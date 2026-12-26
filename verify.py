"""Clean build, axiom audit and kernel replay for Paper I. Run after lake exe cache get."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from hashlib import sha256
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
if sys.argv[1:]:
    raise SystemExit("Usage: python3 verify.py")
toolchain = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=root, text=True).strip())
packages = root / ".lake/packages"
pins = json.loads((root / 'lake-manifest.json').read_text())['packages']
for entry in pins:
    git = ['git', '-C', str(packages / entry['name']), 'rev-parse', 'HEAD']
    if subprocess.check_output(git, cwd=root, text=True).strip() != entry['rev']:
        raise SystemExit('Dependency mismatch at ' + entry['name'])

sources = {}
graph = {}
pattern = re.compile(r'^(?:(?:public|meta|private) )*import +([\w.]+)', re.M)
def include(name):
    if name in sources or name.split('.')[0] in ('Init', 'Std', 'Lean','Mathlib','Batteries'):
        return
    base = root
    src = base / (name.replace('.', '/') + '.lean')
    code = src.read_bytes()
    sources[name] = (base, src, sha256(code).hexdigest())
    deps = pattern.findall(code.decode())
    for dep in deps:
        include(dep)
    graph[name] = [dep for dep in deps if dep in sources]

include('TheoremA')
names = set(sources)
include('AuditTheoremA')
include('TheoremAConsistency')
include('Continuum')
include('Audit')
include('Checks')
expected = {}
for line in (root / 'SOURCES.sha256').read_text().splitlines():
    digest, path = line.split('  ', 1)
    expected[path] = digest
if {str(src.relative_to(root)) for _, src, _ in sources.values()} != {
        path for path in expected if path.endswith('.lean')}:
    raise SystemExit('Unexpected project source set')
def digest():
    for path, h in expected.items():
        if sha256((root / path).read_bytes()).hexdigest() != h:
            raise SystemExit('Source mismatch: ' + path)
    return sha256(''.join(h + '  ' + path + '\n' for path, h in sorted(expected.items())).encode()).hexdigest()

print('Theorem A modules:', len(names), flush=True)
print('SHA-256 of sorted SOURCES.sha256:', digest(), flush=True)
todo = graph
order = TopologicalSorter(todo)
order.prepare()
start = time.monotonic()
def stamp(message):
    print(f'[{time.monotonic()-start:.1f}s] {message}',flush=True)

with TemporaryDirectory(prefix='paper-i-', dir=root / '.lake') as temp:
    out = Path(temp)
    paths = [out]
    paths.extend(sorted(packages.glob('*/.lake/build/lib/lean')))
    env = dict(os.environ, PATH=str(toolchain / 'bin') + os.pathsep + os.environ['PATH'],
               LEAN_PATH=os.pathsep.join(map(str,paths)))
    def run(*args):
        r = subprocess.run(args,cwd=root,env=env,capture_output=True,text=True)
        if r.returncode:
            raise RuntimeError(f'Exit {r.returncode} for {args}: {r.stdout}\n{r.stderr}')
        return r.stdout + r.stderr
    print(run('lean','--version').strip(),flush=True)
    def build(name):
        base, src, _ = sources[name]
        target = out / (name.replace('.','/') + '.olean')
        target.parent.mkdir(parents=True,exist_ok=True)
        # Match the original library's build settings for legacy sources.
        # The new proofs and the audit use stricter diagnostics.
        options = ['-j2']
        if name in ['VerificationPilot', 'CardinalProof', 'ClubProof', 'CollapseProofInduction', 'CollapseProof', 'TheoremA', 'TheoremAConsistency', 'AuditTheoremA']:
            options.extend(['-DautoImplicit=false', '-DwarningAsError=true'])
        return run('lean',*options,'--root='+str(base),'-o',str(target),str(src))
    tasks = {}
    count = 0
    with ThreadPoolExecutor(max_workers=int(os.getenv('PAPER_JOBS','6'))) as pool:
        while order.is_active():
            for m in order.get_ready():
                tasks[pool.submit(build,m)] = m
            finished,_ = wait(tasks,return_when=FIRST_COMPLETED)
            for job in finished:
                m = tasks.pop(job)
                log = job.result()
                if 'declaration uses `sorry`' in log:
                    raise SystemExit('Incomplete declaration in ' + m)
                if m == 'AuditTheoremA':
                    audit = log
                if m == 'Audit':
                    print(log.splitlines()[0], flush=True)
                if m == 'TheoremAConsistency':
                    if log.count('depends on axioms: [propext, Classical.choice, Quot.sound]') != 3:
                        raise SystemExit('Unexpected supplementary axiom report')
                    print(log,flush=True)
                order.done(m)
                count += 1
                if count % 100 == 0:
                    stamp(f'Built {count} / {len(todo)} modules')
    stamp(f'Built {count} modules, including checks and audits. No cached project objects used.')
    listed = {l[7:] for l in audit.splitlines() if l.startswith('SOURCE ')}
    if listed != names:
        raise SystemExit('Imported module mismatch: ' + str(listed ^ names))
    report = '\n'.join(l for l in audit.splitlines() if not l.startswith('SOURCE '))
    print(report,flush=True)
    if report.count('depends on axioms: [propext, Classical.choice, Quot.sound]') != 9:
        raise SystemExit('Unexpected axiom report')
    for target in ('TheoremA', 'TheoremAConsistency', 'Continuum'):
        stamp('Starting fresh replay of ' + target + ' and its imports')
        print(run('leanchecker','--fresh','--verbose',target).strip(),flush=True)
        stamp('Fresh replay passed.')
    print('Rechecked source manifest digest:',digest(),flush=True)
