"""Rebuild the project, audit all proof declarations and replay six roots.

Run python3 verify.py after lake exe cache get. Only the pinned upstream
packages may supply cached objects. See VERIFICATION.md and SUPPLEMENT.md.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
PACKAGES = ROOT / ".lake/packages"
MANIFEST = ROOT / "SOURCES.sha256"
REPLAYS = ("TheoremA", "TheoremAConsistency", "Continuum",
           "SingularRelease", "OmegaAD.Answer", "OmegaAD.Ccc")
# Driver, theorem roots, project module count, declaration count, named checks.
AUDITS = (
    ("AuditTheoremA", ("TheoremA",), 842, 18476, 9),
    ("Audit", ("TheoremAConsistency", "Continuum"), 918, 19383, 1434),
    ("SingularInspect", ("SingularRelease",), 1256, 24995, 1272),
    ("OmegaAD.AnswerAudit", ("OmegaAD.Answer",), 1431, 35124, 76),
    ("OmegaAD.CccAudit", ("OmegaAD.Ccc",), 1341, 32999, 31),
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:(?:private|public|meta) )*import +([\w.]+)", re.M)
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)
STRICT = {"VerificationPilot", "CardinalProof", "ClubProof", "CollapseProofInduction",
          "CollapseProof", "TheoremA", "TheoremAConsistency", "AuditTheoremA"}
START = time.monotonic()


def stamp(message):
    print(f"[{time.monotonic() - START:.1f}s] {message}", flush=True)


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def command(*args, env=None):
    p = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, text=True, encoding="utf-8")
    msg = p.stdout + p.stderr
    check(p.returncode == 0, f"Exit {p.returncode} for {args}\n{msg}")
    return msg


def sources():
    raw = MANIFEST.read_bytes()
    entries = {}
    for line in raw.decode().splitlines():
        digest, name = line.split("  ", 1)
        path = ROOT / name
        check(name not in entries and path.resolve() == path and ROOT in path.parents,
              "Invalid manifest entry: " + name)
        check(sha256(path.read_bytes()).hexdigest() == digest, "Source mismatch: " + name)
        entries[name] = path
    check(set(n for n in entries if not n.endswith(".lean")) ==
          {"lean-toolchain", "lake-manifest.json", "lakefile.toml", "verify.py"},
          "Build configuration missing from manifest")
    return sha256(raw).hexdigest(), {p for n, p in entries.items() if n.endswith(".lean")}


def upstream():
    paths = []
    for pin in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
        pkg = PACKAGES / pin["name"]
        rev = command("git", "-C", str(pkg), "rev-parse", "HEAD").strip()
        check(rev == pin["rev"], "Unexpected revision for " + pin["name"])
        lib = pkg / ".lake/build/lib/lean"
        if lib.is_dir():
            paths.append(lib)
    return sorted(paths)


def module_path(name):
    # Singular is a separate Lake source directory, not part of module names.
    base = ROOT / "Singular" if name.startswith("Singular") else ROOT
    return base, base / (name.replace(".", "/") + ".lean")


def closure(graph, roots):
    todo, found = list(roots), set()
    while todo:
        mod = todo.pop()
        if mod not in found:
            found.add(mod)
            todo.extend(graph[mod])
    return found


def project(files):
    graph = {}

    def visit(name):
        if name in graph or name.split(".")[0] in {"Init", "Std", "Lean", "Mathlib", "Batteries"}:
            return
        _, path = module_path(name)
        check(path in files, "Undeclared import: " + name)
        graph[name] = []
        for dep in IMPORT.findall(path.read_text(encoding="utf-8")):
            visit(dep)
            if dep in graph:
                graph[name].append(dep)

    for name in (*REPLAYS, "Checks", *(d for d, *_ in AUDITS)):
        visit(name)
    check(files == {module_path(m)[1] for m in graph}, "Manifest and import graph disagree")
    check(len(graph) == 2004, "Unexpected number of project modules")
    for driver, roots, count, _, _ in AUDITS:
        deps = closure(graph, roots)
        check(len(deps) == count and closure(graph, [driver]) == deps | {driver},
              "Unexpected audit scope: " + driver)
    return graph


def named_checks(driver, log, total):
    body = module_path(driver)[1].read_text(encoding="utf-8")
    requested = re.findall(r"^#print axioms (\S+)", body, re.M)
    reports = REPORT.findall(log)
    check(total == len(requested) == len(reports), f"Missing reports for {driver}: {len(reports)}")
    # Some requests use names shortened by an open namespace.
    actual = [full for full, _ in reports]
    for short in sorted(requested, key=len, reverse=True):
        full = next((a for a in actual if a == short or a.endswith("." + short)), None)
        check(full is not None, "Missing named check: " + short)
        actual.remove(full)
    for full, deps in reports:
        used = {a.strip() for a in deps.split(",")} if deps else set()
        check(used <= AXIOMS, f"Unexpected axioms for {full}: {used - AXIOMS}")


def audit(graph, logs):
    for driver, roots, mods, decls, tests in AUDITS:
        log = logs[driver]
        if driver == "Audit":
            # The original exhaustive finite audit checks its file list in Lean.
            summary = f"Checked {decls} declarations in {mods} project modules, including the root and supplement."
        else:
            imported = {line[7:] for line in log.splitlines() if line.startswith("SOURCE ")}
            check(imported == closure(graph, roots), "Loaded modules differ from source imports: " + driver)
            summary = f"Audited {decls} declarations in {mods} modules."
        check(summary in log, "Unexpected scope or totals for " + driver)
        named_checks(driver, log, tests)
        print(f"{driver}: {summary} Named reports: {tests}.", flush=True)
    named_checks("TheoremAConsistency", logs["TheoremAConsistency"], 3)
    print("TheoremAConsistency: 3 additional named reports.")
    print("All declaration audits passed. Allowed axioms: propext, Classical.choice, Quot.sound.")
    for driver in ("AuditTheoremA", "TheoremAConsistency", "SingularInspect",
                   "OmegaAD.AnswerAudit", "OmegaAD.CccAudit"):
        lines = logs[driver].splitlines()
        if os.getenv("PAPER_DETAILS") == "1":
            print("\n".join(line for line in lines if not line.startswith("SOURCE ")))
        else:
            for line in lines:
                if line.startswith("'") and any(x in line for x in (
                        "TheoremA.", "Signal.Release.joint'", "Signal.Release.existence'",
                        "SingularHeight.main'", "BooleanOrders.uniform'", "OmegaAD.answer'",
                        "OmegaAD.ccc_endpoint'")):
                    print(line)


def build(graph, out, tool, env, jobs):
    order = TopologicalSorter(graph)
    order.prepare()
    logs, tasks = {}, {}
    keep = {"TheoremAConsistency"} | {d for d, *_ in AUDITS}

    def compile_one(name):
        base, path = module_path(name)
        target = out / (name.replace(".", "/") + ".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        flags = ["-j2"]
        if name in STRICT or name.startswith(("Singular", "OmegaAD.", "PaperII.")):
            flags.extend(["-DautoImplicit=false", "-DwarningAsError=true"])
        log = command(str(tool / "lean"), *flags, "--root=" + str(base),
                      "-o", str(target), str(path), env=env)
        check("declaration uses " + chr(96) + "sorry" not in log, "Incomplete declaration: " + name)
        return log

    count = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            for mod in order.get_ready():
                tasks[pool.submit(compile_one, mod)] = mod
            for task in wait(tasks, return_when=FIRST_COMPLETED).done:
                name = tasks.pop(task)
                log = task.result()
                if name in keep:
                    logs[name] = log
                order.done(name)
                count += 1
                if count % 100 == 0:
                    stamp(f"Built {count} / {len(graph)} modules")
    stamp(f"Built {count} modules, including checks and audits. No cached project objects used.")
    return logs


def main():
    if sys.argv[1:]:
        raise SystemExit("Usage: python3 verify.py")
    digest, files = sources()
    paths = upstream()
    graph = project(files)
    tool = Path(command("lean", "--print-prefix").strip()) / "bin"
    jobs = int(os.getenv("PAPER_JOBS", "6"))
    parallel = int(os.getenv("PAPER_REPLAYS", "1"))
    print("SHA-256 of SOURCES.sha256:", digest)
    print(f"Project files: {len(graph)} Lean modules. Build workers: {jobs}. Replay workers: {parallel}.")
    with TemporaryDirectory(prefix="paper-i-", dir=ROOT / ".lake") as temp:
        out = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *paths])),
                   PATH=str(tool) + os.pathsep + os.environ["PATH"])
        version = command(str(tool / "lean"), "--version", env=env).strip()
        check("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, "Wrong Lean revision")
        print(version, flush=True)
        logs = build(graph, out, tool, env, jobs)
        audit(graph, logs)

        def replay(name):
            stamp("Starting fresh kernel replay of " + name)
            msg = command(str(tool / "leanchecker"), "--fresh", "--verbose", name, env=env)
            check("replaying " + name + " with --fresh" in msg, "No fresh replay of " + name)
            stamp("Fresh kernel replay passed for " + name)

        with ThreadPoolExecutor(max_workers=parallel) as pool:
            list(pool.map(replay, REPLAYS))
    check(sources() == (digest, files) and upstream() == paths, "Inputs changed during verification")
    stamp("Rechecked source manifest and dependency revisions. All checks passed.")


if __name__ == "__main__":
    main()
