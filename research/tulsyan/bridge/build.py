"""Private Lean build of just the named SpectralBooks modules and their imports."""
import concurrent.futures as cf
from collections import Counter
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys

out = Path(os.environ["B"])
roots = {"OAI": Path(os.environ["O"]), "FixedPointTheorems": out / "fixed",
         "Lemmata": out / "lem/lean"}
deps = {}
external = set()


def source(name):
    return Path(name.replace(".", "/") + ".lean")


def root(name):
    return roots.get(name.split(".")[0])


def visit(name):
    if name in deps:
        return
    if not root(name) or not root(name).exists():
        external.add(name.split(".")[0])
        return
    imports = re.findall(r"^(?:public |meta )*import (\S+)",
                         (root(name) / source(name)).read_text(), re.M)
    deps[name] = [m for m in imports if root(m)]
    for m in imports:
        visit(m)


def target(name):
    return out / source(name).with_suffix(".olean")


def build(name):
    f = target(name)
    # The pinned Lemmata sources use Lean's module system. An isolated
    # .olean copied from another build is insufficient for imports.
    if f.is_file() and (not name.startswith("Lemmata.") or all(
            f.with_suffix(ext).is_file() for ext in (".olean.server", ".olean.private", ".ir"))):
        return
    f.parent.mkdir(parents=True, exist_ok=True)
    args = ["lean", "-j1"]
    if not name.startswith("Lemmata."):
        args.append("-DautoImplicit=false")
    subprocess.run(args + ["-o", f, source(name)], cwd=root(name), check=True)


for mod in sys.argv[1:]:
    visit("OAI.LinearAlgebra.SpectralBooks." + mod)
print(Counter(m.split(".")[0] for m in deps), "external", sorted(external), flush=True)
assert external <= {"Lean", "Mathlib", "Std", "Batteries", "Qq", "Aesop"}, external
graph = TopologicalSorter(deps)
graph.prepare()
running = {}
pending = []
count = 0
workers = min(4, max(1, int(os.getenv("BRIDGE_JOBS", "3"))))
with cf.ThreadPoolExecutor(workers) as pool:
    while graph.is_active():
        pending.extend(graph.get_ready())
        while pending and len(running) < workers:
            m = pending.pop()
            running[pool.submit(build, m)] = m
        for f in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
            f.result()
            count += 1
            m = running.pop(f)
            graph.done(m)
            print(count, m, flush=True)
