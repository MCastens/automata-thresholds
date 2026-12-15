"""Run in a disposable directory. Fail on missing obligations, unknown or satisfiable results."""
import sys, tempfile, shutil, subprocess
from pathlib import Path
if not __debug__: raise RuntimeError("Assertions must be enabled")
root=Path(__file__).resolve().parent
def run(*args,cwd=root):
    return subprocess.run(args,cwd=cwd,check=True,capture_output=True,text=True).stdout.strip()
print(run("z3","-version"))
with tempfile.TemporaryDirectory() as tmp:
    dest=Path(tmp)
    for s in (root/"smt").rglob("*.py"):
        path=dest/s.relative_to(root/"smt")
        path.parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(s,path)
    for script in sorted(dest.rglob("*.py")):
        run(sys.executable,script.name,cwd=script.parent)
    stored={x.relative_to(root/"smt") for x in (root/"smt").rglob("*.smt2")}
    built={x.relative_to(dest) for x in dest.rglob("*.smt2")}
    if len(stored)!=50 or stored!=built:raise RuntimeError(stored^built)
    for key in sorted(stored):
        if (root/"smt"/key).read_bytes()!=(dest/key).read_bytes():raise RuntimeError(key)
        result=run("z3",str(dest/key))
        if result!="unsat":raise RuntimeError((key,result))
        print(key,result)
print(run(sys.executable,"direct.py"))
