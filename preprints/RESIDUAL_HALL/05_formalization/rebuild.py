"""Recompile and inspect every named declaration added to Paper 2 through Preprint 1.0."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import zipfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "lean"
ORDER = ["CycleBand", "CycleProjection", "Averaging", "LowTable", "LowBounds",
         "Attainment", "TariffData", "Tariff", "Maxima", "PaperTwoR3",
         "GeneralCycle", "GeneralSampler", "FairDirections", "PaperTwoPreprint"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def inspect_sources():
    names = {}
    for file in sorted(SRC.glob("*.lean")):
        data = file.read_text(encoding="utf8")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|sorryAx)\b", data):
            raise ValueError(file)
        for line in data.splitlines():
            if line.startswith("namespace "):
                ns = line.split()[1]
            match = re.match(r"^(theorem|def|abbrev) (\w+)",line)
            if match:
                name = ns + "." + match[2]
                if name in names:
                    raise ValueError(name)
                names[name] = [file.stem,match[1]]
    return names

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("base",type=Path,help="completed output of clean_build.py")
    ap.add_argument("out",type=Path,help="new empty destination, created by this script")
    args = ap.parse_args()
    base, out = args.base.resolve(), args.out.resolve()
    freeze = json.loads((ROOT/"freeze.json").read_bytes())
    def inventory():
        return {p.name:digest(p) for p in SRC.glob("*.lean")}
    if inventory()!=freeze["sources"] or set(ORDER)!={f.stem for f in SRC.glob("*.lean")}:
        raise ValueError("Extension inventory")
    if digest(ROOT/"frozen_sources.zip") != freeze["base_zip"]:
        raise ValueError("Archive hash")
    with zipfile.ZipFile(ROOT/"frozen_sources.zip") as z:
        key, = [k for k in z.namelist() if k.endswith("/freeze/sources.json")]
        plan = json.loads(z.read(key))
    current = json.loads((base/"sources.json").read_bytes())
    if any(current[k]!=plan[k] for k in ("sources","paper1","spec_blob")):
        raise ValueError("Base source plan")
    exe = os.environ.get("LEAN_EXE","lean")
    version = subprocess.check_output([exe,"--version"],text=True).strip()
    if version!=current["lean"] or "4.35.0-rc3" not in version:
        raise ValueError(version)
    for module in current["sources"]:
        path = base.joinpath(*module.split(".")).with_suffix(".olean")
        if digest(path)!=(base/(module+".ok")).read_text():
            raise ValueError(module)
    deps = [Path(x).resolve() for x in os.environ["LEAN_PATH"].split(os.pathsep) if x]
    for dep in deps+[base]:
        if any((dep/(name+".olean")).exists() for name in ORDER):
            raise ValueError(f"Extension in dependency path {dep}")
    names = inspect_sources()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[out,base,*deps])))
    out.mkdir(parents=True)
    print(version,flush=True)
    print("Base receipts",len(current["sources"]),flush=True)
    def run(module, cmd, data=None):
        proc = subprocess.run([exe,"-j2","-M","5800",*cmd],cwd=SRC,env=env,
                              input=data,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (out/(module+".log")).write_bytes(proc.stdout)
        msg = proc.stdout.decode("utf8")
        if proc.returncode or "declaration uses 'sorry'" in msg:
            raise ValueError((module, proc.returncode, msg[:1600]))
        return msg
    for mod in ORDER:
        target = out/(mod+".olean")
        log = run(mod,["-R",".","-o",target,mod+".lean"])
        (out/(mod+".ok")).write_text(digest(target))
        print(mod,"PASS",log.count("warning:"),"warnings",flush=True)
    code = "import PaperTwoPreprint\n"
    for name in sorted(names):
        code += f"#check @{name}\n#print axioms {name}\n"
    log = run("declarations",["--stdin"],code.encode())
    axioms = {}
    for name, deps in re.findall(r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]",log):
        axioms[name] = sorted(d.strip() for d in deps.split(",") if d.strip())
    for name in re.findall(r"'([^'\n]+)' does not depend on any axioms",log):
        axioms[name] = []
    if set(names)!=set(axioms) or any(set(ds)-ALLOWED for ds in axioms.values()):
        raise ValueError((set(names)^set(axioms),"axiom mismatch"))
    if inventory()!=freeze["sources"]:
        raise ValueError("Sources changed during compilation")
    report = {k:dict(module=names[k][0],kind=names[k][1],axioms=axioms[k]) for k in sorted(names)}
    (out/"axioms.json").write_bytes((json.dumps(report,indent=2)+"\n").encode())
    print("PASS",len(names),"declarations,",sum(kind=="theorem" for _,kind in names.values()),"theorems")

if __name__=="__main__":
    main()
