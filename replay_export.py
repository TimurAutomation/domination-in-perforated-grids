#!/usr/bin/env python3
"""Replay an archived, byte-verified challenge/solution pair with stock Comparator."""
import argparse,hashlib,json,subprocess,tempfile,zipfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
REV="fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
def main():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument("archive",type=Path);p.add_argument("packet")
 p.add_argument("mathlib",type=Path,nargs="?");p.add_argument("--check-only",action="store_true")
 a=p.parse_args()
 cfg=ROOT/"verification"/("comparator.json" if a.packet=="original" else "comparator-"+a.packet+".json")
 json.loads(cfg.read_text())
 prefix="" if a.packet=="original" else a.packet+"-"
 names=[prefix+"challenge.ndjson",prefix+"solution.ndjson"]
 with zipfile.ZipFile(a.archive) as z,tempfile.TemporaryDirectory(prefix="m11-export-") as tmp:
  manifest={e["name"]:e for e in json.loads(z.read("manifest.json"))}
  files=[]
  for n in names:
   dst=Path(tmp)/n;h=hashlib.sha256();size=0
   with z.open(n) as src,dst.open("wb") as w:
    for c in iter(lambda:src.read(1024*1024),b""):h.update(c);size+=len(c);w.write(c)
   if h.hexdigest()!=manifest[n]["sha256"] or size!=manifest[n]["size"]:raise ValueError("Export mismatch: "+n)
   files.append(dst)
  print("ARCHIVE_PAIR_PASS",a.packet,flush=True)
  if not a.check_only:
   if a.mathlib is None:p.error("mathlib checkout required for replay")
   m=a.mathlib.resolve()
   if subprocess.check_output(["git","rev-parse","HEAD"],cwd=m,text=True).strip()!=REV:raise ValueError("mathlib revision mismatch")
   subprocess.run(["lake","comparator","--config",str(cfg),"--challenge-from-export",str(files[0]),"--solution-from-export",str(files[1])],cwd=m,check=True)
   print("COMPARATOR_PASS",a.packet,flush=True)
if __name__=="__main__":main()
