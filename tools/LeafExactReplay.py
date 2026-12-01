# /// script
# requires-python = ">=3.11"
# dependencies = []
# [tool.optima]
# kind = "tool"
# owner = "open-math-lab"
# purpose = "Solver-free verification of both certificates for exact F leaf optimum"
# side_effects = "none"
# expires = ""
# ///
"""Verify the frozen CNF refutation and the independent original-graph witness."""
import importlib.util
import itertools
import json
from pathlib import Path

def main():
    import argparse
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    ROOT=Path(__file__).resolve().parents[1]
    E=ROOT/"evidence"
    source=E/"leaf-port-proof-v1/inputs/verification/LeafPortProof.py"
    spec=importlib.util.spec_from_file_location("leaf_proof_frozen",source)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.replay(E/"leaf-port-proof-v1/output.log")
    line=next(x for x in (E/"residual-witness-v1/output.log").read_text(encoding="utf8").splitlines() if x.startswith("LEAF_PATCH_WITNESS "))
    D={tuple(p) for p in json.loads(line.split(" ",1)[1])["D"]}
    V={(x,y) for x,y in itertools.product(range(27),repeat=2) if (x//3,y//3) not in {(6,1),(5,2),(7,2)} and (x%3,y%3)!=(1,1)}
    assert len(V)==624 and len(D)==159 and D<=V
    assert all(any(abs(x-a)+abs(y-b)<=1 for a,b in D) for x,y in V)
    assert all(abs(x-a)+abs(y-b)>1 for (x,y),(a,b) in itertools.combinations(D,2))
    print("ORIGINAL_WITNESS_PASS",len(V),len(D),flush=True)
    print("EXACT_LEAF_GAMMA_I_159",flush=True)

if __name__=="__main__":
    main()
