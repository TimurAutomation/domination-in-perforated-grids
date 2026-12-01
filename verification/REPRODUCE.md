# Reproducibility


Use Linux, Python 3, Git and Elan with Lean 4.36.0. The dependency is mathlib4 at commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. A prepared mathlib checkout may be reused:

    git clone https://github.com/leanprover-community/mathlib4.git mathlib4
    cd mathlib4
    git checkout fc4f59e577feb1a4956671bc04ac18aaaf8cd842
    lake exe cache get
    cd ..
    python3 /path/to/this/replay.py /path/to/mathlib4 all --out /path/to/new-build

The replay script supports selecting individual targets, resuming validated checkpoints and checking proof exports. Run it with --help for the available options. The exact source inventory and dependency graph are pinned in source-lock.json and dependencies.json. Each challenge has a separate solution. The statements and verification evidence are listed in [the theorem index](../publication/THEOREMS.md).

The recorded clean build compiled all 386 project modules. The main formal targets have recorded kernel acceptance, with a composite receipt for the width-three enumeration theorem and combined acceptance for the count/family targets. See the [verification ledger](../publication/VERIFICATION.md) for precise scope.

The historical export archive is available as [proof-exports.zip](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/download/v1.0.0/proof-exports.zip); see [EXPORT-ARCHIVE.md](EXPORT-ARCHIVE.md).
