# Exploratory computations

The [width 81 notes](../docs/notes/width-eighty-one.md) and [follow-up](../docs/notes/fuse.md) describe the searches and run commands. Run them in this directory. The outputs in this folder are historical logs. The bound at [27 by 27](../docs/notes/twenty-seven-square.md) has a separate C++ search for witnesses. The [direction experiment](../docs/notes/gap27.md) uses Node.js.

These programs and logs are included to explain the discovery process. They carry no proof obligation in the formal results. A failed search is inconclusive unless a separate proof establishes coverage. All constructions and exclusions used for the stated theorems are checked inside Lean.

## Six rows in a mixed-width construction

The [counting note](../docs/notes/mosaic.md) describes the search in [mosaic_all.py](mosaic_all.py) using [arcsix.py](arcsix.py). With CaDiCaL on PATH, run `python experiments/mosaic_all.py` from the repository root. Each process writes temporary files in its own new directory. A timeout is inconclusive. The search has no Lean completeness certificate and is independent of the period proofs.

The [repeat run](../checks/board-search.txt) gave a negative answer for each of the 106 patterns. The order can depend on scheduling.
