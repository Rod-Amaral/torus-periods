# Sixteen more widths in the calculators

[Overview](../README.md) · [Verification](verification.md) · [Lean output](../checks/numerical.txt) · [All test cases](../checks/period-cases.csv)

Both calculators use these individual Lean results directly. The first two rows give two possible values each. In the other fourteen rows Lean proves that the displayed period is the least one. These examples go beyond the families recognized by the earlier calculators.

| Width | Least period or remaining possibilities | Lean declaration |
| ---: | ---: | --- |
| 2,874 | 1,541,491,098,624 or 3,082,982,197,248 | [`Torus.Duplex.Ridge.Lock.width2874`](../proofs/Depth/TorusFiveArborLockPeriod.lean#L70) |
| 2,994 | 1,672,904,254,464 or 3,345,808,508,928 | [`Torus.Duplex.Ridge.Mosaic.width2994`](../proofs/Depth/TorusFiveArborMosaicPeriod.lean#L56) |
| 3,786 | 5,350,060,689,408 | [`Torus.Duplex.Ridge.Mosaic.width3786`](../proofs/Depth/TorusFiveArborMosaicPeriod.lean#L46) |
| 4,098 | 6,268,179,105,792 | [`Torus.High.width4098`](../proofs/Orbit/TorusFiveArborOrbitRaySpringExamples.lean#L24) |
| 31,818 | 27,206,692,038,918,144 | [`Torus.Duplex.Ridge.Lock.width31818`](../proofs/Depth/TorusFiveArborLockPeriod.lean#L48) |
| 31,854 | 27,268,292,076,650,496 | [`Torus.Duplex.Ridge.Lock.width31854`](../proofs/Depth/TorusFiveArborLockPeriod.lean#L55) |
| 31,938 | 27,412,296,386,494,464 | [`Torus.Duplex.Ridge.Lock.width31938`](../proofs/Depth/TorusFiveArborLockPeriod.lean#L62) |
| 31,998 | 27,515,388,797,927,424 | [`Torus.Duplex.Ridge.Mosaic.width31998`](../proofs/Depth/TorusFiveArborMosaicPeriod.lean#L49) |
| 32,826 | 28,957,823,454,560,256 | [`Torus.High.width32826`](../proofs/Orbit/TorusFiveArborOrbitRaySpringExamples.lean#L35) |
| 118,194 | 4,505,075,699,898,580,992 | [`Torus.Duplex.Partial.width118194`](../proofs/Orbit/TorusFiveArborOrbitRayExample.lean#L26) |
| 118,254 | 4,509,650,773,941,092,352 | [`Torus.Duplex.Partial.width118254`](../proofs/Orbit/TorusFiveArborOrbitRayWider.lean#L16) |
| 2,840,258 | 353,249,199,743,949,521,027,072 | [`Torus.Duplex.Ridge.Palette.width2840258`](../proofs/Orbit/TorusFiveArborOrbitRayPowerExample.lean#L22) |
| 3,189,282 | 2,834,071,598,074,508,127,240,192 | [`Torus.Duplex.Partial.width3189282`](../proofs/Orbit/TorusFiveArborOrbitRayThreshold.lean#L26) |
| 4,952,806 | 3,352,099,886,504,363,589,369,856 | [`Torus.Duplex.Ridge.Palette.width4952806`](../proofs/Orbit/TorusFiveArborOrbitRayPowerExample.lean#L44) |
| 28,697,826 | 16,521,727,953,572,188,676,450,942,976 | [`Torus.Duplex.Partial.width28697826`](../proofs/Depth/TorusFiveArborPlusExample.lean#L19) |
| 28,699,674 | 16,523,855,859,450,429,417,745,022,976 | [`Torus.Duplex.Partial.width28699674`](../proofs/Orbit/TorusFiveArborOrbitRayLarge.lean#L17) |

For example, run `python cap.py 118254` or `node cap.mjs 118254`. The output starts with a period that always works for the general construction. Its last line for this example is the least period. The former can be larger.

The [Lean readback](../tools/examples.lean) prints the exact statements and their axiom dependencies. [The Python test](../tools/check_cap.py) checks the saved cases and runs independent exhaustive searches for widths 2, 3 and 4. The tests at large widths check that the programs reproduce the theorems. They do not enumerate all configurations on those grids.
