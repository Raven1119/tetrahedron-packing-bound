# Packing density of regular tetrahedra

Verification code for Jizhou Zhang, *An improved upper bound on the packing density of regular tetrahedra*.

## Run the verifier

Use Python 3.9 or later. The script uses only the standard library and requires no network access or input files.

```sh
python3 -I verify.py
```

Keep assertions enabled. The program refuses to run under `-O` or `-OO`.

## Expected results

| Computation | Result |
| --- | ---: |
| One cap and two further neighbors | 440,189 boxes |
| Near cap | 190 cap-distance intervals |
| Far cap | 949,480 boxes |
| Four small offsets | 6,041 rectangles |

The final lines should read

```text
minimum uncovered fraction: 8855233646149891/45686599355233646149891
maximum packing density <= 45686590500000000000000/45686599355233646149891
PASS: all finite checks completed.
```

The script uses integer and rational arithmetic for the finite inequalities. The geometric reductions and error estimates are proved in the paper.

SHA-256 of `verify.py`

```text
8a44ad96f5d7d9931f5e650389bd4977ac5d0b5c063aaa911edc856e89ce9f6d
```
