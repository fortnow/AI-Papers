# Checks for "The Gilmer–Koucký–Saks Game Has Subpolynomial Cost"

Both scripts use only the Python standard library.

- `r2_sec4.py` is an independent implementation of the local-basis protocol (Proposition 12 and
  Theorem 3). Part A checks every arrival order of one block for seven small parameter sets.
  Part B runs the two instances of Theorem 3 on sampled and adversarially steered orders.
  `python3 r2_sec4.py` takes about two minutes.
- `round2_checks.py` checks the end-of-block marker rule, the integer rounding in the proof of
  Theorem 1 and the online encoder of the local-basis protocol against reverse elimination.

These scripts test the constructions; the guarantees come from the proofs in the paper.
