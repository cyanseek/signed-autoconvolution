# Lean verification of the one-frequency estimates

[Transfer.lean](Transfer.lean) proves several of the analytical steps used in the [candidate lower bound](README.md). It uses Lean and Mathlib 4.36.0. From the root of this repository, with Lean and Lake available, run

```sh
cd lean
lake exe cache get
lake env lean -j1 ../transfer/Transfer.lean
```

The file imports Mathlib only. It requires neither the upper-bound data nor the external nested certificate. Its final nine commands display the axioms of the principal lemmas. The run on the pinned Mathlib revision reported only `propext`, `Classical.choice` and `Quot.sound`.

## What is checked

* `single_atom` constructs a point and a nonnegative atom on an arbitrary short cell. It proves preservation of the selected complex moment, a lower bound on the mass removed and a simultaneous estimate for every other exponential. The derivative identity `remainder` and the two-sided positive weight bound `weight_lower` give the analytic estimates.
* `cell_variance` proves the sharp lower bound $m^3/48$ for the second moment of a measure bounded by twice Lebesgue measure. `saving_sum` proves the finite cubic inequality. `first_saving` and `second_saving` check the two numerical budgets.
* `abs_first_moment` bounds the integral of $|t|$ against the capped measure. `fourier_move` turns that bound into a Fourier variation bound. `localization_on_arc` proves the improved first-arc radius estimate under the specified crossing, arc, closeness and sinc assumptions.
* `ratio` identifies the frequency factor and `numerical_target` checks the arithmetic relating $\beta$, $\delta$, the claimed value and the previous candidate.

## Scope

The Lean file covers these estimates only. The global construction from the cells, the central-mass and tile checks, and the use of the nested certificate are in [the written argument](README.md). The arithmetic checker [verify.py](verify.py) is separate. The final candidate $180000000/134999999$ has not been formalized end to end.
