# FlakeDust

Lean 4 formalization accompanying the paper

> Youyang Shang, *Regular n-flake dusts are never Minkowski measurable*.

## Main results

| Lean declaration | File | Paper |
|---|---|---|
| `FlakeDust.flake_not_measurable` | `FlakeDust/Flake4.lean` | Theorem 4.4 (implies Theorem A) |
| `FlakeDust.not_measurable_ifs` | `FlakeDust/Main.lean` | Theorem C (general planar criterion) |
| `FlakeDust.not_measurable_abstract` | `FlakeDust/Core.lean` | Lemma 3.6 (core lemma) |

`flake_not_measurable`: let `n ≥ 2`, `0 < r < 1`, and assume the first-level polygons
`S_i(K)` of the regular n-gon `K` are pairwise disjoint. Then for every non-empty compact
`F` with `F = ⋃ S_i(F)`, the quotient `λ(F_ε) / ε^(2-D)`, where `D = log n / log(1/r)`,
has no limit as `ε → 0⁺`. In particular, `F` is not Minkowski measurable.

## What is and is not formalized

* `#print axioms` reports only the standard axioms `propext`, `Classical.choice` and
  `Quot.sound` for all three declarations above. The development contains no `sorry`.
* **Kneser's inequality** (Kneser 1951) is not proved here. It enters as the explicit
  hypothesis `KneserTheorem` (defined in `FlakeDust/Main.lean`), not as an axiom.
* The equivalence "the polygons `S_i(K)` are pairwise disjoint ⇔ `r < R_n`"
  (Proposition 4.5 of the paper) is proved on paper only. The Lean theorem uses
  pairwise disjointness as its hypothesis.

## Files

| File | Content |
|---|---|
| `Core.lean` | Telescoping argument, second differences of Kneser functions, mean value estimates, log-periodicity, core lemma |
| `Periodic.lean` | Parallel sets and Lebesgue measure under homotheties; log-periodicity |
| `Lens.lean` | Lower bound for the area of the intersection of two discs |
| `Overlap.lean` | Inclusion–exclusion (Bonferroni) bounds for the overlap function |
| `Slab.lean` | Strip estimate: the overlap at first contact is `o(t)` |
| `Main.lean` | General criterion `not_measurable_ifs` |
| `IFSLemmas.lean` | Lemmas on homothety IFS: vertices lie in `F`, minima of linear functionals, null contact sets |
| `Flake.lean` | Regular n-gon: vertices, reflections |
| `Flake2.lean` | Linear functionals, `0` lies in the convex hull |
| `Flake3.lean` | Separation lemmas; disjointness implies a positive gap |
| `Flake4.lean` | Main theorem `flake_not_measurable` |

The folder `numerics/` contains the Python scripts used for the numerical checks
reported in the paper (NumPy and SciPy required).

## Building

Requires [elan](https://github.com/leanprover/elan). The Lean and Mathlib versions are
pinned by `lean-toolchain` (`leanprover/lean4:v4.37.0-rc2`) and `lake-manifest.json`.

```
lake exe cache get
lake build
```

## License

MIT, see `LICENSE`.
