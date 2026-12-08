# The Thermodynamic Cost of Heredity

This is the Lean 4 package that accompanies the paper *The Thermodynamic Cost of Heredity* by Michael Mislan (Lixiviant Research). It contains 95 theorems. Every theorem is stated in `Challenge.lean` and proved in `Solution.lean`, in the namespace `HeredityCost`.

The paper compares two ways to store a heritable bit under one reversible chemistry driven by a fuel bath at activity ratio `b`. A *compositional* memory keeps an excess of one of two interconverting forms. A *sequence* memory keeps a bond pattern in a copied strand.

## What is proved here, and what is not

Every numbered theorem, proposition and corollary of the paper is formalized. Appendix G of the paper maps each one to its declarations, and `formalization.yaml` gives the informal statement and paper reference of all 95.

| Section of `Challenge.lean` | Paper | Content |
|---|---|---|
| 1. The unified ledger | Theorem 1, Proposition 2 | Edge balance of every reaction type against the stationary weights, the cycle condition, the pathwise entropy identity, the unit-mass ledger, and the ensemble identity with its boundary term on a finite path law. |
| 2. Composition | Theorems 3 and 4 | Fuel per inherited molecule on the polarized ray, its divergence in slow growth, the drive floor, a unique optimal growth rate, and the copy budget of a mission. |
| 3. Templates | Theorems 5 and 6, Proposition 7 | The specificity ceiling of the tail odds, the zero-order growth criterion, non-negative entropy production, the abortion cost, the kinetic proofreading tax of a whole pipeline, and fair-coin assortment. |
| 4. Proofreading at finite fuel affinity | Theorems 8, 10 and 11, Corollary 9 | The balanced stage, its sharp cap `G*(s, b) = ((1 + √s √b)/(√s + √b))²` and where it is attained, the properties of the cap including `G* ≤ b^κ`, finite speed, and the stage-count and work floors. |
| 5. The horizon | Theorem 12 | Neutral transmission, whose template work eventually exceeds every multiple of `log T`, against transmission under selection. |
| 6. Holding a bit | Theorem 13, Proposition 14, Corollary 15 | The holding floor for any network, its sharpness, the crossover algebra and three exact witnesses. |
| 7. Laboratory formulas | Propositions 16 and 17 | Eigen's length, the odds that selection requires, per-competitor odds and the stoichiometric floor. |

The paper's processes are continuous-time Markov chains. This package does not define them. Each theorem is about the explicit rates, weights, currents or path laws written in its statement. The paper states the following connecting steps as definitions, hypotheses or remarks, and they are not formalized:

- the fluid (large-copy-number) limit;
- the tail law of the copolymer;
- the ensemble ledger for unbounded stopping times;
- the copy-number bound of the companion paper, *From Chemical Heredity to Genetic Templates*, which is the hypothesis of Theorem 4;
- the stationary occupancy of the balanced stage, which defines its odds;
- the multiplicative composition of proofreading stages, a hypothesis of Theorem 11;
- the one-to-one re-indexing of interconversion moves, a hypothesis of Theorem 13.

Numerical illustrations, tables of numerical optima, simulations and literature values are not formalized.

## Build and check

Use the release of Lean selected by `lean-toolchain` and the Mathlib revision in `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake build Challenge
python3 scripts/check_palomar_surface.py
```

The default build treats warnings as errors. The separate Challenge build emits one deliberate placeholder warning per statement. The surface checker compares theorem signatures and definitions and asks Lean to report each solution theorem's axiom dependencies, which are `propext`, `Classical.choice` and `Quot.sound`. Palomar also performs an independent kernel comparison on a fixed public commit.

The eleven modules under `HeredityCostProofs/` hold the proof library. To regenerate the Solution wrapper, run `python3 scripts/generate_solution.py`.

## License

The files in this repository are licensed under Apache-2.0. See [LICENSE](LICENSE).
