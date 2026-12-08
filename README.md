# The Thermodynamic Cost of Heredity

This is the Lean 4 package that accompanies the paper *The Thermodynamic Cost of Heredity* by Michael Mislan (Lixiviant Research). It contains 101 theorems. Every theorem is stated in `Challenge.lean` and proved in `Solution.lean`, in the namespace `HeredityCost`.

The paper compares two ways to store a heritable bit under one reversible chemistry driven by a fuel bath at activity ratio `b`. A *compositional* memory keeps an excess of one of two interconverting forms. A *sequence* memory keeps a bond pattern in a copied strand.

## What is proved here, and what is not

Appendix G of the paper maps its numbered results to the compared declarations. `formalization.yaml` gives each declaration’s informal statement and paper reference.

| Section of `Challenge.lean` | Paper | Content |
|---|---|---|
| 1. The unified ledger | Theorem 1, Proposition 2 | Five reaction-pair identities, a cycle product under stepwise balance, medium entropy on a path, mass accounting for the encoded events, and total entropy on a finite path law. |
| 2. Composition | Theorems 3 and 4 | Fuel per inherited molecule on the polarized ray, its divergence in slow growth, the drive floor, a unique optimal growth rate, and a necessary copy-number lower bound conditional on the companion inequality. |
| 3. Templates | Theorems 5 and 6, Proposition 7 | The specificity ceiling of the tail odds, the zero-order growth criterion, non-negative entropy production, the abortion cost, the kinetic proofreading tax of a whole pipeline, and fair-coin assortment. |
| 4. Proofreading at finite fuel affinity | Theorems 8, 10 and 11, Corollary 9 | The balanced stage, its sharp cap `G*(s, b) = ((1 + √s √b)/(√s + √b))²` and where it is attained, the properties of the cap including `G* ≤ b^κ`, finite speed, and the stage-count and work floors. The stage lower bound diverges for fixed positive target log gain. |
| 5. The horizon | Theorem 12 | An achievable compositional budget and a strict neutral discard-template comparison at the same risk and fuel price. A separate inequality handles one-copy fidelity under selection. |
| 6. Holding a bit | Theorem 13, Proposition 14, Corollary 15 | The holding floor under the finite-network hypotheses, convergence of the supplied pump concentration ratio to the bath ratio, the crossover algebra and three exact witnesses. |
| 7. Laboratory formulas | Propositions 16 and 17 | Eigen's length, the odds that selection requires, per-competitor odds and the stoichiometric floor. |

For a directed reaction, write `R = Π(target)/Π(source)`. Lean checks forward/reverse rate ratio `bR` for birth/unit loss and template incorporation/depolymerization, and `R` for pair input/pair loss, X-to-Y/Y-to-X interconversion, and hydrolysis/ligation. On a closed path, the product is `b` raised to the net fuel use if each step obeys the stated balance law. The proofreading reattachment rate follows from the assumed cycle equation `(b k)d = b(d⁻ u)`. For every list of encoded events, `J_F = ΔB + J_W`. The proofreading label consumes one fuel and releases one waste with zero change in built material.

The driven compositional ledger uses reference weights `Π`. At `b = 1`, detailed balance on every allowed reversible edge and a finite normalizer give an equilibrium probability law. For one slot at positive dilution `p`, the level weights sum to `(2/p)^n` and the normalizer converges for `p > 2`. The sum of jump log-rate ratios is medium entropy production. Total entropy production adds `log P₀(x₀) − log P_τ(x_τ)`, using the endpoint marginals of the path law.

For fixed `ℓ, b > 0` the pump formula gives `b − X/Y = ℓ(b − 1)/(ℓ + χ)`, which tends to zero as the pump rate `χ` grows. The paper's separate flux argument for sharpness of the dissipation floor is informal.

For the abort-on-error cost, each attempt restarts at site one after an error. Conditional on reaching any site, the error probability there is `ε`, so the probability of a faithful `k`-site copy in one attempt is `(1 − ε)^k`. In the 48-site witness, `ε = 10/91`. Counting all incorporations, including those spent on aborted attempts, gives more than 50 incorporations per faithful bit. At one fuel molecule per incorporation, this exceeds the supplied compositional cost benchmark of `12 × (5/2) = 30` fuel molecules per bit. The 48-site witness gives no reliability guarantee for composition.

`clocked_neutral_comparison` checks both daughters at each of `T` divisions and follows one prescribed daughter. At a copy number `M`, the compartment has at most `BM` reaction-clock ticks per division, each consuming at most one fuel. A timeout counts as failure and all fuel already spent is charged. Starting from the companion’s fixed-time return estimate for every prepared newborn, Lean proves that a suitable integer `M` meets risk `δ` and gives work at most `C log T` per scheduled bit per division. The same risk on a neutral independent-site binary template forces higher work eventually under the stated discard and paid-yield assumptions. The constants can depend on the chemistry, word length and risk. [Companion paper, Theorem 2(ii) and the proof of Proposition B.3](https://hexagonmath.org/2612.00580v1)

In the companion’s growing, polarized branch, choose a prepared neighbourhood and a fixed time window that contains the transverse division and return of both sisters except with probability at most `A exp(−cM)`. For fixed word length, `shared_clock_rate` bounds the total reaction rate by a constant times `M`. Represent the stopped chain by an independent Poisson clock with mean `aM` over that window, including idle ticks. A cutoff at `BM` ticks, with integer `B ≥ 2a`, at most doubles the failure bound. Iterating the good-return kernel gives mission failure at most `2TA exp(−cM)`. The constructive choice `M₀ + ⌈2 log(T)/c⌉` suffices for all large `T`. At the same risk, a template that can stop after failure must still deliver at least a fraction `1−δ` of the scheduled correct units in expectation. The theorem retains this factor in the template price.

The paper's processes are continuous-time Markov chains. This package does not define them. Each theorem is about the explicit rates, weights, currents or path laws written in its statement. The paper states the following connecting steps as definitions, hypotheses or remarks, and they are not formalized:

- the fluid (large-copy-number) limit;
- the tail law of the copolymer;
- the ensemble ledger for unbounded stopping times;
- the copy-number bound of the companion paper, *From Chemical Heredity to Genetic Templates*, which is the hypothesis of Theorem 4;
- the fixed-time one-cycle return estimate and the representation of the continuous-time process by an independent Poisson clock and a discrete reaction kernel in Theorem 12(iii);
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

The modules under `HeredityCostProofs/` hold the proof library. To regenerate the Solution wrapper, run `python3 scripts/generate_solution.py`.

## License

The files in this repository are licensed under Apache-2.0. See [LICENSE](LICENSE).
