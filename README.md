# growing-host-lean4

Lean 4 formalization of a selection of the PDE results of **"Tumour invasion fronts in a growing host"** (Alan Okpechi Calderón, Independent Researcher, `Okpechicalderon@gmail.com`): 15 deep statements and 13 main theorems; the tables below list what is and is not formalized. The statements are transcribed from revision 3 of the manuscript; revision 4 is in [`paper/`](paper/) and changes no statement that the Lean code transcribes.

- **Release:** v1.1.0 (v1.0.0 is the only earlier release; see "Correction to v1.0.0").
- **Toolchain:** Lean `v4.33.1`, Mathlib `v4.33.1`.
- **License:** MIT (Copyright © 2026 Alan Okpechi; see `LICENSE`).
- **Simulation code and data for the paper:** Zenodo, all-versions DOI [10.5281/zenodo.25549521](https://doi.org/10.5281/zenodo.25549521) (the paper's tables and figures were generated with version 2.1). That DOI archives the numerical code, not this Lean project.

## Paper

Revisions 3 and 4 of the paper "Tumour invasion fronts in a growing host: spreading, front coherence, pushed–pulled transitions, and radial geometry" (Alan Okpechi Calderón, Independent Researcher; preprint, not peer reviewed) are in [`paper/`](paper/), as PDFs with their LaTeX sources; [`paper/README.md`](paper/README.md) lists the files there. The Lean docstrings of `Deep.lean`, `Main.lean` and the core files cite theorem labels and line numbers of `growing_host_rev3.tex`; the headers of the proof modules cite rev 3 or rev 4 line numbers, as marked there (labels are the same in both). Paper DOI of rev 3 (the published version): [10.5281/zenodo.25552097](https://doi.org/10.5281/zenodo.25552097) (all versions: [10.5281/zenodo.25552096](https://doi.org/10.5281/zenodo.25552096)); rev 4 has no DOI of its own yet. The paper makes no claim about this Lean code and does not rely on it.

## What this is, and what it is not

In v1.1.0 every theorem of the library is proved in Lean: the library contains **no `sorry`** and declares **no custom `axiom`**. `#print axioms` reports only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) for every one of the 1030 public theorems and lemmas (compiler-generated declarations excluded), and `Audit.lean` pins each of these footprints with `#guard_msgs`.

- **`GrowingHost/Deep.lean`** states the 15 deep PDE steps of the paper (spreading bounds, front positions, washout, comparison, energy, non-existence, log-gradient and Bramson-delay results). All 15 are proved: 12 by `exact <name>_proof ...`, where `<name>_proof` lives in a separate proof module and has exactly the same binders and type; `colson_m2_dilution_bound` (lemma 11) is proved in `Deep.lean` itself; `fkpp_dirichlet_lower_1d` (lemma 2) and `fkpp_sat_bramson_1d` (lemma 10) are derived from lemmas 13 and 14. No statement of `Deep.lean` was changed to make it provable: statements and binders are byte-identical to the v1.1.0 statements that carried `sorry` (only proof lines, imports and comments changed).
- **`GrowingHost/Main.lean`** derives the paper's main theorems (13 theorems) from `Deep.lean` and the algebra, calculus and closed-form facts of `Clocks.lean`, `Thresholds.lean` and `Stretching.lean`. All 13 are proved.
- **Conditional and formal results.** Results that the manuscript lists as conditional appear only with the companion paper's results as explicit hypotheses (the assumption structure `StaticColsonSpeed`; for example `goal5_thm_pulled_dominance`, Theorem (barrier)(a)). From the formal (non-rigorous) Proposition (adjoint) only an algebraic identity is proved (`level_set_gauge_identity`). Conjectural statements are not theorems: they are unproved `Prop` definitions in `GrowingHost/Conjectures.lean`, and no theorem uses them.

What Lean certifies is that each formal statement follows from its formal hypotheses. That each formal statement says what the paper's theorem says is not machine-checked: it was compared with the paper in hostile-referee passes run by AI agents (Claude sub-agents), and each `Deep.lean` docstring gives the paper location and every deviation. Not every result of the paper is formalized (see the tables below), and some hypotheses are objects that are assumed rather than constructed (see "What is not claimed").

## Status

### Correction to v1.0.0

**What was wrong.** In **v1.0.0** the PDE solution structures in `Framework.lean` (`FKPPSol`, `AlleeSol`, `ColsonSol`, `RadialHeatSol`) imposed the equations only for t > 0 and had no field linking the value at t = 0 to the solution for t > 0 (no initial trace, no continuity at t = 0). The value of a "solution" at t = 0 was therefore unrelated to its values for t > 0, so every initial-data hypothesis said nothing about the solution. As the audit showed by explicit counterexamples (argued on paper; one of them is compiled in Lean below), 14 of the 15 `sorry` statements in `Deep.lean` were false as written, 10 of the 12 `sorry`-dependent theorems in `Main.lean` were false as written, and 5 of the 6 conjectures were disprovable. `no_stationary_comoving` and the two theorems derived from it (`goal3_thm_no_exact_1d`, `goal5_thm_nonexist`) do not involve initial data; they are true, and v1.1.0 proves them in Lean (it also narrows lemma 9 to the paper's C¹ matrix and C² profile). The 79 sorry-free v1.0.0 declarations were not affected. The paper does not rely on the Lean code, so the defect in the Lean transcription does not affect the paper.

**Evidence that v1.0.0 was inconsistent.** The following file compiles against tag `v1.0.0` and derives `False` from the `sorry`'d lemma `ode_washout_ceiling`: the function that is 0 at t = 0 and equals the steady state 1 for t > 0 (growth law g ≡ 1) satisfied every field of the v1.0.0 `FKPPSol`, and the lemma's bound at t = 1 with m₀ = 1/2 would give 1 ≤ e/(1+e) < 1.

```lean
-- compiles against tag v1.0.0; `#print axioms` gives [propext, sorryAx, Classical.choice, Quot.sound]
theorem false_of_ode_washout_ceiling : False := by
  have h := ode_washout_ceiling constLaw 1 jumpSol (m0 := 1 / 2) (by norm_num)
    (by intro y _; simp [jumpSol, jump]) 0 le_rfl 1 zero_le_one
  ...  -- arithmetic: 1 ≤ e/(1+e) is false
```

(The full file, with the definitions of `constLaw`, `jump` and `jumpSol`, is [`audit/FalseFromV100.lean`](audit/FalseFromV100.lean); it compiles only against tag `v1.0.0`. In v1.1.0 the same `jump` is proved not to be a solution, see below.)

**What v1.1.0 changes, and why it removes the known problem.** Each solution structure now carries an initial-trace field `HasInitialTrace` (the t = 0 value is locally integrable and the solution converges to it in L¹_loc as t ↓ 0; the Colson matrix M̂ converges to its initial value at every y), plus classical regularity for t > 0 up to the axis y = 0. A function whose t = 0 value differs from the limit of its values as t ↓ 0 therefore cannot be a solution, which is exactly what every v1.0.0 counterexample used. On top of the repaired structures, every `Deep.lean` statement is now proved in Lean, so none of them can be false as formalized (whether its hypotheses can be met is a separate question, see "What is not claimed").

- `AuditRegression.lean` (repository root; run `lake env lean AuditRegression.lean`) proves without `sorry` that the v1.0.0 counterexample `jump` is not an `FKPPSol` for any growth law or dimension, and that the audit's other decoupled counterexamples (step datum then 0 for `FKPPSol` and for the Colson N̂, the heat-equation and the Colson-matrix examples) are not solutions either. It also proves that all four repaired structures are inhabited (`FKPPSol`, `RadialHeatSol`, `AlleeSol`, `ColsonSol` in Cases M1 and M2), so the new fields are not contradictory. Every check is pinned with `#guard_msgs` to an axiom list without `sorryAx`.
- Before the proofs were written, a separate hostile-referee pass run by AI agents tried, for each of the 12 statements that then carried `sorry`, each conjecture and each `Main.lean` theorem, to build objects meeting every hypothesis while breaking the conclusion (decoupled t = 0 data, solutions vanishing after t = 0, Lean's junk values such as `sSup ∅ = 0`, unconstrained shifts, boundary parameter values). None succeeded. Those 12 statements are now proved in Lean, which settles that they are true as formalized; that each one matches the paper's theorem (equal to it or narrower, apart from documented generalisations that the paper's own proofs cover) is still a comparison outside Lean (hostile-referee passes run by AI agents), recorded in each docstring.

**What is not claimed.**

- *Non-vacuity of the data hypotheses.* Existence of growing-host solutions (`FKPPSol L d` for a general growth law, `ColsonSol`, `AlleeSol`) with compactly supported data is not formalized; Lean checks only that the structures have simple constant solutions (`AuditRegression.lean`). The only existence theorem in the library is the one used inside the proof of lemma 14: existence of a solution of the *static* radial Fisher–KPP equation (`FKPPSol L1 d`, g ≡ 1) from continuous radial data with values in [0, 1], by a Duhamel/Picard construction in ℝ^d (`SatEst.static_exists_est`, `SatExist.static_exists`). That the hypotheses of the other statements can be met with compactly supported data therefore rests on standard parabolic existence theory.
- *The critical wave.* `CriticalKPPWave` (the critical Fisher–KPP travelling wave Φ₂ with Φ₂(0) = 1/2) is a hypothesis object: lemmas 10 and 14 take a wave `W` as an argument. Its existence (a standard ODE fact) is not formalized.
- *Routes that differ from the paper.* Several Lean proofs follow a different route from the paper's pen-and-paper proof; the statements proved are the `Deep.lean` statements in every case.
  - Log-gradient bound (lemma 7, via Theorem (loggrad)): a two-point maximum principle showing that y ↦ û(y, t) e^{y²/(4 s(t))} is non-decreasing, valid for every bounded non-negative classical Neumann solution with only C^{2,1} regularity and no monotone data (`LogGrad.loggrad_finite`). The paper's own argument for this upper half also does not use monotonicity; the restriction is in its statement, not a gap in its proof.
  - Colson breakthrough (lemma 8): the positive lower bound comes from a Gaussian-type lower bound obtained with a moving bump in the adapted coordinate Z = ∫₀^y (1 − M̂)⁻¹ (in which the coefficient M̂_y cancels), instead of Aronson bounds; the log-energy inequality uses the unnormalised window weight y^{d−1}(1 − (y − y_c)²)².
  - Spreading (lemmas 3 and 13): explicit barriers, namely an explicit radial Gaussian supersolution, explicit Gaussian lower bounds (in place of the strong-maximum-principle step), tilted cosine and C² bump subsolutions with the radial drift (d − 1)/y absorbed, and a bump times a Bernoulli amplitude, instead of heat-kernel and off-centre Dirichlet-ball arguments.
  - Bramson delay (lemma 14): after the paper's multiplicative sandwich reduction to the static radial equation, the logarithmic Bramson bounds for the static solution are proved directly for Gaussian-tailed data by explicit barriers of Hamel–Nolen–Roquejoffre–Ryzhik type (the paper instead sandwiches compactly supported data and cites Roquejoffre–Rossi–Roussier-Michon 2019); the interior C^{2,1} estimates are proved from the Duhamel construction of the static solution (no Schauder theorem is assumed); and the Liouville lemma of Hamel–Nolen–Roquejoffre–Ryzhik 2013 (Lemma 4.1), specialised to f(u) = u(1 − u), is proved (`SatLiou.liouville`) with an extra hypothesis that U_s and U_z are bounded, which those interior estimates supply for every limit that occurs.
  - Constants in the barrier proofs are explicit but very large; nothing beyond existence of the constants is claimed.
- *Redundant hypotheses kept.* Some `Deep.lean` hypotheses are not used by the Lean proofs, or follow from the others, and are kept so that the statements match the paper: `hmono0` (non-increasing data, lemma 7), `hgInf` (1 ≤ g∞, lemmas 3 and 14; it follows from g(0) = 1 and monotonicity), `hmb0` and `hθ0` (lemma 8). The docstrings also note that `hκ`, `hN0` (lemma 5), `hd`, `hmb0` (lemma 9) and `hδ` (lemma 15) are not used.
- *The paper.* The manuscript is an unrefereed preprint. Lean checks the formal statements here, not the manuscript's text, and results that are not formalized (see the tables) are not checked.

### Other changes in v1.1.0

- The solution structures now tie the value at t = 0 to the solution: each carries an initial-trace field (`HasInitialTrace`: the t = 0 value is locally integrable and the solution converges to it in L¹_loc as t ↓ 0; the Colson matrix component M̂ converges to its initial value at every y), plus classical C^{2,1} regularity on [0, ∞) × (0, ∞) up to the axis y = 0. This is the paper's solution concept, "bounded, non-negative classical solutions" with bounded initial data that may be discontinuous (the paper uses step data such as 1_{[0,y₀]}), for which joint continuity at t = 0 would be impossible; the reasons for this choice are in the header of `Framework.lean`. `not_HasInitialTrace_of_tendsto_ne` and `not_FKPPSol_decoupled` (in the library) and the root file `AuditRegression.lean` (not part of the library; check it with `lake env lean AuditRegression.lean`) are sorry-free regression checks: the v1.0.0 counterexample `jump` and the audit's other decoupled functions are no longer solutions, and all four repaired solution structures are inhabited. (Restriction: `ColsonSol` needs ∂_y M̂, so the matrix datum must be C¹, as for any classical Colson solution; the paper's simulations with a discontinuous matrix datum are not covered.)
- All 15 statements of `Deep.lean` are proved (v1.0.0: 15 `sorry`). The proof modules are listed under "Modules" and in the table "Deep.lean statements" below.
- Each `Deep.lean` statement was re-checked against the paper. Its docstring gives the theorem label, the line in `growing_host_rev3.tex`, any deviation from the paper, why the statement is true as formalized, and the route of the Lean proof.
- Statements were aligned with the paper: the log-gradient width bound requires one of the two growth regimes the paper proves it in (the intermediate regime is an open problem in the paper); the Colson breakthrough requires κ > 0; the Colson L² ceiling uses the paper's finite-energy hypothesis (uniform on bounded time intervals); the heat upper bound states the paper's erfc bound and drops an extra limsup claim; (C2*) uses the shift x_f(t; 1/2) that the paper specifies.
- Front positions: Lean's `sSup` returns 0 for an empty or unbounded set, where the paper uses −∞. Every conclusion that reads a front position also asserts that the level set is non-empty and bounded (`FrontWellDefined`), or is stated as a level-set inclusion.
- Two duplicate statements were removed: `fkpp_dirichlet_lower_1d` and `fkpp_sat_bramson_1d` are derived from their d-dimensional versions.
- The conjectures were restated so that they are not trivially disprovable and say what their docstrings say.
- `Audit.lean` pins the axiom footprint of every public theorem and lemma of the library (1030); `AXIOMS.txt` holds the raw `#print axioms` output for the 28 theorems of `Deep.lean` and `Main.lean`; `KERNEL-CHECK.txt` records a kernel replay of every library module with `leanchecker`.
- Details, one line per change with its audit finding ID: [`CHANGELOG.md`](CHANGELOG.md).

### Counts (v1.1.0)

Counted on v1.1.0 with Lean and Mathlib v4.33.1:

- `lake build`: **8779 jobs**, no errors, no `declaration uses 'sorry'` warning. The only warnings are 23 unused-variable linter warnings, all on unused hypotheses in theorem signatures: 13 on hypotheses that a `_proof` theorem or a reduction theorem copies from its `Deep.lean` statement (such as `hmono0`, `hmb0`, `hθ0`, `hκ`, `hN0`, `hd`, `hgInf`), and 10 on hypotheses of helper lemmas. There are also 4 informational messages (three `ring_nf` suggestions and one internal `linarith` preprocessing note at `SatBramsonBump.lean`); none is an error.
- `sorry`s: **0** (v1.0.0: 15). Custom `axiom`s: **0**.
- Library modules: **72** source files under `GrowingHost/`, plus the root import file `GrowingHost.lean`.
- Public theorems and lemmas: **1030** in 70 modules (`Conjectures.lean` and `SatExistDefs.lean` contain only definitions), all pinned in `Audit.lean` (1030 `#guard_msgs` entries; `lake env lean Audit.lean` exits 0 with no output). All 1030 depend only on `propext`, `Classical.choice`, `Quot.sound`. Of these, 109 are the declarations of the core files (`Clocks`, `Thresholds`, `Stretching`, `Framework`, `Deep`, `Main`; v1.0.0: 106) and 921 are in the proof modules added in v1.1.0.
- `Deep.lean`: 15 statements, all proved (12 through a proof module, 1 in the file, 2 derived). `Main.lean`: 13 theorems, all proved.
- `AuditRegression.lean`: 12 checked declarations (plus 2 helper definitions), all clean and pinned with `#guard_msgs`.
- Kernel replay: `lake env leanchecker GrowingHost.<Module>` exits 0 for each of the 72 modules, run one at a time; see `KERNEL-CHECK.txt` (the root file `GrowingHost.lean`, which only imports them and declares nothing, could not be replayed on its own within the 15 GB memory of the machine used). This is `leanchecker`'s default mode (each module's own declarations are replayed through the kernel on top of the imported `.olean` files); a `--fresh` replay of Mathlib was not run.

### What is and is not verified

- **Verified by Lean:** every theorem of the library, in particular all 15 statements of `Deep.lean` (the spreading, front-position, washout, comparison, energy, non-existence, log-gradient and Bramson-delay statements listed below) and all 13 theorems of `Main.lean`, together with the algebra, calculus and closed-form facts about the growth laws, thresholds, crossing times and the stretching factor `R(u)`, and the regression checks.
- **Not verified by Lean:** that each formal statement is a faithful transcription of the paper's theorem (compared with the paper in hostile-referee passes run by AI agents; deviations are listed in the docstrings); the existence facts listed under "What is not claimed" (growing-host solutions with compactly supported data, the critical wave Φ₂), on which non-vacuity of some hypotheses rests.
- **Not formalized at all:** see the table below (for example the spectral claim of Proposition (spectral), whose closed-form eigenvalue list is only manipulated arithmetically).

## Use of AI tools

For release v1.1.0 of this Lean project, Claude (Anthropic), run as an agent with code-execution tools and parallel sub-agents, repeated referee-style checks of the paper and the Lean sources, drafted the corrections and the documentation made since release v1.0.0, and wrote all the Lean 4 proofs added since release v1.0.0 (the proof modules listed below, together with the proofs and derivations in `Deep.lean` itself, which discharge all fifteen former `sorry` placeholders of `Deep.lean`). Those proofs are checked by the Lean kernel. They were also reviewed in hostile-referee passes run by Claude sub-agents, which compared each proved statement with the paper and read each proof route.

## Build

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get                 # optional: download the Mathlib build cache
lake build                         # builds the library; must report no `sorry`
lake env lean Audit.lean           # axiom footprints of all 1030 public declarations; silent on success
lake env lean AuditRegression.lean # v1.0.0 regression checks; silent on success
lake env leanchecker GrowingHost.Deep   # kernel replay of one module (repeat for each GrowingHost.<Module>)
```

## Modules

All files below are under `GrowingHost/` unless marked. Every module is `sorry`-free; the numbers in brackets refer to the `Deep.lean` statements in the next table.

**Core** (statements and closed-form facts)

| Module | Contents |
|---|---|
| `Clocks.lean` | `GrowthLaw`, strain rate `γ(t)`, clocks `G_d`, `G`, `s`; closed forms for exponential, linear, logistic and Gompertz growth; logistic clock-shift constant `C_g = 80/3` and integrable saturation for the benchmark law; lemma `int_sat_tail`: integrable saturation `∫(g∞ − g) < ∞` implies `(g∞ − g(t))·t → 0`. |
| `Thresholds.lean` | Washout threshold `1/d`; arithmetic of the closed-form eigenvalue list `{1 − (n+1)γ}` and the count of its positive entries (the spectral claim itself is not formalized); `m̄#(κ)`, `c#(κ)`; Case M2 entry equivalence and closed-form crossing times; neonatal 1D vs 3D split; Gaussian bottleneck arithmetic; strong-Allee threshold. |
| `Stretching.lean` | Stretching factor `R(u)`: `R > 1`, strict monotonicity, limits; linearised-speed factorisation; exceedance ceiling `m̄#_eff`; level-set gauge identity. |
| `Framework.lean` | Solution structures (with an initial-trace field), initial-data hypotheses, fronts and widths, `FrontWellDefined`, `λ_eff`, coherence levels `(C2)`, `(C2*)`, `(C2*)` with prescribed shift, `(C3)`, `(C4)`, the critical wave `CriticalKPPWave` (a hypothesis object), the regression checks `not_HasInitialTrace_of_tendsto_ne`, `not_FKPPSol_decoupled`. |
| `Deep.lean` | The 15 deep PDE statements, each with its paper location, deviations and proof route; 12 closed by `exact <name>_proof ...`, lemma 11 proved here, lemmas 2 and 10 derived. |
| `Main.lean` | The paper's main theorems (13), derived from `Deep.lean` plus the clean algebra/calculus. |
| `Conjectures.lean` | Conjectural statements as unproved `def … : Prop`. Nothing here is proved or assumed. |

**Proof modules added in v1.1.0**

| Modules | For | Contents |
|---|---|---|
| `MaxPrinciple`, `Comparison` | [4], [15] | `radial_max_principle`: comparison principle on [0, ∞) × (0, ∞) for bounded-above radial subsolutions with Neumann condition and an L¹_loc initial trace (weighted (w⁺)³ energy proof); proofs of `ode_washout_ceiling` and `allee_extinct_comparison`. |
| `HeatUpper` | [1] | Explicit Neumann heat solution from M₀ 1_{[0,y₀]} (through Φ(x) = ∫₀ˣ e^{−r²}) and the erfc bound eq:upper-1d. |
| `Bernoulli` | [6], [12] | Bernoulli super- and subsolution comparisons through `radial_max_principle`. |
| `ColsonL2` | [5] | Weighted L² ceiling: energy identity with a truncated exponential weight, Grönwall, limits in the truncation. |
| `NoExact` | [9] | No stationary co-moving wave: integrating factor and ODE uniqueness. |
| `MovingMP`, `SatSpeed` | [3] | Weak maximum principle on moving compact domains (`dirichlet_mp`, `fkpp_moving_lower`); saturating speed: heat upper bound, explicit Gaussian lower bound, tilted cosine and logistic cosine subsolutions. |
| `SpreadCompare`, `SpreadBump`, `SpreadUpper`, `SpreadLower`, `Spreading` | [13], [2] | Time-shifted comparison; C² bump with the radial drift absorbed; explicit radial Gaussian supersolution; moving tilted bump, then stationary bump times a Bernoulli amplitude. |
| `LogGradMP`, `LogGrad` | [7] | Two-point maximum principle (`LogGrad.loggrad_finite`) and the width corollary. |
| `ColsonBreakBasic`, `ColsonBreakMP`, `ColsonBreakZ`, `ColsonBreakGauss`, `ColsonBreakEnergy`, `ColsonBreak` | [8] | M̂ ≤ m̄ and a seed from the trace; maximum principle with drift; the coordinate Z = ∫₀^y (1 − M̂)⁻¹; Gaussian-type lower bound by a moving Z-bump (no Aronson bounds); window log-energy inequality (a weaker form of Theorem (colson-break)(a), `ColsonBreak.energy_ineq`); contradiction lemma. |
| `SatRadialReduce`, `SatRadialSandwich`, `SatRadialClock`, `SatRadialStatic`, `SatRadialFinal` | [14], [10] | Reduction of lemma 14 to the static radial equation by the multiplicative sandwich eq:d-sandwich and clock estimates; final assembly `fkpp_sat_radial_d_proof`. |
| `SatExistDefs`, `SatExistKernel`, `SatExistPicard`, `SatExistGrad`, `SatExistHess`, `SatExistTime`, `SatExistRadial` | [14] | Existence of the static radial solution (an `FKPPSol L1 d`) from continuous data in [0, 1]: Gaussian kernel calculus in ℝ^d, Picard iteration for the mild form, first and second spatial derivatives, time derivative, radial profile. |
| `SatEstKernel`, `SatEstBound`, `SatEstInterp`, `SatEstMain` | [14] | Interior C^{2,1} bounds and a uniform modulus for the constructed static solution (`SatEst.static_exists_est`, `SatEst.profile_interiorEst`); no Schauder theorem assumed. |
| `SatBramsonMP`, `SatBramsonUpper`, `SatBramsonLow1`, `SatBramsonLow2`, `SatBramsonInv`, `SatBramsonBump`, `SatBramsonBehind`, `SatBramsonTail`, `SatBramson` | [14] | Logarithmic Bramson bounds, with the exact delay coefficient (d+2)/2, for the static solution with Gaussian-tailed data: comparison on moving domains, explicit upper barrier, Dirichlet-kernel and Bramson-frame lower barriers, positivity on balls, saturation behind the front, two-sided exponential tail. |
| `SatBridgeUpper`, `SatBridgeLower`, `SatBridge` | [14] | The data û(·/g∞, t₀) of the growing-host solution meet the hypotheses of the static Bramson bounds (bounded by 1, positive near the axis, Gaussian tail). |
| `SatConvPhi`, `SatConvReduce`, `SatConvLimit`, `SatConvAA`, `SatConvCompact`, `SatConvWave`, `SatConvMain` | [14] | Properties of Φ₂; convergence reduction; compactness of the translates by Arzelà–Ascoli; definitions `EntireKPPB` and `KPPLiouville`; non-vacuity of `KPPLiouville` for wave translates. |
| `SatLiouMin`, `SatLiouKernel`, `SatLiouGreen`, `SatLiouApprox`, `SatLiouRep`, `SatLiouSlope`, `SatLiouAlpha`, `SatLiouFrame`, `SatLiouMain` | [14] | The Liouville lemma (`SatLiou.liouville`, `SatLiou.kppLiouville`): strip minimum principle, half-line Dirichlet heat kernel, Green's identity and representation inequality, uniform asymptotic slope, sliding argument. |

**Root files** (not part of the library)

| File | Contents |
|---|---|
| `Audit.lean` | `#print axioms` for all 1030 public theorems and lemmas, each pinned with `#guard_msgs`, so the check fails if any axiom footprint changes. |
| `AuditRegression.lean` | Sorry-free proofs that the v1.0.0 counterexamples are not solutions of the repaired structures, and that all four repaired solution structures are inhabited. |
| `AXIOMS.txt` | Raw `#print axioms` output for the 28 theorems of `Deep.lean` and `Main.lean`, with the command used. |
| `KERNEL-CHECK.txt` | Exit codes of `lake env leanchecker GrowingHost.<Module>` for every library module, with the command and date. |
| `audit/FalseFromV100.lean` | Compiles only against tag `v1.0.0`: derives `False` from the v1.0.0 `sorry`'d lemma `ode_washout_ceiling` (record of the v1.0.0 defect, see "Correction to v1.0.0"). |

## Deep.lean statements

| # | Lean name | rev3 source | Status in Lean |
|---|---|---|---|
| 1 | `fkpp_heat_upper_1d` | Theorem (unbdd-spread)(a), 1D erfc bound eq:upper-1d | proved (`HeatUpper`) |
| 2 | `fkpp_dirichlet_lower_1d` | Theorem (unbdd-spread)(c), d = 1 | derived from 13 |
| 3 | `fkpp_saturating_speed_1d` | Theorem (sat-speed), Lagrangian part, 1D | proved (`SatSpeed`) |
| 4 | `ode_washout_ceiling` | Theorem (washout-dichotomy)(a), Fisher–KPP case | proved (`Comparison`) |
| 5 | `colson_weighted_L2_ceiling` | Theorem (colson-L2-d) | proved (`ColsonL2`) |
| 6 | `fkpp_bernoulli_supersol` | Theorem (bern-sup) | proved (`Bernoulli`) |
| 7 | `fkpp_log_gradient_bound` | Corollary (width)(b) via Theorem (loggrad), in the two regimes of the paper | proved (`LogGrad`) |
| 8 | `colson_log_energy_break` | Theorem (colson-break)(b), limsup breakthrough | proved (`ColsonBreak`) |
| 9 | `no_stationary_comoving` | Theorem (no-exact) | proved (`NoExact`) |
| 10 | `fkpp_sat_bramson_1d` | Theorem (sat-radial)(a), physical-coordinate form | derived from 14 |
| 11 | `colson_m2_dilution_bound` | Theorem (case-m2)(a) | proved (in `Deep.lean`) |
| 12 | `fkpp_bernoulli_subsol_d` | Lemma (bernoulli-sub) | proved (`Bernoulli`) |
| 13 | `fkpp_spreading_d` | Theorem (unbdd-spread)(c) | proved (`Spreading`) |
| 14 | `fkpp_sat_radial_d` | Theorem (sat-radial)(b): (C2*) with shift r_f(t;1/2), O(1) delay, width limit | proved (`SatRadialFinal`) |
| 15 | `allee_extinct_comparison` | Proposition (allee)(a) | proved (`Comparison`) |

Derived in `Main.lean`, all proved: `goal1_cor_exp`, `goal1_thm_sat_phys`, `goal1_cor_lin`, `goal3_thm_no_exact_1d`, `goal3_thm_C2_fails_exp`, `goal3_thm_sat_logistic_benchmark`, `goal3_thm_case_m2_entry`, `goal4_thm_washout_supercritical`, `goal4_thm_washout_critical`, `goal4_prop_allee_washout`, `goal5_thm_nonexist`, `goal5_thm_pulled_dominance`, `goal5_thm_target2_exp`.

## Paper results and their Lean counterparts

| rev3 result | Lean |
|---|---|
| Lemma (bernoulli-sub) | `fkpp_bernoulli_subsol_d` (proved) |
| Theorem (washout-dichotomy) (a) | `ode_washout_ceiling` (proved; Fisher–KPP only, the Colson case is not formalized); supercritical decay `goal4_thm_washout_supercritical` (proved; exponential growth only) |
| Theorem (washout-dichotomy) (b) | `goal4_thm_washout_critical` (proved) |
| Theorem (washout-dichotomy) (c) | not formalized |
| Proposition (curvature-slowdown) | not formalized |
| Theorem (hairtrigger) | partially: dip condition, `t_min` formula and stationarity arithmetic in `Thresholds.lean` (proved); persistence (a) not formalized |
| Proposition (allee) (a) | `allee_extinct_comparison` (proved), `goal4_prop_allee_washout` (proved) |
| Proposition (allee) (b) | not formalized (threshold and lower root defined in `Thresholds.lean`) |
| Theorem (unbdd-spread) (a) | `fkpp_heat_upper_1d` (proved; the 1D erfc bound eq:upper-1d only; the d-dimensional bound eq:upper-d is not formalized) |
| Theorem (unbdd-spread) (b) | not formalized as such (the Lean proof of (c) uses its own explicit radial subsolutions) |
| Theorem (unbdd-spread) (c) | `fkpp_spreading_d` (proved); d = 1 `fkpp_dirichlet_lower_1d`; exponential/linear 1D cases `goal1_cor_exp`, `goal1_cor_lin` (proved) |
| Theorem (sat-speed) | `fkpp_saturating_speed_1d` (proved), `goal1_thm_sat_phys` (proved) |
| Theorem (sat-radial) (a) | `fkpp_sat_bramson_1d`, `goal3_thm_sat_logistic_benchmark` (proved); (C2*) with shift x_f(t;1/2) and x_f(t;1/2) = 2t − (3/2) ln t + O(1), as in the paper (the τ-frame form eq:conv-xtilde is not stated separately); data with û₀ ≥ η₀ > 0 near the origin (the paper assumes only û₀ ≢ 0) |
| Theorem (sat-radial) (b) | `fkpp_sat_radial_d` (proved); (C2*) with shift r_f(t;1/2), O(1) delay, width limit; data with û₀ ≥ η₀ > 0 near the origin (the paper assumes only û₀ ≢ 0) |
| Theorem (bern-sup) | `fkpp_bernoulli_supersol` (proved) |
| Corollary (crossover) | not formalized |
| Theorem (loggrad) | upper half, in integrated two-point form and for every bounded non-negative classical Neumann solution: `LogGrad.loggrad_finite` (proved); the lower half is not formalized |
| Corollary (width) (a) | not formalized as a theorem (its integrated form is used inside the proof of `fkpp_log_gradient_bound`) |
| Corollary (width) (b) | `fkpp_log_gradient_bound` (proved; in the s∞ < ∞ and saturating regimes, as in the paper) |
| Theorem (behind) | not formalized |
| Proposition (smooth-sat) | not formalized |
| Theorem (no-exact) | `no_stationary_comoving` (proved), `goal3_thm_no_exact_1d`, `goal5_thm_nonexist` (proved); half-line Neumann variant not formalized |
| Theorem (dichotomy) (a) | `goal3_thm_C2_fails_exp` (proved; exponential growth only) |
| Theorem (dichotomy) (b), (c) | not formalized |
| Proposition (spectral) | arithmetic only: sign and count of the closed-form list `{1 − (n+1)γ}` in `Thresholds.lean` (proved); the operator, self-adjointness and spectrum are not formalized |
| Proposition (adiabatic) | not formalized |
| Theorem (colson-L2-d) | `colson_weighted_L2_ceiling` (proved) |
| Proposition (frozen) | not formalized |
| Theorem (colson-break) (a) | a weaker form, sufficient for (b): `ColsonBreak.energy_ineq` (proved), on windows [y_c − 1, y_c + 1] with y_c ≥ 2 and the unnormalised weight y^{d−1}(1 − (y − y_c)²)², assuming N̂ > 0 on the window, and with the term ∫∫φ²N̂ replaced by its bound B·(b − a)·∫weight when N̂ ≤ B; the paper's general form (any φ, any R) is not formalized |
| Lemma (log-contradict) | used inside the proof of `colson_log_energy_break`; not stated separately |
| Theorem (colson-break) (b) | `colson_log_energy_break` (proved; level-set form of the limsup) |
| Theorem (colson-break) (c) | `goal5_thm_target2_exp` (proved; exponential growth only, linear growth not formalized) |
| Proposition (m1-pin) | not formalized |
| Theorem (R-law) | `R_gt_one`, `R_strictMonoOn`, `R_tendsto_zero_right`, `R_tendsto_atTop`, `expGrowth_linearised_speed_eq_R` (proved); expansion (b) and linear-growth (d) not formalized |
| Theorem (barrier) (a) | ceiling algebra in `Stretching.lean`, `goal5_thm_pulled_dominance` (proved; assumes `c* ≤ c#` from the companion paper through `StaticColsonSpeed`; covers only `m̄#(κ) < m̄`) |
| Theorem (barrier) (b) | only the barrier speed `cBar` is defined; the upper-solution inequality is not formalized |
| Proposition (adjoint) (formal) | only the gauge identity `level_set_gauge_identity` (proved) |
| Theorem (case-m2) (a) | `colson_m2_dilution_bound` (proved; bound only, the exact formula is not stated) |
| Theorem (case-m2) (b) | not formalized |
| Theorem (case-m2) (c) | `goal3_thm_case_m2_entry` (proved; the bound only, the static-range interpretation is conditional on the companion paper and not formalized), crossing times in `Thresholds.lean` (proved) |
| Conjectures (sigmoid), (c3), (colson-pulled), (p2p) | `LogisticSigmoidProfileConjecture`, `SharpC3CoherenceConjecture`, `ColsonPulledSpreadingConjecture`, `PushedToPulledTransitionConjecture`, `ColsonM1SaturatingCoherenceConjecture` (unproved `Prop`s; the last encodes only the bounded-width part of Conjecture (p2p)(c)) |
| Sharp additive shift `c_{*,d} + 2C_g + o(1)` (conditional/conjectural in rev3) | `SharpAdditiveShiftConjecture` (unproved `Prop`; all d ≥ 1, with c_{*,d} named as the static-clock shift limit) |

## Earlier changes (v1.0.0, to match revision 3)

- `fkpp_sat_bramson_1d` and `goal3_thm_sat_logistic_benchmark` previously concluded the sharp shift `x_f(t;1/2) − (2t − (3/2) ln t) → c_* + 2C_g`. Revision 3 proves only `2t − (3/2) ln t + O(1)` and lists the sharp additive constant as conditional/conjectural, so both now state the O(1) form, and the sharp shift is recorded only as `SharpAdditiveShiftConjecture`.
- Revision 3 notes that integrable saturation already implies `(g∞ − g(t))·t → 0`. This implication is now proved (`int_sat_tail`), and the redundant hypothesis was removed from `fkpp_sat_bramson_1d`, `fkpp_sat_radial_d` and the logistic benchmark.
- Docstrings were updated to revision 3: `CoherenceC2` (width-based operational criterion, not the full Berestycki–Hamel definition), `colson_log_energy_break` (limsup breakthrough for compactly supported data), `colson_weighted_L2_ceiling` (finite-energy hypothesis), the pushed-to-pulled conjecture (densities with `c* > c₀`), and labels now refer to revision 3.
