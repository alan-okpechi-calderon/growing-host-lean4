# Changelog: "Tumour invasion fronts in a growing host", rev 3 (published) to rev 4

Finding IDs refer to the author's internal hostile-referee report (GH-P1 to GH-P15, not published). Where an independent internal check disagreed with that report, the check was followed. The full source diff is in `rev3-to-rev4.diff`. Theorem, equation, table and figure numbers are unchanged; this was checked by comparing every `\newlabel` in the rev 3 and rev 4 `.aux` files.

## Changes

- [GH-P1] Theorem 3.5(b): the sentence "the nonlinear peak still vanishes at t_min" is replaced by a "Nonlinear dip" paragraph. Under the dip condition (3.4), û(0,t_min) ≤ A_lin(t_min) < u0, so the peak falls below its initial value. If also A_lin(t_min) < 1−dγ, there is an interior minimum below both u0 and the plateau. This last condition fails for dγ close enough to 1.
- [GH-P1] Theorem 3.5(b): eq. (3.6) loses its "= O(1/ln(1/(1−dγ))) → 0" tail. New text: when u0 > 1−dγ the ceiling m decreases to 1−dγ, so m(t_min) > 1−dγ, and (3.6) does not by itself indicate a dip. The proof gains the matching two sentences (m > ε, and the continuity and limit argument for the interior minimum).
- [GH-P1] Section 8.3 (hair-trigger runs): states u0 = 0.5, the initial value plotted in Figure 8(a). Adds that in these runs A_lin(t_min) < 1−3γ, so Theorem 3.5(b) certifies a minimum below the plateau. Recomputed values: A_lin(t_min) = 0.067, 0.054, 0.0466, against plateaus 0.20, 0.10, 0.05. Figure 8 caption: adds u0 = 0.5 and the 3γ values.
- [GH-P1] Section 9, item 2: "deep transient density dip at t_min" becomes "its peak density can fall below its initial value (Theorem 3.5(b)), and below the eventual plateau 1−3γ when A_lin(t_min) < 1−3γ, as in the runs of Section 8.3".
- [GH-P1] Ledger: "(and O(1/ln(1/(1−dγ))) nonlinear dip via Theorem 3.2(a))" becomes "(and nonlinear dip of the peak below its initial value)".
- [GH-P2] Theorem 7.6: retitled "Stretching factor of the leading-order linearised front". "the exact linearised tissue-relative spreading speed … of the frozen-matrix leading edge" becomes "the tissue-relative speed … of the leading-order frozen-matrix front proxy y_f^lin := √(4(1−m̄)sG_d)".
- [GH-P2] Theorem 7.6: new sentence saying the proxy agrees with a fixed θ-level set of the linear solution only to leading order, so c_lin is not the speed of a fixed level set (the relative error vanishes only slowly) and is not a proved nonlinear front-speed law. "The universal stretching factor" becomes "The stretching factor". It stays a Theorem, so numbering is unchanged.
- [GH-P2] "universal linearised stretching law/factor" becomes "leading-order linearised stretching factor (of a frozen-matrix front proxy)" in the abstract, contributions, the Section 7 intro, the Section 7.2 title, Figure 10 caption and the ledger.
- [GH-P2] Section 8.4: "parameter-free analytic prediction" becomes "parameter-free closed-form heuristic prediction (a static wave speed compared with the leading-order linear proxy speed of Theorem 7.6; not a derived threshold)".
- [GH-P2] Table 6 and Figure 10 captions: "analytic crossing" becomes "closed-form heuristic crossing". Column m̄_pp^ana is renamed m̄_pp^heur.
- [GH-P3] Section 1: "(recomputed here; release v1.1.1 of [cstar] quotes 0.7655)" becomes "(recomputed here, in agreement with release v1.1.2 of [cstar])".
- [GH-P3] refs.bib entry `cstar`: now cites release v1.1.2 by git tag and release URL, with "Zenodo concept DOI 10.5281/zenodo.25143698 (resolves to the latest archived version)". It previously cited v1.1.1 at 10.5281/zenodo.25143699.
- [GH-P3] paper/README.md: companion link updated the same way.
- [GH-P4] Section 7.3 title, Theorem 7.10 title and (c), Table 2 caption, Figure 9 caption: "static pulled parameter range" becomes "proven static linear-determinacy range {M̂ ≤ m̄#(κ)}".
- [GH-P4] Theorem 7.10(c): new sentence. Because m̄# ≤ m̄_pp, t# is only an upper bound for the first time M∞(t) ≤ m̄_pp(κ). That entry is strictly earlier when m̄_pp > m̄#, as the κ = 1 numerics indicate.
- [GH-P5] Proposition 7.5: retitled "an admissible zero-flux construction with passively advected support edge". The lead-in and the statement now say it holds by construction of the interface weak formulation: any classical Neumann solution on [0,y0] extended by (0,1) satisfies (7.6). It says nothing about selection. It remains a Proposition.
- [GH-P5] The "contrast" is toned down in the abstract ("at m̄ = 1 we exhibit an admissible zero-flux construction …; whether it is the physically selected solution is open"), the contributions, Theorem 7.10(b) and the ledger ("selection open").
- [GH-P6] Ledger, "Formal": deleted the bullet "Sharp asymptotic prefactor ω_d(2d)^{d/2} for 𝓜(t) at γ = 1/d". Remark 3.3 neither states nor derives that prefactor. The proved order Θ(e^t t^{-1}(ln t)^{d/2}) is unchanged.
- [GH-P7] Section 8.4 and the ledger "Formal" bullet now give the same statement: at γ = 0.02, total speed within 0.02% at m̄ = 0.95 (the density where Figure 13(b) compares total speeds), and O(γ) slope within 0.1% at m̄ = 0.95 and 1–2.5% at m̄ = 0.97–0.99. The ledger's "0.1–2.4%" and "m̄ ∈ [0.95, 0.99]" are removed. Figure 13 caption: adds "PDE runs at γ = 0.02".
- [GH-P8] Section 8.2: static Φ2 width 3.9530 becomes 3.9526, and the agreements 0.32% / 0.12% become 0.33% / 0.11%. Recomputed.
- [GH-P9] Section 8.2 Bramson paragraph: says the [100,300] window is pre-asymptotic, since the residual rises by 1.49, several times the universal O(t^{-1/2}) prediction with τ = t + C_g. The [100,300] fits give a fit-dependent extrapolation c∞ ≈ +29.6, with the three fits spread over ±0.9; this is not a statistical error bar. c* ≈ −23.7 is stated as resting on the unproved sharp-shift decomposition.
- [GH-P9] Figure 5 caption, Remark 4.4 and the ledger: matching "pre-asymptotic, fit-dependent" wording. The ledger entry stays under "Conjectured (numerically supported)", and the value is not called unreliable.
- [GH-P10] Section 8.3: the 3γ values 0.80, 0.90, 0.95 of the bottleneck runs are stated. They are shown in the Figure 8(a) legend and reproduce t_min ≈ 2.72, 3.54, 4.44.
- [GH-P11] Section 2: W_y(t;θ1,θ2) := y_f(t;θ1) − y_f(t;θ2) is defined next to W_r and W_x.
- [GH-P11] Proposition 3.6: c_max is now defined in the statement before (a). The borderline case dγ = (1−θ_A)²/4 is stated as not covered.
- [GH-P11] Remark 4.4 and Appendix A: the RRRM angular shift s∞ is renamed ϑ∞, to avoid a clash with the diffusive-clock limit s∞.
- [GH-P11] Appendix A Step 4: the tail constants κ, ρ are renamed k_−, k_+, to avoid a clash with the matrix degradation rate κ and with ρ(τ).
- [GH-P12] Equation (6.4) and Proposition 6.5 are now explicitly for d = 1. A parenthetical gives the d-dimensional large-radius shift λ_n = 1−(n+d)γ. The eigenvalue count now reads "(namely λ0,…,λ_{⌈1/γ⌉−2}; in addition λ_{1/γ−1} = 0 when 1/γ ∈ ℤ≥2)". The abstract, contributions and ledger say "one-dimensional".
- [GH-P13] Section 8.1, protocol (iii): diffusion is Crank–Nicolson in the Fisher–KPP and radial finite-volume runs, with four Rannacher Backward-Euler startup steps for step initial data. It is fully implicit Backward Euler in the Colson runs of Tables 4, 6 and 7. This is consistent with Table 5 and the solver list of Section 8.1.
- [GH-P14] Section 4.1: "the tighter erfc bound" becomes "the following alternative erfc-based bound", noting that it is not uniformly sharper than the d = 1 case of (4.1).
- [GH-P14] Remark 3.3: "(sharper by (ln t)^{d/2} than the naive t^{-1}e^t estimate)" becomes "(larger by a factor (ln t)^{d/2} than e^t t^{-1})".
- [GH-P14] Abstract, contributions and ledger: the log-gradient bound is qualified as one-dimensional, for non-increasing initial data.
- [GH-P14] Abstract and contributions: Theorem 4.3's data hypothesis is stated as "compactly supported radial initial data 0 ≤ û0 ≤ 1_{B_{y0}}".
- [GH-P14] Theorem 6.3(c): the constant is now C = C(γ, η0, θ1, θ2, y0, δ0).
- [version] Date line is "December 25, 2026 (rev. 4)". The paper DOI (10.5281/zenodo.25552097) and code DOI (10.5281/zenodo.25549521) are kept as the published record. Nothing new was added.

## Recomputed numbers (own scripts, not published)

- W_Φ2(0.1, 0.5) = 3.952637. Method: shoot U″ + 2U′ + U(1−U) = 0 from the saddle (1,0) along e^{(√2−1)z}, with DOP853 at rtol 1e-13 and three start offsets, which agree to 1e-13. Relative differences: 0.328% (W_x(100) = 3.9656) and 0.112% (W_x(300) = 3.9482).
- t_min for d = 3, σ0 = 0.8 is 2.722, 3.545 and 4.439 at 3γ = 0.80, 0.90, 0.95. With u0 = 0.5: A_lin(t_min) = 0.0670, 0.0540, 0.0466.
- Universal rise of the Bramson residual from t = 100 to 300, with τ = t + C_g, C_g = 80/3: 0.405. The observed rise, from the paper's own 26.97 and 28.46, is 1.49, a ratio of 3.7. The paper says only "several times", and the 0.405 is not printed.

## Not changed, and why

- GH-P2: Theorem 7.6 is not converted to a Proposition. The independent check calls this optional, and keeping the environment avoids any doubt about numbering (theorems and propositions share a counter in any case). The identity and parts (a)–(d) are correct as stated.
- GH-P2: the referee's phrase "c_lin is not the exact speed of any level set" is not used. Following the independent check, the text says only "not the speed of a fixed level set".
- GH-P3: no v1.1.2 version DOI is cited. None was looked up, and none is invented. The concept DOI is labelled as such.
- GH-P9: the referee's "c∞ ≈ 29–31", "unreliable" and the move to "Open" are not adopted. The independent check's longer run (to t = 2000) gives c∞ ≈ 29.5, consistent with the paper's value. That longer run is not added to the paper, because no new numerical results were to be added.
- GH-P11: c0 (five uses), σ0 (Gaussian width vs. σ0 := 2τ0 in Appendix A), r (radius, logistic rate, speed-ratio threshold) and R (Dirichlet radius, R(u), ℛ) are not renamed. Each use is defined where it occurs and is local to its section, theorem or appendix step, so a reader is not misled. Renaming would touch many formulas for no gain in correctness.
- GH-P15: no change in the paper. The paper makes no Lean or machine-verification claim. The optional Code-availability sentence about the Lean spine is not added: its declaration count (79) could not be re-verified without running Lean, and the Lean files and root README are outside the scope of this paper revision.
- All other numbers in rev 3 that the referee recomputed (R(u) values, Tables 1, 2, 6 and 7, K_Φ2, crossing times, grid orders, C_g) agreed and are unchanged.
- Figures: unchanged (byte-identical to rev 3).

## Second referee round (Dec 25)
- [REF2-S1] Sec. 8.2 and Fig. 5 caption: "three fits spread over ±0.9" → "all three fits within ±0.9 (+29.4 to +30.5)"; "same fit spread" → "same fit range".
- [REF2-S2] Thm 7.10(c): earlier entry into the pulled range now stated only when t# > 0.
- [REF2-N1] Abstract, ledger, Thm 3.5 title: "exact Gaussian bottleneck" → "exact linearised Gaussian bottleneck (time t_min)".
- [REF2-N2] Contributions and ledger: "range m̄#(κ)" → "proven static linear-determinacy range {M̂ ≤ m̄#(κ)}".
- [REF2-N3] Thm 7.7(a): "linearised stretching speed" → "the proxy speed c_lin of Theorem 7.6".
- [REF2-N4] Abstract, contributions, ledger: removed circular "construction ... holds by construction" wording for Prop 7.5.
- [REF2-N7] Reproducibility protocol (ii): 1D Colson runs start from equilibrium-scaled steps (1−dγ0)1_[0,y0], matching Table 5 (was wrong in rev 3 as well).
- Not changed: N5 (proxy error size) and N6 (printing A_lin values) — would add numbers not in rev 3; kept out per the no-new-results rule.

## Note on the Lean companion (Dec 25)
- The Lean companion in this repository's release v1.0.0 had a transcription defect: its PDE solution structures did not tie the initial data to the solution, so most of its `sorry`'d statements were false as written and that release could derive `False`. The paper's mathematics is not affected: rev 3 and rev 4 make no claim about the Lean code, and no theorem, proof or number in the paper relied on it. The corrected Lean companion is release v1.1.0; see the "Correction to v1.0.0" section of the repository README. No change to the paper text was needed for this.
