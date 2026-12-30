/-
  GrowingHost/Main.lean

  Derives the main theorems of the rev3 manuscript (same labels in rev 4) from the deep PDE
  lemmas of `GrowingHost/Deep.lean` combined with the algebraic and calculus results (including
  arithmetic of the closed-form eigenvalue list; the spectral claim itself is not formalized) in
  `Clocks.lean`, `Thresholds.lean`, and `Stretching.lean`.

  v1.1.0: every theorem of this file is proved with no `sorry`, directly or through the lemmas
  of `Deep.lean`, all of which are proved (see the header of `Deep.lean` for the proof module of
  each).  `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound` for all 13
  theorems (pinned in `Audit.lean`, raw output in `AXIOMS.txt`).

  The statements follow the repaired lemmas of `Deep.lean` (audit findings GH-L1, GH-L2,
  GH-L4, GH-L5, GH-L6).  Every conclusion that reads `yFront`/`xFront` also asserts
  `FrontWellDefined`, or is a level-set statement.  In v1.0.0, 10 of the 12 theorems below that
  depended on a `sorry` were false as written because the solution structures did not tie the
  t = 0 data to the solution.
-/
import GrowingHost.Deep

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost

/-! ## Spreading: main theorems (rev3 Section on spreading speed) -/

/-- **rev3 Theorem (unbdd-spread)(c), exponential case, d = 1**: for g(t) = e^{γ t} with 0 < γ < 1,
    the 1D Fisher–KPP front satisfies y_f(t; θ) / √(2 (1 - γ) t / γ) → 1 (tex:365), and the θ-level
    set is eventually non-empty and bounded. -/
theorem goal1_cor_exp (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (sol : FKPPSol (expGrowth γ hγ0.le) 1)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 - γ) :
    (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
    Tendsto (fun t => yFront sol.uHat t θ / Real.sqrt (2 * (1 - γ) * t / γ)) atTop (𝓝 1) := by
  obtain ⟨hwd, hmain⟩ := fkpp_dirichlet_lower_1d (expGrowth γ hγ0.le) sol init
    (expGrowth_s_tendsto hγ0) hγ1
    (Filter.Eventually.of_forall (fun t => by rw [expGrowth_gamma hγ0.le]))
    hθ0 hθ1
  refine ⟨hwd, ?_⟩
  -- Ratio √(4 s(t) G(t)) / √(2 (1-γ) t / γ) = √(2 γ s(t)) → √(1) = 1
  have hratio : Tendsto (fun t => Real.sqrt (4 * (expGrowth γ hγ0.le).s t *
      (expGrowth γ hγ0.le).G t) / Real.sqrt (2 * (1 - γ) * t / γ)) atTop (𝓝 1) := by
    have h2γs : Tendsto (fun t => 2 * γ * (expGrowth γ hγ0.le).s t) atTop (𝓝 (2 * γ * (1 / (2 * γ)))) :=
      (expGrowth_s_tendsto hγ0).const_mul (2 * γ)
    have h1 : 2 * γ * (1 / (2 * γ)) = 1 := by field_simp [hγ0.ne']
    rw [h1] at h2γs
    have hsq : Tendsto (fun t => Real.sqrt (2 * γ * (expGrowth γ hγ0.le).s t)) atTop (𝓝 1) := by
      have h := (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto.comp h2γs
      simpa [Function.comp_def] using h
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1γ : 0 < 1 - γ := by linarith
    have hs_nonneg : 0 ≤ (expGrowth γ hγ0.le).s t := (expGrowth γ hγ0.le).s_nonneg ht.le
    have hden_pos : 0 < 2 * (1 - γ) * t / γ := by positivity
    rw [expGrowth_G hγ0.le, ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hγ0.ne', h1γ.ne', ht.ne']
    ring
  have hprod := hmain.mul hratio
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs_pos : 0 < (expGrowth γ hγ0.le).s t := by
    rw [expGrowth_s hγ0]
    have : Real.exp (-2 * γ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact div_pos (by linarith) (by positivity)
  have hG_pos : 0 < (expGrowth γ hγ0.le).G t := by
    rw [expGrowth_G hγ0.le]; nlinarith
  have hne : Real.sqrt (4 * (expGrowth γ hγ0.le).s t * (expGrowth γ hγ0.le).G t) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hne]

/-- **rev3 Theorem (sat-speed) (Physical speed 2)**: under saturating growth g(t) ↑ g_∞ < ∞
    with γ(t) → 0, the physical front speed returns to 2: x_f(t; θ) / t → 2 (eq:sat-speed-2,
    tex:375), and the θ-level set is eventually non-empty and bounded. -/
theorem goal1_thm_sat_phys (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {gInf : ℝ} (hgInf : 1 ≤ gInf) (hg : Tendsto L.g atTop (𝓝 gInf))
    (hγ : Tendsto L.gamma atTop (𝓝 0))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
    Tendsto (fun t => xFront L sol.uHat t θ / t) atTop (𝓝 2) := by
  obtain ⟨hwd, hy⟩ := fkpp_saturating_speed_1d L sol init hgInf hg hγ hθ0 hθ1
  refine ⟨hwd, ?_⟩
  have hmul := hg.mul hy
  have h2 : gInf * (2 / gInf) = 2 := by
    have hg0 : gInf ≠ 0 := by linarith
    field_simp [hg0]
  rw [h2] at hmul
  refine hmul.congr (fun t => ?_)
  unfold xFront
  ring


/-- **rev3 Theorem (unbdd-spread)(c), linear case, d = 1**: for g(t) = 1 + α t (α > 0),
    the 1D Fisher–KPP front satisfies y_f(t; θ) / √(4 t / α) → 1 (tex:365), and the θ-level set is
    eventually non-empty and bounded. -/
theorem goal1_cor_lin (α : ℝ) (hα : 0 < α)
    (sol : FKPPSol (linGrowth α hα.le) 1)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
    Tendsto (fun t => yFront sol.uHat t θ / Real.sqrt (4 * t / α)) atTop (𝓝 1) := by
  let L := linGrowth α hα.le
  have hγ0 : Tendsto L.gamma atTop (𝓝 0) := by
    have hden : Tendsto (fun t : ℝ => 1 + α * t) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop hα tendsto_id)
    exact tendsto_const_nhds.div_atTop hden
  -- Pick γSup = (1 - θ) / 2 so θ < 1 - γSup < 1
  set γSup := (1 - θ) / 2
  have hγSup : γSup < 1 := by dsimp [γSup]; linarith
  have hθ1' : θ < 1 - γSup := by dsimp [γSup]; linarith
  have hγev : ∀ᶠ t in atTop, L.gamma t ≤ γSup :=
    hγ0.eventually (ge_mem_nhds (by dsimp [γSup]; linarith))
  obtain ⟨hwd, hmain⟩ :=
    fkpp_dirichlet_lower_1d L sol init (linGrowth_s_tendsto hα) hγSup hγev hθ0 hθ1'
  refine ⟨hwd, ?_⟩
  -- Show √(4 s(t) G(t)) / √(4 t / α) = √(α s(t) * (1 - ln(1 + α t)/t)) → 1
  have hlog_div : Tendsto (fun t : ℝ => Real.log (1 + α * t) / t) atTop (𝓝 0) := by
    have hlogx : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa using h
    have hden : Tendsto (fun t : ℝ => 1 + α * t) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop hα tendsto_id)
    have hcomp := hlogx.comp hden
    have hrat : Tendsto (fun t : ℝ => (1 + α * t) / t) atTop (𝓝 α) := by
      have h1 : Tendsto (fun t : ℝ => 1 / t + α) atTop (𝓝 (0 + α)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp [ht.ne']
    have hprod := hcomp.mul hrat
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos : 0 < 1 + α * t := by nlinarith
    simp only [Function.comp_def]
    field_simp [ht.ne', hpos.ne']
  have hGdiv : Tendsto (fun t : ℝ => L.G t / t) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hlog_div
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [GrowthLaw.G_eq]
    change 1 - Real.log (1 + α * t) / t = (t - Real.log (1 + α * t)) / t
    field_simp [ht.ne']
  have hαs : Tendsto (fun t : ℝ => α * L.s t) atTop (𝓝 1) := by
    have h := (linGrowth_s_tendsto hα).const_mul α
    have h1 : α * (1 / α) = 1 := by field_simp [hα.ne']
    rwa [h1] at h
  have hinner : Tendsto (fun t : ℝ => α * L.s t * (L.G t / t)) atTop (𝓝 1) := by
    simpa using hαs.mul hGdiv
  have hsq : Tendsto (fun t : ℝ => Real.sqrt (α * L.s t * (L.G t / t))) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto.comp hinner
    simpa [Function.comp_def] using h
  have hprod := hmain.mul hsq
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hGdiv.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht hGt
  have hs_pos : 0 < L.s t := by
    rw [linGrowth_s hα.le ht.le]
    exact div_pos ht (by nlinarith)
  have hG_pos : 0 < L.G t := by
    have := mul_pos hGt ht
    rwa [div_mul_cancel₀ _ ht.ne'] at this
  have hne : Real.sqrt (4 * L.s t * L.G t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq_eq : Real.sqrt (α * L.s t * (L.G t / t)) =
      Real.sqrt (4 * L.s t * L.G t) / Real.sqrt (4 * t / α) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hα.ne', ht.ne']
  rw [hsq_eq]
  field_simp [hne]

/-! ## Coherence and Case M2: main theorems -/

/-- **rev3 Theorem (no-exact), d = 1 (Failure of exact travelling-wave coherence (C1))**:
    no stationary co-moving front exists for any γ₀ > 0 and m̄ ∈ [0, 1). -/
theorem goal3_thm_no_exact_1d {γ₀ c₀ mb : ℝ} (hγ₀ : 0 < γ₀) (hmb0 : 0 ≤ mb) (hmb1 : mb < 1) :
    IsEmpty (StationaryComovingProfile 1 γ₀ c₀ mb) :=
  no_stationary_comoving (by norm_num) hγ₀ hmb0 hmb1

/-- **rev3 Theorem (dichotomy)(a), exponential case (Failure of bounded-width coherence (C2) under exponential growth)**:
    For g(t) = e^{γ t} (0 < γ < 1), λ_eff(t) → 0 while liminf λ_eff(t) W_x(t) ≥ ln(θ₂/θ₁) > 0,
    so W_x(t; θ₁, θ₂) → +∞ and the width-based operational criterion (C2) fails (rev3 Theorem
    (dichotomy)(a), tex:543).  The paper's theorem also assumes û₀ non-increasing, which is
    `hmono0`. -/
theorem goal3_thm_C2_fails_exp (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (sol : FKPPSol (expGrowth γ hγ0.le) 1)
    (init : CompactInitData (fun y => sol.uHat y 0))
    (hmono0 : AntitoneOn (fun y => sol.uHat y 0) (Ici 0)) :
    ¬ CoherenceC2 (expGrowth γ hγ0.le) sol.uHat (1 - γ) := by
  intro hC2
  let L := expGrowth γ hγ0.le
  set θ₁ := (1 - γ) / 4
  set θ₂ := (1 - γ) / 2
  have h1γ : 0 < 1 - γ := by linarith
  have hθ₁ : 0 < θ₁ := by positivity
  have hθ12 : θ₁ < θ₂ := by dsimp [θ₁, θ₂]; linarith
  have hθ₂ : θ₂ < 1 - γ := by dsimp [θ₂]; linarith
  obtain ⟨T, _, W, hWpos, hW⟩ := hC2 θ₁ θ₂ hθ₁ hθ12 hθ₂
  have hG : Tendsto L.G atTop atTop := by
    have h := Tendsto.const_mul_atTop h1γ tendsto_id
    refine h.congr (fun t => (expGrowth_G hγ0.le t).symm)
  have hlb := (fkpp_log_gradient_bound L sol init hmono0
    (Or.inl ⟨1 / (2 * γ), expGrowth_s_tendsto hγ0⟩) hG hγ1
    (Filter.Eventually.of_forall (fun t => by rw [expGrowth_gamma hγ0.le])) hθ₁ hθ12 hθ₂).2
    (Real.log 2 / 2) (by positivity)
  have hlog2 : Real.log (θ₂ / θ₁) = Real.log 2 := by
    congr 1; dsimp [θ₁, θ₂]; field_simp [h1γ.ne']; ring
  rw [hlog2] at hlb
  -- Show lamEff L t → 0 as t → ∞
  have hlam0 : Tendsto (lamEff L) atTop (𝓝 0) := by
    -- lamEff L t = e^{-γ t} √((1-γ) t / s(t)) ≤ e^{-γ t} √(4 γ (1-γ) t) for large t
    -- Even simpler: (lamEff L t)² = ((1-γ) t / e^{2 γ t}) / s(t) → 0 / (1/(2γ)) = 0
    have hnum : Tendsto (fun t => (1 - γ) * t / Real.exp (2 * γ * t)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun x : ℝ => Real.exp x / x) atTop atTop := by
        simpa using Real.tendsto_exp_div_pow_atTop 1
      have hinv : Tendsto (fun x : ℝ => x / Real.exp x) atTop (𝓝 0) := by
        have h := tendsto_inv_atTop_zero.comp hexp
        refine h.congr (fun x => by simp)
      have hcomp := hinv.comp (Tendsto.const_mul_atTop (by positivity : 0 < 2 * γ) tendsto_id)
      have hscaled := hcomp.const_mul ((1 - γ) / (2 * γ))
      rw [mul_zero] at hscaled
      refine hscaled.congr (fun t => ?_)
      simp only [Function.comp_def, id_eq]
      field_simp [hγ0.ne']
    have hsq0 : Tendsto (fun t => (lamEff L t) ^ 2) atTop (𝓝 0) := by
      have hdiv := hnum.div (expGrowth_s_tendsto hγ0) (by positivity : (1 : ℝ) / (2 * γ) ≠ 0)
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hs_pos : 0 < L.s t := by
        rw [expGrowth_s hγ0]
        have : Real.exp (-2 * γ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        exact div_pos (by linarith) (by positivity)
      have hG_nonneg : 0 ≤ L.G t := by rw [expGrowth_G hγ0.le]; positivity
      simp only [Pi.div_apply]
      unfold lamEff
      rw [mul_pow, Real.sq_sqrt (div_nonneg hG_nonneg hs_pos.le), expGrowth_G hγ0.le]
      have he2 : Real.exp (2 * γ * t) = (Real.exp (γ * t)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [he2]
      change (1 - γ) * t / (Real.exp (γ * t)) ^ 2 / L.s t =
        (Real.exp (γ * t))⁻¹ ^ 2 * ((1 - γ) * t / L.s t)
      field_simp [(Real.exp_pos (γ * t)).ne', hs_pos.ne']
    have hsqrt := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hnonneg : 0 ≤ lamEff L t := by
      unfold lamEff
      exact mul_nonneg (inv_nonneg.mpr (L.g_pos t ht.le).le) (Real.sqrt_nonneg _)
    simp only [Function.comp_def, Real.sqrt_sq hnonneg]
  -- Now lamEff L t * W → 0, contradicting lamEff L t * widthX ≥ log 2 / 2
  have hprod0 : Tendsto (fun t => lamEff L t * W) atTop (𝓝 0) := by
    simpa using hlam0.mul_const W
  have hev_small : ∀ᶠ t in atTop, lamEff L t * W < Real.log 2 / 2 :=
    hprod0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Real.log 2 / 2))
  have hev_all := (hlb.and hev_small).and (eventually_ge_atTop (max T 1))
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := hev_all.exists
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 ≤ t := by linarith [le_max_right T 1]
  have hlam_nonneg : 0 ≤ lamEff L t :=
    mul_nonneg (inv_nonneg.mpr (L.g_pos t ht0).le) (Real.sqrt_nonneg _)
  have h3 : lamEff L t * widthX L sol.uHat t θ₁ θ₂ ≤ lamEff L t * W :=
    mul_le_mul_of_nonneg_left (hW t htT) hlam_nonneg
  linarith

/-- **rev3 Theorem (sat-radial)(a), logistic benchmark**: for g(t) = 3 / (1 + 2 e^{-0.225 t}),
    sup_{x ≥ 0} |u(x, t) - Φ₂(x - x_f(t; 1/2))| → 0, the 1/2-level set is eventually non-empty and
    bounded, and x_f(t; 1/2) = 2 t - (3/2) ln t + O(1).  Derived from lemma 14 of `Deep.lean`
    (`fkpp_sat_radial_d`) through `fkpp_sat_bramson_1d`.  The integrable-saturation hypothesis is discharged by the
    proved lemma `logisticGrowth_benchmark_intSat` (audit finding GH-L9).
    NOT CLAIMED: the sharp shift constant c_* + 2 C_g = c_* + 160/3 (C_g = 80/3 is computed in
    `logisticGrowth_Cg_benchmark`); in rev3 the sharp additive constant is conditional/conjectural. -/
theorem goal3_thm_sat_logistic_benchmark
    (sol : FKPPSol (logisticGrowth 3 (9 / 40) (by norm_num) (by norm_num)) 1)
    (init : CompactInitData (fun y => sol.uHat y 0)) (hM0 : init.M0 ≤ 1)
    (W : CriticalKPPWave) :
    CoherenceC2StarAt (logisticGrowth 3 (9 / 40) (by norm_num) (by norm_num)) sol.uHat W
      (fun t => xFront (logisticGrowth 3 (9 / 40) (by norm_num) (by norm_num)) sol.uHat t (1 / 2)) ∧
    (∀ᶠ t in atTop, FrontWellDefined sol.uHat t (1 / 2)) ∧
    ∃ C > 0, ∀ᶠ t in atTop,
      |xFront (logisticGrowth 3 (9 / 40) (by norm_num) (by norm_num)) sol.uHat t (1 / 2) -
        (2 * t - (3 / 2 : ℝ) * Real.log t)| ≤ C :=
  fkpp_sat_bramson_1d (logisticGrowth 3 (9 / 40) (by norm_num) (by norm_num))
    sol init hM0 W (gInf := 3) (by norm_num)
    (logisticGrowth_tendsto (by norm_num) (by norm_num)) logisticGrowth_benchmark_intSat

/-- **rev3 Theorem (case-m2)(c) (tex:783-786), the bound only**: whenever g(t) → g_∞ with strict
    inequality g_∞^d > m̄ / m̄#(κ), there exists a finite crossing time t# ≥ 0 such that
    M̂(y, t) ≤ m̄#(κ) = 52/(25κ + 52) for all y ≥ 0 and t ≥ t#.  The bound itself is unconditional;
    its interpretation as entry into the static linear-determinacy range is conditional on the
    companion paper and is not formalized (audit finding GH-L9).  This theorem uses only the
    lemma `colson_m2_dilution_bound`, proved in `Deep.lean` itself (it never depended on a
    `sorry`, even before v1.1.0's proofs were added). -/
theorem goal3_thm_case_m2_entry (L : GrowthLaw) (d : ℕ) {κ mb gInf : ℝ}
    (hκ : 0 ≤ κ) (hg : Tendsto L.g atTop (𝓝 gInf))
    (hstrict : crossingRatio κ mb < gInf ^ d)
    (sol : ColsonSol L d κ .M2) (hM0 : ∀ y ≥ 0, sol.MHat y 0 ≤ mb) :
    ∃ tSharp ≥ 0, ∀ t ≥ tSharp, ∀ y ≥ 0, sol.MHat y t ≤ mSharp κ := by
  have hgd : Tendsto (fun t => (L.g t) ^ d) atTop (𝓝 (gInf ^ d)) := hg.pow d
  have hev : ∀ᶠ t in atTop, crossingRatio κ mb < (L.g t) ^ d :=
    hgd.eventually (lt_mem_nhds hstrict)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T, hT⟩ := hev
  refine ⟨max T 0, le_max_right _ _, fun t ht y hy => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have h1 := colson_m2_dilution_bound L d hκ sol hM0 y hy t ht0
  have h2 : mb / (L.g t) ^ d < mSharp κ :=
    (caseM2_strict_entry_iff hκ (L.g_pos t ht0)).mp (hT t htT)
  linarith

/-! ## Washout and Allee: main theorems -/

/-- **rev3 Theorem (washout-dichotomy)(a) (Sharp washout dichotomy, supercritical part)**:
    For exponential growth g(t) = e^{γ t} (γ > 0) in d dimensions, supercritical washout
    (γ > γ_crit(d) = 1/d): û(y, t) ≤ A e^{-(d γ - 1) t} → 0.  Part (b), the critical algebraic
    decay, is `goal4_thm_washout_critical`. -/
theorem goal4_thm_washout_supercritical {d : ℕ} (hd : 0 < d) {γ A : ℝ}
    (hγ : 0 < γ) (hsuper : gammaCrit d < γ) (hA : 0 < A)
    (sol : FKPPSol (expGrowth γ hγ.le) d) (hinit : ∀ y ≥ 0, sol.uHat y 0 ≤ A) :
    (∀ y ≥ 0, ∀ t ≥ 0, sol.uHat y t ≤ A * Real.exp (-((d : ℝ) * γ - 1) * t)) ∧
    Tendsto (fun t => A * Real.exp (-((d : ℝ) * γ - 1) * t)) atTop (𝓝 0) := by
  have hdγ1 : 0 < (d : ℝ) * γ - 1 := by
    have := (washout_supercritical_iff hd γ).mpr hsuper
    linarith
  refine ⟨?_, ?_⟩
  · intro y hy t ht
    have hceil := ode_washout_ceiling (expGrowth γ hγ.le) d hd sol hA hinit y hy t ht
    have hint_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..t, Real.exp ((expGrowth γ hγ.le).Gd d τ) :=
      intervalIntegral.integral_nonneg ht (fun τ _ => (Real.exp_pos _).le)
    have hden : 1 ≤ 1 + A * ∫ τ in (0 : ℝ)..t, Real.exp ((expGrowth γ hγ.le).Gd d τ) := by
      nlinarith
    have hle : A * Real.exp ((expGrowth γ hγ.le).Gd d t) /
        (1 + A * ∫ τ in (0 : ℝ)..t, Real.exp ((expGrowth γ hγ.le).Gd d τ)) ≤
        A * Real.exp ((expGrowth γ hγ.le).Gd d t) :=
      div_le_self (by positivity) hden
    have hGd : (expGrowth γ hγ.le).Gd d t = -((d : ℝ) * γ - 1) * t := by
      rw [expGrowth_Gd hγ.le]; ring
    have hle' := le_trans hceil hle
    rwa [hGd] at hle'
  · simpa using (tendsto_exp_neg_mul_atTop hdγ1).const_mul A

/-- **rev3 Theorem (washout-dichotomy)(b), eq:crit-two-sided (tex:243-245)**: at γ = γ_crit(d) = 1/d
    under g(t) = e^{γ t}, with v the radial heat solution from û₀ and 0 ≤ û₀ ≤ A,
      v(y, s(t)) / (1 + A t) ≤ û(y, t) ≤ A / (1 + A t)   for all y ≥ 0, t ≥ 0.
    Derived from lemmas 12 and 4 of `Deep.lean` (G_d ≡ 0 at criticality). -/
theorem goal4_thm_washout_critical {d : ℕ} (hd : 0 < d) {γ A : ℝ}
    (hγ : 0 < γ) (hcrit : γ = gammaCrit d) (hA : 0 < A)
    (sol : FKPPSol (expGrowth γ hγ.le) d) (hinit : ∀ y ≥ 0, sol.uHat y 0 ≤ A)
    (heat : RadialHeatSol d) (hv_init : ∀ y ≥ 0, heat.v y 0 = sol.uHat y 0) :
    ∀ y ≥ 0, ∀ t ≥ 0,
      heat.v y ((expGrowth γ hγ.le).s t) / (1 + A * t) ≤ sol.uHat y t ∧
      sol.uHat y t ≤ A / (1 + A * t) := by
  have hdγ : (d : ℝ) * γ = 1 := (washout_critical_iff hd γ).mpr hcrit
  have hGd0 : ∀ τ, (expGrowth γ hγ.le).Gd d τ = 0 := by
    intro τ; rw [expGrowth_Gd hγ.le, hdγ]; ring
  have hint : ∀ t, (∫ τ in (0 : ℝ)..t, Real.exp ((expGrowth γ hγ.le).Gd d τ)) = t := by
    intro t; simp [hGd0]
  intro y hy t ht
  constructor
  · have hsub := fkpp_bernoulli_subsol_d (expGrowth γ hγ.le) d hd sol hA hinit heat hv_init y hy t ht
    simpa [hGd0, hint] using hsub
  · have hsup := ode_washout_ceiling (expGrowth γ hγ.le) d hd sol hA hinit y hy t ht
    simpa [hGd0, hint] using hsup

/-- **rev3 Proposition (allee)(a) (Strong Allee exponential washout)**:
    Whenever d γ > (1 - θ)² / 4, every bounded non-negative solution decays exponentially
    with rate δ = d γ - (1 - θ)² / 4 > 0. -/
theorem goal4_prop_allee_washout {d : ℕ} (hd : 0 < d) {θ γ M0 : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : alleeThreshold θ < (d : ℝ) * γ) (hM0 : 0 < M0)
    (sol : AlleeSol (expGrowth γ hγ0) d θ) (hinit : ∀ y ≥ 0, sol.uHat y 0 ≤ M0) :
    (∀ y ≥ 0, ∀ t ≥ 0, sol.uHat y t ≤ M0 * Real.exp (-((d : ℝ) * γ - alleeThreshold θ) * t)) ∧
    Tendsto (fun t => M0 * Real.exp (-((d : ℝ) * γ - alleeThreshold θ) * t)) atTop (𝓝 0) := by
  have hδ : 0 < (d : ℝ) * γ - alleeThreshold θ := by linarith
  have hreact : ∀ u, (u - θ) * (1 - u) - (d : ℝ) * γ ≤ -((d : ℝ) * γ - alleeThreshold θ) := by
    intro u
    have := allee_reaction_nonpos_above_threshold θ d γ u
    linarith
  refine ⟨allee_extinct_comparison hd hγ0 sol hM0 hδ hreact hinit, ?_⟩
  simpa using (tendsto_exp_neg_mul_atTop hδ).const_mul M0

/-! ## Colson Case M1 and non-existence: main theorems -/

/-- **rev3 Theorem (no-exact) (tex:532)**: no stationary co-moving front exists for any γ > 0 (the
    paper also states it on the half-line with Neumann condition, which is not formalized here).
    v1.0.0 carried an unused hypothesis γ < γ_crit(d); the paper's theorem holds for all γ₀ > 0,
    so it was removed (audit finding GH-L9). -/
theorem goal5_thm_nonexist {d : ℕ} (hd : 0 < d) {γ c mb : ℝ}
    (hγ0 : 0 < γ) (hmb0 : 0 ≤ mb) (hmb1 : mb < 1) :
    IsEmpty (StationaryComovingProfile d γ c mb) :=
  no_stationary_comoving hd hγ0 hmb0 hmb1

/-- **rev3 Theorem (barrier)(a) (Linearised-speed exceedance benchmark)**:
    For every κ > 0, m̄ ∈ (m̄#(κ), m̄#_eff(κ; γ t)) (with 0 < d γ < 1 and t > 0),
    the leading-order linearised proxy speed 2 √((1 - m̄)(1 - d γ)) R(γ t) (rev4 Theorem (R-law):
    not the speed of a fixed level set and not a nonlinear front speed) strictly exceeds the
    adiabatic static speed c*(κ, m̄) √(1 - d γ).  This compares the LINEARISED speed against a static
    benchmark; as rev3 states, it does not by itself prove that the nonlinear Colson solution has
    entered a pulled regime.  Only the range m̄#(κ) < m̄ is covered here (the paper also treats
    m̄ < m̄#(κ) directly).  The static ceiling c* ≤ c# is an assumption carried by `StaticColsonSpeed`,
    taken from the companion c* paper. -/
theorem goal5_thm_pulled_dominance {d : ℕ} {κ mb γ t : ℝ}
    (hκ : 0 < κ) (hmb_gt : mSharp κ < mb) (hmb_lt : mb < mSharpEff κ (γ * t))
    (hγ : 0 < γ) (hsub : (d : ℝ) * γ < 1) (ht : 0 < t)
    (S : StaticColsonSpeed κ) :
    S.cStar mb * Real.sqrt (1 - (d : ℝ) * γ) <
      2 * Real.sqrt ((1 - mb) * (1 - (d : ℝ) * γ)) * R (γ * t) := by
  have hu : 0 < γ * t := mul_pos hγ ht
  have hmb1 : mb < 1 := lt_trans hmb_lt (mSharpEff_lt_one hκ hu)
  have hceil : S.cStar mb ≤ cSharp κ := S.ceiling_above_mSharp mb hmb_gt hmb1
  have h1 : S.cStar mb * Real.sqrt (1 - (d : ℝ) * γ) ≤ cSharp κ * Real.sqrt (1 - (d : ℝ) * γ) :=
    mul_le_mul_of_nonneg_right hceil (Real.sqrt_nonneg _)
  have h2 := (pulled_dominance_iff hκ.le hmb1.le hsub hu).mpr hmb_lt
  linarith

/-- **rev3 Theorem (colson-break)(c), first claim of eq:no-perm-pushed, exponential case
    (tex:672-674)**: for κ > 0, any m̄ ∈ [0, 1) (including the static pushed regime) and
    g(t) = e^{γ t} (0 < d γ < 1), any trajectory with y_*(t) ≤ b + C / γ (which is what bounded
    tissue-relative speed C gives, with b = y_*(0)) satisfies limsup (y_f(t; θ) - y_*(t)) = +∞,
    stated in level-set form: for every M and T there are t ≥ T and y ≥ 0 with N̂(y, t) ≥ θ and
    y - y_*(t) ≥ M.  This does not read `yFront` (audit finding GH-L6) and is equivalent to the
    paper's claim with its convention sup ∅ = -∞.  v1.0.0 assumed κ ≥ 0; the paper assumes κ > 0
    (GH-L4).  The linear-growth case and the c_rel statements are not formalized. -/
theorem goal5_thm_target2_exp {d : ℕ} (hd : 0 < d) {κ mb γ : ℝ}
    (hκ : 0 < κ) (hmb0 : 0 ≤ mb) (hmb1 : mb < 1)
    (hγ0 : 0 < γ) (hsub : (d : ℝ) * γ < 1)
    (sol : ColsonSol (expGrowth γ hγ0.le) d κ .M1)
    (init : CompactInitData (fun y => sol.NHat y 0))
    (hM0 : ∀ y ≥ 0, sol.MHat y 0 ≤ mb)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 - (d : ℝ) * γ)
    (yStar : ℝ → ℝ) {y0 C : ℝ}
    (hyStar : ∀ t ≥ 0, yStar t ≤ y0 + C / γ) :
    ∀ M : ℝ, ∀ T ≥ 0, ∃ t ≥ T, ∃ y ≥ 0, θ ≤ sol.NHat y t ∧ M ≤ y - yStar t := by
  let L := expGrowth γ hγ0.le
  obtain ⟨cStar, hcStar, hbreak⟩ := colson_log_energy_break L d hd hκ hmb0 hmb1 sol init hM0
    (expGrowth_s_tendsto hγ0) hsub
    (Filter.Eventually.of_forall (fun t => by rw [expGrowth_gamma hγ0.le])) hθ0 hθ1
  intro M T hT
  -- Choose T₁ large enough that s(t) ≥ 1/(4γ) and cStar √(s(t) G_d(t)) ≥ M + y0 + C/γ
  have h1dg : 0 < 1 - (d : ℝ) * γ := by linarith
  have h14 : (1 : ℝ) / (4 * γ) < 1 / (2 * γ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hs_large : ∀ᶠ t in atTop, 1 / (4 * γ) ≤ L.s t :=
    (expGrowth_s_tendsto hγ0).eventually (le_mem_nhds h14)
  rw [Filter.eventually_atTop] at hs_large
  obtain ⟨Ts, hTs⟩ := hs_large
  set B := max (M + y0 + C / γ) 0
  set T1 := max (max T Ts) (max 1 (4 * γ * B ^ 2 / (cStar ^ 2 * (1 - (d : ℝ) * γ))))
  have hT1_nonneg : 0 ≤ T1 := le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨t, ht1, y, hyt, hθy⟩ := hbreak T1 hT1_nonneg
  have htT : T ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht1
  have htTs : Ts ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht1
  have ht0 : 0 ≤ t := le_trans hT1_nonneg ht1
  have htB : 4 * γ * B ^ 2 / (cStar ^ 2 * (1 - (d : ℝ) * γ)) ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht1
  have hst : 1 / (4 * γ) ≤ L.s t := hTs t htTs
  have hprod : (B / cStar) ^ 2 ≤ L.s t * L.Gd d t := by
    rw [expGrowth_Gd hγ0.le]
    have h1 : B ^ 2 / cStar ^ 2 ≤ (1 / (4 * γ)) * ((1 - (d : ℝ) * γ) * t) := by
      rw [div_le_iff₀ (sq_pos_of_pos hcStar)] at *
      have hden : 0 < cStar ^ 2 * (1 - (d : ℝ) * γ) := by positivity
      have hmul := (div_le_iff₀ hden).mp htB
      have h4γ : 0 < 4 * γ := by positivity
      have hsimp : 4 * γ * (1 / (4 * γ) * ((1 - (d : ℝ) * γ) * t) * cStar ^ 2) =
          t * (cStar ^ 2 * (1 - (d : ℝ) * γ)) := by
        field_simp [hγ0.ne']
      rw [← mul_le_mul_iff_right₀ h4γ]
      linarith [hsimp]
    have h2 : (1 / (4 * γ)) * ((1 - (d : ℝ) * γ) * t) ≤ L.s t * ((1 - (d : ℝ) * γ) * t) :=
      mul_le_mul_of_nonneg_right hst (by positivity)
    rw [div_pow]
    exact le_trans h1 h2
  have hsqrt : B / cStar ≤ Real.sqrt (L.s t * L.Gd d t) := by
    have hBc : 0 ≤ B / cStar := div_nonneg (le_max_right _ _) hcStar.le
    rw [← Real.sqrt_sq hBc]
    exact Real.sqrt_le_sqrt hprod
  have hB_le : B ≤ cStar * Real.sqrt (L.s t * L.Gd d t) := by
    rwa [div_le_iff₀ hcStar, mul_comm] at hsqrt
  have hMy : M + y0 + C / γ ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := le_max_right _ _
  have hys := hyStar t ht0
  exact ⟨t, htT, y, by linarith, hθy, by linarith⟩

end GrowingHost
