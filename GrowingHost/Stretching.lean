/-
  GrowingHost/Stretching.lean

  Universal linearised stretching law R(u) and linearised-speed exceedance ceiling
  m̄#_eff(κ; u) (rev3 Theorems (R-law) & (barrier), formal Proposition (adjoint)(b)).

  Every result in this file is proved completely sorry-free:
  - R(u) = (e^{2u} - 1 + 2u) / (2 √(2u (e^{2u} - 1))) > 1 for all u > 0
  - Strict monotonicity: StrictMonoOn R (Ioi 0)
  - Limits: R(u) → 1 as u ↓ 0 and R(u) → +∞ as u → +∞
  - Exact derivative identity linking g(t) d/dt √(4(1-m̄)s(t)G_d(t)) to R(γ t)
  - m̄#_eff(κ; u) = 1 - (1 - m̄#(κ)) / R(u)²: bounds, strict monotonicity, limits,
    and exact linearised-speed exceedance equivalence c_lin(t) > c#(κ)√(1-dγ) ↔ m̄ < m̄#_eff(κ; γt)
  - Exact level-set gauge identity (rev3 formal Proposition (adjoint)(b))
-/
import GrowingHost.Thresholds

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost

/-- Universal linearised stretching factor R(u) = (e^{2u} - 1 + 2u) / (2 √(2u (e^{2u} - 1))). -/
def R (u : ℝ) : ℝ :=
  (Real.exp (2 * u) - 1 + 2 * u) / (2 * Real.sqrt (2 * u * (Real.exp (2 * u) - 1)))

/-- Auxiliary ratio q(x) = (e^x - 1) / x. -/
private def qRatio (x : ℝ) : ℝ := (Real.exp x - 1) / x

private lemma qRatio_gt_one {x : ℝ} (hx : 0 < x) : 1 < qRatio x := by
  unfold qRatio
  rw [one_lt_div hx]
  have h := Real.add_one_lt_exp hx.ne'
  linarith

private lemma qRatio_strictMonoOn : StrictMonoOn qRatio (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    exact ((Real.continuous_exp.sub continuous_const).continuousAt.div continuous_id.continuousAt hx').continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : (0 : ℝ) < x := hx
    have hderiv : HasDerivAt qRatio ((x * Real.exp x - (Real.exp x - 1)) / x ^ 2) x := by
      unfold qRatio
      have hnum : HasDerivAt (fun t => Real.exp t - 1) (Real.exp x) x :=
        (Real.hasDerivAt_exp x).sub_const 1
      refine (hnum.div (hasDerivAt_id x) hx'.ne').congr_deriv ?_
      simp only [id_eq]; ring
    rw [hderiv.deriv]
    apply div_pos _ (sq_pos_of_pos hx')
    -- Need 1 + (x - 1) e^x > 0, i.e., e^{-x} > 1 - x (strict since -x ≠ 0)
    have hneg : 1 - x < Real.exp (-x) := by
      have := Real.add_one_lt_exp (neg_ne_zero.mpr hx'.ne')
      linarith
    have hmul := mul_lt_mul_of_pos_right hneg (Real.exp_pos x)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith

/-- R(u) expressed in terms of q = (e^{2u} - 1) / (2u):
    R(u) = (√q + 1 / √q) / 2. -/
private lemma R_eq_am_sqrt_q {u : ℝ} (hu : 0 < u) :
    R u = (Real.sqrt (qRatio (2 * u)) + (Real.sqrt (qRatio (2 * u)))⁻¹) / 2 := by
  unfold R qRatio
  have h2u : 0 < 2 * u := by positivity
  have ha : 0 < Real.exp (2 * u) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr h2u)
  have hsq_pos : 0 < Real.sqrt ((Real.exp (2 * u) - 1) / (2 * u)) :=
    Real.sqrt_pos.mpr (div_pos ha h2u)
  have hsq_mul : Real.sqrt (2 * u * (Real.exp (2 * u) - 1)) =
      2 * u * Real.sqrt ((Real.exp (2 * u) - 1) / (2 * u)) := by
    have h1 : 2 * u * (Real.exp (2 * u) - 1) = (2 * u) ^ 2 * ((Real.exp (2 * u) - 1) / (2 * u)) := by
      field_simp [h2u.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2u.le]
  rw [hsq_mul]
  have hsq_sq : (Real.sqrt ((Real.exp (2 * u) - 1) / (2 * u))) ^ 2 =
      (Real.exp (2 * u) - 1) / (2 * u) :=
    Real.sq_sqrt (div_pos ha h2u).le
  field_simp [h2u.ne', hsq_pos.ne']
  rw [hsq_sq]
  field_simp [h2u.ne']

/-- **rev3 Theorem (R-law)(a) — strict positivity**: R(u) > 1 for every u > 0. -/
theorem R_gt_one {u : ℝ} (hu : 0 < u) : 1 < R u := by
  rw [R_eq_am_sqrt_q hu]
  have hq : 1 < qRatio (2 * u) := qRatio_gt_one (by positivity)
  have hsq : 1 < Real.sqrt (qRatio (2 * u)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hq
  have hsq_pos : 0 < Real.sqrt (qRatio (2 * u)) := by linarith
  have hdiff : 0 < (Real.sqrt (qRatio (2 * u)) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hinv : Real.sqrt (qRatio (2 * u)) * (Real.sqrt (qRatio (2 * u)))⁻¹ = 1 :=
    mul_inv_cancel₀ hsq_pos.ne'
  nlinarith

lemma R_pos {u : ℝ} (hu : 0 < u) : 0 < R u := by
  linarith [R_gt_one hu]

/-- **rev3 Theorem (R-law)(a) — strict monotonicity**: R is strictly increasing on (0, ∞). -/
theorem R_strictMonoOn : StrictMonoOn R (Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  rw [R_eq_am_sqrt_q hu₁, R_eq_am_sqrt_q hu₂]
  have hq1 : 1 < qRatio (2 * u₁) := qRatio_gt_one (by linarith [mem_Ioi.mp hu₁])
  have hq12 : qRatio (2 * u₁) < qRatio (2 * u₂) :=
    qRatio_strictMonoOn (by exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hu₁]))
      (by exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hu₂])) (by linarith)
  set s₁ := Real.sqrt (qRatio (2 * u₁))
  set s₂ := Real.sqrt (qRatio (2 * u₂))
  have hs1 : 1 < s₁ := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hq1
  have hs12 : s₁ < s₂ := Real.sqrt_lt_sqrt (by linarith) hq12
  have hs1_pos : 0 < s₁ := by linarith
  have hs2_pos : 0 < s₂ := by linarith
  -- (s₁ + s₁⁻¹)/2 < (s₂ + s₂⁻¹)/2 ↔ (s₂ - s₁)(s₁ s₂ - 1) > 0
  have hprod : 1 < s₁ * s₂ := by nlinarith
  have hkey : s₁ + s₁⁻¹ < s₂ + s₂⁻¹ := by
    have hdiff : (s₂ + s₂⁻¹) - (s₁ + s₁⁻¹) = (s₂ - s₁) * (s₁ * s₂ - 1) / (s₁ * s₂) := by
      field_simp [hs1_pos.ne', hs2_pos.ne']
      ring
    have hpos : 0 < (s₂ - s₁) * (s₁ * s₂ - 1) / (s₁ * s₂) :=
      div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hs1_pos hs2_pos)
    linarith
  linarith

/-- **rev3 Theorem (R-law)(a) — limit at 0⁺**: R(u) → 1 as u ↓ 0. -/
theorem R_tendsto_zero_right : Tendsto R (𝓝[>] 0) (𝓝 1) := by
  have hq0 : Tendsto (fun u : ℝ => qRatio (2 * u)) (𝓝[>] 0) (𝓝 1) := by
    have hderiv : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
    have hsl := hderiv.tendsto_slope_zero_right
    have h2u : Tendsto (fun u : ℝ => 2 * u) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun u : ℝ => 2 * u) (𝓝 (0 : ℝ)) (𝓝 (2 * 0)) :=
          (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 : ℝ)
        simpa using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hu])
    have hcomp := hsl.comp h2u
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp [qRatio, smul_eq_mul, div_eq_inv_mul]
  have hsq : Tendsto (fun u => Real.sqrt (qRatio (2 * u))) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto.comp hq0
    simpa [Function.comp_def] using h
  have hlim : Tendsto (fun u => (Real.sqrt (qRatio (2 * u)) +
      (Real.sqrt (qRatio (2 * u)))⁻¹) / 2) (𝓝[>] 0) (𝓝 ((1 + 1⁻¹) / 2)) :=
    (hsq.add (hsq.inv₀ one_ne_zero)).div_const 2
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (R_eq_am_sqrt_q hu).symm

/-- **rev3 Theorem (R-law)(c) — unbounded acceleration**: R(u) → +∞ as u → +∞. -/
theorem R_tendsto_atTop : Tendsto R atTop atTop := by
  have hq_inf : Tendsto (fun u : ℝ => qRatio (2 * u)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => Real.exp x / x) atTop atTop :=
      by simpa using Real.tendsto_exp_div_pow_atTop 1
    have h2 : Tendsto (fun x : ℝ => (Real.exp x - 1) / x) atTop atTop := by
      have hsub : Tendsto (fun x : ℝ => Real.exp x / x - 1 / x) atTop atTop :=
        Tendsto.atTop_add h1 (tendsto_const_nhds.div_atTop tendsto_id).neg
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      ring
    exact h2.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
  have hsq_inf : Tendsto (fun u : ℝ => Real.sqrt (qRatio (2 * u))) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun b => by
      obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hq_inf (max b 0 ^ 2)
      refine ⟨M, fun u hu => ?_⟩
      have := Real.sqrt_le_sqrt (hM u hu)
      rw [Real.sqrt_sq (le_max_right b 0)] at this
      exact le_trans (le_max_left b 0) this)
  have hhalf : Tendsto (fun u : ℝ => Real.sqrt (qRatio (2 * u)) / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hsq_inf
  refine Filter.tendsto_atTop_mono' atTop ?_ hhalf
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [R_eq_am_sqrt_q hu]
  have hinv : 0 ≤ (Real.sqrt (qRatio (2 * u)))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  linarith

/-- **rev3 Theorem (R-law) — exact linearised speed factorisation**:
    For g(t) = e^{γ t} (0 < d γ < 1) and m̄ ∈ [0, 1), the tissue-relative linearised speed
    c_lin(t) = g(t) · d/dt √(4 (1 - m̄) s(t) G_d(t)) equals 2 √((1 - m̄)(1 - d γ)) R(γ t). -/
theorem expGrowth_linearised_speed_eq_R {d : ℕ} {γ mb t : ℝ}
    (hγ : 0 < γ) (hsub : (d : ℝ) * γ < 1) (hmb : mb < 1) (ht : 0 < t) :
    let L := expGrowth γ hγ.le
    HasDerivAt (fun τ => Real.sqrt (4 * (1 - mb) * L.s τ * L.Gd d τ))
      (2 * Real.sqrt ((1 - mb) * (1 - (d : ℝ) * γ)) * R (γ * t) / L.g t) t := by
  intro L
  have h1mb : 0 < 1 - mb := by linarith
  have h1dg : 0 < 1 - (d : ℝ) * γ := by linarith
  have hs_pos : 0 < L.s t := by
    rw [expGrowth_s hγ]
    have hexp : Real.exp (-2 * γ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact div_pos (by linarith) (by positivity)
  have hGd_pos : 0 < L.Gd d t := by
    rw [expGrowth_Gd hγ.le]; positivity
  have hprod_pos : 0 < 4 * (1 - mb) * L.s t * L.Gd d t := by positivity
  have hs_d : HasDerivAt L.s ((L.g t)⁻¹ ^ 2) t := L.hasDerivAt_s ht
  have hGd_d : HasDerivAt (L.Gd d) (1 - (d : ℝ) * γ) t := by
    have h := L.hasDerivAt_Gd d ht.le
    rwa [show L.gamma t = γ from expGrowth_gamma hγ.le t] at h
  have hinner : HasDerivAt (fun τ => 4 * (1 - mb) * L.s τ * L.Gd d τ)
      (4 * (1 - mb) * ((L.g t)⁻¹ ^ 2 * L.Gd d t + L.s t * (1 - (d : ℝ) * γ))) t := by
    have hm : HasDerivAt (fun τ => L.s τ * L.Gd d τ)
        ((L.g t)⁻¹ ^ 2 * L.Gd d t + L.s t * (1 - (d : ℝ) * γ)) t := hs_d.mul hGd_d
    have hcm := hm.const_mul (4 * (1 - mb))
    have hfun : (fun τ => 4 * (1 - mb) * L.s τ * L.Gd d τ) =
        (fun τ => 4 * (1 - mb) * (L.s τ * L.Gd d τ)) := by funext τ; ring
    rw [hfun]
    exact hcm
  refine (hinner.sqrt hprod_pos.ne').congr_deriv ?_
  -- Pure algebraic verification using s(t) = (1 - e^{-2γt})/(2γ), G_d(t) = (1-dγ)t, g(t) = e^{γt}
  rw [expGrowth_s hγ, expGrowth_Gd hγ.le]
  unfold R
  simp only [L, expGrowth]
  have hegt : 0 < Real.exp (γ * t) := Real.exp_pos _
  have he2gt : Real.exp (2 * (γ * t)) = (Real.exp (γ * t)) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hem2gt : Real.exp (-2 * γ * t) = ((Real.exp (γ * t)) ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  have h2gt_pos : 0 < 2 * (γ * t) := by positivity
  have he_sub : 0 < Real.exp (2 * (γ * t)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr h2gt_pos)
  have hsq_eq : Real.sqrt (4 * (1 - mb) * ((1 - Real.exp (-2 * γ * t)) / (2 * γ)) *
      ((1 - (d : ℝ) * γ) * t)) =
      Real.sqrt ((1 - mb) * (1 - (d : ℝ) * γ)) *
      Real.sqrt (2 * (γ * t) * (Real.exp (2 * (γ * t)) - 1)) / (γ * Real.exp (γ * t)) := by
    rw [← Real.sqrt_mul (mul_pos h1mb h1dg).le]
    have hden_pos : 0 < γ * Real.exp (γ * t) := mul_pos hγ hegt
    have hs_nonneg : 0 ≤ 4 * (1 - mb) * ((1 - Real.exp (-2 * γ * t)) / (2 * γ)) * ((1 - (d : ℝ) * γ) * t) := by
      have : 0 ≤ 1 - Real.exp (-2 * γ * t) := by
        have : Real.exp (-2 * γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith
      positivity
    rw [eq_div_iff hden_pos.ne', ← Real.sqrt_sq hden_pos.le, ← Real.sqrt_mul hs_nonneg]
    congr 1
    rw [he2gt, hem2gt]
    field_simp [hγ.ne', hegt.ne']
    ring
  rw [hsq_eq]
  have hsq1 : 0 < Real.sqrt ((1 - mb) * (1 - (d : ℝ) * γ)) :=
    Real.sqrt_pos.mpr (mul_pos h1mb h1dg)
  have hsq2 : 0 < Real.sqrt (2 * (γ * t) * (Real.exp (2 * (γ * t)) - 1)) :=
    Real.sqrt_pos.mpr (mul_pos h2gt_pos he_sub)
  have hsq1_sq : (Real.sqrt ((1 - mb) * (1 - (d : ℝ) * γ))) ^ 2 = (1 - mb) * (1 - (d : ℝ) * γ) :=
    Real.sq_sqrt (mul_pos h1mb h1dg).le
  rw [he2gt, hem2gt]
  have hsq1' : Real.sqrt ((1 - mb) * (1 - γ * (d : ℝ))) ≠ 0 := by
    rw [mul_comm γ (d : ℝ)]; exact hsq1.ne'
  have hsq2' : Real.sqrt (γ * t * ((Real.exp (γ * t)) ^ 2 - 1) * 2) ≠ 0 := by
    have : γ * t * ((Real.exp (γ * t)) ^ 2 - 1) * 2 = 2 * (γ * t) * (Real.exp (2 * (γ * t)) - 1) := by
      rw [he2gt]; ring
    rw [this]; exact hsq2.ne'
  field_simp [hγ.ne', hegt.ne', hsq1.ne', hsq2.ne', hsq1', hsq2']
  have hsq1_sq' : (Real.sqrt ((1 - mb) * (1 - γ * (d : ℝ)))) ^ 2 = (1 - mb) * (1 - γ * (d : ℝ)) := by
    rw [mul_comm γ (d : ℝ)]; exact hsq1_sq
  nlinarith [hsq1_sq']

/-! ### Linearised-speed exceedance ceiling m̄#_eff(κ; u) (rev3 Theorem (barrier)(a)) -/

/-- Linearised-speed exceedance ceiling m̄#_eff(κ; u) = 1 - (1 - m̄#(κ)) / R(u)². -/
def mSharpEff (κ u : ℝ) : ℝ := 1 - (1 - mSharp κ) / (R u) ^ 2

lemma mSharpEff_eq {κ : ℝ} (hκ : 0 ≤ κ) (u : ℝ) :
    mSharpEff κ u = 1 - 25 * κ / ((25 * κ + 52) * (R u) ^ 2) := by
  unfold mSharpEff
  rw [one_sub_mSharp hκ, div_div]

lemma mSharp_lt_mSharpEff {κ u : ℝ} (hκ : 0 < κ) (hu : 0 < u) :
    mSharp κ < mSharpEff κ u := by
  unfold mSharpEff
  have h1m : 0 < 1 - mSharp κ := by linarith [mSharp_lt_one hκ]
  have hR2 : 1 < (R u) ^ 2 := by nlinarith [R_gt_one hu]
  have hdiv : (1 - mSharp κ) / (R u) ^ 2 < 1 - mSharp κ := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

lemma mSharpEff_lt_one {κ u : ℝ} (hκ : 0 < κ) (hu : 0 < u) :
    mSharpEff κ u < 1 := by
  unfold mSharpEff
  have h1m : 0 < 1 - mSharp κ := by linarith [mSharp_lt_one hκ]
  have hR2 : 0 < (R u) ^ 2 := sq_pos_of_pos (R_pos hu)
  linarith [div_pos h1m hR2]

lemma mSharpEff_strictMonoOn {κ : ℝ} (hκ : 0 < κ) : StrictMonoOn (mSharpEff κ) (Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  unfold mSharpEff
  have h1m : 0 < 1 - mSharp κ := by linarith [mSharp_lt_one hκ]
  have hR1 : 0 < R u₁ := R_pos hu₁
  have hR12 : R u₁ < R u₂ := R_strictMonoOn hu₁ hu₂ hlt
  have hsq : (R u₁) ^ 2 < (R u₂) ^ 2 := by nlinarith
  have hdiv : (1 - mSharp κ) / (R u₂) ^ 2 < (1 - mSharp κ) / (R u₁) ^ 2 :=
    div_lt_div_of_pos_left h1m (sq_pos_of_pos hR1) hsq
  linarith

lemma mSharpEff_tendsto_zero_right (κ : ℝ) :
    Tendsto (mSharpEff κ) (𝓝[>] 0) (𝓝 (mSharp κ)) := by
  unfold mSharpEff
  have hR2 : Tendsto (fun u => (R u) ^ 2) (𝓝[>] 0) (𝓝 (1 ^ 2)) :=
    R_tendsto_zero_right.pow 2
  have hlim : Tendsto (fun u => 1 - (1 - mSharp κ) / (R u) ^ 2) (𝓝[>] 0)
      (𝓝 (1 - (1 - mSharp κ) / 1 ^ 2)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 1 - mSharp κ)).div hR2 (by norm_num))
  simpa using hlim

lemma mSharpEff_tendsto_atTop (κ : ℝ) :
    Tendsto (mSharpEff κ) atTop (𝓝 1) := by
  unfold mSharpEff
  have hR2 : Tendsto (fun u => (R u) ^ 2) atTop atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp R_tendsto_atTop
  have hlim : Tendsto (fun u => 1 - (1 - mSharp κ) / (R u) ^ 2) atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 1 - mSharp κ)).div_atTop hR2)
  simpa using hlim

/-- **rev3 Theorem (barrier)(a) exact equivalence**:
    c_lin(t) = 2 √((1 - m̄)(1 - d γ)) R(u) > c#(κ) √(1 - d γ) ↔ m̄ < m̄#_eff(κ; u). -/
theorem pulled_dominance_iff {d : ℕ} {κ mb γ u : ℝ}
    (hκ : 0 ≤ κ) (hmb : mb ≤ 1) (hsub : (d : ℝ) * γ < 1) (hu : 0 < u) :
    cSharp κ * Real.sqrt (1 - (d : ℝ) * γ) <
      2 * Real.sqrt ((1 - mb) * (1 - (d : ℝ) * γ)) * R u ↔
      mb < mSharpEff κ u := by
  have h1dg : 0 < 1 - (d : ℝ) * γ := by linarith
  have h1mb : 0 ≤ 1 - mb := by linarith
  have h1ms : 0 ≤ 1 - mSharp κ := by linarith [mSharp_le_one hκ]
  have hsq_dg : 0 < Real.sqrt (1 - (d : ℝ) * γ) := Real.sqrt_pos.mpr h1dg
  have hR : 0 < R u := R_pos hu
  unfold cSharp mSharpEff
  rw [Real.sqrt_mul h1mb]
  have hsimp : 2 * Real.sqrt (1 - mSharp κ) * Real.sqrt (1 - (d : ℝ) * γ) <
      2 * (Real.sqrt (1 - mb) * Real.sqrt (1 - (d : ℝ) * γ)) * R u ↔
      Real.sqrt (1 - mSharp κ) < Real.sqrt (1 - mb) * R u := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hsimp]
  have hsq_iff : Real.sqrt (1 - mSharp κ) < Real.sqrt (1 - mb) * R u ↔
      1 - mSharp κ < (1 - mb) * (R u) ^ 2 := by
    constructor
    · intro h
      have h2 := sq_lt_sq' (by nlinarith [Real.sqrt_nonneg (1 - mSharp κ), Real.sqrt_nonneg (1 - mb)]) h
      rw [Real.sq_sqrt h1ms, mul_pow, Real.sq_sqrt h1mb] at h2
      exact h2
    · intro h
      rw [← Real.sqrt_sq hR.le, ← Real.sqrt_mul h1mb]
      exact Real.sqrt_lt_sqrt h1ms h
  rw [hsq_iff, ← div_lt_iff₀ (sq_pos_of_pos hR)]
  constructor <;> intro h <;> linarith

/-! ### Shifted barrier speed and level-set gauge identity (rev3 Theorem (barrier)(b) & formal Proposition (adjoint)(b)) -/

/-- Pre-horizon shifted upper-barrier speed c̃_bar(ε_d, Z_max) = 2 √(1 - m̄) + ε_d Z_max. -/
def cBar (mb εd Zmax : ℝ) : ℝ := 2 * Real.sqrt (1 - mb) + εd * Zmax

/-- **rev3 Proposition (adjoint)(b) exact level-set gauge identity** (the surrounding adjoint speed
    shift is a FORMAL, non-rigorous asymptotic in rev3; only this algebraic identity is proved here):
    With ε_d = γ / (1 - d γ) and Z₀ = √(1 - d γ) z₀, the adjoint shift
    √(1 - d γ) · ε_d · (-Z₀) equals the exact kinematic shift -γ z₀. -/
lemma level_set_gauge_identity {d : ℕ} {γ z₀ : ℝ} (hsub : (d : ℝ) * γ < 1) :
    let εd := γ / (1 - (d : ℝ) * γ)
    let Z₀ := Real.sqrt (1 - (d : ℝ) * γ) * z₀
    Real.sqrt (1 - (d : ℝ) * γ) * (εd * (-Z₀)) = -γ * z₀ := by
  intro εd Z₀
  have h1 : 0 < 1 - (d : ℝ) * γ := by linarith
  have hsq : Real.sqrt (1 - (d : ℝ) * γ) * Real.sqrt (1 - (d : ℝ) * γ) = 1 - (d : ℝ) * γ :=
    Real.mul_self_sqrt h1.le
  dsimp only [εd, Z₀]
  have hstep : Real.sqrt (1 - (d : ℝ) * γ) * (γ / (1 - (d : ℝ) * γ) * -(Real.sqrt (1 - (d : ℝ) * γ) * z₀)) =
      -(Real.sqrt (1 - (d : ℝ) * γ) * Real.sqrt (1 - (d : ℝ) * γ)) * (γ / (1 - (d : ℝ) * γ)) * z₀ := by
    ring
  rw [hstep, hsq]
  field_simp [h1.ne']

end GrowingHost
