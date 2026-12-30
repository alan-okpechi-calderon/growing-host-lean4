/-
  GrowingHost/SatBramsonBehind.lean

  Saturation behind the Bramson position for the static radial Fisher–KPP solution:
  `StaticBehind d Z`, i.e. for every ε > 0 there is K with Z(r, σ) ≥ 1 - ε for 0 ≤ r ≤ r₀(σ) - K,
  σ large, r₀(σ) = 2σ - ((d+2)/2) ln σ.

  Proof.  Fix a bump radius R with μ_R ≤ ε/4.
  * Moving part.  By the lower Bramson bound (`low2_bound`), at every σ' ≥ σ₃ the solution is
    ≥ δ := (3/4) m e^{-(L+1+2R)} on the window r₀(σ') + [L+1, L+1+2R].  A logistic bump of radius R
    centred at Y(σ') = r₀(σ') + c, c = L+1+R, started at σ' (`static_bump_logistic`) gives
    Z(Y(σ'), σ) ≥ 1 - ε/2 for all σ ≥ σ' + τ, τ independent of σ'.  Since r₀ is continuous, the
    centres Y(σ'), σ₃ ≤ σ' ≤ σ - τ, fill [r₀(σ₃) + c, r₀(σ - τ) + c] ⊇ [r₀(σ₃) + c, r₀(σ) - 2τ + c].
  * Fixed ball.  On [0, r₀(σ₃) + c] use invasion of large balls (`inv_ball_pos`) and a centred
    logistic bump of a radius R' so large that b_{R'} ≥ 1 - ε/4 there.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatBramsonBump
import GrowingHost.SatBramsonLow2
import GrowingHost.SatConvReduce

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatBramson

open GrowingHost.MovingMP GrowingHost.SatRadial GrowingHost.Spread MaxPrinciple GrowingHost.SatConv

/-- b_R(w) ≥ 1 - 3 w²/R² when |w| ≤ R. -/
lemma bump_ge {R w : ℝ} (hR : 0 < R) (hw : w ^ 2 ≤ R ^ 2) : 1 - 3 * (w ^ 2 / R ^ 2) ≤ bump R w := by
  unfold bump psi
  set x := w ^ 2 / R ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; exact hw
  rw [max_eq_left (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hx0 hx0) (show 0 ≤ 3 - x by linarith)]

lemma bump_ball_aux {e R' Rfix r : ℝ} (he0 : 0 < e) (he2 : e ≤ 1 / 2) (hR'0 : 0 < R')
    (h4 : 4 * Rfix ≤ e * R') (hr0 : 0 ≤ r) (hr : r ≤ Rfix) : 1 - e / 4 ≤ bump R' r := by
  have hrR : r ≤ e * R' / 4 := by linarith
  have hrR' : r ≤ R' := by nlinarith
  have hrR2 : r ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ hr0 hrR' 2
  have hbg := bump_ge hR'0 hrR2
  have hx : r ^ 2 / R' ^ 2 ≤ e ^ 2 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    have : r ^ 2 ≤ (e * R' / 4) ^ 2 := pow_le_pow_left₀ hr0 hrR 2
    nlinarith
  have : e ^ 2 / 16 ≤ e / 32 := by nlinarith
  linarith

/-- r₀(σ - τ) ≥ r₀(σ) - 2τ for τ ≥ 0. -/
lemma r0_sub_ge (d : ℕ) {σ τ : ℝ} (hτ : 0 ≤ τ) (hστ : 0 < σ - τ) :
    r0 d σ - 2 * τ ≤ r0 d (σ - τ) := by
  unfold r0
  have hk : 0 ≤ ((d : ℝ) + 2) / 2 := by positivity
  have hl : Real.log (σ - τ) ≤ Real.log σ := Real.log_le_log hστ (by linarith)
  nlinarith

/-- **Saturation behind the Bramson position.** -/
theorem static_behind {d : ℕ} (hd : 0 < d) (Z : FKPPSol L1 d)
    (hZc : ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (h1 : ∀ r ≥ 0, Z.uHat r 0 ≤ 1) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hηρ : ∀ r ∈ Icc 0 ρ, η ≤ Z.uHat r 0) :
    StaticBehind d Z := by
  intro ε hε
  set e := min ε (1 / 2) with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  have he2 : e ≤ 1 / 2 := min_le_right _ _
  set D := (d : ℝ) - 1 with hDdef
  have hD : 0 ≤ D := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  -- positivity on [2, 10] at some σ₁ ≥ 1, and the lower Bramson bound
  obtain ⟨σ1, hσ1, η1, hη1, hpos1⟩ := inv_ball_pos hd Z h1 hη hρ hηρ 10 (by norm_num)
  obtain ⟨m, hm, Lz, hLz, σ2, hσ2, hlow⟩ :=
    low2_bound hd Z hZc hσ1 hη1 (fun r hr => hpos1 r ⟨by linarith [hr.1], hr.2⟩)
  -- the bump radius
  set R := Real.sqrt ((3 / 8) * (5 + D) ^ 2 / (e / 4)) + 1 with hRdef
  have hsq0 := Real.sqrt_nonneg ((3 / 8) * (5 + D) ^ 2 / (e / 4))
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hRsq : (3 / 8) * (5 + D) ^ 2 / (e / 4) ≤ R ^ 2 := by
    have h := Real.sq_sqrt (show 0 ≤ (3 / 8) * (5 + D) ^ 2 / (e / 4) by positivity)
    nlinarith
  have hμ : muR D R ≤ e / 4 := muR_le hD (by positivity) hRsq hR0
  have hμ1 : muR D R < 1 := by linarith
  set a := 1 - muR D R with ha
  have ha0 : 0 < a := by linarith
  set c := Lz + 1 + R with hc
  set δ := (3 / 4) * m * Real.exp (-(Lz + 1 + 2 * R)) with hδ
  have hδ0 : 0 < δ := by positivity
  set A0 := min δ a with hA0
  have hA00 : 0 < A0 := lt_min hδ0 ha0
  obtain ⟨τ, hτ0, hτ⟩ := Alog_ge ha0 hA00 (min_le_right _ _) (ε := e / 4) (by positivity)
  set τ' := τ + 1 with hτ'
  -- σ₃
  obtain ⟨Sr, hSr⟩ := eventually_atTop.1 (r0_ge d)
  set σ3 := max (max σ2 ((1 + 2 * R) ^ 2)) (max Sr 1) with hσ3
  have hσ32 : σ2 ≤ σ3 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hσ3R : (1 + 2 * R) ^ 2 ≤ σ3 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hσ3S : Sr ≤ σ3 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hσ31 : 1 ≤ σ3 := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Claim A: moving bumps
  have claimA : ∀ σ' ≥ σ3, ∀ t ≥ σ' + τ', 1 - e / 2 ≤ Z.uHat (r0 d σ' + c) t := by
    intro σ' hσ' t ht
    have hσ'0 : 0 ≤ σ' := by linarith
    have hr0 : σ' ≤ r0 d σ' := hSr σ' (le_trans hσ3S hσ')
    have hRY : R ≤ r0 d σ' + c := by rw [hc]; linarith
    have hsqrt : 1 + 2 * R ≤ Real.sqrt σ' := by
      rw [show 1 + 2 * R = Real.sqrt ((1 + 2 * R) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (le_trans hσ3R hσ')
    have hpos : ∀ y ≥ 0, |y - (r0 d σ' + c)| < R → δ ≤ Z.uHat y σ' := by
      intro y hy hyR
      obtain ⟨hl, hr⟩ := abs_lt.1 hyR
      set z := y - r0 d σ' with hz
      have hz1 : Lz + 1 ≤ z := by rw [hc] at hl; linarith
      have hz2 : z ≤ Lz + 1 + 2 * R := by rw [hc] at hr; linarith
      have h := hlow σ' (le_trans hσ32 hσ') z (by linarith) (by linarith)
      rw [show r0 d σ' + z = y by rw [hz]; ring] at h
      have hV : 3 / 4 ≤ Vf2 (z - Lz) := by have := Vf2_ge (y := z - Lz); linarith
      have hE : Real.exp (-(Lz + 1 + 2 * R)) ≤ Real.exp (-z) := Real.exp_le_exp.2 (by linarith)
      have hmE : 0 ≤ m * Real.exp (-z) := by positivity
      calc δ = m * Real.exp (-(Lz + 1 + 2 * R)) * (3 / 4) := by rw [hδ]; ring
        _ ≤ m * Real.exp (-z) * (3 / 4) := by gcongr
        _ ≤ m * Real.exp (-z) * Vf2 (z - Lz) := mul_le_mul_of_nonneg_left hV hmE
        _ ≤ Z.uHat y σ' := h
    have hb := static_bump_logistic hd Z hσ'0 hR0 (Or.inr hRY) hδ0 hμ1 hpos
      (r0 d σ' + c) (by linarith) t (by linarith)
    rw [sub_self, bump_zero, mul_one] at hb
    have := hτ σ' t (by linarith)
    linarith
  -- Claim B: the fixed ball
  set Rfix := r0 d σ3 + c with hRfix
  have hRfix0 : 0 ≤ Rfix := by
    have := hSr σ3 hσ3S
    rw [hRfix, hc]; linarith
  set R' := R + 4 * Rfix / e with hR'
  have hRR' : R ≤ R' := by
    have : 0 ≤ 4 * Rfix / e := by positivity
    linarith
  have hR'0 : 0 < R' := by linarith
  have hμ' : muR D R' ≤ e / 4 := (muR_anti hD hR0 hRR').trans hμ
  have hμ'1 : muR D R' < 1 := by linarith
  set a' := 1 - muR D R' with ha'
  have ha'0 : 0 < a' := by linarith
  obtain ⟨σs, hσs, η', hη', hposs⟩ := inv_ball_pos hd Z h1 hη hρ hηρ R' hR'0
  set A0' := min η' a' with hA0'
  have hA0'0 : 0 < A0' := lt_min hη' ha'0
  obtain ⟨τ2, hτ20, hτ2⟩ := Alog_ge ha'0 hA0'0 (min_le_right _ _) (ε := e / 4) (by positivity)
  have claimB : ∀ t ≥ σs + τ2 + 1, ∀ r, 0 ≤ r → r ≤ Rfix → 1 - e ≤ Z.uHat r t := by
    intro t ht r hr0 hr
    have hσs0 : 0 ≤ σs := by linarith
    have hb := static_bump_logistic hd Z hσs0 hR'0 (Or.inl rfl) hη' hμ'1
      (fun y hy hyR => hposs y ⟨hy, by rw [sub_zero, abs_of_nonneg hy] at hyR; exact hyR.le⟩)
      r hr0 t (by linarith)
    rw [sub_zero] at hb
    have hA := hτ2 σs t (by linarith)
    have h4 : 4 * Rfix ≤ e * R' := by
      have : 4 * Rfix / e ≤ R' := by linarith
      rw [div_le_iff₀ he0] at this
      linarith
    have hb1 : 1 - e / 4 ≤ bump R' r := bump_ball_aux he0 he2 hR'0 h4 hr0 hr
    have hA1 : 1 - e / 2 ≤ Alog a' A0' σs t := by linarith
    have hprod : (1 - e / 2) * (1 - e / 4) ≤ Alog a' A0' σs t * bump R' r :=
      mul_le_mul hA1 hb1 (by linarith) (by linarith)
    have hq : (1 - e / 2) * (1 - e / 4) = 1 - e + (e / 4 + e ^ 2 / 8) := by ring
    have hq0 : 0 ≤ e / 4 + e ^ 2 / 8 := by positivity
    linarith
  -- assembly
  refine ⟨2 * τ' - c, ?_⟩
  filter_upwards [eventually_ge_atTop (σ3 + τ'), eventually_ge_atTop (σs + τ2 + 1)] with σ hσA hσB
  intro r hr0 hr
  rcases le_or_gt r Rfix with hrf | hrf
  · linarith [claimB σ hσB r hr0 hrf]
  · -- IVT in σ'
    have hσpos : 0 < σ - τ' := by linarith
    have hr0s := r0_sub_ge d (τ := τ') (by linarith) hσpos
    have hrmem : r ∈ Icc (r0 d σ3 + c) (r0 d (σ - τ') + c) := ⟨hrf.le, by linarith⟩
    have hcont : ContinuousOn (fun s => r0 d s + c) (Icc σ3 (σ - τ')) :=
      (r0_contOn d (by linarith : (0:ℝ) < σ3)).add continuousOn_const
    obtain ⟨σ', hσ'mem, hσ'eq⟩ := intermediate_value_Icc (by linarith) hcont hrmem
    have := claimA σ' hσ'mem.1 σ (by linarith [hσ'mem.2])
    simp only at hσ'eq
    rw [hσ'eq] at this
    linarith

end GrowingHost.SatBramson
