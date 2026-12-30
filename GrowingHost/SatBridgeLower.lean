/-
  GrowingHost/SatBridgeLower.lean

  Positive lower bound near the axis for the growing-host radial Fisher–KPP solution with
  û₀ ≥ η₀ on [0, y_*]: the bump b_R(y) = ((1 - y²/R²)⁺)³ CENTRED AT THE AXIS satisfies
      b_R'' + ((d-1)/y) b_R' ≥ -μ b_R,      μ = 3 (d+4)² / (8 R²)      (y > 0),
  (`bump_radial`: the left side plus μ b_R equals 6q/R² (2 - (d+4)q/4)² with q = 1 - y²/R²), so
      P(y, t) = η₀ e^{G_d(t) - (μ + M) t} b_R(y),     R = y_*,  M ≥ max(sup û, 1),
  is a sub-solution (g ≥ 1, û ≤ M), and `compare_general` from t = 0 gives û ≥ P.
  Consequence `sol_lower_at`: for every t₀ > 0 and g_∞ > 0 there are η, ρ > 0 with
  û(r/g_∞, t₀) ≥ η for 0 ≤ r ≤ ρ.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SpreadBump

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatBridge

open GrowingHost.Spread MaxPrinciple

/-- **Radial drift inequality for the centred bump.** -/
lemma bump_radial {R y : ℝ} (hR : 0 < R) (hy : 0 < y) (d : ℕ) :
    -(3 * ((d : ℝ) + 4) ^ 2 / (8 * R ^ 2)) * bump R y ≤
      bump2 R y + ((d : ℝ) - 1) / y * bump1 R y := by
  set q := 1 - y ^ 2 / R ^ 2 with hq
  rcases le_or_gt q 0 with h | h
  · simp [bump, bump1, bump2, psi, psi1, psi2, ← hq, max_eq_right h]
  · have hm : max q 0 = q := max_eq_left h.le
    have hid : bump2 R y + ((d : ℝ) - 1) / y * bump1 R y -
        (-(3 * ((d : ℝ) + 4) ^ 2 / (8 * R ^ 2)) * bump R y) =
        6 * q / R ^ 2 * (2 - ((d : ℝ) + 4) * q / 4) ^ 2 := by
      simp only [bump, bump1, bump2, psi, psi1, psi2, ← hq, hm]
      rw [hq]
      field_simp
      ring
    have : 0 ≤ 6 * q / R ^ 2 * (2 - ((d : ℝ) + 4) * q / 4) ^ 2 := by positivity
    linarith

lemma bump1_zero (R : ℝ) : bump1 R 0 = 0 := by simp [bump1]

/-- b_R ≥ 27/64 on [0, R/2]. -/
lemma bump_ge_half {R y : ℝ} (hR : 0 < R) (hy : 0 ≤ y) (hyR : y ≤ R / 2) :
    (27 / 64 : ℝ) ≤ bump R y := by
  unfold bump psi
  have hq : 3 / 4 ≤ 1 - y ^ 2 / R ^ 2 := by
    have h1 : y ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ hy hyR 2
    have h2 : y ^ 2 / R ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  rw [max_eq_left (by linarith)]
  have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3 / 4) hq 3
  norm_num at this ⊢
  linarith

variable (L : GrowthLaw)

/-- Amplitude A(t) = a e^{G_d(t) - k t}. -/
def Af (d : ℕ) (a k t : ℝ) : ℝ := a * Real.exp (L.Gd d t - k * t)

/-- A'(t). -/
def Aft (d : ℕ) (a k t : ℝ) : ℝ := Af L d a k t * ((1 - (d : ℝ) * L.gamma t) - k)

lemma Af_hasDerivAt (d : ℕ) (a k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (Af L d a k) (Aft L d a k t) t := by
  have h := ((L.hasDerivAt_Gd d ht).sub ((hasDerivAt_id t).const_mul k)).exp.const_mul a
  refine h.congr_deriv ?_
  simp only [Aft, Af, id, Pi.sub_apply]; ring

lemma Af_contOn (d : ℕ) (a k : ℝ) : ContinuousOn (Af L d a k) (Ici 0) :=
  continuousOn_const.mul (continuous_exp.comp_continuousOn
    ((BernoulliComp.Gd_contOn L d).sub (continuousOn_const.mul continuousOn_id)))

lemma Aft_contOn (d : ℕ) (a k : ℝ) : ContinuousOn (Aft L d a k) (Ici 0) :=
  (Af_contOn L d a k).mul ((continuousOn_const.sub (continuousOn_const.mul
    (BernoulliComp.gamma_contOn L))).sub continuousOn_const)

lemma Af_pos (d : ℕ) {a : ℝ} (ha : 0 < a) (k t : ℝ) : 0 < Af L d a k t :=
  mul_pos ha (Real.exp_pos _)

lemma Af_le (d : ℕ) {a k : ℝ} (ha : 0 < a) (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    Af L d a k t ≤ a := by
  unfold Af
  have h1 : L.Gd d t ≤ t := by
    unfold GrowthLaw.Gd
    have := Real.log_nonneg (L.one_le_g ht)
    have : 0 ≤ (d : ℝ) * Real.log (L.g t) := mul_nonneg (Nat.cast_nonneg d) this
    linarith
  have : L.Gd d t - k * t ≤ 0 := by nlinarith
  calc a * Real.exp (L.Gd d t - k * t) ≤ a * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr this) ha.le
    _ = a := mul_one a

lemma contOn2 {A : ℝ → ℝ} {f : ℝ → ℝ} (hA : ContinuousOn A (Ici 0)) (hf : Continuous f) :
    ContinuousOn (fun p : ℝ × ℝ => A p.2 * f p.1) (Ici 0 ×ˢ Ici 0) :=
  (contOn_snd hA).mul (hf.comp_continuousOn continuousOn_fst)

/-- **Lower comparison with the centred bump.** -/
theorem sol_ge_bump (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) :
    ∃ k : ℝ, ∀ y ≥ 0, ∀ t > 0,
      Af L d init.η0 k t * bump init.yStar y ≤ sol.uHat y t := by
  obtain ⟨M, -, hM⟩ := sol.bdd
  set R := init.yStar with hRdef
  have hR : 0 < R := init.hyStar
  set μ := 3 * ((d : ℝ) + 4) ^ 2 / (8 * R ^ 2) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  set M1 := max M 1 with hM1
  set k := μ + M1 with hk
  have hk1 : 1 ≤ k := by have := le_max_right M 1; linarith
  set a := init.η0
  have ha : 0 < a := init.hη0
  refine ⟨k, ?_⟩
  have hsub : Ici (0:ℝ) ×ˢ Ioi (0:ℝ) ⊆ Ici (0:ℝ) ×ˢ Ici (0:ℝ) :=
    fun p hp => ⟨hp.1, mem_Ici.mpr (le_of_lt (mem_Ioi.mp hp.2))⟩
  have hPc := contOn2 (Af_contOn L d a k) (continuous_bump R)
  have hPtc := contOn2 (Aft_contOn L d a k) (continuous_bump R)
  have hPyc := contOn2 (Af_contOn L d a k) (continuous_bump1 R)
  have hPyyc := contOn2 (Af_contOn L d a k) (continuous_bump2 R)
  refine compare_general L d hd le_rfl
    (fun y t => Af L d a k t * bump R y) (fun y t => Aft L d a k t * bump R y)
    (fun y t => Af L d a k t * bump1 R y) (fun y t => Af L d a k t * bump2 R y)
    sol.uHat sol.uHat_t sol.uHat_y sol.uHat_yy
    (trace_shift_of_contOn (f := fun y t => Af L d a k t * bump R y) (t0 := 0) hPc) (trace_shift_sol sol le_rfl)
    (hPc.mono hsub) (hPtc.mono hsub) (hPyc.mono hsub) (hPyyc.mono hsub)
    sol.cont sol.cont_t sol.cont_y sol.cont_yy
    (fun y _ t ht => (Af_hasDerivAt L d a k ht.le).mul_const _)
    (fun y _ t _ => ((hasDerivAt_bump R y).const_mul _).hasDerivWithinAt)
    (fun y _ t _ => (hasDerivAt_bump1 R y).const_mul _)
    (fun t _ => by simp [bump1_zero])
    (fun y hy t ht => sol.hasDeriv_t y hy t ht) (fun y hy t ht => sol.hasDeriv_y y hy t ht)
    (fun y hy t ht => sol.hasDeriv_yy y hy t ht) (fun t ht => sol.neumann t ht)
    (B := a) ?_ (fun y hy t ht => sol.nonneg y hy t ht.le) ?_ ?_ ?_
  · intro y hy t ht
    have h1 := Af_le L d ha hk1 ht.le
    have h2 := bump_le_one R y
    have h3 := bump_nonneg R y
    have h4 := Af_pos L d ha k t
    calc Af L d a k t * bump R y ≤ a * 1 := mul_le_mul h1 h2 h3 ha.le
      _ = a := mul_one a
  · intro y hy t ht _
    have hA := Af_pos L d ha k t
    have hb := bump_nonneg R y
    have hrad := bump_radial hR hy d
    have hg1 := L.one_le_g ht.le
    have hginv : (L.g t)⁻¹ ^ 2 ≤ 1 := by
      have : (L.g t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1
      have h0 : 0 ≤ (L.g t)⁻¹ := by positivity
      nlinarith
    have hginv0 : 0 ≤ (L.g t)⁻¹ ^ 2 := by positivity
    have huM : sol.uHat y t ≤ M1 := (hM y hy.le t ht.le).trans (le_max_left _ _)
    -- g⁻² A (b'' + (d-1)/y b') ≥ -μ A b
    have hlap : -μ * (Af L d a k t * bump R y) ≤
        (L.g t)⁻¹ ^ 2 * (Af L d a k t * bump2 R y + ((d : ℝ) - 1) / y *
          (Af L d a k t * bump1 R y)) := by
      have e : Af L d a k t * bump2 R y + ((d : ℝ) - 1) / y * (Af L d a k t * bump1 R y) =
          Af L d a k t * (bump2 R y + ((d : ℝ) - 1) / y * bump1 R y) := by ring
      rw [e]
      have h1 : Af L d a k t * (-μ * bump R y) ≤
          Af L d a k t * (bump2 R y + ((d : ℝ) - 1) / y * bump1 R y) :=
        mul_le_mul_of_nonneg_left hrad hA.le
      have h2 : 0 ≤ μ * (Af L d a k t * bump R y) := by positivity
      have h3 : (L.g t)⁻¹ ^ 2 * (-μ * (Af L d a k t * bump R y)) ≤
          (L.g t)⁻¹ ^ 2 * (Af L d a k t * (bump2 R y + ((d : ℝ) - 1) / y * bump1 R y)) :=
        mul_le_mul_of_nonneg_left (by linarith) hginv0
      nlinarith
    have hQ : sol.uHat y t * (Af L d a k t * bump R y) ≤ M1 * (Af L d a k t * bump R y) :=
      mul_le_mul_of_nonneg_right huM (by positivity)
    show Aft L d a k t * bump R y ≤ _
    unfold Aft
    rw [hk] at hQ hlap ⊢
    nlinarith
  · intro y hy t ht _
    rw [sol.pde y hy t ht]
  · intro y hy
    show Af L d a k 0 * bump R y ≤ sol.uHat y 0
    have hA0 : Af L d a k 0 = a := by simp [Af, L.Gd_zero]
    rw [hA0]
    rcases (bump_nonneg R y).lt_or_eq with hb | hb
    · have hyR := abs_lt_of_bump_pos hR hb
      have hyS : y ≤ init.yStar := by
        have := (abs_lt.mp hyR).2; rw [hRdef] at this; linarith
      have hη := init.lower y hy hyS
      calc a * bump R y ≤ a * 1 := mul_le_mul_of_nonneg_left (bump_le_one R y) ha.le
        _ = a := mul_one a
        _ ≤ sol.uHat y 0 := hη
    · rw [← hb, mul_zero]; exact sol.nonneg y hy 0 le_rfl

/-- **Positive lower bound near the axis at a fixed time, in r = g_∞ y.** -/
theorem sol_lower_at (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) {gInf : ℝ} (hgI : 0 < gInf)
    {t0 : ℝ} (ht0 : 0 < t0) :
    ∃ η > 0, ∃ ρ > 0, ∀ r, 0 ≤ r → r ≤ ρ → η ≤ sol.uHat (r / gInf) t0 := by
  obtain ⟨k, hk⟩ := sol_ge_bump L d hd sol init
  have hA := Af_pos L d init.hη0 k t0
  refine ⟨Af L d init.η0 k t0 * (27 / 64), by positivity, gInf * (init.yStar / 2),
    mul_pos hgI (half_pos init.hyStar), fun r hr hrρ => ?_⟩
  have hy : 0 ≤ r / gInf := div_nonneg hr hgI.le
  have hyR : r / gInf ≤ init.yStar / 2 := by
    rw [div_le_iff₀ hgI]; linarith
  have hb := bump_ge_half init.hyStar hy hyR
  calc Af L d init.η0 k t0 * (27 / 64) ≤ Af L d init.η0 k t0 * bump init.yStar (r / gInf) :=
        mul_le_mul_of_nonneg_left hb hA.le
    _ ≤ sol.uHat (r / gInf) t0 := hk _ hy t0 ht0

end GrowingHost.SatBridge
