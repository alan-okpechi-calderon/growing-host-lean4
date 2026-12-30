/-
  GrowingHost/SatBramsonLow2.lean

  Lower bound, step 2: the logarithmic (Bramson) frame.  With z = r - r₀(σ),
  r₀(σ) = 2σ - k ln σ, k = (d+2)/2, D = d - 1, and the time-independent profile
      V(y) = y - (1 - e^{-y/2})/2      (V(0) = 0, 3y/4 ≤ V ≤ y),
  the function P(r, σ) = m e^{-z} V(z - L) satisfies the identity
      P_rr + (D/r) P_r + P - P² - P_σ = m e^{-z} [V'' - (k/σ - D/r)(V' - V) - m e^{-z} V²],
  and the bracket is ≥ 0 for z ≥ L, 0 ≤ k/σ - D/r ≤ 1/72 and m e^{-L} ≤ 1/128 (`P2_sub`).
  On the box L ≤ z ≤ L + √σ, σ ≥ σ₂, comparison (`static_lower_moving`) with the step-L1 bound
  on the right edge and at σ = σ₂ (exact logarithmic matching:
  e^{-(2+y)} = e^{-z} σ^k e^{-2σ₁} and r^{-D/2} σ^k (s√s)^{-1} ≥ 3^{-D/2}) gives
      Z(r₀(σ) + z, σ) ≥ m e^{-z} V(z - L)    (L ≤ z ≤ L + √σ, σ ≥ σ₂)   (`low2_bound`).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatBramsonLow1

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatBramson

open GrowingHost.MovingMP GrowingHost.SatRadial GrowingHost.Spread

/-! ### The profile V -/

def Vf2 (y : ℝ) : ℝ := y - (1 - Real.exp (-y / 2)) / 2
def Vd2 (y : ℝ) : ℝ := 1 - Real.exp (-y / 2) / 4
def Vdd2 (y : ℝ) : ℝ := Real.exp (-y / 2) / 8

lemma Vf2_hasDerivAt (y : ℝ) : HasDerivAt Vf2 (Vd2 y) y := by
  have h : HasDerivAt (fun y : ℝ => Real.exp (-y / 2)) (Real.exp (-y / 2) * (-1 / 2)) y := by
    have := ((hasDerivAt_id y).neg.div_const 2).exp
    simpa using this
  have h2 := (hasDerivAt_id y).sub ((h.const_sub 1).div_const 2)
  unfold Vf2 Vd2
  refine h2.congr_deriv ?_
  ring

lemma Vd2_hasDerivAt (y : ℝ) : HasDerivAt Vd2 (Vdd2 y) y := by
  have h : HasDerivAt (fun y : ℝ => Real.exp (-y / 2)) (Real.exp (-y / 2) * (-1 / 2)) y := by
    have := ((hasDerivAt_id y).neg.div_const 2).exp
    simpa using this
  have h2 := (h.div_const 4).const_sub 1
  unfold Vd2 Vdd2
  refine h2.congr_deriv ?_
  ring

lemma Vf2_zero : Vf2 0 = 0 := by simp [Vf2]

lemma one_sub_exp_le {y : ℝ} : 1 - Real.exp (-y / 2) ≤ y / 2 := by
  have := Real.add_one_le_exp (-y / 2)
  linarith

lemma Vf2_le {y : ℝ} (hy : 0 ≤ y) : Vf2 y ≤ y := by
  unfold Vf2
  have : Real.exp (-y / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

lemma Vf2_ge {y : ℝ} : 3 * y / 4 ≤ Vf2 y := by
  unfold Vf2
  have := one_sub_exp_le (y := y)
  linarith

/-- y² e^{-y/2} ≤ 8 for y ≥ 0. -/
lemma sq_mul_exp_le {y : ℝ} (hy : 0 ≤ y) : y ^ 2 * Real.exp (-y / 2) ≤ 8 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := y / 2) (by linarith)
  have h2 : Real.exp (y / 2) * Real.exp (-y / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h3 : y ^ 2 ≤ 8 * Real.exp (y / 2) := by nlinarith
  have hE := Real.exp_pos (-y / 2)
  calc y ^ 2 * Real.exp (-y / 2) ≤ 8 * Real.exp (y / 2) * Real.exp (-y / 2) :=
        mul_le_mul_of_nonneg_right h3 hE.le
    _ = 8 := by rw [mul_assoc, h2, mul_one]

/-! ### r₀ and the sub-solution -/

lemma r0_hasDerivAt (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (r0 d) (2 - ((d : ℝ) + 2) / 2 / σ) σ := by
  have h := ((hasDerivAt_id σ).const_mul 2).sub ((Real.hasDerivAt_log hσ.ne').const_mul
    (((d : ℝ) + 2) / 2))
  unfold r0
  refine h.congr_deriv ?_
  field_simp

section P2

variable (d : ℕ) (m Lz : ℝ)

def P2 (r σ : ℝ) : ℝ := m * Real.exp (-(r - r0 d σ)) * Vf2 (r - r0 d σ - Lz)
def P2r (r σ : ℝ) : ℝ :=
  m * Real.exp (-(r - r0 d σ)) * (Vd2 (r - r0 d σ - Lz) - Vf2 (r - r0 d σ - Lz))
def P2rr (r σ : ℝ) : ℝ :=
  m * Real.exp (-(r - r0 d σ)) *
    (Vdd2 (r - r0 d σ - Lz) - 2 * Vd2 (r - r0 d σ - Lz) + Vf2 (r - r0 d σ - Lz))
def P2t (r σ : ℝ) : ℝ :=
  m * Real.exp (-(r - r0 d σ)) * (-(2 - ((d : ℝ) + 2) / 2 / σ)) *
    (Vd2 (r - r0 d σ - Lz) - Vf2 (r - r0 d σ - Lz))

variable {d m Lz}

lemma P2_hasDerivAt_t (r : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun τ => P2 d m Lz r τ) (P2t d m Lz r σ) σ := by
  have hz : HasDerivAt (fun τ => r - r0 d τ) (-(2 - ((d : ℝ) + 2) / 2 / σ)) σ :=
    (r0_hasDerivAt d hσ).const_sub r
  have he : HasDerivAt (fun τ => Real.exp (-(r - r0 d τ)))
      (Real.exp (-(r - r0 d σ)) * -(-(2 - ((d : ℝ) + 2) / 2 / σ))) σ := hz.neg.exp
  have hv := (Vf2_hasDerivAt (r - r0 d σ - Lz)).comp σ (hz.sub_const Lz)
  have h := (he.const_mul m).mul hv
  unfold P2 P2t
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

lemma P2_hasDerivAt_r (r σ : ℝ) :
    HasDerivAt (fun x => P2 d m Lz x σ) (P2r d m Lz r σ) r := by
  have hz : HasDerivAt (fun x => x - r0 d σ) 1 r := (hasDerivAt_id r).sub_const _
  have he : HasDerivAt (fun x => Real.exp (-(x - r0 d σ)))
      (Real.exp (-(r - r0 d σ)) * -1) r := hz.neg.exp
  have hv := (Vf2_hasDerivAt (r - r0 d σ - Lz)).comp r (hz.sub_const Lz)
  have h := (he.const_mul m).mul hv
  unfold P2 P2r
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

lemma P2r_hasDerivAt_r (r σ : ℝ) :
    HasDerivAt (fun x => P2r d m Lz x σ) (P2rr d m Lz r σ) r := by
  have hz : HasDerivAt (fun x => x - r0 d σ) 1 r := (hasDerivAt_id r).sub_const _
  have he : HasDerivAt (fun x => Real.exp (-(x - r0 d σ)))
      (Real.exp (-(r - r0 d σ)) * -1) r := hz.neg.exp
  have hv := (Vf2_hasDerivAt (r - r0 d σ - Lz)).comp r (hz.sub_const Lz)
  have hv' := (Vd2_hasDerivAt (r - r0 d σ - Lz)).comp r (hz.sub_const Lz)
  have h := (he.const_mul m).mul (hv'.sub hv)
  unfold P2r P2rr
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Function.comp_apply]
  ring

/-- **The sub-solution inequality for P₂.** -/
lemma P2_sub {m Lz r σ : ℝ} (hm : 0 ≤ m) (hmL : m * Real.exp (-Lz) ≤ 1 / 128) (hσ : 0 < σ)
    (hr : 0 < r) (hy : 0 ≤ r - r0 d σ - Lz)
    (hq0 : ((d : ℝ) - 1) / r ≤ ((d : ℝ) + 2) / 2 / σ)
    (hq1 : ((d : ℝ) + 2) / 2 / σ ≤ 1 / 72) (hD : 0 ≤ (d : ℝ) - 1) :
    P2t d m Lz r σ ≤ P2rr d m Lz r σ + ((d : ℝ) - 1) / r * P2r d m Lz r σ +
      P2 d m Lz r σ - P2 d m Lz r σ ^ 2 := by
  set y := r - r0 d σ - Lz with hydef
  set E := Real.exp (-y / 2) with hE
  set q := ((d : ℝ) + 2) / 2 / σ - ((d : ℝ) - 1) / r with hq
  set e := Real.exp (-(r - r0 d σ)) with he
  have hE0 : 0 < E := Real.exp_pos _
  have he0 : 0 < e := Real.exp_pos _
  have hez : e = Real.exp (-Lz) * (E * E) := by
    rw [he, hE, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hydef]; ring
  have hid : P2rr d m Lz r σ + ((d : ℝ) - 1) / r * P2r d m Lz r σ + P2 d m Lz r σ -
      P2 d m Lz r σ ^ 2 - P2t d m Lz r σ =
      m * e * (Vdd2 y - q * (Vd2 y - Vf2 y) - m * e * Vf2 y ^ 2) := by
    unfold P2rr P2r P2 P2t
    rw [← he, ← hydef, hq]
    ring
  have hV0 : 0 ≤ Vf2 y := le_trans (by linarith) (Vf2_ge (y := y))
  have hV1 : Vf2 y ≤ y := Vf2_le hy
  have hq0' : 0 ≤ q := by rw [hq]; linarith
  have hq1' : q ≤ 1 / 72 := by
    have : 0 ≤ ((d : ℝ) - 1) / r := div_nonneg hD hr.le
    rw [hq]; linarith
  -- the quadratic term
  have hquad : m * e * Vf2 y ^ 2 ≤ E / 16 := by
    have h1 : Vf2 y ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hV0 hV1 2
    have h2 : y ^ 2 * E ≤ 8 := sq_mul_exp_le hy
    calc m * e * Vf2 y ^ 2 ≤ m * e * y ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (m * Real.exp (-Lz)) * E * (y ^ 2 * E) := by rw [hez]; ring
      _ ≤ (1 / 128) * E * 8 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hmL hE0.le) h2 (by positivity)
            (by positivity)
      _ = E / 16 := by ring
  have hbr : 0 ≤ Vdd2 y - q * (Vd2 y - Vf2 y) - m * e * Vf2 y ^ 2 := by
    have hdiff : Vd2 y - Vf2 y = 3 / 2 - y - 3 / 4 * E := by
      unfold Vd2 Vf2; rw [← hE]; ring
    have hVdd : Vdd2 y = E / 8 := rfl
    rw [hdiff, hVdd]
    rcases le_or_gt (3 / 2) y with h | h
    · have : q * (3 / 2 - y - 3 / 4 * E) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hq0' (by linarith)
      linarith
    · have hE3 : 1 / 3 ≤ E := by
        have h1 : Real.exp (-1) ≤ E := Real.exp_le_exp.2 (by linarith)
        have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
        have h3 := Real.exp_one_lt_d9
        have h4 := Real.exp_pos (-1)
        nlinarith
      have : q * (3 / 2 - y - 3 / 4 * E) ≤ 1 / 72 * (3 / 2) := by
        have hb : 3 / 2 - y - 3 / 4 * E ≤ 3 / 2 := by linarith
        have hb0 : -(3 / 2) ≤ 3 / 2 - y - 3 / 4 * E := by
          have : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          linarith
        rcases le_or_gt 0 (3 / 2 - y - 3 / 4 * E) with h0 | h0
        · exact mul_le_mul hq1' hb h0 (by norm_num)
        · have := mul_nonpos_of_nonneg_of_nonpos hq0' h0.le
          linarith
      linarith
  have := mul_nonneg (mul_nonneg hm he0.le) hbr
  linarith

end P2

/-! ### Step L1 in the frame z = r - r₀(σ) -/

lemma klog_sqrt (k : ℝ) (hk : 0 ≤ k) : ∀ᶠ σ in atTop, k * Real.log σ ≤ Real.sqrt σ / 2 := by
  filter_upwards [eventually_ge_atTop (max 1 ((64 * k ^ 2) ^ 2))] with σ hσ
  have h1 : 1 ≤ σ := le_trans (le_max_left _ _) hσ
  have hs1 : 1 ≤ Real.sqrt σ := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
  have hs2 : 64 * k ^ 2 ≤ Real.sqrt σ := by
    rw [show 64 * k ^ 2 = Real.sqrt ((64 * k ^ 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hσ)
  have h := klog_le (k := 4 * k) (t := Real.sqrt σ) (by positivity) hs1 (by nlinarith)
  have hl : Real.log σ = 2 * Real.log (Real.sqrt σ) := by
    rw [Real.log_sqrt (by linarith)]; ring
  rw [hl]; linarith

/-- The L1 bound written in z = r - r₀(σ): Z(r₀(σ) + z, σ) ≥ c₁ e^{-z} y_L, with
y_L = z - k ln σ + 2σ₁ - 2 the L1 variable. -/
lemma low1_frame {d : ℕ} (hd : 0 < d) (Z : FKPPSol L1 d) {σ1 a : ℝ} (hσ1 : 1 ≤ σ1) (ha : 0 < a)
    (hL1 : ∀ σ ≥ σ1, ∀ y, 0 ≤ y → y ≤ 2 * Real.sqrt (σ - σ1 + 1) →
      a * (2 * (σ - σ1) + 2 + y) ^ (-((d : ℝ) - 1) / 2) * Real.exp (-(2 + y)) *
        Kf y (σ - σ1 + 1) ≤ Z.uHat (2 * (σ - σ1) + 2 + y) σ)
    {σ z : ℝ} (hσ : σ1 ≤ σ)
    (hy0 : 0 ≤ z - ((d : ℝ) + 2) / 2 * Real.log σ + 2 * σ1 - 2)
    (hy2 : z - ((d : ℝ) + 2) / 2 * Real.log σ + 2 * σ1 - 2 ≤ 2 * Real.sqrt (σ - σ1 + 1))
    (hr3 : r0 d σ + z ≤ 3 * σ) :
    a * Real.exp (-1) * Real.exp (-(2 * σ1)) * (3:ℝ) ^ (-((d : ℝ) - 1) / 2) * Real.exp (-z) *
        (z - ((d : ℝ) + 2) / 2 * Real.log σ + 2 * σ1 - 2) ≤ Z.uHat (r0 d σ + z) σ := by
  set k := ((d : ℝ) + 2) / 2 with hk
  set D := (d : ℝ) - 1 with hD
  have hD0 : 0 ≤ D := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set y := z - k * Real.log σ + 2 * σ1 - 2 with hydef
  set s := σ - σ1 + 1 with hs
  have hσp : 0 < σ := by linarith
  have hs0 : 0 < s := by linarith
  have hsσ : s ≤ σ := by linarith
  have hr : 2 * (σ - σ1) + 2 + y = r0 d σ + z := by
    rw [hydef]; unfold r0; ring
  have h := hL1 σ hσ y hy0 hy2
  rw [hr] at h
  refine le_trans ?_ h
  set r := r0 d σ + z with hrdef
  have hr0 : 0 < r := by rw [← hr]; linarith
  -- e^{-(2+y)} = e^{-z} σ^k e^{-2σ₁}
  have hexp : Real.exp (-(2 + y)) = Real.exp (-z) * σ ^ k * Real.exp (-(2 * σ1)) := by
    rw [Real.rpow_def_of_pos hσp, ← Real.exp_add, ← Real.exp_add]
    congr 1; rw [hydef]; ring
  -- K(y, s) ≥ y e^{-1}/(s√s)
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
  have hssp : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hK : y * Real.exp (-1) / (s * Real.sqrt s) ≤ Kf y s := by
    unfold Kf
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hy0
    apply Real.exp_le_exp.2
    have h4 : y ^ 2 ≤ 4 * s := by
      have := pow_le_pow_left₀ hy0 hy2 2
      rw [mul_pow, hsq] at this; linarith
    rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]
    linarith
  -- r^{-D/2} σ^k ≥ 3^{-D/2} s √s
  have hpow : (3:ℝ) ^ (-D / 2) * (s * Real.sqrt s) ≤ r ^ (-D / 2) * σ ^ k := by
    have h1 : (3 * σ) ^ (-D / 2) ≤ r ^ (-D / 2) :=
      Real.rpow_le_rpow_of_nonpos hr0 hr3 (by linarith)
    have h2 : (3 * σ) ^ (-D / 2) = (3:ℝ) ^ (-D / 2) * σ ^ (-D / 2) :=
      Real.mul_rpow (by norm_num) hσp.le
    have h3 : σ ^ (-D / 2) * σ ^ k = σ * Real.sqrt σ := by
      rw [← Real.rpow_add hσp, Real.sqrt_eq_rpow]
      rw [show -D / 2 + k = 1 + 1 / 2 by rw [hD, hk]; ring, Real.rpow_add hσp, Real.rpow_one]
    have h4 : s * Real.sqrt s ≤ σ * Real.sqrt σ :=
      mul_le_mul hsσ (Real.sqrt_le_sqrt hsσ) hssp.le hσp.le
    have h5 : 0 < σ ^ k := Real.rpow_pos_of_pos hσp k
    have h6 : 0 ≤ (3:ℝ) ^ (-D / 2) := Real.rpow_nonneg (by norm_num) _
    calc (3:ℝ) ^ (-D / 2) * (s * Real.sqrt s) ≤ (3:ℝ) ^ (-D / 2) * (σ * Real.sqrt σ) :=
          mul_le_mul_of_nonneg_left h4 h6
      _ = (3 * σ) ^ (-D / 2) * σ ^ k := by rw [h2, ← h3]; ring
      _ ≤ r ^ (-D / 2) * σ ^ k := mul_le_mul_of_nonneg_right h1 h5.le
  have hneg : -((d : ℝ) - 1) / 2 = -D / 2 := by rw [hD]
  rw [hneg, hexp]
  have hez := Real.exp_pos (-z)
  have he1 := Real.exp_pos (-(2 * σ1))
  have hem := Real.exp_pos (-1)
  calc a * Real.exp (-1) * Real.exp (-(2 * σ1)) * (3:ℝ) ^ (-D / 2) * Real.exp (-z) * y
      = (a * Real.exp (-z) * Real.exp (-(2 * σ1))) *
          ((3:ℝ) ^ (-D / 2) * (s * Real.sqrt s)) * (y * Real.exp (-1) / (s * Real.sqrt s)) := by
        field_simp
    _ ≤ (a * Real.exp (-z) * Real.exp (-(2 * σ1))) * (r ^ (-D / 2) * σ ^ k) * Kf y s := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hK
          (by positivity) (by positivity)
    _ = a * r ^ (-D / 2) * (Real.exp (-z) * σ ^ k * Real.exp (-(2 * σ1))) * Kf y s := by ring


lemma P2_contOn (d : ℕ) (m Lz : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => P2 d m Lz q.1 q.2) (univ ×ˢ Ioi 0) := by
  intro q hq
  have h1 : q.2 ≠ 0 := (show (0:ℝ) < q.2 from hq.2).ne'
  refine ContinuousAt.continuousWithinAt ?_
  unfold P2 Vf2 r0
  fun_prop (disch := assumption)

lemma r0_contOn (d : ℕ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (r0 d) (Icc a b) := by
  intro t ht
  have : t ≠ 0 := (ha.trans_le ht.1).ne'
  refine ContinuousAt.continuousWithinAt ?_
  unfold r0
  fun_prop (disch := assumption)

/-- **Step L2: the lower Bramson bound in the logarithmic frame.** -/
theorem low2_bound {d : ℕ} (hd : 0 < d) (Z : FKPPSol L1 d)
    (hZc : ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0))
    {σ1 η1 : ℝ} (hσ1 : 1 ≤ σ1) (hη1 : 0 < η1)
    (hpos : ∀ r ∈ Icc (2:ℝ) 10, η1 ≤ Z.uHat r σ1) :
    ∃ m > 0, ∃ Lz ≥ 0, ∃ σ2 ≥ 1, ∀ σ ≥ σ2, ∀ z, Lz ≤ z → z ≤ Lz + Real.sqrt σ →
      m * Real.exp (-z) * Vf2 (z - Lz) ≤ Z.uHat (r0 d σ + z) σ := by
  obtain ⟨a, ha, hL1⟩ := low1_bound hd Z hZc (by linarith) hη1 hpos
  set k := ((d : ℝ) + 2) / 2 with hk
  set D := (d : ℝ) - 1 with hDdef
  have hD : 0 ≤ D := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hk0 : 0 < k := by positivity
  have h2k : 2 * k - 3 = D := by rw [hk, hDdef]; ring
  set c1 := a * Real.exp (-1) * Real.exp (-(2 * σ1)) * (3:ℝ) ^ (-((d : ℝ) - 1) / 2) with hc1
  have hc1p : 0 < c1 := by
    have : 0 < (3:ℝ) ^ (-((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  set m := c1 / 2 with hm
  have hmp : 0 < m := by positivity
  -- thresholds
  obtain ⟨S0, hS0⟩ := eventually_atTop.1 ((klog_sqrt k hk0.le).and
    (eventually_ge_atTop (max (max 16 (72 * k)) (max (k ^ 2) (2 * σ1)))))
  have hLt : Tendsto (fun σ => 2 - 2 * σ1 + k * Real.log σ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.const_mul_atTop hk0)
  obtain ⟨σ2, hσ2⟩ := eventually_atTop.1 ((eventually_ge_atTop (max S0 1)).and
    ((hLt.eventually_ge_atTop 0).and (hLt.eventually_ge_atTop (Real.log (128 * m)))))
  obtain ⟨hσ2S, hLz0, hLzm⟩ := hσ2 σ2 le_rfl
  set Lz := 2 - 2 * σ1 + k * Real.log σ2 with hLz
  have hσ21 : 1 ≤ σ2 := le_trans (le_max_right _ _) hσ2S
  have hσ2S0 : S0 ≤ σ2 := le_trans (le_max_left _ _) hσ2S
  have hmL : m * Real.exp (-Lz) ≤ 1 / 128 := by
    have h1 : Real.exp (-Lz) ≤ Real.exp (-Real.log (128 * m)) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-Real.log (128 * m)) = (128 * m)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
    calc m * Real.exp (-Lz) ≤ m * (128 * m)⁻¹ := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hmp.le
      _ = 1 / 128 := by field_simp
  -- facts valid for every σ ≥ σ₂
  have facts : ∀ σ ≥ σ2, 1 ≤ σ ∧ 0 < σ ∧ k * Real.log σ ≤ Real.sqrt σ / 2 ∧
      0 ≤ k * Real.log σ ∧ Real.sqrt σ ≤ σ / 4 ∧ 16 ≤ σ ∧ 72 * k ≤ σ ∧ k ≤ Real.sqrt σ ∧
      2 * σ1 ≤ σ ∧ k * Real.log σ2 ≤ k * Real.log σ := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := hS0 σ (le_trans hσ2S0 hσ)
    have h16 : 16 ≤ σ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h2
    have h72 : 72 * k ≤ σ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h2
    have hk2 : k ^ 2 ≤ σ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h2
    have hs1 : 2 * σ1 ≤ σ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h2
    have hσp : 0 < σ := by linarith
    have hsq : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσp.le
    have hs4 : 4 ≤ Real.sqrt σ := by
      rw [show (4:ℝ) = Real.sqrt 16 by
        rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h16
    have hks : k ≤ Real.sqrt σ := by
      rw [show k = Real.sqrt (k ^ 2) by rw [Real.sqrt_sq hk0.le]]
      exact Real.sqrt_le_sqrt hk2
    refine ⟨by linarith, hσp, h1, mul_nonneg hk0.le (Real.log_nonneg (by linarith)), ?_, h16,
      h72, hks, hs1, ?_⟩
    · nlinarith
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hσ) hk0.le
  refine ⟨m, hmp, Lz, hLz0, σ2, hσ21, ?_⟩
  intro σ hσ z hz1 hz2
  obtain ⟨hσ1', hσp, -, -, -, -, -, -, -, -⟩ := facts σ hσ
  -- comparison on [σ₂, σ]
  set α : ℝ → ℝ := fun t => r0 d t + Lz with hα
  set β : ℝ → ℝ := fun t => r0 d t + Lz + Real.sqrt t with hβ
  have hr0pos : ∀ t ≥ σ2, 0 < r0 d t ∧ r0 d t ≤ 2 * t := by
    intro t ht
    obtain ⟨_, htp, h3, h4, h5, -⟩ := facts t ht
    unfold r0
    constructor <;> nlinarith
  have hαpos : ∀ t ∈ Icc σ2 σ, 0 < α t := fun t ht => by
    simp only [hα]; linarith [(hr0pos t ht.1).1]
  have hαβ : ∀ t ∈ Icc σ2 σ, α t ≤ β t := fun t ht => by
    simp only [hα, hβ]; linarith [Real.sqrt_nonneg t]
  have hσ20 : (0:ℝ) < σ2 := by linarith
  have hαc : ContinuousOn α (Icc σ2 σ) := (r0_contOn d hσ20).add continuousOn_const
  have hβc : ContinuousOn β (Icc σ2 σ) :=
    ((r0_contOn d hσ20).add continuousOn_const).add Real.continuous_sqrt.continuousOn
  have hPc : ContinuousOn (fun q : ℝ × ℝ => P2 d m Lz q.1 q.2) (Dom σ2 σ α β) :=
    (P2_contOn d m Lz).mono fun q hq => ⟨trivial, show (0:ℝ) < q.2 by linarith [hq.1.1]⟩
  -- the right-edge and initial estimates through L1
  have hL1z : ∀ t ≥ σ2, ∀ z', 0 ≤ z' - k * Real.log t + 2 * σ1 - 2 →
      z' - k * Real.log t + 2 * σ1 - 2 ≤ Real.sqrt t → z' ≤ Lz + Real.sqrt t →
      c1 * Real.exp (-z') * (z' - k * Real.log t + 2 * σ1 - 2) ≤ Z.uHat (r0 d t + z') t := by
    intro t ht z' h0 h1 h2
    obtain ⟨ht1, htp, h3, h4, h5, h16, -, -, hs1, h6⟩ := facts t ht
    have hst : Real.sqrt t ≤ 2 * Real.sqrt (t - σ1 + 1) := by
      rw [show 2 * Real.sqrt (t - σ1 + 1) = Real.sqrt (4 * (t - σ1 + 1)) by
        rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hr3 : r0 d t + z' ≤ 3 * t := by
      have := (hr0pos t ht).2
      have hLz' : Lz ≤ 2 + Real.sqrt t / 2 := by
        rw [hLz]; linarith
      nlinarith
    exact low1_frame hd Z hσ1 ha hL1 (by linarith) h0 (h1.trans hst) hr3
  have key := static_lower_moving Z hZc hσ20.le hσ hαβ hαc hβc hαpos (P := P2 d m Lz)
    (Pt := P2t d m Lz) (Pr := P2r d m Lz) (Prr := P2rr d m Lz) hPc
    (fun t ht y _ => P2_hasDerivAt_t y (by linarith [ht.1]))
    (fun t _ y _ => P2_hasDerivAt_r y t)
    (fun t _ y _ => P2r_hasDerivAt_r y t)
    (fun t ht y hy _ => by
      obtain ⟨-, htp, h3, h4, h5, h16, h72, hks, -, -⟩ := facts t ht.1.le
      have hyα : r0 d t + Lz < y := hy.1
      have hr0 := (hr0pos t ht.1.le).1
      have hy0 : 0 < y := by linarith
      have hq0 : ((d : ℝ) - 1) / y ≤ k / t := by
        rw [div_le_div_iff₀ hy0 htp]
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htp.le
        have hkl : k * (k * Real.log t) ≤ 3 * t := by
          have h7 : k * (k * Real.log t) ≤ k * (Real.sqrt t / 2) :=
            mul_le_mul_of_nonneg_left h3 hk0.le
          have h8 : k * Real.sqrt t ≤ t := by
            calc k * Real.sqrt t ≤ Real.sqrt t * Real.sqrt t :=
                  mul_le_mul_of_nonneg_right hks (Real.sqrt_nonneg t)
              _ = t := hsq
          have e : k * (Real.sqrt t / 2) = (k * Real.sqrt t) / 2 := by ring
          linarith
        have h9 : k * (2 * t - k * Real.log t) ≤ k * y := by
          apply mul_le_mul_of_nonneg_left _ hk0.le
          have hr : r0 d t = 2 * t - k * Real.log t := by rw [hk]; rfl
          linarith
        have e1 : ((d : ℝ) - 1) * t = 2 * (k * t) - 3 * t := by rw [hk]; ring
        have e2 : k * (2 * t - k * Real.log t) = 2 * (k * t) - k * (k * Real.log t) := by ring
        linarith
      have hq1 : k / t ≤ 1 / 72 := by rw [div_le_div_iff₀ htp (by norm_num)]; linarith
      exact P2_sub hmp.le hmL htp hy0 (by linarith) hq0 hq1 hD)
    (fun t ht => by
      have h0 : P2 d m Lz (α t) t = 0 := by
        simp only [hα, P2, show r0 d t + Lz - r0 d t - Lz = 0 by ring, Vf2_zero, mul_zero]
      rw [h0]; exact Z.nonneg _ (hαpos t ht).le t (by linarith [ht.1]))
    (fun t ht => by
      obtain ⟨ht1, htp, h3, h4, h5, h16, -, -, hs1, h6⟩ := facts t ht.1
      set z' := Lz + Real.sqrt t with hz'
      have hyL : z' - k * Real.log t + 2 * σ1 - 2 = Real.sqrt t + k * Real.log σ2 - k * Real.log t := by
        rw [hz', hLz]; ring
      have hk2 : 0 ≤ k * Real.log σ2 := mul_nonneg hk0.le (Real.log_nonneg hσ21)
      have hb := hL1z t ht.1 z' (by rw [hyL]; linarith) (by rw [hyL]; linarith) le_rfl
      have hP : P2 d m Lz (β t) t = m * Real.exp (-z') * Vf2 (Real.sqrt t) := by
        simp only [hβ, P2, hz']; ring_nf
      have hβz : β t = r0 d t + z' := by simp only [hβ, hz']; ring
      rw [hP, hβz]
      refine le_trans ?_ hb
      rw [hyL]
      have hV := Vf2_le (Real.sqrt_nonneg t)
      have he := Real.exp_pos (-z')
      calc m * Real.exp (-z') * Vf2 (Real.sqrt t) ≤ m * Real.exp (-z') * Real.sqrt t :=
            mul_le_mul_of_nonneg_left hV (by positivity)
        _ = c1 * Real.exp (-z') * (Real.sqrt t / 2) := by rw [hm]; ring
        _ ≤ c1 * Real.exp (-z') * (Real.sqrt t + k * Real.log σ2 - k * Real.log t) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith)
    (fun y hy => by
      set z' := y - r0 d σ2 with hz'
      have hy' : y = r0 d σ2 + z' := by ring
      have hz1' : Lz ≤ z' := by have := hy.1; simp only [hα] at this; linarith
      have hz2' : z' ≤ Lz + Real.sqrt σ2 := by have := hy.2; simp only [hβ] at this; linarith
      have hyL : z' - k * Real.log σ2 + 2 * σ1 - 2 = z' - Lz := by rw [hLz]; ring
      have hb := hL1z σ2 le_rfl z' (by rw [hyL]; linarith) (by rw [hyL]; linarith) hz2'
      rw [hyL, ← hy'] at hb
      refine le_trans ?_ hb
      have hP : P2 d m Lz y σ2 = m * Real.exp (-z') * Vf2 (z' - Lz) := by
        simp only [P2, hz']
      rw [hP]
      have hV := Vf2_le (show 0 ≤ z' - Lz by linarith)
      have he := Real.exp_pos (-z')
      calc m * Real.exp (-z') * Vf2 (z' - Lz) ≤ m * Real.exp (-z') * (z' - Lz) :=
            mul_le_mul_of_nonneg_left hV (by positivity)
        _ ≤ c1 * Real.exp (-z') * (z' - Lz) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            apply mul_le_mul_of_nonneg_right _ he.le
            rw [hm]; linarith)
  have hmem : r0 d σ + z ∈ Icc (α σ) (β σ) := ⟨by simp only [hα]; linarith,
    by simp only [hβ]; linarith⟩
  have h := key σ ⟨hσ, le_rfl⟩ _ hmem
  have hP : P2 d m Lz (r0 d σ + z) σ = m * Real.exp (-z) * Vf2 (z - Lz) := by
    simp only [P2, show r0 d σ + z - r0 d σ = z by ring]
  rw [hP] at h
  exact h

end GrowingHost.SatBramson
