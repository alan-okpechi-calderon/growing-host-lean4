/-
  GrowingHost/SatBramsonUpper.lean

  Upper logarithmic Bramson bound for the static radial Fisher–KPP equation
      Z_σ = Z_rr + ((d-1)/r) Z_r + Z - Z²,     0 ≤ Z ≤ 1,
  with Gaussian-tailed datum Z(r,0) ≤ C₀ e^{-r²/C₀}:

      Z(r, σ) ≤ 2 m_∞ (z + 1) e^{-z}   whenever  z := r - 2t + k ln t ≥ 0,  t = σ + T,
                                                   k = (d+2)/2.

  Explicit super-solution (in the frame z, with y = z + 1, E = e^{-y²/(8t)}):
      Q(r, σ) = m(t) e^{-z} V(y, t),   V = y E² + y E / √t,   m(t) = m₀ e^{2C(T^{-1/2} - t^{-1/2})},
  so that m'/m = C t^{-3/2}.  One computes
      Q_σ - Q_rr - ((d-1)/r) Q_r - Q = m e^{-z} [ (m'/m) V + V_t - V_yy + (k/t - (d-1)/r)(V_y - V) ],
  and the bracket is ≥ 0 for y ≥ 1, t ≥ T (`upper_ineq`): the factor y e^{-y²/(4t)} is t^{3/2}
  times the Dirichlet heat kernel (exact for the drift 3/(2t)); the defect of the drift for
  large y/√t is absorbed by the wider second Gaussian, and its defect for y/√t ≤ 24 + 16(d-1)
  by the slowly increasing factor m(t) (bounded, since t^{-3/2} is integrable).  Comparison
  (`static_upper_moving`) on {z ≥ 0, r ≤ R}: Z ≤ 1 ≤ Q at z = 0, Z ≤ Q at r = R through the
  global Gaussian bound (`static_gauss`), Z(·,0) ≤ Q(·,0) through the Gaussian tail.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatBramsonMP

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatBramson

open GrowingHost.MovingMP GrowingHost.SatRadial GrowingHost.Spread

/-! ### The polynomial inequality -/

/-- η₁ = 24 + 16 D. -/
def eta1 (D : ℝ) : ℝ := 24 + 16 * D

/-- The constant C of the slowly increasing factor m(t). -/
def Cup (D : ℝ) : ℝ :=
  (3 + D) * eta1 D / 4 + D * eta1 D ^ 2 / 8 +
    (5 / 4 + (3 / 8 + D / 4) * eta1 D + D * eta1 D ^ 2 / 16) / Real.exp (-(eta1 D ^ 2) / 8)

lemma Cup_nonneg {D : ℝ} (hD : 0 ≤ D) : 0 ≤ Cup D := by
  unfold Cup eta1
  have := Real.exp_pos (-((24 + 16 * D) ^ 2) / 8)
  positivity

/-- The core inequality in the variables η = y/√t, u = 1/√t, E = e^{-η²/8}. -/
lemma poly_ineq {D C η u E : ℝ} (hD : 0 ≤ D) (hC : Cup D ≤ C) (hη : 0 ≤ η) (hu0 : 0 < u)
    (hu1 : u ≤ 1) (hDu : D * u ^ 2 ≤ 1 / 4) (hE0 : 0 < E)
    (hEI : η ≤ eta1 D → Real.exp (-(eta1 D ^ 2) / 8) ≤ E)
    (hEII : E * η ^ 4 ≤ 128) :
    0 ≤ E ^ 2 * (C * η + 3 / 2 - 3 / 4 * η ^ 2 - D / 4 * η ^ 2 + D / 4 * η * u -
          D / 8 * η ^ 3 * u) +
        E * (C * η * u + η / 4 + η ^ 3 / 16 + 3 / 2 * u - 3 / 2 * η - 3 / 8 * η ^ 2 * u +
          D / 4 * η * u ^ 2 - D / 4 * η ^ 2 * u - D / 16 * η ^ 3 * u ^ 2) := by
  obtain ⟨A1, hA1def⟩ : ∃ A, A = C * η + 3 / 2 - 3 / 4 * η ^ 2 - D / 4 * η ^ 2 + D / 4 * η * u -
          D / 8 * η ^ 3 * u := ⟨_, rfl⟩
  obtain ⟨A2, hA2def⟩ : ∃ A, A = C * η * u + η / 4 + η ^ 3 / 16 + 3 / 2 * u - 3 / 2 * η -
          3 / 8 * η ^ 2 * u + D / 4 * η * u ^ 2 - D / 4 * η ^ 2 * u - D / 16 * η ^ 3 * u ^ 2 :=
    ⟨_, rfl⟩
  rw [← hA1def, ← hA2def]
  set e1 := Real.exp (-(eta1 D ^ 2) / 8) with he1
  have he1p : 0 < e1 := Real.exp_pos _
  have hCnn : 0 ≤ C := (Cup_nonneg hD).trans hC
  have hu2 : u ^ 2 ≤ u := by nlinarith
  rcases le_or_gt η (eta1 D) with hI | hII
  · -- region I
    have hE := hEI hI
    set N := 5 / 4 * η + (3 / 8 + D / 4) * η ^ 2 + D / 16 * η ^ 3 with hN
    have hNn : 0 ≤ N := by positivity
    -- C η ≥ (3+D)/4 η² + D/8 η³ + N / e1
    have hCη : (3 + D) / 4 * η ^ 2 + D / 8 * η ^ 3 + N / e1 ≤ C * η := by
      have h1 : Cup D * η ≤ C * η := mul_le_mul_of_nonneg_right hC hη
      have hη1 : η ≤ eta1 D := hI
      have k1 : (3 + D) / 4 * η ^ 2 ≤ (3 + D) * eta1 D / 4 * η := by
        have : (3 + D) / 4 * η * η ≤ (3 + D) / 4 * η * eta1 D :=
          mul_le_mul_of_nonneg_left hη1 (by positivity)
        nlinarith
      have k2 : D / 8 * η ^ 3 ≤ D * eta1 D ^ 2 / 8 * η := by
        have hsq : η ^ 2 ≤ eta1 D ^ 2 := pow_le_pow_left₀ hη hη1 2
        have : D / 8 * η * η ^ 2 ≤ D / 8 * η * eta1 D ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        nlinarith
      have k3 : N ≤ (5 / 4 + (3 / 8 + D / 4) * eta1 D + D * eta1 D ^ 2 / 16) * η := by
        have hsq : η ^ 2 ≤ eta1 D ^ 2 := pow_le_pow_left₀ hη hη1 2
        have a1 : (3 / 8 + D / 4) * η * η ≤ (3 / 8 + D / 4) * η * eta1 D :=
          mul_le_mul_of_nonneg_left hη1 (by positivity)
        have a2 : D / 16 * η * η ^ 2 ≤ D / 16 * η * eta1 D ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        rw [hN]; nlinarith
      have k4 : N / e1 ≤ (5 / 4 + (3 / 8 + D / 4) * eta1 D + D * eta1 D ^ 2 / 16) / e1 * η := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right k3 he1p.le
      have : Cup D * η = (3 + D) * eta1 D / 4 * η + D * eta1 D ^ 2 / 8 * η +
          (5 / 4 + (3 / 8 + D / 4) * eta1 D + D * eta1 D ^ 2 / 16) / e1 * η := by
        unfold Cup; rw [← he1]; ring
      linarith
    have hA1 : N / e1 ≤ A1 := by
      rw [hA1def]
      have a1 : D / 8 * η ^ 3 * u ≤ D / 8 * η ^ 3 :=
        mul_le_of_le_one_right (by positivity) hu1
      have a2 : 0 ≤ D / 4 * η * u := by positivity
      have a3 : (3 + D) / 4 * η ^ 2 = 3 / 4 * η ^ 2 + D / 4 * η ^ 2 := by ring
      linarith
    have hA2 : -N ≤ A2 := by
      rw [hA2def]
      have b1 : 3 / 8 * η ^ 2 * u ≤ 3 / 8 * η ^ 2 := mul_le_of_le_one_right (by positivity) hu1
      have b2 : D / 4 * η ^ 2 * u ≤ D / 4 * η ^ 2 := mul_le_of_le_one_right (by positivity) hu1
      have hu21 : u ^ 2 ≤ 1 := hu2.trans hu1
      have b3 : D / 16 * η ^ 3 * u ^ 2 ≤ D / 16 * η ^ 3 :=
        mul_le_of_le_one_right (by positivity) hu21
      have c1 : 0 ≤ C * η * u := by positivity
      have c2 : 0 ≤ D / 4 * η * u ^ 2 := by positivity
      have c3 : 0 ≤ η ^ 3 / 16 := by positivity
      have c4 : 0 ≤ 3 / 2 * u := by positivity
      have e : N = 5 / 4 * η + 3 / 8 * η ^ 2 + D / 4 * η ^ 2 + D / 16 * η ^ 3 := by
        rw [hN]; ring
      linarith
    have hNd : 0 ≤ N / e1 := div_nonneg hNn he1p.le
    have hNE : N ≤ E * (N / e1) := by
      have e : N = e1 * (N / e1) := by field_simp
      calc N = e1 * (N / e1) := e
        _ ≤ E * (N / e1) := mul_le_mul_of_nonneg_right hE hNd
    have s1 : E ^ 2 * (N / e1) ≤ E ^ 2 * A1 := mul_le_mul_of_nonneg_left hA1 (by positivity)
    have s2 : E * (-N) ≤ E * A2 :=
      mul_le_mul_of_nonneg_left hA2 hE0.le
    have s3 : E * N ≤ E ^ 2 * (N / e1) := by
      have := mul_le_mul_of_nonneg_left hNE hE0.le
      calc E * N ≤ E * (E * (N / e1)) := this
        _ = E ^ 2 * (N / e1) := by ring
    have s4 : E * (-N) = -(E * N) := by ring
    linarith only [s1, s2, s3, s4]
  · -- region II
    have hη24 : 24 ≤ η := by unfold eta1 at hII; linarith
    have hηD : 24 + 16 * D ≤ η := hII.le
    have hA2 : η ^ 3 / 64 ≤ A2 := by
      rw [hA2def]
      have b1 : 3 / 8 * η ^ 2 * u ≤ 3 / 8 * η ^ 2 := mul_le_of_le_one_right (by positivity) hu1
      have b2 : D / 4 * η ^ 2 * u ≤ D / 4 * η ^ 2 := mul_le_of_le_one_right (by positivity) hu1
      have b3 : D / 16 * η ^ 3 * u ^ 2 ≤ η ^ 3 / 64 := by
        have h3 : 0 ≤ η ^ 3 := by positivity
        have : D * u ^ 2 * η ^ 3 ≤ 1 / 4 * η ^ 3 := mul_le_mul_of_nonneg_right hDu h3
        have e : D / 16 * η ^ 3 * u ^ 2 = D * u ^ 2 * η ^ 3 / 16 := by ring
        linarith
      have b4 : (3 / 8 + D / 4) * η ^ 2 ≤ η ^ 3 / 64 := by
        have e1 : (3 / 8 + D / 4) * η ^ 2 * 64 = (24 + 16 * D) * η ^ 2 := by ring
        have e2 : η * η ^ 2 = η ^ 3 := by ring
        have : (24 + 16 * D) * η ^ 2 ≤ η * η ^ 2 :=
          mul_le_mul_of_nonneg_right hηD (by positivity)
        linarith
      have h576 : 576 ≤ η ^ 2 := by
        have := mul_le_mul hη24 hη24 (by norm_num) hη
        rw [pow_two]; linarith
      have b5 : 5 / 4 * η ≤ η ^ 3 / 64 := by
        have := mul_le_mul_of_nonneg_left h576 hη
        have e2 : η * η ^ 2 = η ^ 3 := by ring
        linarith
      have c1 : 0 ≤ C * η * u := by positivity
      have c2 : 0 ≤ D / 4 * η * u ^ 2 := by positivity
      have c3 : 0 ≤ 3 / 2 * u := by positivity
      have e : (3 / 8 + D / 4) * η ^ 2 = 3 / 8 * η ^ 2 + D / 4 * η ^ 2 := by ring
      linarith
    have hA1 : -((3 + D) / 4 * η ^ 2 + D / 8 * η ^ 3) ≤ A1 := by
      rw [hA1def]
      have a1 : D / 8 * η ^ 3 * u ≤ D / 8 * η ^ 3 := mul_le_of_le_one_right (by positivity) hu1
      have a2 : 0 ≤ D / 4 * η * u := by positivity
      have a3 : 0 ≤ C * η := by positivity
      have a4 : (3 + D) / 4 * η ^ 2 = 3 / 4 * η ^ 2 + D / 4 * η ^ 2 := by ring
      linarith
    -- E η² ≤ 1/4 and E η³ ≤ 6
    have h576 : 576 ≤ η ^ 2 := by
        have := mul_le_mul hη24 hη24 (by norm_num) hη
        rw [pow_two]; linarith
    have hE4 : E * η ^ 4 = E * η ^ 2 * η ^ 2 := by ring
    have hEη2n : 0 ≤ E * η ^ 2 := by positivity
    have hEη2 : E * η ^ 2 ≤ 1 / 4 := by
      have : E * η ^ 2 * 576 ≤ E * η ^ 2 * η ^ 2 := mul_le_mul_of_nonneg_left h576 hEη2n
      linarith
    have hEη3 : E * η ^ 3 ≤ 6 := by
      have hn : 0 ≤ E * η ^ 3 := by positivity
      have : E * η ^ 3 * 24 ≤ E * η ^ 3 * η := mul_le_mul_of_nonneg_left hη24 hn
      have e : E * η ^ 3 * η = E * η ^ 4 := by ring
      linarith
    have hB : E * ((3 + D) / 4 * η ^ 2 + D / 8 * η ^ 3) ≤ η ^ 3 / 64 := by
      have e1 : E * ((3 + D) / 4 * η ^ 2 + D / 8 * η ^ 3) =
          (3 + D) / 4 * (E * η ^ 2) + D / 8 * (E * η ^ 3) := by ring
      have e2 : (3 + D) / 4 * (E * η ^ 2) ≤ (3 + D) / 16 := by
        have := mul_le_mul_of_nonneg_left hEη2 (by positivity : (0:ℝ) ≤ (3 + D) / 4)
        linarith
      have e3 : D / 8 * (E * η ^ 3) ≤ 3 / 4 * D := by
        have := mul_le_mul_of_nonneg_left hEη3 (by positivity : (0:ℝ) ≤ D / 8)
        linarith
      have h3 : 576 * η ≤ η ^ 3 := by
        have := mul_le_mul_of_nonneg_left h576 hη
        have e : η * η ^ 2 = η ^ 3 := by ring
        linarith
      linarith
    have s1 : E * (E * -((3 + D) / 4 * η ^ 2 + D / 8 * η ^ 3)) ≤ E * (E * A1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA1 hE0.le) hE0.le
    have s2 : E * (η ^ 3 / 64) ≤ E * A2 :=
      mul_le_mul_of_nonneg_left hA2 hE0.le
    have s3 : E * (E * ((3 + D) / 4 * η ^ 2 + D / 8 * η ^ 3)) ≤ E * (η ^ 3 / 64) :=
      mul_le_mul_of_nonneg_left hB hE0.le
    have q1 : E * (E * -((3 + D) / 4 * η ^ 2 + D / 8 * η ^ 3)) =
        -(E * (E * ((3 + D) / 4 * η ^ 2 + D / 8 * η ^ 3))) := by ring
    have q2 : E * (E * A1) = E ^ 2 * A1 := by ring
    linarith only [s1, s2, s3, q1, q2]

/-! ### The profile V(y,t) = y e^{-y²/(4t)} + y e^{-y²/(8t)} / √t and its derivatives -/

def E4 (y t : ℝ) : ℝ := Real.exp (-(y ^ 2) / (4 * t))
def E8 (y t : ℝ) : ℝ := Real.exp (-(y ^ 2) / (8 * t))

def Vf (y t : ℝ) : ℝ := y * E4 y t + y * E8 y t / Real.sqrt t
def Vy (y t : ℝ) : ℝ :=
  (1 - y ^ 2 / (2 * t)) * E4 y t + (1 - y ^ 2 / (4 * t)) * E8 y t / Real.sqrt t
def Vyy (y t : ℝ) : ℝ :=
  (-(3 * y) / (2 * t) + y ^ 3 / (4 * t ^ 2)) * E4 y t +
    (-(3 * y) / (4 * t) + y ^ 3 / (16 * t ^ 2)) * E8 y t / Real.sqrt t
def Vt (y t : ℝ) : ℝ :=
  y ^ 3 / (4 * t ^ 2) * E4 y t + (y ^ 3 / (8 * t ^ 2) - y / (2 * t)) * E8 y t / Real.sqrt t

lemma E4_eq (y t : ℝ) (ht : t ≠ 0) : E4 y t = E8 y t ^ 2 := by
  unfold E4 E8
  rw [pow_two (Real.exp (-(y ^ 2) / (8 * t))), ← Real.exp_add]; congr 1; field_simp; ring

lemma E_path {c : ℝ} {Y Tt : ℝ → ℝ} {Y' T' σ : ℝ} (hY : HasDerivAt Y Y' σ)
    (hT : HasDerivAt Tt T' σ) (hc : c * Tt σ ≠ 0) :
    HasDerivAt (fun σ => Real.exp (-(Y σ ^ 2) / (c * Tt σ)))
      (Real.exp (-(Y σ ^ 2) / (c * Tt σ)) *
        (-(2 * Y σ * Y') / (c * Tt σ) + Y σ ^ 2 * (c * T') / (c * Tt σ) ^ 2)) σ := by
  have h1 : HasDerivAt (fun σ => -(Y σ ^ 2)) (-(2 * Y σ * Y')) σ := by
    have := (hY.pow 2).neg
    refine this.congr_deriv ?_
    push_cast; ring
  have h2 : HasDerivAt (fun σ => c * Tt σ) (c * T') σ := hT.const_mul c
  have h3 := (h1.div h2 hc).exp
  simp only [Pi.div_apply] at h3
  refine h3.congr_deriv ?_
  field_simp
  ring

/-- Derivative of V along a path (Y(σ), T(σ)), T > 0. -/
lemma Vf_path {Y Tt : ℝ → ℝ} {Y' T' σ : ℝ} (hY : HasDerivAt Y Y' σ)
    (hT : HasDerivAt Tt T' σ) (hpos : 0 < Tt σ) :
    HasDerivAt (fun σ => Vf (Y σ) (Tt σ))
      (Vy (Y σ) (Tt σ) * Y' + Vt (Y σ) (Tt σ) * T') σ := by
  have h4 := E_path (c := 4) hY hT (by positivity)
  have h8 := E_path (c := 8) hY hT (by positivity)
  have hs : HasDerivAt (fun σ => Real.sqrt (Tt σ)) (T' / (2 * Real.sqrt (Tt σ))) σ :=
    hT.sqrt hpos.ne'
  have hsp : 0 < Real.sqrt (Tt σ) := Real.sqrt_pos.2 hpos
  have h := (hY.mul h4).add ((hY.mul h8).div hs hsp.ne')
  simp only [Pi.mul_apply] at h
  unfold Vf Vy Vt E4 E8
  refine h.congr_deriv ?_
  have hsq : Real.sqrt (Tt σ) ^ 2 = Tt σ := Real.sq_sqrt hpos.le
  set q := Real.sqrt (Tt σ) with hq
  set a4 := Real.exp (-(Y σ ^ 2) / (4 * Tt σ))
  set a8 := Real.exp (-(Y σ ^ 2) / (8 * Tt σ))
  rw [← hsq]
  field_simp
  ring

lemma Vf_hasDerivAt_y {y t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => Vf y t) (Vy y t) y := by
  have h := Vf_path (Y := fun y => y) (Tt := fun _ => t) (hasDerivAt_id y)
    (hasDerivAt_const y t) ht
  simpa using h

lemma Vy_hasDerivAt_y {y t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => Vy y t) (Vyy y t) y := by
  have h4 := E_path (c := 4) (hasDerivAt_id y) (hasDerivAt_const y t) (by positivity)
  have h8 := E_path (c := 8) (hasDerivAt_id y) (hasDerivAt_const y t) (by positivity)
  have hq : ∀ c : ℝ, HasDerivAt (fun y : ℝ => 1 - y ^ 2 / (c * t)) (-(2 * y) / (c * t)) y := by
    intro c
    have := ((hasDerivAt_pow 2 y).div_const (c * t)).const_sub 1
    refine this.congr_deriv ?_
    push_cast; ring
  have h := ((hq 2).mul h4).add (((hq 4).mul h8).div_const (Real.sqrt t))
  unfold Vy Vyy E4 E8
  refine h.congr_deriv ?_
  simp only [id, mul_zero, zero_div, add_zero]
  field_simp
  ring

/-- **The super-solution inequality for V.** -/
lemma upper_ineq {D C y t b : ℝ} (hD : 0 ≤ D) (hC : Cup D ≤ C) (hy : 1 ≤ y) (ht1 : 1 ≤ t)
    (ht2 : 4 * (D + 1) ≤ t) (hb : b ≤ 3 / (2 * t) + D * y / (4 * t ^ 2)) :
    0 ≤ C / (t * Real.sqrt t) * Vf y t + (Vt y t - Vyy y t) + b * (Vy y t - Vf y t) := by
  have ht : 0 < t := by linarith
  set S := Real.sqrt t with hS
  have hSp : 0 < S := Real.sqrt_pos.2 ht
  have hS2 : S ^ 2 = t := Real.sq_sqrt ht.le
  have hS1 : 1 ≤ S := by rw [hS]; exact Real.one_le_sqrt.2 ht1
  set E := E8 y t with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE4 : E4 y t = E ^ 2 := E4_eq y t ht.ne'
  have hyp : 0 < y := by linarith
  -- V_y - V ≤ 0
  have hneg : Vy y t - Vf y t ≤ 0 := by
    unfold Vy Vf
    rw [← hE, hE4]
    have a1 : (1 - y ^ 2 / (2 * t)) * E ^ 2 - y * E ^ 2 = (1 - y - y ^ 2 / (2 * t)) * E ^ 2 := by
      ring
    have a2 : 1 - y - y ^ 2 / (2 * t) ≤ 0 := by
      have : 0 ≤ y ^ 2 / (2 * t) := by positivity
      linarith
    have a3 : 1 - y - y ^ 2 / (4 * t) ≤ 0 := by
      have : 0 ≤ y ^ 2 / (4 * t) := by positivity
      linarith
    have b1 : (1 - y - y ^ 2 / (2 * t)) * E ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg a2 (by positivity)
    have b2 : (1 - y - y ^ 2 / (4 * t)) * E / S ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg a3 hE0.le) hSp.le
    have e : (1 - y ^ 2 / (2 * t)) * E ^ 2 + (1 - y ^ 2 / (4 * t)) * E / S -
        (y * E ^ 2 + y * E / S) = (1 - y - y ^ 2 / (2 * t)) * E ^ 2 +
          (1 - y - y ^ 2 / (4 * t)) * E / S := by ring
    rw [e]; linarith
  set bb := 3 / (2 * t) + D * y / (4 * t ^ 2) with hbb
  have hstep : bb * (Vy y t - Vf y t) ≤ b * (Vy y t - Vf y t) :=
    mul_le_mul_of_nonpos_right hb hneg
  -- the identity
  set η := y / S with hη
  set u := 1 / S with hu
  have hid : t * (C / (t * S) * Vf y t + (Vt y t - Vyy y t) + bb * (Vy y t - Vf y t)) =
      E ^ 2 * (C * η + 3 / 2 - 3 / 4 * η ^ 2 - D / 4 * η ^ 2 + D / 4 * η * u -
          D / 8 * η ^ 3 * u) +
        E * (C * η * u + η / 4 + η ^ 3 / 16 + 3 / 2 * u - 3 / 2 * η - 3 / 8 * η ^ 2 * u +
          D / 4 * η * u ^ 2 - D / 4 * η ^ 2 * u - D / 16 * η ^ 3 * u ^ 2) := by
    unfold Vf Vy Vyy Vt
    rw [← hE, hE4, ← hS, hbb, hη, hu, ← hS2]
    field_simp
    ring
  have hηn : 0 ≤ η := by positivity
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hSp]; exact hS1
  have hDu : D * u ^ 2 ≤ 1 / 4 := by
    have : u ^ 2 = 1 / t := by rw [hu, div_pow, one_pow, hS2]
    rw [this, mul_one_div, div_le_iff₀ ht]; linarith
  have hEη : E = Real.exp (-(η ^ 2) / 8) := by
    rw [hE, E8, hη, div_pow, hS2]; congr 1; field_simp
  have hEI : η ≤ eta1 D → Real.exp (-(eta1 D ^ 2) / 8) ≤ E := by
    intro h
    rw [hEη]
    apply Real.exp_le_exp.2
    have : η ^ 2 ≤ eta1 D ^ 2 := pow_le_pow_left₀ hηn h 2
    linarith
  have hEII : E * η ^ 4 ≤ 128 := by
    have hq := Real.quadratic_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ η ^ 2 / 8)
    have hprod : E * Real.exp (η ^ 2 / 8) = 1 := by
      rw [hEη, ← Real.exp_add, show -(η ^ 2) / 8 + η ^ 2 / 8 = 0 by ring, Real.exp_zero]
    have : E * ((η ^ 2 / 8) ^ 2 / 2) ≤ E * Real.exp (η ^ 2 / 8) := by
      have : (η ^ 2 / 8) ^ 2 / 2 ≤ Real.exp (η ^ 2 / 8) := by
        have : 0 ≤ 1 + η ^ 2 / 8 := by positivity
        linarith
      exact mul_le_mul_of_nonneg_left this hE0.le
    have e : E * ((η ^ 2 / 8) ^ 2 / 2) = E * η ^ 4 / 128 := by ring
    linarith
  have hP := poly_ineq hD hC hηn hu0 hu1 hDu hE0 hEI hEII
  rw [← hid] at hP
  have hG : 0 ≤ C / (t * S) * Vf y t + (Vt y t - Vyy y t) + bb * (Vy y t - Vf y t) := by
    by_contra hc
    push Not at hc
    have := mul_neg_of_pos_of_neg ht hc
    linarith
  linarith

/-! ### Elementary facts -/

/-- k ln t ≤ t for t ≥ max(1, 4k²). -/
lemma klog_le {k t : ℝ} (hk : 0 ≤ k) (ht1 : 1 ≤ t) (htk : 4 * k ^ 2 ≤ t) : k * Real.log t ≤ t := by
  have ht : 0 < t := by linarith
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hlog : Real.log t ≤ 2 * Real.sqrt t := by
    have h1 : Real.log t = 2 * Real.log (Real.sqrt t) := by
      rw [Real.log_sqrt ht.le]; ring
    have h2 := Real.log_le_sub_one_of_pos hs
    linarith
  have hk2 : 2 * k ≤ Real.sqrt t := by
    rw [show 2 * k = Real.sqrt ((2 * k) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  calc k * Real.log t ≤ k * (2 * Real.sqrt t) := mul_le_mul_of_nonneg_left hlog hk
    _ = 2 * k * Real.sqrt t := by ring
    _ ≤ Real.sqrt t * Real.sqrt t := mul_le_mul_of_nonneg_right hk2 hs.le
    _ = t := hss

/-! ### The super-solution Q -/

section Q

variable (k C m0 T : ℝ)

/-- m(t) = m₀ exp(2C(T^{-1/2} - t^{-1/2})). -/
def mf (t : ℝ) : ℝ := m0 * Real.exp (2 * C * (1 / Real.sqrt T - 1 / Real.sqrt t))

/-- z(r,σ) = r - 2t + k ln t, t = σ + T. -/
def zf (r σ : ℝ) : ℝ := r - 2 * (σ + T) + k * Real.log (σ + T)

def Qf (r σ : ℝ) : ℝ :=
  mf C m0 T (σ + T) * Real.exp (-zf k T r σ) * Vf (zf k T r σ + 1) (σ + T)

def Qr (r σ : ℝ) : ℝ :=
  mf C m0 T (σ + T) * Real.exp (-zf k T r σ) *
    (Vy (zf k T r σ + 1) (σ + T) - Vf (zf k T r σ + 1) (σ + T))

def Qrr (r σ : ℝ) : ℝ :=
  mf C m0 T (σ + T) * Real.exp (-zf k T r σ) *
    (Vyy (zf k T r σ + 1) (σ + T) - 2 * Vy (zf k T r σ + 1) (σ + T) +
      Vf (zf k T r σ + 1) (σ + T))

def Qt (r σ : ℝ) : ℝ :=
  mf C m0 T (σ + T) * Real.exp (-zf k T r σ) *
    (C / ((σ + T) * Real.sqrt (σ + T)) * Vf (zf k T r σ + 1) (σ + T) +
      (-2 + k / (σ + T)) * (Vy (zf k T r σ + 1) (σ + T) - Vf (zf k T r σ + 1) (σ + T)) +
      Vt (zf k T r σ + 1) (σ + T))

variable {k C m0 T}

lemma mf_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (mf C m0 T) (mf C m0 T t * (C / (t * Real.sqrt t))) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h1 : HasDerivAt (fun t => 1 / Real.sqrt t) (-(1 / (2 * Real.sqrt t)) / Real.sqrt t ^ 2) t := by
    have := ((hasDerivAt_id t).sqrt ht.ne').inv hs.ne'
    simp only [id] at this
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall
      (fun x => by simp [one_div]))
    field_simp
  have h2 := ((h1.const_sub (1 / Real.sqrt T)).const_mul (2 * C)).exp.const_mul m0
  unfold mf
  refine h2.congr_deriv ?_
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set q := Real.sqrt t
  rw [← hsq]
  field_simp

lemma zf_hasDerivAt_t (r : ℝ) {σ : ℝ} (hσ : 0 < σ + T) :
    HasDerivAt (fun τ => zf k T r τ) (-2 + k / (σ + T)) σ := by
  have h1 : HasDerivAt (fun τ => τ + T) 1 σ := (hasDerivAt_id σ).add_const T
  have h2 := (h1.log hσ.ne').const_mul k
  have h3 := ((h1.const_mul 2).const_sub r).add h2
  unfold zf
  refine h3.congr_deriv ?_
  ring

lemma zf_hasDerivAt_r (r σ : ℝ) : HasDerivAt (fun x => zf k T x σ) 1 r := by
  have := ((hasDerivAt_id r).sub_const (2 * (σ + T))).add_const (k * Real.log (σ + T))
  simpa [zf] using this

lemma Qf_hasDerivAt_t (r : ℝ) {σ : ℝ} (hσ : 0 < σ + T) :
    HasDerivAt (fun τ => Qf k C m0 T r τ) (Qt k C m0 T r σ) σ := by
  have h1 : HasDerivAt (fun τ => τ + T) 1 σ := (hasDerivAt_id σ).add_const T
  have hm := (mf_hasDerivAt (C := C) (m0 := m0) (T := T) hσ).comp σ h1
  have hz := zf_hasDerivAt_t (k := k) (T := T) r hσ
  have he := hz.neg.exp
  have hv := Vf_path (hz.add_const 1) h1 hσ
  have h := (hm.mul he).mul hv
  simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply] at h
  unfold Qf Qt
  refine h.congr_deriv ?_
  ring

lemma Qf_hasDerivAt_r (r σ : ℝ) (hσ : 0 < σ + T) :
    HasDerivAt (fun x => Qf k C m0 T x σ) (Qr k C m0 T r σ) r := by
  have hz := zf_hasDerivAt_r (k := k) (T := T) r σ
  have he := hz.neg.exp
  have hv := (Vf_hasDerivAt_y (y := zf k T r σ + 1) hσ).comp r (hz.add_const 1)
  have h := (he.const_mul (mf C m0 T (σ + T))).mul hv
  simp only [Function.comp_apply, Pi.neg_apply] at h
  unfold Qf Qr
  refine h.congr_deriv ?_
  ring

lemma Qr_hasDerivAt_r (r σ : ℝ) (hσ : 0 < σ + T) :
    HasDerivAt (fun x => Qr k C m0 T x σ) (Qrr k C m0 T r σ) r := by
  have hz := zf_hasDerivAt_r (k := k) (T := T) r σ
  have he := hz.neg.exp
  have hv1 := (Vy_hasDerivAt_y (y := zf k T r σ + 1) hσ).comp r (hz.add_const 1)
  have hv0 := (Vf_hasDerivAt_y (y := zf k T r σ + 1) hσ).comp r (hz.add_const 1)
  have h := (he.const_mul (mf C m0 T (σ + T))).mul (hv1.sub hv0)
  simp only [Function.comp_apply, Pi.neg_apply, Pi.sub_apply] at h
  unfold Qr Qrr
  refine h.congr_deriv ?_
  ring


lemma Vf_nonneg {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) : 0 ≤ Vf y t := by
  unfold Vf E4 E8
  have := Real.sqrt_nonneg t
  positivity

lemma Vf_le {y t : ℝ} (hy : 0 ≤ y) (ht : 1 ≤ t) : Vf y t ≤ 2 * y := by
  unfold Vf E4 E8
  have hs : 1 ≤ Real.sqrt t := Real.one_le_sqrt.2 ht
  have e1 : Real.exp (-(y ^ 2) / (4 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ y ^ 2 / (4 * t) := by positivity
    rw [neg_div]; linarith)
  have e2 : Real.exp (-(y ^ 2) / (8 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ y ^ 2 / (8 * t) := by positivity
    rw [neg_div]; linarith)
  have a1 : y * Real.exp (-(y ^ 2) / (4 * t)) ≤ y := mul_le_of_le_one_right hy e1
  have a2 : y * Real.exp (-(y ^ 2) / (8 * t)) / Real.sqrt t ≤ y := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_of_le_one_right hy e2
    nlinarith
  linarith

/-- Standing hypotheses on the constants. -/
structure UpConst (d : ℕ) (C m0 T : ℝ) : Prop where
  hC : Cup ((d : ℝ) - 1) ≤ C
  hm0 : 0 < m0
  hT1 : 1 ≤ T
  hT2 : 4 * (((d : ℝ) - 1) + 1) ≤ T
  hTk : 4 * (((d : ℝ) + 2) / 2) ^ 2 ≤ T

lemma UpConst.C_nonneg {d : ℕ} {C m0 T : ℝ} (hd : 0 < d) (h : UpConst d C m0 T) : 0 ≤ C := by
  have : (0:ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact (Cup_nonneg this).trans h.hC

lemma mf_ge {C m0 T t : ℝ} (hC : 0 ≤ C) (hm0 : 0 ≤ m0) (hT : 0 < T) (ht : T ≤ t) :
    m0 ≤ mf C m0 T t := by
  unfold mf
  have h1 : Real.sqrt T ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
  have h2 : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have h3 : 1 / Real.sqrt t ≤ 1 / Real.sqrt T := one_div_le_one_div_of_le h2 h1
  have : 1 ≤ Real.exp (2 * C * (1 / Real.sqrt T - 1 / Real.sqrt t)) :=
    Real.one_le_exp (mul_nonneg (by positivity) (by linarith))
  nlinarith

lemma mf_le {C m0 T t : ℝ} (hC : 0 ≤ C) (hm0 : 0 ≤ m0) (ht : 0 ≤ t) :
    mf C m0 T t ≤ m0 * Real.exp (2 * C / Real.sqrt T) := by
  unfold mf
  apply mul_le_mul_of_nonneg_left _ hm0
  apply Real.exp_le_exp.2
  have : 0 ≤ 1 / Real.sqrt t := by positivity
  have : 2 * C * (1 / Real.sqrt t) ≥ 0 := by positivity
  have e : 2 * C * (1 / Real.sqrt T - 1 / Real.sqrt t) = 2 * C / Real.sqrt T -
      2 * C * (1 / Real.sqrt t) := by ring
  linarith

/-- The super-solution inequality for Q. -/
lemma Q_super {d : ℕ} (hd : 0 < d) {C m0 T : ℝ} (h : UpConst d C m0 T) {r σ : ℝ}
    (hσ : 0 ≤ σ) (hz : 0 ≤ zf (((d : ℝ) + 2) / 2) T r σ) :
    Qrr (((d : ℝ) + 2) / 2) C m0 T r σ + ((d : ℝ) - 1) / r * Qr (((d : ℝ) + 2) / 2) C m0 T r σ +
      Qf (((d : ℝ) + 2) / 2) C m0 T r σ ≤ Qt (((d : ℝ) + 2) / 2) C m0 T r σ := by
  have hTk := h.hTk
  have hT2 := h.hT2
  have hCC := h.hC
  set k := ((d : ℝ) + 2) / 2 with hk
  set D := (d : ℝ) - 1 with hD
  have hD0 : 0 ≤ D := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hk0 : 0 ≤ k := by positivity
  set t := σ + T with htdef
  have ht1 : 1 ≤ t := by linarith [h.hT1]
  have ht0 : 0 < t := by linarith
  set z := zf k T r σ with hzdef
  set y := z + 1 with hy
  have hy1 : 1 ≤ y := by linarith
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hkl : k * Real.log t ≤ t := klog_le hk0 ht1 (by linarith)
  have hr : r = z + 2 * t - k * Real.log t := by rw [hzdef, zf]; ring
  have hrpos : 0 < r := by
    have : 0 ≤ k * Real.log t := mul_nonneg hk0 hlog
    rw [hr]; linarith
  have hry : r ≤ y + 2 * t := by
    have : 0 ≤ k * Real.log t := mul_nonneg hk0 hlog
    rw [hr, hy]; linarith
  -- the drift bound
  have hb : k / t - D / r ≤ 3 / (2 * t) + D * y / (4 * t ^ 2) := by
    have h1 : D / (y + 2 * t) ≤ D / r := div_le_div_of_nonneg_left hD0 hrpos hry
    have h2 : k / t - D / (y + 2 * t) = 3 / (2 * t) + D * y / (2 * t * (y + 2 * t)) := by
      rw [hk, hD]; field_simp; ring
    have h3 : D * y / (2 * t * (y + 2 * t)) ≤ D * y / (4 * t ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    linarith
  have hineq := upper_ineq (C := C) hD0 hCC hy1 ht1 (by linarith) hb
  have hm : 0 ≤ mf C m0 T t := by unfold mf; have := h.hm0; positivity
  have e : Qt k C m0 T r σ - (Qrr k C m0 T r σ + D / r * Qr k C m0 T r σ + Qf k C m0 T r σ) =
      mf C m0 T t * Real.exp (-z) * (C / (t * Real.sqrt t) * Vf y t + (Vt y t - Vyy y t) +
        (k / t - D / r) * (Vy y t - Vf y t)) := by
    unfold Qt Qrr Qr Qf
    rw [← hzdef, ← hy, ← htdef]
    ring
  have : 0 ≤ mf C m0 T t * Real.exp (-z) * (C / (t * Real.sqrt t) * Vf y t + (Vt y t - Vyy y t) +
        (k / t - D / r) * (Vy y t - Vf y t)) :=
    mul_nonneg (mul_nonneg hm (Real.exp_pos _).le) hineq
  linarith

/-- Q ≤ 2 m₀ e^{2C/√T} (z + 1) e^{-z} for z ≥ 0. -/
lemma Q_le {k C m0 T r σ : ℝ} (hC : 0 ≤ C) (hm0 : 0 ≤ m0) (hT : 1 ≤ T) (hσ : 0 ≤ σ)
    (hz : 0 ≤ zf k T r σ) :
    Qf k C m0 T r σ ≤ 2 * (m0 * Real.exp (2 * C / Real.sqrt T)) * (zf k T r σ + 1) *
      Real.exp (-zf k T r σ) := by
  unfold Qf
  have h1 := mf_le (T := T) hC hm0 (t := σ + T) (by linarith)
  have h2 := Vf_le (y := zf k T r σ + 1) (by linarith) (t := σ + T) (by linarith)
  have h3 := Vf_nonneg (y := zf k T r σ + 1) (by linarith) (t := σ + T) (by linarith)
  have hm : 0 ≤ mf C m0 T (σ + T) := by unfold mf; positivity
  have he := Real.exp_pos (-zf k T r σ)
  calc mf C m0 T (σ + T) * Real.exp (-zf k T r σ) * Vf (zf k T r σ + 1) (σ + T)
      ≤ (m0 * Real.exp (2 * C / Real.sqrt T)) * Real.exp (-zf k T r σ) *
          (2 * (zf k T r σ + 1)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 he.le) h2 h3 (by positivity)
    _ = _ := by ring

/-- Q ≥ 1 on the line z = 0. -/
lemma Q_left {k C m0 T σ : ℝ} (hC : 0 ≤ C) (hm0 : 2 ≤ m0) (hT : 1 ≤ T) (hσ : 0 ≤ σ) :
    1 ≤ Qf k C m0 T (2 * (σ + T) - k * Real.log (σ + T)) σ := by
  have hz : zf k T (2 * (σ + T) - k * Real.log (σ + T)) σ = 0 := by unfold zf; ring
  unfold Qf
  rw [hz]
  have ht : 1 ≤ σ + T := by linarith
  have hm := mf_ge (C := C) (m0 := m0) (T := T) (t := σ + T) hC (by linarith) (by linarith)
    (le_add_of_nonneg_left hσ)
  have hV : Real.exp (-(1:ℝ) / 4) ≤ Vf (0 + 1) (σ + T) := by
    unfold Vf E4 E8
    have : Real.exp (-(1:ℝ) / 4) ≤ Real.exp (-((0 + 1 : ℝ) ^ 2) / (4 * (σ + T))) := by
      apply Real.exp_le_exp.2
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have : 0 ≤ (0 + 1 : ℝ) * Real.exp (-((0 + 1 : ℝ) ^ 2) / (8 * (σ + T))) /
        Real.sqrt (σ + T) := by positivity
    linarith
  have he : (3:ℝ) / 4 ≤ Real.exp (-(1:ℝ) / 4) := by
    have := Real.add_one_le_exp (-(1:ℝ) / 4); linarith
  rw [neg_zero, Real.exp_zero, mul_one]
  have h34 : (3 : ℝ) / 4 ≤ Vf (0 + 1) (σ + T) := he.trans hV
  generalize Vf (0 + 1) (σ + T) = V at h34 ⊢
  generalize mf C m0 T (σ + T) = M at hm ⊢
  nlinarith

/-- The datum lies below Q(·, 0). -/
lemma Q_init {d : ℕ} (hd : 0 < d) {C m0 T C0 : ℝ} (h : UpConst d C m0 T) (hC0 : 0 < C0)
    (hTC : C0 ≤ T) (hm0 : C0 * Real.exp (C0 / 2 + 1 / (2 * C0)) ≤ m0) {r : ℝ}
    (hz : 0 ≤ zf (((d : ℝ) + 2) / 2) T r 0) :
    C0 * Real.exp (-(r ^ 2) / C0) ≤ Qf (((d : ℝ) + 2) / 2) C m0 T r 0 := by
  set k := ((d : ℝ) + 2) / 2 with hk
  have hk0 : 0 ≤ k := by positivity
  have hT0 : 0 < T := by linarith [h.hT1]
  have hkl : k * Real.log T ≤ T := klog_le hk0 h.hT1 h.hTk
  set z := zf k T r 0 with hzdef
  have hzr : z ≤ r := by
    have : z = r - 2 * T + k * Real.log T := by rw [hzdef, zf]; ring
    linarith
  have hr0 : 0 ≤ r := hz.trans hzr
  unfold Qf
  rw [← hzdef, zero_add]
  have hm : mf C m0 T T = m0 := by simp [mf]
  rw [hm]
  -- V ≥ E4
  have hV : Real.exp (-((r + 1) ^ 2) / (4 * C0)) ≤ Vf (z + 1) T := by
    unfold Vf E4 E8
    have a1 : Real.exp (-((r + 1) ^ 2) / (4 * C0)) ≤ Real.exp (-((z + 1) ^ 2) / (4 * T)) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_div, neg_le_neg_iff]
      have hsq : (z + 1) ^ 2 ≤ (r + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      calc (z + 1) ^ 2 / (4 * T) ≤ (r + 1) ^ 2 / (4 * T) :=
            div_le_div_of_nonneg_right hsq (by positivity)
        _ ≤ (r + 1) ^ 2 / (4 * C0) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have a2 : Real.exp (-((z + 1) ^ 2) / (4 * T)) ≤ (z + 1) * Real.exp (-((z + 1) ^ 2) / (4 * T)) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
    have a3 : 0 ≤ (z + 1) * Real.exp (-((z + 1) ^ 2) / (8 * T)) / Real.sqrt T := by
      have : 0 ≤ z + 1 := by linarith
      positivity
    linarith
  have hez : Real.exp (-r) ≤ Real.exp (-z) := Real.exp_le_exp.2 (by linarith)
  -- the exponent comparison
  have hexp : C0 * Real.exp (-(r ^ 2) / C0) ≤
      m0 * (Real.exp (-r) * Real.exp (-((r + 1) ^ 2) / (4 * C0))) := by
    rw [← Real.exp_add]
    calc C0 * Real.exp (-(r ^ 2) / C0)
        ≤ C0 * Real.exp (C0 / 2 + 1 / (2 * C0) + (-r + -((r + 1) ^ 2) / (4 * C0))) := by
          apply mul_le_mul_of_nonneg_left _ hC0.le
          apply Real.exp_le_exp.2
          have key : 0 ≤ 3 * r ^ 2 - (4 * C0 + 2) * r + 2 * C0 ^ 2 + 1 := by
            nlinarith [sq_nonneg (3 * r - 2 * C0 - 1), sq_nonneg (C0 - 1)]
          have e : C0 / 2 + 1 / (2 * C0) + (-r + -((r + 1) ^ 2) / (4 * C0)) - (-(r ^ 2) / C0) =
              (3 * r ^ 2 - (4 * C0 + 2) * r + 2 * C0 ^ 2 + 1) / (4 * C0) := by
            field_simp; ring
          have : 0 ≤ (3 * r ^ 2 - (4 * C0 + 2) * r + 2 * C0 ^ 2 + 1) / (4 * C0) :=
            div_nonneg key (by positivity)
          linarith
      _ = C0 * Real.exp (C0 / 2 + 1 / (2 * C0)) * Real.exp (-r + -((r + 1) ^ 2) / (4 * C0)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ m0 * Real.exp (-r + -((r + 1) ^ 2) / (4 * C0)) :=
          mul_le_mul_of_nonneg_right hm0 (Real.exp_pos _).le
  calc C0 * Real.exp (-(r ^ 2) / C0)
      ≤ m0 * (Real.exp (-r) * Real.exp (-((r + 1) ^ 2) / (4 * C0))) := hexp
    _ ≤ m0 * (Real.exp (-z) * Vf (z + 1) T) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith [h.hm0])
        exact mul_le_mul hez hV (Real.exp_pos _).le (Real.exp_pos _).le
    _ = m0 * Real.exp (-z) * Vf (z + 1) T := by ring


/-- The radius of the truncation at time horizon T₁ (and beyond the point r). -/
def Rsel (C0 m0 T T1 r : ℝ) : ℝ :=
  8 * (T1 + T) + 3 + 8 * (T1 + T) * (T1 + |Real.log (C0 * (T1 + T) / m0)|) + 2 * (T1 + T) + |r|

/-- At r = R (large) the global Gaussian bound lies below Q. -/
lemma Q_right {d : ℕ} {C m0 T C0 T1 τ R : ℝ} (h : UpConst d C m0 T) (hC : 0 ≤ C) (hC0 : 0 < C0)
    (hTC : C0 ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ T1) (hR : 8 * (T1 + T) + 3 +
      8 * (T1 + T) * (T1 + |Real.log (C0 * (T1 + T) / m0)|) + 2 * (T1 + T) ≤ R) :
    gauss C0 R τ ≤ Qf (((d : ℝ) + 2) / 2) C m0 T R τ := by
  have hm0 := h.hm0
  have hT1 := h.hT1
  have hTk := h.hTk
  set k := ((d : ℝ) + 2) / 2 with hk
  have hk0 : 0 ≤ k := by positivity
  set t := τ + T with htdef
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  set W := T1 + T with hW
  have hW1 : t ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  set L := Real.log (C0 * W / m0) with hL
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hkl : k * Real.log t ≤ t := klog_le hk0 ht1 (by linarith)
  set z := zf k T R τ with hzdef
  have hzR : z ≤ R := by
    have : z = R - 2 * t + k * Real.log t := by rw [hzdef, zf]
    linarith
  have hLa : L ≤ |L| := le_abs_self L
  have hLn : 0 ≤ |L| := abs_nonneg L
  have hR1 : 0 ≤ 8 * W * (T1 + |L|) := by
    have : 0 ≤ T1 := hτ.le.trans hτ1
    positivity
  have hRpos : 2 * W ≤ R := by nlinarith
  have hz0 : 0 ≤ z := by
    have : z = R - 2 * t + k * Real.log t := by rw [hzdef, zf]
    have : 0 ≤ k * Real.log t := mul_nonneg hk0 hlog
    linarith
  -- lower bound for Q
  have hs1 : Real.sqrt t ≤ W := by
    have : Real.sqrt t ≤ t := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hsp : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hQ : m0 * Real.exp (-R) * (Real.exp (-((R + 1) ^ 2) / (8 * t)) / W) ≤
      Qf k C m0 T R τ := by
    unfold Qf
    rw [← hzdef, ← htdef]
    have hm := mf_ge (C := C) (m0 := m0) (T := T) (t := t) hC hm0.le (by linarith) (by linarith)
    have he : Real.exp (-R) ≤ Real.exp (-z) := Real.exp_le_exp.2 (by linarith)
    have hE : Real.exp (-((R + 1) ^ 2) / (8 * t)) ≤ Real.exp (-((z + 1) ^ 2) / (8 * t)) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2)
        (by positivity)
    have hV : Real.exp (-((R + 1) ^ 2) / (8 * t)) / W ≤ Vf (z + 1) t := by
      unfold Vf E4 E8
      have a1 : Real.exp (-((R + 1) ^ 2) / (8 * t)) / W ≤
          Real.exp (-((z + 1) ^ 2) / (8 * t)) / Real.sqrt t :=
        div_le_div₀ (Real.exp_pos _).le hE hsp hs1
      have a2 : Real.exp (-((z + 1) ^ 2) / (8 * t)) / Real.sqrt t ≤
          (z + 1) * Real.exp (-((z + 1) ^ 2) / (8 * t)) / Real.sqrt t := by
        rw [mul_div_assoc]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      have a3 : 0 ≤ (z + 1) * Real.exp (-((z + 1) ^ 2) / (4 * t)) := by
        have : 0 ≤ z + 1 := by linarith
        positivity
      linarith
    calc m0 * Real.exp (-R) * (Real.exp (-((R + 1) ^ 2) / (8 * t)) / W)
        ≤ mf C m0 T t * Real.exp (-z) * Vf (z + 1) t := by
          have hmf : 0 ≤ mf C m0 T t := by linarith
          apply mul_le_mul (mul_le_mul hm he (Real.exp_pos _).le hmf) hV
            (div_nonneg (Real.exp_pos _).le hW0.le) (mul_nonneg hmf (Real.exp_pos _).le)
      _ = _ := rfl
  -- the Gaussian
  have hG : gauss C0 R τ ≤ m0 * Real.exp (-R) * (Real.exp (-((R + 1) ^ 2) / (8 * t)) / W) := by
    unfold gauss
    have hCW : C0 = m0 / W * Real.exp L := by
      rw [hL, Real.exp_log (div_pos (mul_pos hC0 hW0) hm0)]; field_simp
    rw [show C0 * Real.exp (τ - R ^ 2 / (4 * τ + C0)) =
      m0 / W * Real.exp L * Real.exp (τ - R ^ 2 / (4 * τ + C0)) by rw [← hCW]]
    have key : L + τ - R ^ 2 / (4 * τ + C0) ≤ -R + -((R + 1) ^ 2) / (8 * t) := by
      have h1 : R ^ 2 / (4 * t) ≤ R ^ 2 / (4 * τ + C0) :=
        div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) (by linarith)
      have hRR : 0 ≤ R ^ 2 - 2 * R - 1 := by nlinarith
      have h2 : (R ^ 2 - 2 * R - 1) / (8 * W) ≤ (R ^ 2 - 2 * R - 1) / (8 * t) :=
        div_le_div_of_nonneg_left hRR (by positivity) (by linarith)
      have h3 : 8 * W * (R + T1 + |L|) ≤ R ^ 2 - 2 * R - 1 := by nlinarith
      have h4 : R + T1 + |L| ≤ (R ^ 2 - 2 * R - 1) / (8 * W) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have e : R ^ 2 / (4 * t) - (R + 1) ^ 2 / (8 * t) = (R ^ 2 - 2 * R - 1) / (8 * t) := by
        field_simp; ring
      rw [neg_div]
      linarith
    calc m0 / W * Real.exp L * Real.exp (τ - R ^ 2 / (4 * τ + C0))
        = m0 / W * Real.exp (L + τ - R ^ 2 / (4 * τ + C0)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ m0 / W * Real.exp (-R + -((R + 1) ^ 2) / (8 * t)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) (by positivity)
      _ = m0 * Real.exp (-R) * (Real.exp (-((R + 1) ^ 2) / (8 * t)) / W) := by
          rw [Real.exp_add]; ring
  exact hG.trans hQ

lemma Qf_contOn (k C m0 : ℝ) {T : ℝ} (hT : 0 < T) :
    ContinuousOn (fun p : ℝ × ℝ => Qf k C m0 T p.1 p.2) (univ ×ˢ Ici 0) := by
  intro p hp
  have hp2 : 0 ≤ p.2 := hp.2
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : p.2 + T ≠ 0 := by positivity
  have h2 : 4 * (p.2 + T) ≠ 0 := by positivity
  have h3 : 8 * (p.2 + T) ≠ 0 := by positivity
  have h4 : Real.sqrt (p.2 + T) ≠ 0 := by positivity
  have h5 : Real.sqrt T ≠ 0 := by positivity
  unfold Qf mf zf Vf E4 E8
  fun_prop (disch := assumption)

/-- **Upper logarithmic Bramson bound.** -/
theorem static_upper_bound {d : ℕ} (hd : 0 < d) (Z : FKPPSol L1 d)
    (hZc : ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (h1 : ∀ r ≥ 0, Z.uHat r 0 ≤ 1)
    {C0 : ℝ} (hC0 : 0 < C0) (htail : ∀ r ≥ 0, Z.uHat r 0 ≤ C0 * Real.exp (-(r ^ 2) / C0)) :
    ∃ T ≥ 1, ∃ A > 0, ∀ σ ≥ 0, ∀ r : ℝ,
      0 ≤ r - 2 * (σ + T) + ((d : ℝ) + 2) / 2 * Real.log (σ + T) →
      Z.uHat r σ ≤ A * (r - 2 * (σ + T) + ((d : ℝ) + 2) / 2 * Real.log (σ + T) + 1) *
        Real.exp (-(r - 2 * (σ + T) + ((d : ℝ) + 2) / 2 * Real.log (σ + T))) := by
  set k := ((d : ℝ) + 2) / 2 with hk
  have hk0 : 0 ≤ k := by positivity
  set D := (d : ℝ) - 1 with hD
  have hD0 : 0 ≤ D := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set C := Cup D with hCdef
  have hC : 0 ≤ C := Cup_nonneg hD0
  set T := 4 * k ^ 2 + 4 * (D + 1) + C0 + 1 with hTdef
  set m0 := C0 * Real.exp (C0 / 2 + 1 / (2 * C0)) + 2 with hm0def
  have hm0p : 0 < m0 := by positivity
  have hm02 : 2 ≤ m0 := by
    have : 0 ≤ C0 * Real.exp (C0 / 2 + 1 / (2 * C0)) := by positivity
    linarith
  have hT1 : 1 ≤ T := by nlinarith
  have hTC : C0 ≤ T := by nlinarith
  have hUC : UpConst d C m0 T := ⟨le_rfl, hm0p, hT1, by nlinarith, by nlinarith⟩
  have hZ1 : ∀ r ≥ 0, ∀ σ ≥ 0, Z.uHat r σ ≤ 1 := u_le_one hd Z h1
  refine ⟨T, hT1, 2 * (m0 * Real.exp (2 * C / Real.sqrt T)), by positivity, ?_⟩
  intro σ hσ r hz
  have hzf : zf k T r σ = r - 2 * (σ + T) + k * Real.log (σ + T) := rfl
  rw [← hzf] at hz ⊢
  have hkl : ∀ t, T ≤ t → k * Real.log t ≤ t := fun t ht => klog_le hk0 (by linarith)
    (by linarith)
  have hr0 : 0 ≤ r := by
    have := hkl (σ + T) (by linarith)
    have : 0 ≤ k * Real.log (σ + T) := mul_nonneg hk0 (Real.log_nonneg (by linarith))
    rw [hzf] at hz; linarith
  refine le_trans ?_ (Q_le hC hm0p.le hT1 hσ hz)
  rcases hσ.lt_or_eq with hσp | hσ0
  · -- comparison on [0, σ] × [α, R]
    set α : ℝ → ℝ := fun τ => 2 * (τ + T) - k * Real.log (τ + T) with hα
    set R := Rsel C0 m0 T σ r with hRdef
    have hαpos : ∀ τ ∈ Icc (0:ℝ) σ, 0 < α τ := by
      intro τ hτ
      have := hkl (τ + T) (by linarith [hτ.1])
      simp only [hα]; linarith [hτ.1]
    have hαle : ∀ τ ∈ Icc (0:ℝ) σ, α τ ≤ 2 * (σ + T) := by
      intro τ hτ
      have : 0 ≤ k * Real.log (τ + T) := mul_nonneg hk0 (Real.log_nonneg (by linarith [hτ.1]))
      simp only [hα]; linarith [hτ.2]
    have hLn : 0 ≤ |Real.log (C0 * (σ + T) / m0)| := abs_nonneg _
    have hRb : 8 * (σ + T) + 3 + 8 * (σ + T) * (σ + |Real.log (C0 * (σ + T) / m0)|) +
        2 * (σ + T) ≤ R := by
      rw [hRdef, Rsel]; linarith [abs_nonneg r]
    have hR2 : 2 * (σ + T) ≤ R := by
      have : 0 ≤ 8 * (σ + T) * (σ + |Real.log (C0 * (σ + T) / m0)|) := by positivity
      linarith
    have hrR : r ≤ R := by
      have : 0 ≤ 8 * (σ + T) * (σ + |Real.log (C0 * (σ + T) / m0)|) := by positivity
      rw [hRdef, Rsel]; linarith [le_abs_self r]
    have hαc : ContinuousOn α (Icc 0 σ) := by
      intro τ hτ
      have : τ + T ≠ 0 := by linarith [hτ.1]
      refine ContinuousAt.continuousWithinAt ?_
      simp only [hα]
      fun_prop (disch := assumption)
    have hdom : ∀ p ∈ Dom 0 σ α (fun _ => R), p ∈ (univ : Set ℝ) ×ˢ Ici (0:ℝ) :=
      fun p hp => ⟨trivial, hp.1.1⟩
    have hz_of : ∀ τ ∈ Icc (0:ℝ) σ, ∀ y, α τ ≤ y → 0 ≤ zf k T y τ := by
      intro τ hτ y hy
      simp only [hα] at hy
      unfold zf; linarith
    have key := static_upper_moving Z hZc le_rfl hσp.le (α := α) (β := fun _ => R)
      (fun τ hτ => (hαle τ hτ).trans hR2) hαc continuousOn_const hαpos
      (Q := Qf k C m0 T) (Qt := Qt k C m0 T) (Qr := Qr k C m0 T) (Qrr := Qrr k C m0 T)
      ((Qf_contOn k C m0 (by linarith)).mono hdom)
      (fun τ hτ y _ => Qf_hasDerivAt_t y (by linarith [hτ.1]))
      (fun τ hτ y _ => Qf_hasDerivAt_r y τ (by linarith [hτ.1]))
      (fun τ hτ y _ => Qr_hasDerivAt_r y τ (by linarith [hτ.1]))
      (fun τ hτ y hy => Q_super hd hUC hτ.1.le (hz_of τ ⟨hτ.1.le, hτ.2⟩ y hy.1.le))
      (fun τ hτ => by
        have hl := Q_left (k := k) (C := C) (m0 := m0) (T := T) hC hm02 hT1 hτ.1
        have := hZ1 (α τ) (hαpos τ hτ).le τ hτ.1
        simp only [hα]; linarith)
      (fun τ hτ => by
        rcases hτ.1.lt_or_eq with hτp | hτ0
        · have hg := static_gauss hd Z hC0 htail R (by linarith) τ hτp
          have hq := Q_right (T1 := σ) hUC hC hC0 hTC hτp hτ.2 hRb
          linarith
        · subst hτ0
          have := Q_init hd hUC hC0 hTC (by linarith) (r := R)
            (hz_of 0 ⟨le_rfl, hσp.le⟩ R ((hαle 0 ⟨le_rfl, hσp.le⟩).trans hR2))
          have := htail R (by linarith)
          linarith)
      (fun y hy => by
        have := Q_init hd hUC hC0 hTC (by linarith) (r := y) (hz_of 0 ⟨le_rfl, hσp.le⟩ y hy.1)
        have hy0 : 0 ≤ y := (hαpos 0 ⟨le_rfl, hσp.le⟩).le.trans hy.1
        have := htail y hy0
        linarith)
    have hrα : α σ ≤ r := by
      simp only [hα]; unfold zf at hz; linarith
    exact key σ ⟨hσp.le, le_rfl⟩ r ⟨hrα, hrR⟩
  · subst hσ0
    have := Q_init hd hUC hC0 hTC (by linarith) (r := r) hz
    have := htail r hr0
    linarith

end Q

end GrowingHost.SatBramson
