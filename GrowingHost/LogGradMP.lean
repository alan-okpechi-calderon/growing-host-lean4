/-
  GrowingHost/LogGradMP.lean

  Finite (two-point) form of the universal log-gradient bound of rev4 Theorem (loggrad)
  (tex:454-459): for every bounded non-negative classical solution of the 1D growing-host
  Fisher–KPP equation with Neumann condition,
      û(y₁, t) · exp(-(y₂² - y₁²) / (4 s(t))) ≤ û(y₂, t)      (0 ≤ y₁ ≤ y₂, t > 0),
  i.e. y ↦ û(y, t) e^{y² / (4 s(t))} is non-decreasing, which is the integrated form of
  -∂_y ln û ≤ y / (2 s(t)).

  Route (avoids the third y-derivative used in the paper's proof, which `FKPPSol` does not
  provide).  Fix t₀ > 0, σ(t) = s(t) - s(t₀), and the TWO-POINT function
      Z(y₁, y₂, t) = û(y₂, t) - û(y₁, t) E,   E = exp((y₁² - y₂²) / (4 σ(t)))
  on the triangle 0 ≤ y₁ ≤ y₂.  A direct computation with the PDE gives
      Z_t = g⁻² (Z_{y₁y₁} + Z_{y₂y₂} - (y₁/σ) Z_{y₁}) + r(û₂) - E r(û₁),
  r(u) = (1 - γ) u - u², and r(û₂) - E r(û₁) ≥ Z whenever Z ≤ 0 (γ ≥ 0, 0 < E ≤ 1).  At a
  minimum point only one-variable second derivatives of û appear, and the singular drift
  vanishes because Z_{y₁} = 0 there.  With the barrier
      F = e^{-t} Z + ε e^{5t} (1 + y₁² + y₂²)
  a non-positive minimum of F on a compact triangle × [t₁, T] is impossible (`F_pos`); the
  boundary y₁ = 0 is handled by the Neumann condition and a one-sided second-derivative lemma,
  the diagonal y₁ = y₂ has Z = 0, the far side y₂ = R is controlled by boundedness of û, and the
  initial line t₁ ↓ t₀ by uniform continuity of û near t₀ (E → 0 off the diagonal).  Then
  ε ↓ 0 and t₀ ↓ 0.  No monotonicity and no initial trace is needed.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.MovingMP
import GrowingHost.Bernoulli
import GrowingHost.SatSpeed

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.LogGrad

/-! ### One-variable calculus lemmas -/

/-- At a left-endpoint minimum with vanishing derivative, a second derivative continuous up to
the endpoint is non-negative. -/
lemma second_deriv_nonneg_of_endpoint_min {f f' f'' : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : ∀ x ∈ Ico 0 b, HasDerivWithinAt f (f' x) (Ici 0) x)
    (hf' : ∀ x ∈ Ioo 0 b, HasDerivAt f' (f'' x) x)
    (hf'c : ContinuousWithinAt f' (Ici 0) 0)
    (hf''c : ContinuousWithinAt f'' (Ici 0) 0)
    (h0 : f' 0 = 0) (hmin : ∀ x ∈ Ico 0 b, f 0 ≤ f x) : 0 ≤ f'' 0 := by
  by_contra hneg
  push Not at hneg
  have hev : ∀ᶠ x in 𝓝[Ici 0] (0:ℝ), f'' x < 0 := hf''c.eventually (gt_mem_nhds hneg)
  obtain ⟨δ0, hδ0, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set δ := min (δ0 / 2) (b / 2) with hδdef
  have hδpos : 0 < δ := by positivity
  have hδb : δ < b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hδ0' : δ < δ0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hneg' : ∀ x ∈ Icc 0 δ, f'' x < 0 := by
    intro x hx
    refine hball ⟨?_, hx.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    linarith [hx.2]
  have hf'neg : ∀ x ∈ Ioc 0 δ, f' x < 0 := by
    intro x hx
    have hcont : ContinuousOn f' (Icc 0 x) := by
      intro z hz
      rcases eq_or_lt_of_le hz.1 with h | h
      · rw [← h]; exact hf'c.mono Icc_subset_Ici_self
      · exact (hf' z ⟨h, by linarith [hz.2, hx.2]⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f' f'' hx.1 hcont
      (fun z hz => hf' z ⟨hz.1, by linarith [hz.2, hx.2]⟩)
    have h1 := hneg' c ⟨hc.1.le, by linarith [hc.2, hx.2]⟩
    rw [hceq, h0, sub_zero, sub_zero] at h1
    exact (div_neg_iff.mp h1).elim (fun h => absurd hx.1 (not_lt.mpr h.2.le)) (fun h => h.1)
  have hcont : ContinuousOn f (Icc 0 δ) := fun z hz =>
    ((hf z ⟨hz.1, by linarith [hz.2]⟩).continuousWithinAt).mono Icc_subset_Ici_self
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f f' hδpos hcont
    (fun z hz => (hf z ⟨hz.1.le, by linarith [hz.2]⟩).hasDerivAt (Ici_mem_nhds hz.1))
  have h1 := hf'neg c ⟨hc.1, hc.2.le⟩
  rw [hceq, sub_zero] at h1
  have h2 := hmin δ ⟨hδpos.le, hδb⟩
  have : f δ - f 0 < 0 := by
    rcases div_neg_iff.mp h1 with h | h
    · exact absurd hδpos (not_lt.mpr h.2.le)
    · exact h.1
  linarith

/-- At an interior local minimum a second derivative is non-negative. -/
lemma second_deriv_nonneg_of_localMin {f f' : ℝ → ℝ} {x f'' : ℝ} (hmin : IsLocalMin f x)
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y) (hdd : HasDerivAt f' f'' x) : 0 ≤ f'' := by
  have h := MovingMP.second_deriv_nonpos_of_localMax (f := fun y => -f y) (f' := fun y => -f' y)
    hmin.neg (hd.mono fun y hy => hy.neg) hdd.neg
  linarith

/-- A function with a left local minimum at `t` has non-positive derivative there. -/
lemma deriv_nonpos_of_left_min {g : ℝ → ℝ} {g' t : ℝ} (hd : HasDerivAt g g' t)
    (hle : ∀ᶠ τ in 𝓝[<] t, g t ≤ g τ) : g' ≤ 0 := by
  have h := MovingMP.deriv_nonneg_of_left_max (g := fun τ => -g τ) hd.neg
    (hle.mono fun τ hτ => by simpa using hτ)
  linarith

/-! ### The key algebraic contradiction at a minimum point -/

/-- All the information available at a non-positive minimum point of
F = A Z + Bc (1 + a² + b²) (A = e^{-t}, Bc = ε e^{5t}) is contradictory. -/
lemma key_alg {A Bc q γ σ a b u1 u2 p1 w1 w2 E ut1 ut2 : ℝ} (hA : 0 < A) (hB : 0 < Bc)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hγ : 0 ≤ γ) (hσ : 0 < σ) (ha : 0 ≤ a)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hE0 : 0 < E) (hE1 : E ≤ 1)
    (hut1 : ut1 = q * w1 + (1 - γ) * u1 - u1 ^ 2)
    (hut2 : ut2 = q * w2 + (1 - γ) * u2 - u2 ^ 2)
    (hF : A * (u2 - u1 * E) + Bc * (1 + a ^ 2 + b ^ 2) ≤ 0)
    (hy1 : A * (-(p1 * E + u1 * (E * (2 * a / (4 * σ))))) + Bc * (2 * a) = 0)
    (hy11 : 0 ≤ A * (-(w1 * E + p1 * (E * (2 * a / (4 * σ))) +
        (p1 * (E * (2 * a / (4 * σ))) +
          u1 * (E * (2 * a / (4 * σ)) * (2 * a / (4 * σ)) + E * (2 / (4 * σ)))))) + 2 * Bc)
    (hy22 : 0 ≤ A * (w2 - u1 * (E * (-(2 * b) / (4 * σ)) * (-(2 * b) / (4 * σ)) +
        E * (-2 / (4 * σ)))) + 2 * Bc)
    (ht : -A * (u2 - u1 * E) + A * (ut2 - (ut1 * E + u1 * (E * ((b ^ 2 - a ^ 2) * q /
        (4 * σ ^ 2))))) + 5 * Bc * (1 + a ^ 2 + b ^ 2) ≤ 0) : False := by
  set Z := u2 - u1 * E with hZdef
  have hpos : 0 < Bc * (1 + a ^ 2 + b ^ 2) := by positivity
  have hZ : Z ≤ 0 := by
    by_contra h; push Not at h
    have := mul_pos hA h; linarith
  set h1 := -(p1 * E + u1 * (E * (2 * a / (4 * σ)))) with hh1
  set h11 := -(w1 * E + p1 * (E * (2 * a / (4 * σ))) +
        (p1 * (E * (2 * a / (4 * σ))) +
          u1 * (E * (2 * a / (4 * σ)) * (2 * a / (4 * σ)) + E * (2 / (4 * σ))))) with hh11
  set h22 := w2 - u1 * (E * (-(2 * b) / (4 * σ)) * (-(2 * b) / (4 * σ)) +
        E * (-2 / (4 * σ))) with hh22
  set Y := h11 + h22 - a / σ * h1 with hY
  have hid : ut2 - (ut1 * E + u1 * (E * ((b ^ 2 - a ^ 2) * q / (4 * σ ^ 2)))) =
      q * Y + (((1 - γ) * u2 - u2 ^ 2) - E * ((1 - γ) * u1 - u1 ^ 2)) := by
    rw [hut1, hut2, hY, hh1, hh11, hh22]
    field_simp
    ring
  have hreac : 0 ≤ ((1 - γ) * u2 - u2 ^ 2) - E * ((1 - γ) * u1 - u1 ^ 2) - Z := by
    have e1 : ((1 - γ) * u2 - u2 ^ 2) - E * ((1 - γ) * u1 - u1 ^ 2) - Z =
        γ * (-Z) + (u2 + E * u1) * (-Z) + E * (1 - E) * u1 ^ 2 := by
      rw [hZdef]; ring
    rw [e1]
    have := mul_nonneg hγ (neg_nonneg.mpr hZ)
    have := mul_nonneg (add_nonneg hu2 (mul_nonneg hE0.le hu1)) (neg_nonneg.mpr hZ)
    have := mul_nonneg (mul_nonneg hE0.le (sub_nonneg.mpr hE1)) (sq_nonneg u1)
    linarith
  have hAY : -4 * Bc ≤ A * Y := by
    have hdrift : A * (a / σ * h1) = a / σ * (-(Bc * (2 * a))) := by
      have : A * h1 = -(Bc * (2 * a)) := by linarith
      rw [← this]; ring
    have hdn : a / σ * (-(Bc * (2 * a))) ≤ 0 := by
      have : 0 ≤ a / σ * (Bc * (2 * a)) := by positivity
      linarith
    have : A * Y = A * h11 + A * h22 - A * (a / σ * h1) := by rw [hY]; ring
    linarith
  have hqAY : -4 * Bc ≤ q * (A * Y) := by
    have h0 : 0 ≤ q * (A * Y + 4 * Bc) := mul_nonneg hq0.le (by linarith)
    have h1' : q * (4 * Bc) ≤ 4 * Bc := mul_le_of_le_one_left (by positivity) hq1
    have : q * (A * Y + 4 * Bc) = q * (A * Y) + q * (4 * Bc) := by ring
    linarith
  have hAr := mul_nonneg hA.le hreac
  rw [hid] at ht
  have : -A * Z + A * (q * Y + (((1 - γ) * u2 - u2 ^ 2) - E * ((1 - γ) * u1 - u1 ^ 2))) =
      q * (A * Y) + A * (((1 - γ) * u2 - u2 ^ 2) - E * ((1 - γ) * u1 - u1 ^ 2) - Z) := by ring
  have h5 : Bc ≤ Bc * (1 + a ^ 2 + b ^ 2) := by
    have : 0 ≤ Bc * (a ^ 2 + b ^ 2) := by positivity
    linarith [show Bc * (1 + a ^ 2 + b ^ 2) = Bc + Bc * (a ^ 2 + b ^ 2) by ring]
  linarith

lemma div_cancel_aux {X e P : ℝ} (h : e * P ≠ 0) : -X / (2 * (e * P)) * e * P = -X / 2 := by
  rw [mul_assoc, div_mul_eq_mul_div, mul_div_mul_right _ _ h]

/-! ### The two-point function and its derivatives -/

section Main

variable (L : GrowthLaw) (sol : FKPPSol L 1)

/-- Shifted diffusive clock σ(t) = s(t) - s(t₀). -/
def sig (t0 t : ℝ) : ℝ := L.s t - L.s t0

/-- E(y₁, y₂, t) = exp((y₁² - y₂²) / (4 σ(t))). -/
def Ef (t0 y1 y2 t : ℝ) : ℝ := Real.exp ((y1 ^ 2 - y2 ^ 2) / (4 * sig L t0 t))

/-- Two-point function Z = û(y₂, t) - û(y₁, t) E. -/
def Zf (t0 y1 y2 t : ℝ) : ℝ := sol.uHat y2 t - sol.uHat y1 t * Ef L t0 y1 y2 t

/-- Barrier-corrected function F = e^{-t} Z + ε e^{5t} (1 + y₁² + y₂²). -/
def Ff (t0 ε y1 y2 t : ℝ) : ℝ :=
  Real.exp (-t) * Zf L sol t0 y1 y2 t + ε * Real.exp (5 * t) * (1 + y1 ^ 2 + y2 ^ 2)

lemma sig_pos {t0 t : ℝ} (ht0 : 0 < t0) (ht : t0 < t) : 0 < sig L t0 t := by
  unfold sig
  rw [SatSpeed.s_sub L ht0.le ht.le]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ ?_ ht
  · exact ((BernoulliComp.diff_contOn L).mono (Icc_subset_Ici_iff ht.le |>.mpr ht0.le)).intervalIntegrable_of_Icc ht.le
  · intro x hx
    have := L.g_pos x (ht0.le.trans hx.1.le)
    positivity

lemma Ef_pos (t0 y1 y2 t : ℝ) : 0 < Ef L t0 y1 y2 t := Real.exp_pos _

lemma Ef_le_one {t0 y1 y2 t : ℝ} (hσ : 0 < sig L t0 t) (hy1 : 0 ≤ y1) (hy12 : y1 ≤ y2) :
    Ef L t0 y1 y2 t ≤ 1 := by
  unfold Ef
  rw [Real.exp_le_one_iff]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith

lemma Ef_self (t0 y t : ℝ) : Ef L t0 y y t = 1 := by simp [Ef]

lemma hasDerivAt_Ef_y1 (t0 y1 y2 t : ℝ) :
    HasDerivAt (fun r => Ef L t0 r y2 t) (Ef L t0 y1 y2 t * (2 * y1 / (4 * sig L t0 t))) y1 := by
  have h := (((hasDerivAt_id y1).mul (hasDerivAt_id y1)).sub_const (y2 ^ 2)).div_const
    (4 * sig L t0 t) |>.exp
  convert h using 1
  · funext r; simp [Ef, sq]
  · simp only [Ef, Pi.mul_apply, id_eq, sq]; ring

lemma hasDerivAt_Ef_y2 (t0 y1 y2 t : ℝ) :
    HasDerivAt (fun r => Ef L t0 y1 r t) (Ef L t0 y1 y2 t * (-(2 * y2) / (4 * sig L t0 t))) y2 := by
  have h := (((hasDerivAt_id y2).mul (hasDerivAt_id y2)).const_sub (y1 ^ 2)).div_const
    (4 * sig L t0 t) |>.exp
  convert h using 1
  · funext r; simp [Ef, sq]
  · simp only [Ef, Pi.mul_apply, id_eq, sq]; ring

/-- The PDE (d = 1) in the form used, valid also on the axis y = 0 (by continuity). -/
lemma pde1 {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    sol.uHat_t y t = (L.g t)⁻¹ ^ 2 * sol.uHat_yy y t + (1 - L.gamma t) * sol.uHat y t -
      sol.uHat y t ^ 2 := by
  have hpos : ∀ y > 0, sol.uHat_t y t = (L.g t)⁻¹ ^ 2 * sol.uHat_yy y t +
      (1 - L.gamma t) * sol.uHat y t - sol.uHat y t ^ 2 := by
    intro y hy
    rw [sol.pde y hy t ht]
    simp
  rcases eq_or_lt_of_le hy with h | h
  · subst h
    have hsl : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ Ioi 0) →
        ContinuousWithinAt (fun y => f y t) (Ioi 0) 0 := fun hf =>
      ((hf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hy => ⟨hy, ht⟩)).continuousWithinAt
        (mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self
    have h1 := hsl sol.cont_t
    have h2 : ContinuousWithinAt (fun y => (L.g t)⁻¹ ^ 2 * sol.uHat_yy y t +
        (1 - L.gamma t) * sol.uHat y t - sol.uHat y t ^ 2) (Ioi 0) 0 :=
      ((continuousWithinAt_const.mul (hsl sol.cont_yy)).add
        (continuousWithinAt_const.mul (hsl sol.cont))).sub ((hsl sol.cont).pow 2)
    exact tendsto_nhds_unique h1.tendsto
      (h2.tendsto.congr' (eventually_nhdsWithin_of_forall fun y hy => (hpos y hy).symm))
  · exact hpos y h

/-- y₁-derivative of F. -/
def F1 (t0 ε y1 y2 t : ℝ) : ℝ :=
  Real.exp (-t) * (-(sol.uHat_y y1 t * Ef L t0 y1 y2 t +
    sol.uHat y1 t * (Ef L t0 y1 y2 t * (2 * y1 / (4 * sig L t0 t))))) +
  ε * Real.exp (5 * t) * (2 * y1)

/-- Second y₁-derivative of F. -/
def F11 (t0 ε y1 y2 t : ℝ) : ℝ :=
  Real.exp (-t) * (-(sol.uHat_yy y1 t * Ef L t0 y1 y2 t +
    sol.uHat_y y1 t * (Ef L t0 y1 y2 t * (2 * y1 / (4 * sig L t0 t))) +
    (sol.uHat_y y1 t * (Ef L t0 y1 y2 t * (2 * y1 / (4 * sig L t0 t))) +
      sol.uHat y1 t * (Ef L t0 y1 y2 t * (2 * y1 / (4 * sig L t0 t)) * (2 * y1 / (4 * sig L t0 t)) +
        Ef L t0 y1 y2 t * (2 / (4 * sig L t0 t)))))) +
  2 * (ε * Real.exp (5 * t))

/-- y₂-derivative of F. -/
def F2 (t0 ε y1 y2 t : ℝ) : ℝ :=
  Real.exp (-t) * (sol.uHat_y y2 t - sol.uHat y1 t *
    (Ef L t0 y1 y2 t * (-(2 * y2) / (4 * sig L t0 t)))) +
  ε * Real.exp (5 * t) * (2 * y2)

/-- Second y₂-derivative of F. -/
def F22 (t0 ε y1 y2 t : ℝ) : ℝ :=
  Real.exp (-t) * (sol.uHat_yy y2 t - sol.uHat y1 t *
    (Ef L t0 y1 y2 t * (-(2 * y2) / (4 * sig L t0 t)) * (-(2 * y2) / (4 * sig L t0 t)) +
      Ef L t0 y1 y2 t * (-2 / (4 * sig L t0 t)))) +
  2 * (ε * Real.exp (5 * t))

/-- t-derivative of F. -/
def Ft (t0 ε y1 y2 t : ℝ) : ℝ :=
  -Real.exp (-t) * (sol.uHat y2 t - sol.uHat y1 t * Ef L t0 y1 y2 t) +
  Real.exp (-t) * (sol.uHat_t y2 t - (sol.uHat_t y1 t * Ef L t0 y1 y2 t +
    sol.uHat y1 t * (Ef L t0 y1 y2 t * ((y2 ^ 2 - y1 ^ 2) * (L.g t)⁻¹ ^ 2 /
      (4 * sig L t0 t ^ 2))))) +
  5 * (ε * Real.exp (5 * t)) * (1 + y1 ^ 2 + y2 ^ 2)

lemma hasDerivAt_quad (c d : ℝ) (y : ℝ) :
    HasDerivAt (fun r => c * (1 + r ^ 2 + d)) (c * (2 * y)) y := by
  have h := (((hasDerivAt_pow 2 y).const_add 1).add_const d).const_mul c
  refine h.congr_deriv ?_
  simp

lemma hasDerivWithinAt_F_y1 {t0 ε y1 y2 t : ℝ} (hy1 : 0 ≤ y1) (ht : 0 < t) :
    HasDerivWithinAt (fun r => Ff L sol t0 ε r y2 t) (F1 L sol t0 ε y1 y2 t) (Ici 0) y1 := by
  have hu := sol.hasDeriv_y y1 hy1 t ht
  have hE := (hasDerivAt_Ef_y1 L t0 y1 y2 t).hasDerivWithinAt (s := Ici 0)
  have hq := (hasDerivAt_quad (ε * Real.exp (5 * t)) (y2 ^ 2) y1).hasDerivWithinAt (s := Ici 0)
  have h := (((hu.mul hE).const_sub (sol.uHat y2 t)).const_mul (Real.exp (-t))).add hq
  refine h.congr_deriv ?_
  unfold F1; ring

lemma hasDerivAt_F1_y1 {t0 ε y1 y2 t : ℝ} (hy1 : 0 < y1) (ht : 0 < t) :
    HasDerivAt (fun r => F1 L sol t0 ε r y2 t) (F11 L sol t0 ε y1 y2 t) y1 := by
  have hu : HasDerivAt (fun r => sol.uHat r t) (sol.uHat_y y1 t) y1 :=
    (sol.hasDeriv_y y1 hy1.le t ht).hasDerivAt (Ici_mem_nhds hy1)
  have huy := sol.hasDeriv_yy y1 hy1 t ht
  have hE := hasDerivAt_Ef_y1 L t0 y1 y2 t
  have hk : HasDerivAt (fun r => 2 * r / (4 * sig L t0 t)) (2 / (4 * sig L t0 t)) y1 := by
    have := ((hasDerivAt_id y1).const_mul 2).div_const (4 * sig L t0 t)
    exact this.congr_deriv (by simp)
  have h2 : HasDerivAt (fun r => ε * Real.exp (5 * t) * (2 * r)) (2 * (ε * Real.exp (5 * t))) y1 := by
    have := ((hasDerivAt_id y1).const_mul 2).const_mul (ε * Real.exp (5 * t))
    exact this.congr_deriv (by simp; ring)
  have h := (((huy.mul hE).add (hu.mul (hE.mul hk))).neg.const_mul (Real.exp (-t))).add h2
  refine h.congr_deriv ?_
  unfold F11; simp only [Pi.mul_apply]

lemma hasDerivAt_F_y2 {t0 ε y1 y2 t : ℝ} (hy2 : 0 < y2) (ht : 0 < t) :
    HasDerivAt (fun r => Ff L sol t0 ε y1 r t) (F2 L sol t0 ε y1 y2 t) y2 := by
  have hu : HasDerivAt (fun r => sol.uHat r t) (sol.uHat_y y2 t) y2 :=
    (sol.hasDeriv_y y2 hy2.le t ht).hasDerivAt (Ici_mem_nhds hy2)
  have hE := hasDerivAt_Ef_y2 L t0 y1 y2 t
  have hq : HasDerivAt (fun r => ε * Real.exp (5 * t) * (1 + y1 ^ 2 + r ^ 2))
      (ε * Real.exp (5 * t) * (2 * y2)) y2 := by
    have h := (((hasDerivAt_pow 2 y2).const_add (1 + y1 ^ 2))).const_mul (ε * Real.exp (5 * t))
    refine (h.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    ring
  have h := ((hu.sub (hE.const_mul (sol.uHat y1 t))).const_mul (Real.exp (-t))).add hq
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  · unfold F2; ring
  · simp only [Ff, Zf, Pi.add_apply, Pi.sub_apply]

lemma hasDerivAt_F2_y2 {t0 ε y1 y2 t : ℝ} (hy2 : 0 < y2) (ht : 0 < t) :
    HasDerivAt (fun r => F2 L sol t0 ε y1 r t) (F22 L sol t0 ε y1 y2 t) y2 := by
  have huy := sol.hasDeriv_yy y2 hy2 t ht
  have hE := hasDerivAt_Ef_y2 L t0 y1 y2 t
  have hk : HasDerivAt (fun r => -(2 * r) / (4 * sig L t0 t)) (-2 / (4 * sig L t0 t)) y2 := by
    have := ((hasDerivAt_id y2).const_mul 2).neg.div_const (4 * sig L t0 t)
    exact this.congr_deriv (by simp)
  have h2 : HasDerivAt (fun r => ε * Real.exp (5 * t) * (2 * r)) (2 * (ε * Real.exp (5 * t))) y2 := by
    have := ((hasDerivAt_id y2).const_mul 2).const_mul (ε * Real.exp (5 * t))
    exact this.congr_deriv (by simp; ring)
  have h := ((huy.sub ((hE.mul hk).const_mul (sol.uHat y1 t))).const_mul (Real.exp (-t))).add h2
  refine h.congr_deriv ?_
  unfold F22; ring

lemma hasDerivAt_F_t {t0 ε y1 y2 t : ℝ} (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (ht0 : 0 < t0)
    (ht : t0 < t) :
    HasDerivAt (fun τ => Ff L sol t0 ε y1 y2 τ) (Ft L sol t0 ε y1 y2 t) t := by
  have htp : 0 < t := ht0.trans ht
  have hσp := sig_pos L ht0 ht
  have hσ : HasDerivAt (sig L t0) ((L.g t)⁻¹ ^ 2) t := (L.hasDerivAt_s htp).sub_const _
  have hq : HasDerivAt (fun τ => (y1 ^ 2 - y2 ^ 2) / (4 * sig L t0 τ))
      ((0 * (4 * sig L t0 t) - (y1 ^ 2 - y2 ^ 2) * (4 * (L.g t)⁻¹ ^ 2)) / (4 * sig L t0 t) ^ 2) t :=
    (hasDerivAt_const t _).div (hσ.const_mul 4) (by positivity)
  have hE : HasDerivAt (fun τ => Ef L t0 y1 y2 τ) (Ef L t0 y1 y2 t *
      ((0 * (4 * sig L t0 t) - (y1 ^ 2 - y2 ^ 2) * (4 * (L.g t)⁻¹ ^ 2)) / (4 * sig L t0 t) ^ 2)) t :=
    hq.exp
  have hu1 := sol.hasDeriv_t y1 hy1 t htp
  have hu2 := sol.hasDeriv_t y2 hy2 t htp
  have hex : HasDerivAt (fun τ => Real.exp (-τ)) (Real.exp (-t) * (-1)) t := (hasDerivAt_neg t).exp
  have h5 : HasDerivAt (fun τ => Real.exp (5 * τ)) (Real.exp (5 * t) * (5 * 1)) t :=
    ((hasDerivAt_id t).const_mul 5).exp
  have h := (hex.mul (hu2.sub (hu1.mul hE))).add ((h5.const_mul ε).mul_const (1 + y1 ^ 2 + y2 ^ 2))
  refine h.congr_deriv ?_
  unfold Ft
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

/-- Continuity of F on any set of points with y₁, y₂ ≥ 0 and t > t₀. -/
lemma contOn_F {t0 ε : ℝ} (ht0 : 0 < t0) (S : Set (ℝ × ℝ × ℝ))
    (hS : ∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ t0 < p.2.2) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => Ff L sol t0 ε p.1 p.2.1 p.2.2) S := by
  have ht : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
  have hy2 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have hu2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => sol.uHat p.2.1 p.2.2) S :=
    sol.cont.comp continuous_snd.continuousOn
      (fun p hp => ⟨(hS p hp).2.1, ht0.trans (hS p hp).2.2⟩)
  have hu1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => sol.uHat p.1 p.2.2) S :=
    sol.cont.comp (continuous_fst.prodMk ht).continuousOn
      (fun p hp => ⟨(hS p hp).1, ht0.trans (hS p hp).2.2⟩)
  have hs : ContinuousOn (fun p : ℝ × ℝ × ℝ => sig L t0 p.2.2) S :=
    ((BernoulliComp.s_contOn L).comp ht.continuousOn
      (fun p hp => mem_Ici.2 (ht0.trans (hS p hp).2.2).le)).sub continuousOn_const
  have hE : ContinuousOn (fun p : ℝ × ℝ × ℝ => Ef L t0 p.1 p.2.1 p.2.2) S := by
    refine Real.continuous_exp.comp_continuousOn (ContinuousOn.div ?_ (continuousOn_const.mul hs) ?_)
    · exact ((continuous_fst.pow 2).sub (hy2.pow 2)).continuousOn
    · intro p hp
      have := sig_pos L ht0 (hS p hp).2.2
      positivity
  exact ((Real.continuous_exp.comp ht.neg).continuousOn.mul (hu2.sub (hu1.mul hE))).add
    ((continuousOn_const.mul (Real.continuous_exp.comp (continuous_const.mul ht)).continuousOn).mul
      (((continuous_const.add (continuous_fst.pow 2)).add (hy2.pow 2)).continuousOn))

/-- **Two-point maximum principle** on the compact region
{0 ≤ y₁ ≤ y₂ ≤ R} × [t₁, T]: if F > 0 on the initial line and on the far side y₂ = R, then
F > 0 everywhere. -/
theorem F_pos {t0 t1 T R ε : ℝ} (ht0 : 0 < t0) (hε : 0 < ε) (ht01 : t0 < t1)
    (hinit : ∀ y1 y2, 0 ≤ y1 → y1 ≤ y2 → y2 ≤ R → 0 < Ff L sol t0 ε y1 y2 t1)
    (hR : ∀ t ∈ Icc t1 T, ∀ y1, 0 ≤ y1 → y1 ≤ R → 0 < Ff L sol t0 ε y1 R t) :
    ∀ y1 y2 t, 0 ≤ y1 → y1 ≤ y2 → y2 ≤ R → t ∈ Icc t1 T → 0 < Ff L sol t0 ε y1 y2 t := by
  intro y1 y2 t hy1 hy12 hy2R ht
  set D : Set (ℝ × ℝ × ℝ) :=
    {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ R ∧ t1 ≤ p.2.2 ∧ p.2.2 ≤ T} with hD
  have hDc : IsCompact D := by
    have hK : IsCompact (Icc (0:ℝ) R ×ˢ (Icc (0:ℝ) R ×ˢ Icc t1 T)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    refine hK.of_isClosed_subset ?_ ?_
    · have h3 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
      have h4 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst h3).inter ((isClosed_le h3 continuous_const).inter
          ((isClosed_le continuous_const h4).inter (isClosed_le h4 continuous_const))))
    · rintro p ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩, ⟨h4, h5⟩⟩
  have hne : D.Nonempty := ⟨(y1, y2, t), hy1, hy12, hy2R, ht.1, ht.2⟩
  have hFc := contOn_F L sol (ε := ε) ht0 D
    (fun p hp => ⟨hp.1, hp.1.trans hp.2.1, ht01.trans_le hp.2.2.2.1⟩)
  obtain ⟨p, hp, hmin⟩ := hDc.exists_isMinOn hne hFc
  have hle : Ff L sol t0 ε p.1 p.2.1 p.2.2 ≤ Ff L sol t0 ε y1 y2 t :=
    hmin (show (y1, y2, t) ∈ D from ⟨hy1, hy12, hy2R, ht.1, ht.2⟩)
  by_contra hcon
  push Not at hcon
  have hp0 : Ff L sol t0 ε p.1 p.2.1 p.2.2 ≤ 0 := hle.trans hcon
  obtain ⟨a, b, τ⟩ := p
  obtain ⟨ha, hab, hbR, hτ1, hτT⟩ := hp
  simp only at hp0 ha hab hbR hτ1 hτT
  have hmin' : ∀ a' b' τ', 0 ≤ a' → a' ≤ b' → b' ≤ R → t1 ≤ τ' → τ' ≤ T →
      Ff L sol t0 ε a b τ ≤ Ff L sol t0 ε a' b' τ' := fun a' b' τ' h1 h2 h3 h4 h5 =>
    hmin (show (a', b', τ') ∈ D from ⟨h1, h2, h3, h4, h5⟩)
  have hτ1' : t1 < τ := by
    refine lt_of_le_of_ne hτ1 fun h => ?_
    rw [← h] at hp0
    exact absurd (hinit a b ha hab hbR) (not_lt.mpr hp0)
  have hbR' : b < R := by
    refine lt_of_le_of_ne hbR fun h => ?_
    rw [h] at hp0
    exact absurd (hR τ ⟨hτ1, hτT⟩ a ha (hab.trans hbR)) (not_lt.mpr hp0)
  have hτ0 : t0 < τ := ht01.trans hτ1'
  have hτp : 0 < τ := ht0.trans hτ0
  have hσ : 0 < sig L t0 τ := sig_pos L ht0 hτ0
  have hab' : a < b := by
    refine lt_of_le_of_ne hab fun h => ?_
    rw [← h] at hp0
    have he : Ff L sol t0 ε a a τ = ε * Real.exp (5 * τ) * (1 + a ^ 2 + a ^ 2) := by
      simp [Ff, Zf, Ef_self]
    rw [he] at hp0
    have : 0 < ε * Real.exp (5 * τ) * (1 + a ^ 2 + a ^ 2) := by positivity
    linarith
  have hb0 : 0 < b := lt_of_le_of_lt ha hab'
  -- time direction: left minimum
  have hFt : Ft L sol t0 ε a b τ ≤ 0 := by
    refine deriv_nonpos_of_left_min (hasDerivAt_F_t L sol ha hb0.le ht0 hτ0) ?_
    filter_upwards [Ioo_mem_nhdsLT hτ1'] with τ' hτ'
    exact hmin' a b τ' ha hab hbR hτ'.1.le (hτ'.2.le.trans hτT)
  -- y₂ direction: interior minimum
  have hF22 : 0 ≤ F22 L sol t0 ε a b τ := by
    refine second_deriv_nonneg_of_localMin (f := fun r => Ff L sol t0 ε a r τ)
      (f' := fun r => F2 L sol t0 ε a r τ) ?_ ?_ (hasDerivAt_F2_y2 L sol hb0 hτp)
    · filter_upwards [Ioo_mem_nhds hab' hbR'] with r hr
      exact hmin' a r τ ha hr.1.le hr.2.le hτ1 hτT
    · filter_upwards [Ioo_mem_nhds hab' hbR'] with r hr
      exact hasDerivAt_F_y2 L sol (lt_of_le_of_lt ha hr.1) hτp
  -- y₁ direction: interior minimum, or boundary minimum at y₁ = 0 (Neumann)
  have hy1 : F1 L sol t0 ε a b τ = 0 ∧ 0 ≤ F11 L sol t0 ε a b τ := by
    rcases eq_or_lt_of_le ha with h0 | hapos
    · subst h0
      have hF1z : F1 L sol t0 ε 0 b τ = 0 := by simp [F1, sol.neumann τ hτp]
      refine ⟨hF1z, ?_⟩
      have hsl : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ Ioi 0) →
          ContinuousOn (fun y => f y τ) (Ici 0) := fun hf =>
        hf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hy => ⟨hy, hτp⟩)
      have hu := hsl sol.cont
      have huy := hsl sol.cont_y
      have huyy := hsl sol.cont_yy
      have hEc : ContinuousOn (fun r => Ef L t0 r b τ) (Ici 0) := by
        unfold Ef; fun_prop
      have hc1 : ContinuousOn (fun r => F1 L sol t0 ε r b τ) (Ici 0) := by
        unfold F1; fun_prop
      have hc11 : ContinuousOn (fun r => F11 L sol t0 ε r b τ) (Ici 0) := by
        unfold F11; fun_prop
      refine second_deriv_nonneg_of_endpoint_min (f := fun r => Ff L sol t0 ε r b τ)
        (f' := fun r => F1 L sol t0 ε r b τ) (f'' := fun r => F11 L sol t0 ε r b τ) hb0 ?_ ?_
        (hc1.continuousWithinAt (mem_Ici.2 le_rfl)) (hc11.continuousWithinAt (mem_Ici.2 le_rfl))
        hF1z ?_
      · intro x hx
        exact hasDerivWithinAt_F_y1 L sol hx.1 hτp
      · intro x hx
        exact hasDerivAt_F1_y1 L sol hx.1 hτp
      · intro x hx
        exact hmin' x b τ hx.1 hx.2.le hbR hτ1 hτT
    · have hloc : IsLocalMin (fun r => Ff L sol t0 ε r b τ) a := by
        filter_upwards [Ioo_mem_nhds hapos hab'] with r hr
        exact hmin' r b τ hr.1.le hr.2.le hbR hτ1 hτT
      have hd : ∀ᶠ r in 𝓝 a, HasDerivAt (fun r => Ff L sol t0 ε r b τ) (F1 L sol t0 ε r b τ) r := by
        filter_upwards [Ioi_mem_nhds hapos] with r hr
        exact (hasDerivWithinAt_F_y1 L sol (le_of_lt hr) hτp).hasDerivAt (Ici_mem_nhds hr)
      exact ⟨hloc.hasDerivAt_eq_zero hd.self_of_nhds,
        second_deriv_nonneg_of_localMin hloc hd (hasDerivAt_F1_y1 L sol hapos hτp)⟩
  obtain ⟨hF1, hF11⟩ := hy1
  have hq0 : 0 < (L.g τ)⁻¹ ^ 2 := by have := L.g_pos τ hτp.le; positivity
  have hq1 : (L.g τ)⁻¹ ^ 2 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.2 (L.g_pos τ hτp.le).le) (inv_le_one_of_one_le₀ (L.one_le_g hτp.le))
  exact key_alg (A := Real.exp (-τ)) (Bc := ε * Real.exp (5 * τ)) (q := (L.g τ)⁻¹ ^ 2)
    (γ := L.gamma τ) (σ := sig L t0 τ) (a := a) (b := b) (u1 := sol.uHat a τ)
    (u2 := sol.uHat b τ) (p1 := sol.uHat_y a τ) (w1 := sol.uHat_yy a τ) (w2 := sol.uHat_yy b τ)
    (E := Ef L t0 a b τ) (ut1 := sol.uHat_t a τ) (ut2 := sol.uHat_t b τ)
    (Real.exp_pos _) (by positivity) hq0 hq1 (L.gamma_nonneg hτp.le) hσ ha
    (sol.nonneg a ha τ hτp.le) (sol.nonneg b hb0.le τ hτp.le) (Ef_pos L t0 a b τ)
    (Ef_le_one L hσ ha hab) (pde1 L sol ha hτp) (pde1 L sol hb0.le hτp) hp0 hF1 hF11 hF22 hFt

/-- **Two-point bound from time t₀.**  For t₀ > 0, T > t₀ and 0 ≤ y₁ ≤ y₂:
û(y₁, T) exp((y₁² - y₂²) / (4 (s(T) - s(t₀)))) ≤ û(y₂, T). -/
theorem two_point {t0 T y1 y2 : ℝ} (ht0 : 0 < t0) (hT : t0 < T) (hy1 : 0 ≤ y1)
    (hy12 : y1 ≤ y2) : sol.uHat y1 T * Ef L t0 y1 y2 T ≤ sol.uHat y2 T := by
  obtain ⟨M, hM, hMb⟩ := sol.bdd
  have key : ∀ ε > 0, 0 < Ff L sol t0 ε y1 y2 T := by
    intro ε hε
    set R := max y2 (M / ε + 1) with hRdef
    have hMe : 0 < M / ε := div_pos hM hε
    have hR1 : 1 ≤ R := le_trans (by linarith) (le_max_right _ _)
    have hRM : M ≤ ε * R ^ 2 := by
      have h1 : M / ε ≤ R := le_trans (by linarith) (le_max_right _ _)
      have h2 : R ≤ R ^ 2 := by nlinarith
      have h3 : M ≤ ε * R := by rw [div_le_iff₀ hε] at h1; linarith
      have h4 : ε * R ≤ ε * R ^ 2 := mul_le_mul_of_nonneg_left h2 hε.le
      linarith
    have hy2R : y2 ≤ R := le_max_left _ _
    -- uniform continuity of û near t₀
    set K := Icc (0:ℝ) R ×ˢ Icc t0 (t0 + 1) with hK
    have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hKsub : K ⊆ Ici 0 ×ˢ Ioi 0 := fun p hp => ⟨hp.1.1, lt_of_lt_of_le ht0 hp.2.1⟩
    have hUC := hKc.uniformContinuousOn_of_continuous (sol.cont.mono hKsub)
    obtain ⟨η, hη, hUCη⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε / 2) (by positivity)
    -- choice of the initial time t₁ close to t₀
    have htend : Tendsto (fun t => M * Real.exp (-(η ^ 2 * (4 * sig L t0 t)⁻¹))) (𝓝[>] t0)
        (𝓝 0) := by
      have hs0 : Tendsto (fun t => 4 * sig L t0 t) (𝓝[>] t0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : ContinuousAt L.s t0 := (L.hasDerivAt_s ht0).continuousAt
          have h : ContinuousAt (fun t => 4 * sig L t0 t) t0 :=
            continuousAt_const.mul (hc.sub continuousAt_const)
          have h' := h.tendsto
          have h0 : 4 * sig L t0 t0 = 0 := by simp [sig]
          rw [h0] at h'
          exact h'.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact mul_pos four_pos (sig_pos L ht0 ht)
      have h2 := (tendsto_inv_nhdsGT_zero.comp hs0).const_mul_atTop (by positivity : 0 < η ^ 2)
      have h3 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h2)
      have h4 := h3.const_mul M
      rw [mul_zero] at h4
      exact h4
    have hev : ∀ᶠ t in 𝓝[>] t0,
        (M * Real.exp (-(η ^ 2 * (4 * sig L t0 t)⁻¹)) < ε / 2 ∧ t < min T (t0 + 1)) ∧ t0 < t := by
      refine ((htend.eventually (gt_mem_nhds (by positivity))).and ?_).and self_mem_nhdsWithin
      filter_upwards [Ioo_mem_nhdsGT (lt_min hT (by linarith : t0 < t0 + 1))] with t ht using ht.2
    obtain ⟨t1, ⟨hsmall, ht1lt⟩, ht1gt⟩ := hev.exists
    have hσ1 : 0 < sig L t0 t1 := sig_pos L ht0 ht1gt
    have ht1T : t1 ≤ T := ht1lt.le.trans (min_le_left _ _)
    have ht1u : t1 ≤ t0 + 1 := ht1lt.le.trans (min_le_right _ _)
    have ht1p : 0 < t1 := ht0.trans ht1gt
    -- positivity on the initial line
    have hinit : ∀ a b, 0 ≤ a → a ≤ b → b ≤ R → 0 < Ff L sol t0 ε a b t1 := by
      intro a b ha hab hbR
      have hu1 := sol.nonneg a ha t1 ht1p.le
      have hu1M := hMb a ha t1 ht1p.le
      have hu2 := sol.nonneg b (ha.trans hab) t1 ht1p.le
      have hE1 := Ef_le_one L hσ1 ha hab
      have hE0 := Ef_pos L t0 a b t1
      have hZ : -(ε / 2) < Zf L sol t0 a b t1 := by
        unfold Zf
        by_cases hd : b - a < η
        · have hmemA : (a, t1) ∈ K := ⟨⟨ha, hab.trans hbR⟩, ⟨ht1gt.le, ht1u⟩⟩
          have hmemB : (b, t1) ∈ K := ⟨⟨ha.trans hab, hbR⟩, ⟨ht1gt.le, ht1u⟩⟩
          have hdist : dist (b, t1) (a, t1) < η := by
            rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (by linarith)]
            exact max_lt hd hη
          have h1 := hUCη (b, t1) hmemB (a, t1) hmemA hdist
          rw [Real.dist_eq] at h1
          have h2 : sol.uHat a t1 * Ef L t0 a b t1 ≤ sol.uHat a t1 := mul_le_of_le_one_right hu1 hE1
          have h3 := (abs_lt.mp h1).1
          linarith
        · push Not at hd
          have hexp : Ef L t0 a b t1 ≤ Real.exp (-(η ^ 2 * (4 * sig L t0 t1)⁻¹)) := by
            unfold Ef
            apply Real.exp_le_exp.mpr
            rw [div_eq_mul_inv]
            have h1 : a ^ 2 - b ^ 2 ≤ -(η ^ 2) := by nlinarith
            have hpos : 0 < (4 * sig L t0 t1)⁻¹ := by positivity
            nlinarith
          have h1 : sol.uHat a t1 * Ef L t0 a b t1 ≤ M * Real.exp (-(η ^ 2 * (4 * sig L t0 t1)⁻¹)) :=
            mul_le_mul hu1M hexp hE0.le hM.le
          linarith
      unfold Ff
      have he : 0 < Real.exp (-t1) := Real.exp_pos _
      have he1 : Real.exp (-t1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h5 : 1 ≤ Real.exp (5 * t1) := Real.one_le_exp (by linarith)
      have hq : ε ≤ ε * Real.exp (5 * t1) * (1 + a ^ 2 + b ^ 2) := by
        have h6 : 1 ≤ Real.exp (5 * t1) * (1 + a ^ 2 + b ^ 2) := by
          have : 1 ≤ 1 + a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
          nlinarith
        have := mul_le_mul_of_nonneg_left h6 hε.le
        linarith
      have hZ' : -(ε / 2) < Real.exp (-t1) * Zf L sol t0 a b t1 := by
        rcases le_or_gt 0 (Zf L sol t0 a b t1) with h | h
        · have := mul_nonneg he.le h; linarith
        · have : Zf L sol t0 a b t1 ≤ Real.exp (-t1) * Zf L sol t0 a b t1 := by nlinarith
          linarith
      linarith
    -- positivity on the far side y₂ = R
    have hRb : ∀ t ∈ Icc t1 T, ∀ a, 0 ≤ a → a ≤ R → 0 < Ff L sol t0 ε a R t := by
      intro t ht a ha haR
      have htp : 0 < t := by linarith [ht.1]
      have hσt := sig_pos L ht0 (ht1gt.trans_le ht.1)
      have hu1M := hMb a ha t htp.le
      have hu1 := sol.nonneg a ha t htp.le
      have hu2 := sol.nonneg R (ha.trans haR) t htp.le
      have hE1 := Ef_le_one L hσt ha haR
      have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have he0 := Real.exp_pos (-t)
      have h5 : 1 ≤ Real.exp (5 * t) := Real.one_le_exp (by linarith)
      unfold Ff Zf
      have hprod : sol.uHat a t * Ef L t0 a R t ≤ M :=
        (mul_le_of_le_one_right hu1 hE1).trans hu1M
      have h1 : -M ≤ Real.exp (-t) * (sol.uHat R t - sol.uHat a t * Ef L t0 a R t) := by
        have h0 : -M ≤ sol.uHat R t - sol.uHat a t * Ef L t0 a R t := by linarith
        rcases le_or_gt 0 (sol.uHat R t - sol.uHat a t * Ef L t0 a R t) with h | h
        · have := mul_nonneg he0.le h; linarith
        · nlinarith
      have h2 : ε * (1 + R ^ 2) ≤ ε * Real.exp (5 * t) * (1 + a ^ 2 + R ^ 2) := by
        have h6 : 1 + R ^ 2 ≤ Real.exp (5 * t) * (1 + a ^ 2 + R ^ 2) := by
          have h7 : 1 + R ^ 2 ≤ 1 + a ^ 2 + R ^ 2 := by nlinarith [sq_nonneg a]
          have h8 : 0 ≤ 1 + a ^ 2 + R ^ 2 := by positivity
          nlinarith
        have := mul_le_mul_of_nonneg_left h6 hε.le
        linarith
      nlinarith
    exact F_pos L sol ht0 hε ht1gt hinit hRb y1 y2 T hy1 hy12 hy2R ⟨ht1T, le_rfl⟩
  -- let ε ↓ 0
  by_contra hcon
  push Not at hcon
  have hZ : Zf L sol t0 y1 y2 T < 0 := by unfold Zf; linarith
  have heT := Real.exp_pos (-T)
  have hC : 0 < Real.exp (5 * T) * (1 + y1 ^ 2 + y2 ^ 2) := by positivity
  have hnum : 0 < -(Real.exp (-T) * Zf L sol t0 y1 y2 T) := by
    have := mul_neg_of_pos_of_neg heT hZ; linarith
  have h := key (-(Real.exp (-T) * Zf L sol t0 y1 y2 T) / (2 * (Real.exp (5 * T) *
    (1 + y1 ^ 2 + y2 ^ 2)))) (div_pos hnum (by positivity))
  unfold Ff at h
  have he : -(Real.exp (-T) * Zf L sol t0 y1 y2 T) / (2 * (Real.exp (5 * T) *
      (1 + y1 ^ 2 + y2 ^ 2))) * Real.exp (5 * T) * (1 + y1 ^ 2 + y2 ^ 2) =
      -(Real.exp (-T) * Zf L sol t0 y1 y2 T) / 2 := div_cancel_aux hC.ne'
  rw [he] at h
  linarith

/-- **Finite log-gradient bound** (integrated form of rev4 Theorem (loggrad), tex:454-459):
for every t > 0 and 0 ≤ y₁ ≤ y₂,  û(y₁, t) exp((y₁² - y₂²) / (4 s(t))) ≤ û(y₂, t).
No hypothesis on the initial datum is needed. -/
theorem loggrad_finite {t y1 y2 : ℝ} (ht : 0 < t) (hy1 : 0 ≤ y1) (hy12 : y1 ≤ y2) :
    sol.uHat y1 t * Real.exp ((y1 ^ 2 - y2 ^ 2) / (4 * L.s t)) ≤ sol.uHat y2 t := by
  have hst : 0 < L.s t := BernoulliComp.s_pos L ht
  have hs0 : Tendsto L.s (𝓝[>] 0) (𝓝 0) :=
    (BernoulliComp.s_tendsto L).mono_right nhdsWithin_le_nhds
  have hne : (4 * (L.s t - 0)) ≠ 0 := by rw [sub_zero]; positivity
  have hcont : ContinuousAt
      (fun x => sol.uHat y1 t * Real.exp ((y1 ^ 2 - y2 ^ 2) / (4 * (L.s t - x)))) 0 :=
    continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) hne))
  have hlim := hcont.tendsto.comp hs0
  rw [sub_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with t0 ht0
  exact two_point L sol ht0.1 ht0.2 hy1 hy12

end Main

end GrowingHost.LogGrad
