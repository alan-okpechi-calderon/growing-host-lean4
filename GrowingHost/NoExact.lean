/-
  GrowingHost/NoExact.lean

  Proof of rev3 Theorem (no-exact) (eq:stat-ode, tex:532-538; proof tex:1268ff):
  for γ₀ > 0 there is no exact stationary co-moving travelling wave.

  Argument (the paper's, on all of ℝ).  Write a := 1 - M ∈ [1 - m̄, 1], r := 1 - dγ₀, and let
  ψ(z) := ∫₀^z (c₀ - γ₀ s)/a(s) ds and J := e^ψ a Φ'.  The ODE is equivalent to
  J' = -e^ψ Φ (r - Φ).
  * Uniqueness: if Φ(z₀) = Φ'(z₀) = 0 then Φ ≡ 0.  (Φ, Φ') solves the linear system
    X' = (X₂, α(z) X₂ + β(z) X₁), α := (M' - (c₀ - γ₀ z))/a, β := -(r - Φ)/a, with continuous
    coefficients, so it is Lipschitz in X on every compact z-interval; Mathlib's
    `ODE_solution_unique_of_mem_Ioo` compares it with the zero solution.
  * Hence Φ > 0 everywhere (a zero of Φ ≥ 0 is a minimum, so Φ' vanishes there too).
  * ψ(z) ≤ K + c₀ z - γ₀ z²/2 on both half-lines cut at c₀/γ₀, so ψ ≤ 0 for |z| large.
  * r > 0: J is non-increasing where Φ < r/2; some Φ'(z₁) < 0 (else Φ is non-decreasing to 0,
    forcing Φ = 0 somewhere), so J ≤ J(z₁) < 0 beyond z₁ and, where ψ ≤ 0, Φ' ≤ J(z₁);
    Φ then becomes negative.
  * r ≤ 0: J is strictly increasing; J > 0 somewhere would make Φ non-decreasing to 0;
    so J ≤ J(-1) < 0 on (-∞, -1], and Φ' ≤ J(-1) where ψ ≤ 0 makes Φ unbounded as z → -∞.
-/
import GrowingHost.Framework

open Real Set Filter Topology

noncomputable section

namespace GrowingHost

namespace NoExact

/-- Antitone on `Ici a` from a global derivative that is `≤ 0` on `Ioi a`. -/
lemma antitoneOn_Ici_of {f f' : ℝ → ℝ} {a : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x, a < x → f' x ≤ 0) : AntitoneOn f (Ici a) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => (hf x).hasDerivWithinAt)
    (fun x hx => h x (by simpa using hx))

/-- Monotone on `Ici a` from a global derivative that is `≥ 0` on `Ioi a`. -/
lemma monotoneOn_Ici_of {f f' : ℝ → ℝ} {a : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x, a < x → 0 ≤ f' x) : MonotoneOn f (Ici a) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => (hf x).hasDerivWithinAt)
    (fun x hx => h x (by simpa using hx))

/-- Antitone on `Iic a` from a global derivative that is `≤ 0` on `Iio a`. -/
lemma antitoneOn_Iic_of {f f' : ℝ → ℝ} {a : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x, x < a → f' x ≤ 0) : AntitoneOn f (Iic a) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic a)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => (hf x).hasDerivWithinAt)
    (fun x hx => h x (by simpa using hx))

/-- Monotone on `Iic a` from a global derivative that is `≥ 0` on `Iio a`. -/
lemma monotoneOn_Iic_of {f f' : ℝ → ℝ} {a : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x, x < a → 0 ≤ f' x) : MonotoneOn f (Iic a) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic a)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => (hf x).hasDerivWithinAt)
    (fun x hx => h x (by simpa using hx))

/-- A downward parabola is eventually non-positive in both directions. -/
lemma quad_eventually_nonpos {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (K c : ℝ) :
    ∃ R, 1 ≤ R ∧ ∀ z, R ≤ |z| → K + c * z - γ₀ * z ^ 2 / 2 ≤ 0 := by
  refine ⟨2 * (|c| + |K| + 1) / γ₀ + 1, ?_, ?_⟩
  · have : 0 ≤ 2 * (|c| + |K| + 1) / γ₀ := by positivity
    linarith
  intro z hz
  have hR : γ₀ * (2 * (|c| + |K| + 1) / γ₀ + 1) = 2 * (|c| + |K| + 1) + γ₀ := by
    field_simp
  have h1 : 1 ≤ |z| := by
    have : 0 ≤ 2 * (|c| + |K| + 1) / γ₀ := by positivity
    linarith
  have hcz : c * z ≤ |c| * |z| := by
    rw [← abs_mul]; exact le_abs_self _
  have hK : K ≤ |K| * |z| := by
    have := le_abs_self K
    nlinarith [abs_nonneg K]
  have hz2 : z ^ 2 = |z| * |z| := by rw [abs_mul_abs_self]; ring
  have hmain : γ₀ * (2 * (|c| + |K| + 1) / γ₀ + 1) * |z| ≤ γ₀ * |z| * |z| := by
    have := mul_le_mul_of_nonneg_left hz (le_of_lt hγ₀)
    nlinarith [abs_nonneg z]
  rw [hR] at hmain
  nlinarith [abs_nonneg z, abs_nonneg c, abs_nonneg K]

variable {d : ℕ} {γ₀ c₀ mb : ℝ} (P : StationaryComovingProfile d γ₀ c₀ mb)

lemma M_cont : Continuous P.M :=
  continuous_iff_continuousAt.2 fun z => (P.M_deriv z).continuousAt

lemma Phi_cont : Continuous P.Phi :=
  continuous_iff_continuousAt.2 fun z => (P.Phi_deriv z).continuousAt

lemma a_pos (hmb1 : mb < 1) (z : ℝ) : 0 < 1 - P.M z := by
  linarith [(P.M_bounds z).2]

lemma a_le_one (z : ℝ) : 1 - P.M z ≤ 1 := by
  linarith [(P.M_bounds z).1]

/-- **ODE uniqueness.**  A profile with Φ(z₀) = Φ'(z₀) = 0 vanishes identically. -/
lemma unique_zero (hmb1 : mb < 1) {z₀ : ℝ} (h0 : P.Phi z₀ = 0) (h1 : P.Phi' z₀ = 0) :
    ∀ z, P.Phi z = 0 := by
  intro z
  set r : ℝ := 1 - (d : ℝ) * γ₀ with hr
  set α : ℝ → ℝ := fun t => (P.M' t - (c₀ - γ₀ * t)) / (1 - P.M t) with hα
  set β : ℝ → ℝ := fun t => -(r - P.Phi t) / (1 - P.M t) with hβ
  have hane : ∀ t, 1 - P.M t ≠ 0 := fun t => (a_pos P hmb1 t).ne'
  have hαc : Continuous α :=
    (P.M'_cont.sub (continuous_const.sub (continuous_const.mul continuous_id))).div
      (continuous_const.sub (M_cont P)) hane
  have hβc : Continuous β :=
    ((continuous_const.sub (Phi_cont P)).neg).div (continuous_const.sub (M_cont P)) hane
  obtain ⟨A0, B0, hz, hz0⟩ : ∃ A0 B0 : ℝ, z ∈ Ioo A0 B0 ∧ z₀ ∈ Ioo A0 B0 := by
    refine ⟨min z z₀ - 1, max z z₀ + 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [min_le_left z z₀]
    · linarith [le_max_left z z₀]
    · linarith [min_le_right z z₀]
    · linarith [le_max_right z z₀]
  obtain ⟨Ca, hCa⟩ := (isCompact_Icc (a := A0) (b := B0)).exists_bound_of_continuousOn
    hαc.continuousOn
  obtain ⟨Cb, hCb⟩ := (isCompact_Icc (a := A0) (b := B0)).exists_bound_of_continuousOn
    hβc.continuousOn
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun t x => (x.2, α t * x.2 + β t * x.1)
  have hK0 : (0 : ℝ) ≤ 1 + |Ca| + |Cb| := by positivity
  have hv : ∀ t ∈ Ioo A0 B0, LipschitzOnWith (Real.toNNReal (1 + |Ca| + |Cb|)) (v t) univ := by
    intro t ht
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have ha : |α t| ≤ Ca := by simpa [Real.norm_eq_abs] using hCa t (Ioo_subset_Icc_self ht)
    have hb : |β t| ≤ Cb := by simpa [Real.norm_eq_abs] using hCb t (Ioo_subset_Icc_self ht)
    rw [Real.coe_toNNReal _ hK0, Prod.dist_eq, Prod.dist_eq]
    simp only [v, Real.dist_eq]
    set m := max |x.1 - y.1| |x.2 - y.2|
    have h1 : |x.1 - y.1| ≤ m := le_max_left _ _
    have h2 : |x.2 - y.2| ≤ m := le_max_right _ _
    have hm : 0 ≤ m := le_trans (abs_nonneg _) h1
    have hCa' : |α t| ≤ |Ca| := ha.trans (le_abs_self _)
    have hCb' : |β t| ≤ |Cb| := hb.trans (le_abs_self _)
    apply max_le
    · nlinarith [abs_nonneg Ca, abs_nonneg Cb]
    · have e : α t * x.2 + β t * x.1 - (α t * y.2 + β t * y.1)
          = α t * (x.2 - y.2) + β t * (x.1 - y.1) := by ring
      rw [e]
      calc |α t * (x.2 - y.2) + β t * (x.1 - y.1)|
          ≤ |α t * (x.2 - y.2)| + |β t * (x.1 - y.1)| := abs_add_le _ _
        _ = |α t| * |x.2 - y.2| + |β t| * |x.1 - y.1| := by rw [abs_mul, abs_mul]
        _ ≤ |Ca| * m + |Cb| * m := by
            gcongr
        _ ≤ (1 + |Ca| + |Cb|) * m := by nlinarith
  have hf : ∀ t ∈ Ioo A0 B0, HasDerivAt (fun s => (P.Phi s, P.Phi' s))
      (v t ((fun s => (P.Phi s, P.Phi' s)) t)) t ∧ (fun s => (P.Phi s, P.Phi' s)) t ∈ univ := by
    intro t _
    refine ⟨?_, trivial⟩
    have hd2 : P.Phi'' t = α t * P.Phi' t + β t * P.Phi t := by
      have hode := P.ode t
      have key : α t * P.Phi' t + β t * P.Phi t
          = ((P.M' t - (c₀ - γ₀ * t)) * P.Phi' t - (r - P.Phi t) * P.Phi t) / (1 - P.M t) := by
        simp only [hα, hβ]; ring
      rw [key, eq_div_iff (hane t), hr]
      linear_combination hode
    have := (P.Phi_deriv t).prodMk (P.Phi'_deriv t)
    simpa [v, hd2] using this
  have hg : ∀ t ∈ Ioo A0 B0, HasDerivAt (fun _ => ((0 : ℝ), (0 : ℝ)))
      (v t ((fun _ => ((0 : ℝ), (0 : ℝ))) t)) t ∧ (fun _ => ((0 : ℝ), (0 : ℝ))) t ∈ univ := by
    intro t _
    refine ⟨?_, trivial⟩
    have : v t ((0 : ℝ), (0 : ℝ)) = 0 := by simp [v]
    simp only [this]
    exact hasDerivAt_const t _
  have heq : (fun s => (P.Phi s, P.Phi' s)) z₀ = (fun _ => ((0 : ℝ), (0 : ℝ))) z₀ := by
    simp [h0, h1]
  have := ODE_solution_unique_of_mem_Ioo hv hz0 hf hg heq hz
  simpa using congrArg Prod.fst this

/-- Φ > 0 everywhere. -/
lemma Phi_pos (hmb1 : mb < 1) (z : ℝ) : 0 < P.Phi z := by
  rcases (P.Phi_nonneg z).lt_or_eq with h | h
  · exact h
  · exfalso
    have hmin : IsLocalMin P.Phi z :=
      Filter.Eventually.of_forall (fun y => by rw [← h]; exact P.Phi_nonneg y)
    have h1 : P.Phi' z = 0 := hmin.hasDerivAt_eq_zero (P.Phi_deriv z)
    obtain ⟨w, hw⟩ := P.Phi_nontriv
    have := unique_zero P hmb1 h.symm h1 w
    linarith

end NoExact

open NoExact in
/-- **rev3 Theorem (no-exact), eq:stat-ode (tex:532-538).  PROVED (no `sorry`).**
    Same hypotheses and conclusion as `no_stationary_comoving` in `GrowingHost/Deep.lean`:
    for γ₀ > 0 and 0 ≤ M ≤ m̄ < 1, no `StationaryComovingProfile` exists.  `hd` and `hmb0` are
    not needed by the argument; `Phi''_cont` is not used either (the uniqueness step needs only
    continuity of M', Φ and M). -/
theorem no_stationary_comoving_proof {d : ℕ} (hd : 0 < d) {γ₀ c₀ mb : ℝ}
    (hγ₀ : 0 < γ₀) (hmb0 : 0 ≤ mb) (hmb1 : mb < 1) :
    IsEmpty (StationaryComovingProfile d γ₀ c₀ mb) := by
  refine ⟨fun P => ?_⟩
  set r : ℝ := 1 - (d : ℝ) * γ₀ with hr
  have hapos := a_pos P hmb1
  have hale := a_le_one P
  have hpos := Phi_pos P hmb1
  -- the integrating factor ψ
  have hψc : Continuous (fun s => (c₀ - γ₀ * s) / (1 - P.M s)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).div
      (continuous_const.sub (M_cont P)) (fun t => (hapos t).ne')
  set ψ : ℝ → ℝ := fun z => ∫ s in (0 : ℝ)..z, (c₀ - γ₀ * s) / (1 - P.M s) with hψdef
  have hψ : ∀ z, HasDerivAt ψ ((c₀ - γ₀ * z) / (1 - P.M z)) z := fun z =>
    (hψc.integral_hasStrictDerivAt 0 z).hasDerivAt
  -- ψ ≤ K + c₀ z - γ₀ z²/2 on both half-lines
  set h : ℝ → ℝ := fun z => ψ z - (c₀ * z - γ₀ * z ^ 2 / 2) with hhdef
  have hh : ∀ z, HasDerivAt h ((c₀ - γ₀ * z) / (1 - P.M z) - (c₀ - γ₀ * z)) z := by
    intro z
    have hq1 : HasDerivAt (fun z : ℝ => c₀ * z) c₀ z := by
      simpa using (hasDerivAt_id z).const_mul c₀
    have hq2 : HasDerivAt (fun z : ℝ => γ₀ * z ^ 2 / 2) (γ₀ * z) z :=
      (((hasDerivAt_pow 2 z).const_mul γ₀).div_const 2).congr_deriv (by push_cast; ring)
    have hq := hq1.sub hq2
    exact (hψ z).sub hq
  set s₀ : ℝ := c₀ / γ₀ with hs₀
  have hs₀' : c₀ = γ₀ * s₀ := by rw [hs₀]; field_simp
  have hhanti : AntitoneOn h (Ici s₀) := by
    refine antitoneOn_Ici_of hh (fun x hx => ?_)
    have hneg : c₀ - γ₀ * x ≤ 0 := by rw [hs₀']; nlinarith
    have : (c₀ - γ₀ * x) / (1 - P.M x) ≤ c₀ - γ₀ * x := by
      rw [div_le_iff₀ (hapos x)]; nlinarith [hale x]
    linarith
  have hhmono : MonotoneOn h (Iic s₀) := by
    refine monotoneOn_Iic_of hh (fun x hx => ?_)
    have hnn : 0 ≤ c₀ - γ₀ * x := by rw [hs₀']; nlinarith
    have : c₀ - γ₀ * x ≤ (c₀ - γ₀ * x) / (1 - P.M x) := by
      rw [le_div_iff₀ (hapos x)]; nlinarith [hale x]
    linarith
  obtain ⟨R, hR1, hR⟩ := quad_eventually_nonpos hγ₀ (h s₀) c₀
  have hψtop : ∀ z, max s₀ R ≤ z → ψ z ≤ 0 := by
    intro z hz
    have hzs : s₀ ≤ z := (le_max_left _ _).trans hz
    have hzR : R ≤ z := (le_max_right _ _).trans hz
    have h1 : h z ≤ h s₀ := hhanti (self_mem_Ici) hzs hzs
    have h2 := hR z (by rw [abs_of_nonneg (by linarith)]; exact hzR)
    have e : h z = ψ z - (c₀ * z - γ₀ * z ^ 2 / 2) := rfl
    linarith
  have hψbot : ∀ z, z ≤ min s₀ (-R) → ψ z ≤ 0 := by
    intro z hz
    have hzs : z ≤ s₀ := hz.trans (min_le_left _ _)
    have hzR : z ≤ -R := hz.trans (min_le_right _ _)
    have h1 : h z ≤ h s₀ := hhmono hzs (self_mem_Iic) hzs
    have h2 := hR z (by rw [abs_of_neg (by linarith)]; linarith)
    have e : h z = ψ z - (c₀ * z - γ₀ * z ^ 2 / 2) := rfl
    linarith
  -- the weighted flux J
  set J : ℝ → ℝ := fun z => Real.exp (ψ z) * ((1 - P.M z) * P.Phi' z) with hJdef
  have hJ : ∀ z, HasDerivAt J (-(Real.exp (ψ z) * (P.Phi z * (r - P.Phi z)))) z := by
    intro z
    have hA : HasDerivAt (fun z => 1 - P.M z) (-P.M' z) z :=
      ((hasDerivAt_const z (1 : ℝ)).sub (P.M_deriv z)).congr_deriv (by ring)
    have hB := hA.mul (P.Phi'_deriv z)
    have hE := (hψ z).exp
    refine (hE.mul hB).congr_deriv ?_
    have hode := P.ode z
    have hdiv : (c₀ - γ₀ * z) / (1 - P.M z) * ((1 - P.M z) * P.Phi' z)
        = (c₀ - γ₀ * z) * P.Phi' z := by
      field_simp [(hapos z).ne']
    simp only [Pi.mul_apply] at *
    rw [mul_assoc (Real.exp (ψ z)), hdiv, hr]
    linear_combination (Real.exp (ψ z)) * hode
  -- from a negative flux bound to a derivative bound where ψ ≤ 0
  have hder : ∀ z δ, 0 < δ → J z ≤ -δ → ψ z ≤ 0 → P.Phi' z ≤ -δ := by
    intro z δ hδ hJz hψz
    have he1 : Real.exp (ψ z) ≤ 1 := Real.exp_le_one_iff.2 hψz
    have he0 : 0 < Real.exp (ψ z) := Real.exp_pos _
    set w := Real.exp (ψ z) * (1 - P.M z) with hw
    have hw0 : 0 < w := mul_pos he0 (hapos z)
    have hw1 : w ≤ 1 := by
      have := mul_le_mul he1 (hale z) (hapos z).le zero_le_one
      simpa [hw] using this
    have hJw : J z = w * P.Phi' z := by simp only [hJdef, hw]; ring
    rw [hJw] at hJz
    by_contra hc
    push Not at hc
    rcases le_or_gt 0 (P.Phi' z) with hp | hp
    · nlinarith
    · nlinarith
  -- J has the sign of Φ'
  have hJsign : ∀ z, 0 < J z → 0 < P.Phi' z := by
    intro z hJz
    have : 0 < Real.exp (ψ z) * (1 - P.M z) := mul_pos (Real.exp_pos _) (hapos z)
    have e : J z = (Real.exp (ψ z) * (1 - P.M z)) * P.Phi' z := by simp only [hJdef]; ring
    rw [e] at hJz
    exact pos_of_mul_pos_right hJz this.le
  have hJneg : ∀ z, P.Phi' z < 0 → J z < 0 := by
    intro z hz
    have : 0 < Real.exp (ψ z) * (1 - P.M z) := mul_pos (Real.exp_pos _) (hapos z)
    have e : J z = (Real.exp (ψ z) * (1 - P.M z)) * P.Phi' z := by simp only [hJdef]; ring
    rw [e]
    exact mul_neg_of_pos_of_neg this hz
  -- Φ cannot be non-decreasing on a half-line [z₁, ∞)
  have hnomono : ∀ z₁, ¬ (∀ z, z₁ < z → 0 ≤ P.Phi' z) := by
    intro z₁ hmono
    have hm : MonotoneOn P.Phi (Ici z₁) := monotoneOn_Ici_of P.Phi_deriv hmono
    have hle : P.Phi z₁ ≤ 0 := by
      refine ge_of_tendsto P.Phi_decay ?_
      rw [Filter.eventually_atTop]
      exact ⟨z₁, fun z hz => hm self_mem_Ici hz hz⟩
    linarith [hpos z₁]
  rcases lt_or_ge 0 r with hrpos | hrnpos
  · -- Case 1: 1 - dγ₀ > 0
    obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.1
      (P.Phi_decay.eventually (gt_mem_nhds (half_pos hrpos)))
    have hJanti : AntitoneOn J (Ici Z₀) := by
      refine antitoneOn_Ici_of hJ (fun x hx => ?_)
      have h1 := hZ₀ x hx.le
      have h2 := P.Phi_nonneg x
      have : 0 ≤ P.Phi x * (r - P.Phi x) := mul_nonneg h2 (by linarith)
      have := mul_nonneg (Real.exp_pos (ψ x)).le this
      linarith
    obtain ⟨z₁, hz₁, hz₁'⟩ : ∃ z₁, Z₀ < z₁ ∧ P.Phi' z₁ < 0 := by
      by_contra hc
      push Not at hc
      exact hnomono Z₀ hc
    set δ := -J z₁ with hδ
    have hδpos : 0 < δ := by have := hJneg z₁ hz₁'; linarith
    set z₃ := max z₁ (max s₀ R) with hz₃
    have hPhi' : ∀ z, z₃ ≤ z → P.Phi' z ≤ -δ := by
      intro z hz
      have hz1 : z₁ ≤ z := (le_max_left _ _).trans hz
      have hJz : J z ≤ J z₁ := hJanti (show Z₀ ≤ z₁ from hz₁.le) (show Z₀ ≤ z by linarith) hz1
      exact hder z δ hδpos (by linarith) (hψtop z ((le_max_right _ _).trans hz))
    have hFanti : AntitoneOn (fun z => P.Phi z + δ * z) (Ici z₃) := by
      refine antitoneOn_Ici_of (f' := fun z => P.Phi' z + δ * 1)
        (fun z => (P.Phi_deriv z).add ((hasDerivAt_id z).const_mul δ)) (fun x hx => ?_)
      have := hPhi' x hx.le
      linarith
    set zz := z₃ + (P.Phi z₃ + 1) / δ with hzz
    have hzz' : z₃ ≤ zz := by
      have : 0 ≤ (P.Phi z₃ + 1) / δ := by have := P.Phi_nonneg z₃; positivity
      linarith
    have h1 := hFanti self_mem_Ici hzz' hzz'
    simp only at h1
    have e : δ * zz = δ * z₃ + (P.Phi z₃ + 1) := by
      rw [hzz]; field_simp
    have := P.Phi_nonneg zz
    linarith
  · -- Case 2: 1 - dγ₀ ≤ 0
    have hJmono : StrictMono J := by
      refine strictMono_of_hasDerivAt_pos hJ (fun x => ?_)
      have h1 := hpos x
      have : P.Phi x * (r - P.Phi x) < 0 := mul_neg_of_pos_of_neg h1 (by linarith)
      have := mul_neg_of_pos_of_neg (Real.exp_pos (ψ x)) this
      linarith
    have hJle : ∀ z, J z ≤ 0 := by
      intro z₁
      by_contra hc
      push Not at hc
      refine hnomono z₁ (fun z hz => ?_)
      exact (hJsign z (lt_trans hc (hJmono hz))).le
    set δ := -J (-1) with hδ
    have hδpos : 0 < δ := by
      have := hJmono (show (-1 : ℝ) < 0 by norm_num)
      have := hJle 0
      linarith
    set z₃ := min (-1) (min s₀ (-R)) with hz₃
    have hPhi' : ∀ z, z ≤ z₃ → P.Phi' z ≤ -δ := by
      intro z hz
      have hz1 : z ≤ -1 := hz.trans (min_le_left _ _)
      have hJz : J z ≤ J (-1) := hJmono.monotone hz1
      exact hder z δ hδpos (by linarith) (hψbot z (hz.trans (min_le_right _ _)))
    have hFanti : AntitoneOn (fun z => P.Phi z + δ * z) (Iic z₃) := by
      refine antitoneOn_Iic_of (f' := fun z => P.Phi' z + δ * 1)
        (fun z => (P.Phi_deriv z).add ((hasDerivAt_id z).const_mul δ)) (fun x hx => ?_)
      have := hPhi' x hx.le
      linarith
    obtain ⟨B, hB0, hB⟩ := P.Phi_bdd
    set zz := z₃ - (B + 1) / δ with hzz
    have hzz' : zz ≤ z₃ := by
      have : 0 ≤ (B + 1) / δ := by positivity
      linarith
    have h1 := hFanti hzz' self_mem_Iic hzz'
    simp only at h1
    have e : δ * zz = δ * z₃ - (B + 1) := by
      rw [hzz]; field_simp
    have := hB zz
    have := P.Phi_nonneg z₃
    linarith

end GrowingHost
