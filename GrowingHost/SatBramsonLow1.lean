/-
  GrowingHost/SatBramsonLow1.lean

  Lower bound, step 1: a heat-kernel lower bound in the frame ξ = r - 2σ (no logarithmic
  shift), started from Z(·,0) ≥ η on [0, ρ₀].

  With ρ(r) = r^{-(d-1)/2} (so that Δ(ρ W) = ρ (W_rr - c_d W / r²), c_d = (d-1)(d-3)/4) and the
  one-dimensional Dirichlet kernels K(y,s) = y s^{-3/2} e^{-y²/(4s)} (K_s = K_yy), the function
      P(r, σ) = ρ(r) e^{-ξ} a(σ) H(y, s),   H = K(y, s) - K(y, s + b)/4,
      y = ξ - ξ_b,  s = σ + T',  a(σ) = a₀ exp(2N (s^{-1/2} - T'^{-1/2}))
  is a sub-solution of the static equation where it is positive:
      P_σ - ΔP - P + P² = ρ e^{-ξ} H (a' + a c_d / r² + ρ e^{-ξ} a² H) ≤ 0,
  because a'/a = -N s^{-3/2} beats |c_d|/(4 s²) + ρ(ξ_b) e^{-ξ_b} a₀ s^{-3/2}.  It vanishes at
  y = 0 and is ≤ 0 at y = M(s + b) (M² = 14/b), and lies below Z at σ = 0 (it is supported in
  [ξ_b, ρ₀] there).  Comparison (`static_lower_moving`) gives, for 0 ≤ y ≤ 2√s,
      Z(2σ + ξ_b + y, σ) ≥ ρ e^{-(ξ_b + y)} a_∞ K(y, s) / 4.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatBramsonUpper

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatBramson

open GrowingHost.MovingMP GrowingHost.SatRadial GrowingHost.Spread

/-! ### The Dirichlet kernel K(y,s) = y s^{-3/2} e^{-y²/(4s)} -/

def Kf (y s : ℝ) : ℝ := y * Real.exp (-(y ^ 2) / (4 * s)) / (s * Real.sqrt s)
def Ky (y s : ℝ) : ℝ := (1 - y ^ 2 / (2 * s)) * Real.exp (-(y ^ 2) / (4 * s)) / (s * Real.sqrt s)
def Kyy (y s : ℝ) : ℝ :=
  (-(3 * y) / (2 * s) + y ^ 3 / (4 * s ^ 2)) * Real.exp (-(y ^ 2) / (4 * s)) / (s * Real.sqrt s)

lemma Kf_path {Y S : ℝ → ℝ} {Y' S' σ : ℝ} (hY : HasDerivAt Y Y' σ) (hS : HasDerivAt S S' σ)
    (hpos : 0 < S σ) :
    HasDerivAt (fun σ => Kf (Y σ) (S σ)) (Ky (Y σ) (S σ) * Y' + Kyy (Y σ) (S σ) * S') σ := by
  have hE := E_path (c := 4) hY hS (by positivity)
  have hs : HasDerivAt (fun σ => Real.sqrt (S σ)) (S' / (2 * Real.sqrt (S σ))) σ :=
    hS.sqrt hpos.ne'
  have hsp : 0 < Real.sqrt (S σ) := Real.sqrt_pos.2 hpos
  have hden := hS.mul hs
  have h := (hY.mul hE).div hden (mul_pos hpos hsp).ne'
  simp only [Pi.mul_apply] at h
  unfold Kf Ky Kyy
  refine h.congr_deriv ?_
  have hsq : Real.sqrt (S σ) ^ 2 = S σ := Real.sq_sqrt hpos.le
  set q := Real.sqrt (S σ)
  set e := Real.exp (-(Y σ ^ 2) / (4 * S σ))
  rw [← hsq]
  field_simp
  ring

lemma Kf_hasDerivAt_y {y s : ℝ} (hs : 0 < s) : HasDerivAt (fun y => Kf y s) (Ky y s) y := by
  have h := Kf_path (Y := fun y => y) (S := fun _ => s) (hasDerivAt_id y)
    (hasDerivAt_const y s) hs
  simpa using h

lemma Ky_hasDerivAt_y {y s : ℝ} (hs : 0 < s) : HasDerivAt (fun y => Ky y s) (Kyy y s) y := by
  have hE := E_path (c := 4) (hasDerivAt_id y) (hasDerivAt_const y s) (by positivity)
  have hq : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / (2 * s)) (-(2 * y) / (2 * s)) y := by
    have := ((hasDerivAt_pow 2 y).div_const (2 * s)).const_sub 1
    refine this.congr_deriv ?_
    push_cast; ring
  have h := (hq.mul hE).div_const (s * Real.sqrt s)
  unfold Ky Kyy
  refine h.congr_deriv ?_
  simp only [id, mul_zero, zero_div, add_zero]
  have hsp : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  field_simp
  ring

lemma Kf_le {y s : ℝ} (hy : 0 ≤ y) (hs : 0 < s) : Kf y s ≤ y / (s * Real.sqrt s) := by
  unfold Kf
  have hsp : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_of_le_one_right hy
  apply Real.exp_le_one_iff.2
  have : 0 ≤ y ^ 2 / (4 * s) := by positivity
  rw [neg_div]; linarith

lemma Kf_nonneg {y s : ℝ} (hy : 0 ≤ y) (hs : 0 < s) : 0 ≤ Kf y s := by
  unfold Kf
  have hsp : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  positivity

/-! ### H = K(y,s) - K(y,s+b)/4 -/

section H

variable (b : ℝ)

def Hf (y s : ℝ) : ℝ := Kf y s - Kf y (s + b) / 4
def Hy (y s : ℝ) : ℝ := Ky y s - Ky y (s + b) / 4
def Hyy (y s : ℝ) : ℝ := Kyy y s - Kyy y (s + b) / 4

variable {b}

lemma Hf_path {Y S : ℝ → ℝ} {Y' S' σ : ℝ} (hb : 0 ≤ b) (hY : HasDerivAt Y Y' σ)
    (hS : HasDerivAt S S' σ) (hpos : 0 < S σ) :
    HasDerivAt (fun σ => Hf b (Y σ) (S σ)) (Hy b (Y σ) (S σ) * Y' + Hyy b (Y σ) (S σ) * S') σ := by
  have h1 := Kf_path hY hS hpos
  have h2 := Kf_path hY (hS.add_const b) (by linarith)
  have h := h1.sub (h2.div_const 4)
  unfold Hf Hy Hyy
  refine h.congr_deriv ?_
  ring

lemma Hf_hasDerivAt_y {y s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) :
    HasDerivAt (fun y => Hf b y s) (Hy b y s) y := by
  have h := (Kf_hasDerivAt_y (y := y) hs).sub
    ((Kf_hasDerivAt_y (y := y) (s := s + b) (by linarith)).div_const 4)
  exact h

lemma Hy_hasDerivAt_y {y s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) :
    HasDerivAt (fun y => Hy b y s) (Hyy b y s) y := by
  have h := (Ky_hasDerivAt_y (y := y) hs).sub
    ((Ky_hasDerivAt_y (y := y) (s := s + b) (by linarith)).div_const 4)
  exact h

lemma Hf_le {y s : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) (hs : 0 < s) : Hf b y s ≤ y / (s * Real.sqrt s) := by
  have h1 := Kf_le hy hs
  have h2 := Kf_nonneg hy (s := s + b) (by linarith)
  unfold Hf; linarith

end H

/-! ### The sub-solution P₁ -/

section P1

variable (p xb Tp b a0 N : ℝ)

/-- a(σ) = a₀ exp(2N(s^{-1/2} - T'^{-1/2})), s = σ + T'. -/
def af (σ : ℝ) : ℝ := a0 * Real.exp (2 * N * ((Real.sqrt (σ + Tp))⁻¹ - (Real.sqrt Tp)⁻¹))

def Wf (r σ : ℝ) : ℝ :=
  Real.exp (-(r - 2 * σ)) * af Tp a0 N σ * Hf b (r - 2 * σ - xb) (σ + Tp)
def Wr (r σ : ℝ) : ℝ :=
  Real.exp (-(r - 2 * σ)) * af Tp a0 N σ *
    (Hy b (r - 2 * σ - xb) (σ + Tp) - Hf b (r - 2 * σ - xb) (σ + Tp))
def Wrr (r σ : ℝ) : ℝ :=
  Real.exp (-(r - 2 * σ)) * af Tp a0 N σ *
    (Hyy b (r - 2 * σ - xb) (σ + Tp) - 2 * Hy b (r - 2 * σ - xb) (σ + Tp) +
      Hf b (r - 2 * σ - xb) (σ + Tp))
def Wt (r σ : ℝ) : ℝ :=
  Real.exp (-(r - 2 * σ)) * (2 * af Tp a0 N σ * Hf b (r - 2 * σ - xb) (σ + Tp) +
    af Tp a0 N σ * (-(N / ((σ + Tp) * Real.sqrt (σ + Tp)))) * Hf b (r - 2 * σ - xb) (σ + Tp) +
    af Tp a0 N σ * (-2 * Hy b (r - 2 * σ - xb) (σ + Tp) + Hyy b (r - 2 * σ - xb) (σ + Tp)))

def P1 (r σ : ℝ) : ℝ := r ^ p * Wf xb Tp b a0 N r σ
def P1r (r σ : ℝ) : ℝ := p * r ^ (p - 1) * Wf xb Tp b a0 N r σ + r ^ p * Wr xb Tp b a0 N r σ
def P1rr (r σ : ℝ) : ℝ :=
  p * ((p - 1) * r ^ (p - 1 - 1)) * Wf xb Tp b a0 N r σ +
    2 * (p * r ^ (p - 1)) * Wr xb Tp b a0 N r σ + r ^ p * Wrr xb Tp b a0 N r σ
def P1t (r σ : ℝ) : ℝ := r ^ p * Wt xb Tp b a0 N r σ

variable {p xb Tp b a0 N}

lemma af_hasDerivAt {σ : ℝ} (hs : 0 < σ + Tp) :
    HasDerivAt (af Tp a0 N) (af Tp a0 N σ * (-(N / ((σ + Tp) * Real.sqrt (σ + Tp))))) σ := by
  have hsp : 0 < Real.sqrt (σ + Tp) := Real.sqrt_pos.2 hs
  have h1 : HasDerivAt (fun σ => σ + Tp) 1 σ := (hasDerivAt_id σ).add_const Tp
  have h2 := (h1.sqrt hs.ne').inv hsp.ne'
  have h3 := ((h2.sub_const (Real.sqrt Tp)⁻¹).const_mul (2 * N)).exp.const_mul a0
  simp only [Pi.inv_apply] at h3
  unfold af
  refine h3.congr_deriv ?_
  have hsq : Real.sqrt (σ + Tp) ^ 2 = σ + Tp := Real.sq_sqrt hs.le
  set q := Real.sqrt (σ + Tp)
  rw [← hsq]
  field_simp

lemma Wf_hasDerivAt_t (hb : 0 ≤ b) (r : ℝ) {σ : ℝ} (hs : 0 < σ + Tp) :
    HasDerivAt (fun τ => Wf xb Tp b a0 N r τ) (Wt xb Tp b a0 N r σ) σ := by
  have hy : HasDerivAt (fun τ => r - 2 * τ - xb) (-2) σ := by
    have := (((hasDerivAt_id σ).const_mul 2).const_sub r).sub_const xb
    simpa using this
  have h1 : HasDerivAt (fun τ => τ + Tp) 1 σ := (hasDerivAt_id σ).add_const Tp
  have he : HasDerivAt (fun τ => Real.exp (-(r - 2 * τ))) (Real.exp (-(r - 2 * σ)) * 2) σ := by
    have := (((hasDerivAt_id σ).const_mul 2).const_sub r).neg.exp
    simpa using this
  have h := (he.mul (af_hasDerivAt (a0 := a0) (N := N) hs)).mul (Hf_path hb hy h1 hs)
  simp only [Pi.mul_apply] at h
  unfold Wf Wt
  refine h.congr_deriv ?_
  ring

lemma Wf_hasDerivAt_r (hb : 0 ≤ b) (r σ : ℝ) (hs : 0 < σ + Tp) :
    HasDerivAt (fun x => Wf xb Tp b a0 N x σ) (Wr xb Tp b a0 N r σ) r := by
  have hy : HasDerivAt (fun x => x - 2 * σ - xb) 1 r := by
    simpa using ((hasDerivAt_id r).sub_const (2 * σ)).sub_const xb
  have he : HasDerivAt (fun x => Real.exp (-(x - 2 * σ))) (-Real.exp (-(r - 2 * σ))) r := by
    have := ((hasDerivAt_id r).sub_const (2 * σ)).neg.exp
    simpa using this
  have hH := (Hf_hasDerivAt_y (b := b) (y := r - 2 * σ - xb) hb hs).comp r hy
  have h := (he.mul_const (af Tp a0 N σ)).mul hH
  simp only [Function.comp_apply] at h
  unfold Wf Wr
  refine h.congr_deriv ?_
  ring

lemma Wr_hasDerivAt_r (hb : 0 ≤ b) (r σ : ℝ) (hs : 0 < σ + Tp) :
    HasDerivAt (fun x => Wr xb Tp b a0 N x σ) (Wrr xb Tp b a0 N r σ) r := by
  have hy : HasDerivAt (fun x => x - 2 * σ - xb) 1 r := by
    simpa using ((hasDerivAt_id r).sub_const (2 * σ)).sub_const xb
  have he : HasDerivAt (fun x => Real.exp (-(x - 2 * σ))) (-Real.exp (-(r - 2 * σ))) r := by
    have := ((hasDerivAt_id r).sub_const (2 * σ)).neg.exp
    simpa using this
  have hH := (Hf_hasDerivAt_y (b := b) (y := r - 2 * σ - xb) hb hs).comp r hy
  have hH1 := (Hy_hasDerivAt_y (b := b) (y := r - 2 * σ - xb) hb hs).comp r hy
  have h := (he.mul_const (af Tp a0 N σ)).mul (hH1.sub hH)
  simp only [Function.comp_def, Pi.sub_apply] at h
  unfold Wr Wrr
  refine h.congr_deriv ?_
  ring

lemma P1_hasDerivAt_t (hb : 0 ≤ b) (r : ℝ) {σ : ℝ} (hs : 0 < σ + Tp) :
    HasDerivAt (fun τ => P1 p xb Tp b a0 N r τ) (P1t p xb Tp b a0 N r σ) σ :=
  (Wf_hasDerivAt_t hb r hs).const_mul (r ^ p)

lemma P1_hasDerivAt_r (hb : 0 ≤ b) {r : ℝ} (hr : 0 < r) (σ : ℝ) (hs : 0 < σ + Tp) :
    HasDerivAt (fun x => P1 p xb Tp b a0 N x σ) (P1r p xb Tp b a0 N r σ) r := by
  have h1 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hr.ne')
  exact h1.mul (Wf_hasDerivAt_r hb r σ hs)

lemma P1r_hasDerivAt_r (hb : 0 ≤ b) {r : ℝ} (hr : 0 < r) (σ : ℝ) (hs : 0 < σ + Tp) :
    HasDerivAt (fun x => P1r p xb Tp b a0 N x σ) (P1rr p xb Tp b a0 N r σ) r := by
  have h1 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hr.ne')
  have h2 := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hr.ne')).const_mul p
  have h := (h2.mul (Wf_hasDerivAt_r (xb := xb) (a0 := a0) (N := N) hb r σ hs)).add
    (h1.mul (Wr_hasDerivAt_r (xb := xb) (a0 := a0) (N := N) hb r σ hs))
  unfold P1r P1rr
  refine h.congr_deriv ?_
  ring


lemma af_le {Tp a0 N σ : ℝ} (hTp : 0 < Tp) (ha0 : 0 ≤ a0) (hN : 0 ≤ N) (hσ : 0 ≤ σ) :
    af Tp a0 N σ ≤ a0 := by
  unfold af
  have h1 : Real.sqrt Tp ≤ Real.sqrt (σ + Tp) := Real.sqrt_le_sqrt (by linarith)
  have h2 : 0 < Real.sqrt Tp := Real.sqrt_pos.2 hTp
  have h3 : (Real.sqrt (σ + Tp))⁻¹ ≤ (Real.sqrt Tp)⁻¹ := inv_anti₀ h2 h1
  have : Real.exp (2 * N * ((Real.sqrt (σ + Tp))⁻¹ - (Real.sqrt Tp)⁻¹)) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  exact mul_le_of_le_one_right ha0 this

lemma af_ge {Tp a0 N σ : ℝ} (hTp : 0 < Tp) (ha0 : 0 ≤ a0) (hN : 0 ≤ N) (hσ : 0 ≤ σ) :
    a0 * Real.exp (-(2 * N / Real.sqrt Tp)) ≤ af Tp a0 N σ := by
  unfold af
  apply mul_le_mul_of_nonneg_left _ ha0
  apply Real.exp_le_exp.2
  have : 0 ≤ (Real.sqrt (σ + Tp))⁻¹ := by positivity
  have e : 2 * N * ((Real.sqrt (σ + Tp))⁻¹ - (Real.sqrt Tp)⁻¹) =
      2 * N * (Real.sqrt (σ + Tp))⁻¹ - 2 * N / Real.sqrt Tp := by ring
  have : 0 ≤ 2 * N * (Real.sqrt (σ + Tp))⁻¹ := by positivity
  linarith

lemma af_nonneg {Tp a0 N σ : ℝ} (ha0 : 0 ≤ a0) : 0 ≤ af Tp a0 N σ := by
  unfold af; positivity

/-- c_d = (d-1)(d-3)/4 written with D = d - 1. -/
def cD (D : ℝ) : ℝ := D * (D - 2) / 4

/-- **The sub-solution inequality for P₁** (where H > 0). -/
lemma P1_sub {D xb Tp a0 N r σ : ℝ} (hD : 0 ≤ D) (hTp : 0 < Tp) (hxb : 2 * Tp ≤ xb)
    (ha0 : 0 ≤ a0)
    (hN : |cD D| / (4 * Real.sqrt Tp) + xb ^ (-D / 2) * Real.exp (-xb) * a0 ≤ N)
    (hσ : 0 ≤ σ) (hy : 0 ≤ r - 2 * σ - xb) (hH : 0 < Hf Tp (r - 2 * σ - xb) (σ + Tp)) :
    P1t (-D / 2) xb Tp Tp a0 N r σ ≤ P1rr (-D / 2) xb Tp Tp a0 N r σ +
      D / r * P1r (-D / 2) xb Tp Tp a0 N r σ + P1 (-D / 2) xb Tp Tp a0 N r σ -
      P1 (-D / 2) xb Tp Tp a0 N r σ ^ 2 := by
  set p := -D / 2 with hp
  set s := σ + Tp with hs
  have hs0 : 0 < s := by linarith
  set y := r - 2 * σ - xb with hydef
  have hxb0 : 0 < xb := by linarith
  have hr2 : 2 * s ≤ r := by rw [hs]; linarith
  have hr0 : 0 < r := by linarith
  have hxr : xb ≤ r := by linarith
  set e := Real.exp (-(r - 2 * σ)) with he
  set A := af Tp a0 N σ with hA
  set H := Hf Tp y s with hHdef
  set ρ := r ^ p with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hr0 p
  have hρ1 : r ^ (p - 1) = ρ / r := Real.rpow_sub_one hr0.ne' p
  have hρ2 : r ^ (p - 1 - 1) = ρ / r / r := by
    rw [Real.rpow_sub_one hr0.ne', hρ1]
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  set N' := N / (s * Real.sqrt s) with hN'
  -- the identity
  have hid : P1rr p xb Tp Tp a0 N r σ + D / r * P1r p xb Tp Tp a0 N r σ +
      P1 p xb Tp Tp a0 N r σ - P1 p xb Tp Tp a0 N r σ ^ 2 - P1t p xb Tp Tp a0 N r σ =
      ρ * e * H * (A * N' - A * cD D / r ^ 2 - ρ * e * A ^ 2 * H) := by
    unfold P1rr P1r P1 P1t Wf Wr Wrr Wt
    rw [← he, ← hA, ← hs, ← hydef, ← hHdef, hρ1, hρ2, ← hρ, hN', cD, hp]
    field_simp
    ring
  -- the bracket
  have hN0 : 0 ≤ N := by
    have : 0 ≤ |cD D| / (4 * Real.sqrt Tp) := by positivity
    have : 0 ≤ xb ^ (-D / 2) * Real.exp (-xb) * a0 :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hxb0.le _) (Real.exp_pos _).le) ha0
    linarith
  have hA0 : 0 ≤ A := af_nonneg ha0
  have hAa : A ≤ a0 := af_le hTp ha0 hN0 hσ
  have hT1 : A * cD D / r ^ 2 ≤ A * (|cD D| / (4 * Real.sqrt Tp)) / (s * Real.sqrt s) := by
    have hsT : Real.sqrt Tp ≤ Real.sqrt s := Real.sqrt_le_sqrt (by linarith)
    have hTp' : 0 < Real.sqrt Tp := Real.sqrt_pos.2 hTp
    have h1 : cD D ≤ |cD D| := le_abs_self _
    have h2 : 4 * Real.sqrt Tp * (s * Real.sqrt s) ≤ r ^ 2 := by
      have : s = Real.sqrt s * Real.sqrt s := (Real.mul_self_sqrt hs0.le).symm
      have h3 : Real.sqrt Tp * (s * Real.sqrt s) ≤ s * s := by
        calc Real.sqrt Tp * (s * Real.sqrt s) = s * (Real.sqrt Tp * Real.sqrt s) := by ring
          _ ≤ s * (Real.sqrt s * Real.sqrt s) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsT hss.le) hs0.le
          _ = s * s := by rw [← this]
      nlinarith
    rw [mul_div_assoc, mul_div_assoc, div_div]
    apply mul_le_mul_of_nonneg_left _ hA0
    calc cD D / r ^ 2 ≤ |cD D| / r ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ |cD D| / (4 * Real.sqrt Tp * (s * Real.sqrt s)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h2
  have hT2 : ρ * e * A ^ 2 * H ≤ A * (xb ^ (-D / 2) * Real.exp (-xb) * a0) / (s * Real.sqrt s) := by
    have hρb : ρ ≤ xb ^ (-D / 2) := Real.rpow_le_rpow_of_nonpos hxb0 hxr (by linarith)
    have he2 : e = Real.exp (-xb) * Real.exp (-y) := by
      rw [he, ← Real.exp_add]; congr 1; rw [hydef]; ring
    have hHle : H ≤ y / (s * Real.sqrt s) := Hf_le hTp.le hy hs0
    have hey : Real.exp (-y) * y ≤ 1 := by
      have h1 := Real.add_one_le_exp y
      have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      have : Real.exp (-y) * y ≤ Real.exp (-y) * Real.exp y :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      linarith
    have hH0 : 0 ≤ H := hH.le
    calc ρ * e * A ^ 2 * H ≤ xb ^ (-D / 2) * e * (A * a0) * H := by
          have : A ^ 2 ≤ A * a0 := by nlinarith
          apply mul_le_mul_of_nonneg_right _ hH0
          apply mul_le_mul (mul_le_mul_of_nonneg_right hρb (Real.exp_pos _).le) this
            (by positivity) (by positivity)
      _ ≤ xb ^ (-D / 2) * e * (A * a0) * (y / (s * Real.sqrt s)) :=
          mul_le_mul_of_nonneg_left hHle (by positivity)
      _ = xb ^ (-D / 2) * Real.exp (-xb) * (A * a0) * (Real.exp (-y) * y) / (s * Real.sqrt s) := by
          rw [he2]; ring
      _ ≤ xb ^ (-D / 2) * Real.exp (-xb) * (A * a0) * 1 / (s * Real.sqrt s) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hey (by positivity)
      _ = A * (xb ^ (-D / 2) * Real.exp (-xb) * a0) / (s * Real.sqrt s) := by ring
  have hT3 : A * (|cD D| / (4 * Real.sqrt Tp)) / (s * Real.sqrt s) +
      A * (xb ^ (-D / 2) * Real.exp (-xb) * a0) / (s * Real.sqrt s) ≤ A * N' := by
    rw [hN', ← add_div, ← mul_add, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hA0
    exact div_le_div_of_nonneg_right hN (by positivity)
  have hbr : 0 ≤ A * N' - A * cD D / r ^ 2 - ρ * e * A ^ 2 * H := by linarith
  have he0 : 0 ≤ e := by rw [he]; exact (Real.exp_pos _).le
  have := mul_nonneg (mul_nonneg (mul_nonneg hρ0.le he0) hH.le) hbr
  linarith

end P1

/-! ### Kernel facts for the comparison -/

lemma exp_four_gt : (12:ℝ) < Real.exp 4 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h0 : (0:ℝ) ≤ 2.7182818283 := by norm_num
  have : (2.7182818283:ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ h0 h.le 4
  nlinarith

lemma Kf_pos {y s : ℝ} (hy : 0 < y) (hs : 0 < s) : 0 < Kf y s := by
  unfold Kf
  have hsp : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  positivity

/-- At y = (4/√b)(s+b), s ≥ b > 0, the difference H is non-positive. -/
lemma Hf_right {b s : ℝ} (hb : 0 < b) (hs : b ≤ s) :
    Hf b (4 / Real.sqrt b * (s + b)) s ≤ 0 := by
  have hs0 : 0 < s := by linarith
  have hsb : 0 < s + b := by linarith
  set y := 4 / Real.sqrt b * (s + b) with hy
  have hbq : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hy0 : 0 < y := by positivity
  have hy2 : y ^ 2 = 16 * (s + b) ^ 2 / b := by
    rw [hy, mul_pow, div_pow, Real.sq_sqrt hb.le]; ring
  set E1 := Real.exp (-(y ^ 2) / (4 * s))
  set E2 := Real.exp (-(y ^ 2) / (4 * (s + b)))
  have hE : E1 * Real.exp 4 ≤ E2 := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [hy2]
    have : 4 ≤ 4 * (s + b) / s := by rw [le_div_iff₀ hs0]; linarith
    have e : -(16 * (s + b) ^ 2 / b) / (4 * (s + b)) - (-(16 * (s + b) ^ 2 / b) / (4 * s) + 4) =
        4 * (s + b) / s - 4 := by field_simp; ring
    linarith
  have hE12 : 12 * E1 ≤ E2 := by
    have := exp_four_gt
    have hE1 : 0 < E1 := Real.exp_pos _
    nlinarith
  have hsq : Real.sqrt (s + b) ≤ 3 / 2 * Real.sqrt s := by
    rw [show 3 / 2 * Real.sqrt s = Real.sqrt (9 / 4 * s) by
      rw [Real.sqrt_mul (by norm_num), show (9:ℝ) / 4 = (3 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsp : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hsbp : 0 < Real.sqrt (s + b) := Real.sqrt_pos.2 hsb
  have hden : (s + b) * Real.sqrt (s + b) ≤ 3 * (s * Real.sqrt s) := by
    have h1 : s + b ≤ 2 * s := by linarith
    calc (s + b) * Real.sqrt (s + b) ≤ (2 * s) * (3 / 2 * Real.sqrt s) :=
          mul_le_mul h1 hsq hsbp.le (by linarith)
      _ = 3 * (s * Real.sqrt s) := by ring
  unfold Hf Kf
  have hE1 : 0 < E1 := Real.exp_pos _
  have hA : 0 < s * Real.sqrt s := mul_pos hs0 hsp
  have hB : 0 < (s + b) * Real.sqrt (s + b) := mul_pos hsb hsbp
  have key : y * E1 / (s * Real.sqrt s) ≤ y * E2 / ((s + b) * Real.sqrt (s + b)) / 4 := by
    rw [div_div, div_le_div_iff₀ hA (by positivity)]
    calc y * E1 * ((s + b) * Real.sqrt (s + b) * 4)
        ≤ y * E1 * (3 * (s * Real.sqrt s) * 4) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = y * (12 * E1) * (s * Real.sqrt s) := by ring
      _ ≤ y * E2 * (s * Real.sqrt s) := by
          apply mul_le_mul_of_nonneg_right _ hA.le
          exact mul_le_mul_of_nonneg_left hE12 hy0.le
  linarith

/-- H ≥ K/4 for 0 ≤ y ≤ 2√s. -/
lemma Hf_lower {b y s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (hy : 0 ≤ y) (hy2 : y ≤ 2 * Real.sqrt s) :
    Kf y s / 4 ≤ Hf b y s := by
  have hsb : 0 < s + b := by linarith
  have hsp : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hsbp : 0 < Real.sqrt (s + b) := Real.sqrt_pos.2 hsb
  have hysq : y ^ 2 ≤ 4 * s := by
    have := pow_le_pow_left₀ hy hy2 2
    rw [mul_pow, Real.sq_sqrt hs.le] at this; linarith
  set E1 := Real.exp (-(y ^ 2) / (4 * s))
  set E2 := Real.exp (-(y ^ 2) / (4 * (s + b)))
  have hE : E2 ≤ 3 * E1 := by
    have h1 : E2 ≤ Real.exp 1 * E1 := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have : y ^ 2 / (4 * s) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have : 0 ≤ y ^ 2 / (4 * (s + b)) := by positivity
      rw [neg_div, neg_div]; linarith
    have := Real.exp_one_lt_d9
    have : 0 < E1 := Real.exp_pos _
    nlinarith
  have hden : s * Real.sqrt s ≤ (s + b) * Real.sqrt (s + b) :=
    mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) hsp.le hsb.le
  have hK2 : Kf y (s + b) ≤ 3 * Kf y s := by
    unfold Kf
    have hE2 : 0 ≤ y * E2 := mul_nonneg hy (Real.exp_pos _).le
    calc y * E2 / ((s + b) * Real.sqrt (s + b)) ≤ y * E2 / (s * Real.sqrt s) :=
          div_le_div_of_nonneg_left hE2 (by positivity) hden
      _ ≤ y * (3 * E1) / (s * Real.sqrt s) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE hy) (by positivity)
      _ = 3 * (y * E1 / (s * Real.sqrt s)) := by ring
  unfold Hf; linarith

/-! ### The comparison (T' = b = 1, ξ_b = 2) -/

lemma P1_contOn (p a0 N : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => P1 p 2 1 1 a0 N q.1 q.2) (Ioi 0 ×ˢ Ici 0) := by
  intro q hq
  have h1 : q.1 ≠ 0 := (show (0:ℝ) < q.1 from hq.1).ne'
  have hq2 : (0:ℝ) ≤ q.2 := hq.2
  have h2 : q.2 + 1 ≠ 0 := by positivity
  have h3 : q.2 + 1 + 1 ≠ 0 := by positivity
  have h4 : Real.sqrt (q.2 + 1) ≠ 0 := by positivity
  have h5 : Real.sqrt (q.2 + 1 + 1) ≠ 0 := by positivity
  have h6 : (q.2 + 1) * Real.sqrt (q.2 + 1) ≠ 0 := by positivity
  have h7 : (q.2 + 1 + 1) * Real.sqrt (q.2 + 1 + 1) ≠ 0 := by positivity
  have h8 : 4 * (q.2 + 1) ≠ 0 := by positivity
  have h9 : 4 * (q.2 + 1 + 1) ≠ 0 := by positivity
  have h10 : Real.sqrt 1 ≠ 0 := by positivity
  have hr : ContinuousAt (fun q : ℝ × ℝ => q.1 ^ p) q :=
    (Real.continuousAt_rpow_const _ _ (Or.inl h1)).comp continuousAt_fst
  refine ContinuousAt.continuousWithinAt ?_
  have hW : ContinuousAt (fun q : ℝ × ℝ => Wf 2 1 1 a0 N q.1 q.2) q := by
    unfold Wf af Hf Kf
    fun_prop (disch := assumption)
  exact hr.mul hW


lemma P1_nonpos_of {p a0 N r τ : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a0)
    (hH : Hf 1 (r - 2 * τ - 2) (τ + 1) ≤ 0) : P1 p 2 1 1 a0 N r τ ≤ 0 := by
  unfold P1 Wf
  have h1 : 0 < r ^ p := Real.rpow_pos_of_pos hr p
  have h2 : 0 ≤ af 1 a0 N τ := af_nonneg ha0
  have h3 : 0 ≤ Real.exp (-(r - 2 * τ)) * af 1 a0 N τ := by positivity
  exact mul_nonpos_of_nonneg_of_nonpos h1.le (mul_nonpos_of_nonneg_of_nonpos h3 hH)

/-- **Step L1: heat-kernel lower bound in the frame r - 2σ.** If Z(·, σ₁) ≥ η₁ on [2, 10],
then for σ ≥ σ₁, s = σ - σ₁ + 1, 0 ≤ y ≤ 2√s:
  Z(2(σ - σ₁) + 2 + y, σ) ≥ a · r^{-(d-1)/2} e^{-(2+y)} K(y, s). -/
theorem low1_bound {d : ℕ} (hd : 0 < d) (Z : FKPPSol L1 d)
    (hZc : ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0))
    {σ1 η1 : ℝ} (hσ1 : 0 ≤ σ1) (hη1 : 0 < η1)
    (hpos : ∀ r ∈ Icc (2:ℝ) 10, η1 ≤ Z.uHat r σ1) :
    ∃ a > 0, ∀ σ ≥ σ1, ∀ y, 0 ≤ y → y ≤ 2 * Real.sqrt (σ - σ1 + 1) →
      a * (2 * (σ - σ1) + 2 + y) ^ (-((d : ℝ) - 1) / 2) * Real.exp (-(2 + y)) *
        Kf y (σ - σ1 + 1) ≤ Z.uHat (2 * (σ - σ1) + 2 + y) σ := by
  set D := (d : ℝ) - 1 with hDdef
  have hD : 0 ≤ D := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set p := -D / 2 with hp
  have hp0 : p ≤ 0 := by rw [hp]; linarith
  set a0 := η1 / 8 with ha0
  have ha0p : 0 < a0 := by positivity
  set N := |cD D| / (4 * Real.sqrt 1) + (2:ℝ) ^ (-D / 2) * Real.exp (-2) * a0 with hN
  have hN0 : 0 ≤ N := by
    have : 0 ≤ (2:ℝ) ^ (-D / 2) := Real.rpow_nonneg (by norm_num) _
    positivity
  have hsq1 : Real.sqrt 1 = 1 := Real.sqrt_one
  refine ⟨a0 * Real.exp (-(2 * N / Real.sqrt 1)) / 4, by positivity, ?_⟩
  intro σ hσ y hy0 hy2
  set τ := σ - σ1 with hτ
  have hτ0 : 0 ≤ τ := by rw [hτ]; linarith
  set s := τ + 1 with hs
  have hs0 : 0 < s := by linarith
  -- the comparison on [σ₁, σ]
  set α : ℝ → ℝ := fun t => 2 * (t - σ1) + 2 with hα
  set β : ℝ → ℝ := fun t => 2 * (t - σ1) + 2 + 4 / Real.sqrt 1 * (t - σ1 + 1 + 1) with hβ
  set P : ℝ → ℝ → ℝ := fun r t => P1 p 2 1 1 a0 N r (t - σ1) with hP
  have hαpos : ∀ t ∈ Icc σ1 σ, 0 < α t := fun t ht => by
    simp only [hα]; linarith [ht.1]
  have hαβ : ∀ t ∈ Icc σ1 σ, α t ≤ β t := fun t ht => by
    simp only [hα, hβ, hsq1]; linarith [ht.1]
  have hαc : ContinuousOn α (Icc σ1 σ) := by
    simp only [hα]; fun_prop
  have hβc : ContinuousOn β (Icc σ1 σ) := by
    simp only [hβ]; fun_prop
  have hPc : ContinuousOn (fun q : ℝ × ℝ => P q.1 q.2) (Dom σ1 σ α β) := by
    have h := P1_contOn p a0 N
    have hm : Set.MapsTo (fun q : ℝ × ℝ => (q.1, q.2 - σ1)) (Dom σ1 σ α β) (Ioi 0 ×ˢ Ici 0) := by
      intro q hq
      exact ⟨(hαpos q.2 hq.1).trans_le hq.2.1, by simp only [mem_Ici]; linarith [hq.1.1]⟩
    exact h.comp (continuousOn_fst.prodMk (continuousOn_snd.sub continuousOn_const)) hm
  have hpos' : ∀ t ∈ Ioc σ1 σ, ∀ r ∈ Ioo (α t) (β t), 0 < r ∧ 0 < t - σ1 + 1 := fun t ht r hr =>
    ⟨(hαpos t ⟨ht.1.le, ht.2⟩).trans hr.1, by linarith [ht.1]⟩
  have key := static_lower_moving Z hZc hσ1 hσ hαβ hαc hβc hαpos (P := P)
    (Pt := fun r t => P1t p 2 1 1 a0 N r (t - σ1))
    (Pr := fun r t => P1r p 2 1 1 a0 N r (t - σ1))
    (Prr := fun r t => P1rr p 2 1 1 a0 N r (t - σ1)) hPc
    (fun t ht r hr => by
      have h := P1_hasDerivAt_t (p := p) (xb := 2) (a0 := a0) (N := N) zero_le_one r
        (σ := t - σ1) (hpos' t ht r hr).2
      exact h.comp_sub_const t σ1)
    (fun t ht r hr => P1_hasDerivAt_r zero_le_one (hpos' t ht r hr).1 _ (hpos' t ht r hr).2)
    (fun t ht r hr => P1r_hasDerivAt_r zero_le_one (hpos' t ht r hr).1 _ (hpos' t ht r hr).2)
    (fun t ht r hr hlt => by
      have hr0 := (hpos' t ht r hr).1
      have ht0 : 0 ≤ t - σ1 := by linarith [ht.1]
      have hy : 0 ≤ r - 2 * (t - σ1) - 2 := by
        have := hr.1; simp only [hα] at this; linarith
      by_cases hH : 0 < Hf 1 (r - 2 * (t - σ1) - 2) (t - σ1 + 1)
      · have hN' : |cD D| / (4 * Real.sqrt 1) + 2 ^ (-D / 2) * Real.exp (-2) * a0 ≤ N := le_rfl
        exact P1_sub hD one_pos (by norm_num) ha0p.le hN' ht0 hy hH
      · exfalso
        push Not at hH
        have := P1_nonpos_of (p := p) (N := N) hr0 ha0p.le hH
        have := Z.nonneg r hr0.le t (by linarith [ht.1])
        simp only [hP] at hlt
        linarith)
    (fun t ht => by
      have hr0 := hαpos t ht
      have h0 : P (α t) t = 0 := by
        simp only [hP, hα, P1, Wf, Hf, Kf]
        ring_nf
      rw [h0]; exact Z.nonneg _ hr0.le t (by linarith [ht.1]))
    (fun t ht => by
      have hr0 : 0 < β t := (hαpos t ht).trans_le (hαβ t ht)
      have hH : Hf 1 (β t - 2 * (t - σ1) - 2) (t - σ1 + 1) ≤ 0 := by
        have h := Hf_right (b := 1) (s := t - σ1 + 1) one_pos (by linarith [ht.1])
        have e : β t - 2 * (t - σ1) - 2 = 4 / Real.sqrt 1 * (t - σ1 + 1 + 1) := by
          simp only [hβ]; ring
        rw [e]; exact h
      have := P1_nonpos_of (p := p) (N := N) hr0 ha0p.le hH
      have := Z.nonneg _ hr0.le t (by linarith [ht.1])
      simp only [hP]; linarith)
    (fun r hr => by
      have hα0 : α σ1 = 2 := by simp only [hα]; ring
      have hβ0 : β σ1 = 10 := by simp only [hβ, hsq1]; ring
      rw [hα0, hβ0] at hr
      have hZ := hpos r hr
      have hr0 : 0 < r := by linarith [hr.1]
      have e : P r σ1 = r ^ p * (Real.exp (-r) * af 1 a0 N 0 * Hf 1 (r - 2) 1) := by
        simp only [hP, P1, Wf, sub_self]; ring_nf
      rw [e]
      have h1 : r ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hr.1]) hp0
      have h1' : 0 < r ^ p := Real.rpow_pos_of_pos hr0 p
      have h2 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h3 : af 1 a0 N 0 ≤ a0 := af_le one_pos ha0p.le hN0 le_rfl
      have h3' : 0 ≤ af 1 a0 N 0 := af_nonneg ha0p.le
      have h4 : Hf 1 (r - 2) 1 ≤ (r - 2) / (1 * Real.sqrt 1) :=
        Hf_le zero_le_one (by linarith [hr.1]) one_pos
      rw [hsq1, mul_one, div_one] at h4
      have h5 : Real.exp (-r) * af 1 a0 N 0 ≤ a0 := by
        have := mul_le_mul h2 h3 h3' zero_le_one
        linarith
      have h6 : Real.exp (-r) * af 1 a0 N 0 * Hf 1 (r - 2) 1 ≤ a0 * 8 := by
        rcases le_or_gt (Hf 1 (r - 2) 1) 0 with hH | hH
        · have : Real.exp (-r) * af 1 a0 N 0 * Hf 1 (r - 2) 1 ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hH
          linarith
        · calc Real.exp (-r) * af 1 a0 N 0 * Hf 1 (r - 2) 1
              ≤ a0 * (r - 2) := mul_le_mul h5 h4 hH.le ha0p.le
            _ ≤ a0 * 8 := mul_le_mul_of_nonneg_left (by linarith [hr.2]) ha0p.le
      have h7 : r ^ p * (Real.exp (-r) * af 1 a0 N 0 * Hf 1 (r - 2) 1) ≤ a0 * 8 := by
        rcases le_or_gt (Real.exp (-r) * af 1 a0 N 0 * Hf 1 (r - 2) 1) 0 with hH | hH
        · have := mul_nonpos_of_nonneg_of_nonpos h1'.le hH
          linarith
        · calc r ^ p * (Real.exp (-r) * af 1 a0 N 0 * Hf 1 (r - 2) 1)
              ≤ 1 * (a0 * 8) := mul_le_mul h1 h6 hH.le zero_le_one
            _ = a0 * 8 := one_mul _
      rw [ha0] at h7; linarith)
  -- evaluate at (2τ + 2 + y, σ)
  have hmem : 2 * (σ - σ1) + 2 + y ∈ Icc (α σ) (β σ) := by
    refine ⟨by simp only [hα]; linarith, ?_⟩
    have hsqs : Real.sqrt s ≤ s + 1 := by
      have := Real.sqrt_le_sqrt (show s ≤ (s + 1) ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    simp only [hβ, hsq1]
    rw [hs, hτ] at hsqs
    linarith
  have hk := key σ ⟨hσ, le_rfl⟩ _ hmem
  refine le_trans ?_ hk
  simp only [hP, P1, Wf]
  have e1 : 2 * (σ - σ1) + 2 + y - 2 * (σ - σ1) - 2 = y := by ring
  have e2 : -(2 * (σ - σ1) + 2 + y - 2 * (σ - σ1)) = -(2 + y) := by ring
  rw [e1, e2]
  set r := 2 * (σ - σ1) + 2 + y with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hρ : 0 < r ^ p := Real.rpow_pos_of_pos hr0 p
  have hA := af_ge (Tp := 1) (a0 := a0) one_pos ha0p.le hN0 (σ := σ - σ1) (by linarith)
  have hH := Hf_lower (b := 1) zero_le_one hs0 hy0 hy2
  have hK0 := Kf_nonneg hy0 hs0
  have hE := Real.exp_pos (-(2 + y))
  calc a0 * Real.exp (-(2 * N / Real.sqrt 1)) / 4 * r ^ p * Real.exp (-(2 + y)) *
        Kf y (σ - σ1 + 1)
      = r ^ p * (Real.exp (-(2 + y)) * (a0 * Real.exp (-(2 * N / Real.sqrt 1))) *
          (Kf y (σ - σ1 + 1) / 4)) := by ring
    _ ≤ r ^ p * (Real.exp (-(2 + y)) * af 1 a0 N (σ - σ1) * Hf 1 y (σ - σ1 + 1)) := by
      apply mul_le_mul_of_nonneg_left _ hρ.le
      apply mul_le_mul (mul_le_mul_of_nonneg_left hA hE.le) hH (by positivity)
        (mul_nonneg hE.le (af_nonneg ha0p.le))

end GrowingHost.SatBramson
