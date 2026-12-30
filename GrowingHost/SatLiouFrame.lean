/-
  GrowingHost/SatLiouFrame.lean

  Liouville lemma, part B7: uniform asymptotic slope of an entire Fisher–KPP solution U with
  bounded U_s, U_z, 0 ≤ U ≤ 1 and the two-sided tail k₋ y e^{-y} ≤ U(s,2s+y) ≤ k₊(1+y)e^{-y}
  (y ≥ y₁):  there is α > 0 with  e^y U(s,2s+y) / y → α  uniformly in s.

  Moving frame: w(s,y) = e^y U(s,2s+y) solves w_s = w_yy - e^y U²; with Y ≥ max(y₁,0) and
  b(s) = w(s,Y), the function ω(s,x) = w(s,Y+x) - b(s)e^{-x} satisfies the hypotheses of
  `GreenData` (ω(s,0) = 0, |ω| ≤ C(1+x), |ω_x| ≤ Ceˣ, |ω_s - ω_xx| ≤ Ce^{-x/2}), so
  `GreenData.slope` applies.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatLiouAlpha
import GrowingHost.SatLiouMin

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatLiou

/-- Derivative along the characteristic τ ↦ (τ, 2τ + c) (continuous partial derivatives). -/
lemma hasDerivAt_diag {U : ℝ → ℝ → ℝ} (S : KSol U)
    (hcz : Continuous (fun p : ℝ × ℝ => S.Uz p.1 p.2)) (s c : ℝ) :
    HasDerivAt (fun τ => U τ (2 * τ + c)) (S.Us s (2 * s + c) + 2 * S.Uz s (2 * s + c)) s := by
  set z0 := 2 * s + c with hz0
  have hB : HasDerivAt (fun τ => U τ z0) (S.Us s z0) s := S.hs s z0
  have hA : HasDerivAt (fun τ => U τ (2 * τ + c) - U τ z0) (2 * S.Uz s z0) s := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont := hcz.continuousAt (x := (s, z0))
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hδc⟩ := hcont (ε / 2) (by positivity)
    have hball : Ioo (s - δ / 4) (s + δ / 4) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hball] with τ hτ
    have hτs : |τ - s| < δ / 4 := by rw [abs_lt]; constructor <;> linarith [hτ.1, hτ.2]
    set g : ℝ → ℝ := fun x => U τ x - S.Uz s z0 * x with hg
    have hgd : ∀ x ∈ uIcc z0 (2 * τ + c), HasDerivWithinAt g (S.Uz τ x - S.Uz s z0)
        (uIcc z0 (2 * τ + c)) x := by
      intro x _
      exact ((S.hz τ x).sub ((hasDerivAt_id' x).const_mul (S.Uz s z0))).hasDerivWithinAt.congr_deriv
        (by ring)
    have hgb : ∀ x ∈ uIcc z0 (2 * τ + c), ‖S.Uz τ x - S.Uz s z0‖ ≤ ε / 2 := by
      intro x hx
      have hx' : |x - z0| ≤ |2 * τ + c - z0| := by
        rcases le_total z0 (2 * τ + c) with h | h
        · rw [uIcc_of_le h] at hx
          rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]; linarith [hx.2]
        · rw [uIcc_of_ge h] at hx
          rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]; linarith [hx.1]
      have h2 : |2 * τ + c - z0| = 2 * |τ - s| := by
        rw [hz0, show 2 * τ + c - (2 * s + c) = 2 * (τ - s) by ring, abs_mul]; norm_num
      have hd : dist (τ, x) (s, z0) < δ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        constructor <;> linarith
      have := hδc hd
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]; exact this.le
    have hmv := (convex_uIcc z0 (2 * τ + c)).norm_image_sub_le_of_norm_hasDerivWithin_le hgd hgb
      left_mem_uIcc right_mem_uIcc
    simp only [hg, Real.norm_eq_abs] at hmv ⊢
    have e : U τ (2 * τ + c) - U τ z0 - (U s (2 * s + c) - U s z0) - (τ - s) • (2 * S.Uz s z0) =
        U τ (2 * τ + c) - S.Uz s z0 * (2 * τ + c) - (U τ z0 - S.Uz s z0 * z0) := by
      rw [smul_eq_mul, hz0]; ring
    rw [e]
    have h2 : |2 * τ + c - z0| = 2 * |τ - s| := by
      rw [hz0, show 2 * τ + c - (2 * s + c) = 2 * (τ - s) by ring, abs_mul]; norm_num
    rw [h2] at hmv
    linarith
  have := hA.add hB
  refine this.congr_deriv (by ring) |>.congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun τ => by rw [Pi.add_apply]; ring

/-- w(s,y) = e^y U(s, 2s + y). -/
def wU (U : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ := Real.exp y * U s (2 * s + y)

/-- Hypotheses on U used for the slope. -/
structure SlopeHyp (U : ℝ → ℝ → ℝ) extends KSol U where
  M : ℝ
  hM : ∀ s z, |Us s z| ≤ M ∧ |Uz s z| ≤ M
  cont_s : Continuous (fun p : ℝ × ℝ => Us p.1 p.2)
  cont_z : Continuous (fun p : ℝ × ℝ => Uz p.1 p.2)
  cont_zz : Continuous (fun p : ℝ × ℝ => Uzz p.1 p.2)
  h01 : ∀ s z, 0 ≤ U s z ∧ U s z ≤ 1
  km : ℝ
  kp : ℝ
  y1 : ℝ
  hkm : 0 < km
  htail : ∀ s, ∀ y ≥ y1, km * y * Real.exp (-y) ≤ U s (2 * s + y) ∧
    U s (2 * s + y) ≤ kp * (1 + y) * Real.exp (-y)

namespace SlopeHyp

variable {U : ℝ → ℝ → ℝ} (H : SlopeHyp U)
include H

/-- Tail start. -/
def Y : ℝ := max H.y1 0

lemma Y_nonneg : 0 ≤ H.Y := le_max_right _ _
lemma y1_le_Y : H.y1 ≤ H.Y := le_max_left _ _

lemma kp_nonneg : 0 ≤ H.kp := by
  have h := (H.htail 0 H.Y H.y1_le_Y).2
  have h0 := (H.h01 0 (2 * 0 + H.Y)).1
  have : 0 < (1 + H.Y) * Real.exp (-H.Y) := by have := H.Y_nonneg; positivity
  by_contra hk
  push Not at hk
  nlinarith

lemma w_le {s y : ℝ} (hy : H.y1 ≤ y) : wU U s y ≤ H.kp * (1 + y) := by
  have h := (H.htail s y hy).2
  unfold wU
  have e : Real.exp y * (H.kp * (1 + y) * Real.exp (-y)) = H.kp * (1 + y) := by
    rw [mul_comm, mul_assoc, ← Real.exp_add]; simp
  calc Real.exp y * U s (2 * s + y) ≤ Real.exp y * (H.kp * (1 + y) * Real.exp (-y)) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := e

lemma w_ge {s y : ℝ} (hy : H.y1 ≤ y) : H.km * y ≤ wU U s y := by
  have h := (H.htail s y hy).1
  unfold wU
  have e : Real.exp y * (H.km * y * Real.exp (-y)) = H.km * y := by
    rw [mul_comm, mul_assoc, ← Real.exp_add]; simp
  calc H.km * y = Real.exp y * (H.km * y * Real.exp (-y)) := e.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

lemma w_nonneg (s y : ℝ) : 0 ≤ wU U s y := mul_nonneg (Real.exp_pos _).le (H.h01 _ _).1

/-- ω(s,x) = w(s,Y+x) - w(s,Y) e^{-x}. -/
def om (s x : ℝ) : ℝ := wU U s (H.Y + x) - wU U s H.Y * Real.exp (-x)

def wS (s y : ℝ) : ℝ := Real.exp y * (H.Us s (2 * s + y) + 2 * H.Uz s (2 * s + y))
def wY (s y : ℝ) : ℝ := Real.exp y * (U s (2 * s + y) + H.Uz s (2 * s + y))
def wYY (s y : ℝ) : ℝ :=
  Real.exp y * (U s (2 * s + y) + 2 * H.Uz s (2 * s + y) + H.Uzz s (2 * s + y))

def omS (s x : ℝ) : ℝ := H.wS s (H.Y + x) - H.wS s H.Y * Real.exp (-x)
def omX (s x : ℝ) : ℝ := H.wY s (H.Y + x) + wU U s H.Y * Real.exp (-x)
def omXX (s x : ℝ) : ℝ := H.wYY s (H.Y + x) - wU U s H.Y * Real.exp (-x)

lemma hasDerivAt_w_s (s y : ℝ) : HasDerivAt (fun τ => wU U τ y) (H.wS s y) s := by
  have := (hasDerivAt_diag H.toKSol H.cont_z s y).const_mul (Real.exp y)
  exact this

lemma hasDerivAt_w_y (s y : ℝ) : HasDerivAt (fun y' => wU U s y') (H.wY s y) y := by
  have h1 : HasDerivAt (fun y' => U s (2 * s + y')) (H.Uz s (2 * s + y)) y := by
    exact ((H.hz s (2 * s + y)).comp y ((hasDerivAt_id' y).const_add (2 * s))).congr_deriv
      (mul_one _)
  have := (Real.hasDerivAt_exp y).mul h1
  unfold wU wY
  exact this.congr_deriv (by ring)

lemma hasDerivAt_wY_y (s y : ℝ) : HasDerivAt (fun y' => H.wY s y') (H.wYY s y) y := by
  have h1 : HasDerivAt (fun y' => U s (2 * s + y')) (H.Uz s (2 * s + y)) y := by
    exact ((H.hz s (2 * s + y)).comp y ((hasDerivAt_id' y).const_add (2 * s))).congr_deriv
      (mul_one _)
  have h2 : HasDerivAt (fun y' => H.Uz s (2 * s + y')) (H.Uzz s (2 * s + y)) y := by
    exact ((H.hzz s (2 * s + y)).comp y ((hasDerivAt_id' y).const_add (2 * s))).congr_deriv
      (mul_one _)
  have := (Real.hasDerivAt_exp y).mul (h1.add h2)
  unfold wY wYY
  exact this.congr_deriv (by simp only [Pi.add_apply]; ring)

lemma cont_w : Continuous (fun p : ℝ × ℝ => wU U p.1 p.2) := by
  unfold wU
  exact (Real.continuous_exp.comp continuous_snd).mul
    (H.cont.comp (f := fun p : ℝ × ℝ => (p.1, 2 * p.1 + p.2)) (by fun_prop))

omit H in
lemma comp_diag {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => f p.1 (2 * p.1 + p.2)) :=
  hf.comp (f := fun p : ℝ × ℝ => (p.1, 2 * p.1 + p.2)) (by fun_prop)

lemma cont_wS : Continuous (fun p : ℝ × ℝ => H.wS p.1 p.2) := by
  unfold wS
  exact (Real.continuous_exp.comp continuous_snd).mul
    ((comp_diag H.cont_s).add (continuous_const.mul (comp_diag H.cont_z)))

lemma cont_wY : Continuous (fun p : ℝ × ℝ => H.wY p.1 p.2) := by
  unfold wY
  exact (Real.continuous_exp.comp continuous_snd).mul ((comp_diag H.cont).add (comp_diag H.cont_z))

lemma cont_wYY : Continuous (fun p : ℝ × ℝ => H.wYY p.1 p.2) := by
  unfold wYY
  exact (Real.continuous_exp.comp continuous_snd).mul
    (((comp_diag H.cont).add (continuous_const.mul (comp_diag H.cont_z))).add
      (comp_diag H.cont_zz))

omit H in
lemma shiftY {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (Y : ℝ) :
    Continuous (fun p : ℝ × ℝ => f p.1 (Y + p.2)) :=
  hf.comp (f := fun p : ℝ × ℝ => (p.1, Y + p.2)) (by fun_prop)

omit H in
lemma atY {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (Y : ℝ) :
    Continuous (fun p : ℝ × ℝ => f p.1 Y) :=
  hf.comp (f := fun p : ℝ × ℝ => (p.1, Y)) (by fun_prop)

/-- The constant of the `GreenData`. -/
def Cg : ℝ := 8 * H.kp ^ 2 * Real.exp ((1 + H.Y) / 2) + 3 * |H.M| * Real.exp H.Y +
  3 * H.kp * (1 + H.Y) + Real.exp H.Y * (1 + |H.M|) + 1

lemma Cg_nonneg : 0 ≤ H.Cg := by
  have := H.kp_nonneg; have := H.Y_nonneg
  unfold Cg; positivity

lemma wS_bound (s y : ℝ) : |H.wS s y| ≤ 3 * |H.M| * Real.exp y := by
  unfold wS
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := (H.hM s (2 * s + y)).1
  have h2 := (H.hM s (2 * s + y)).2
  have : |H.Us s (2 * s + y) + 2 * H.Uz s (2 * s + y)| ≤ 3 * |H.M| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    have := le_abs_self H.M
    linarith
  nlinarith [Real.exp_pos y]

/-- **The `GreenData` for ω.** -/
def green : GreenData H.om where
  ωs := H.omS
  ωx := H.omX
  ωxx := H.omXX
  F := fun s x => H.omS s x - H.omXX s x
  C := H.Cg
  hC := H.Cg_nonneg
  cont := by
    unfold om
    exact (shiftY H.cont_w H.Y).sub ((atY H.cont_w H.Y).mul
      (Real.continuous_exp.comp continuous_snd.neg))
  cont_s := by
    unfold omS
    exact (shiftY H.cont_wS H.Y).sub ((atY H.cont_wS H.Y).mul
      (Real.continuous_exp.comp continuous_snd.neg))
  cont_x := by
    unfold omX
    exact (shiftY H.cont_wY H.Y).add ((atY H.cont_w H.Y).mul
      (Real.continuous_exp.comp continuous_snd.neg))
  cont_xx := by
    unfold omXX
    exact (shiftY H.cont_wYY H.Y).sub ((atY H.cont_w H.Y).mul
      (Real.continuous_exp.comp continuous_snd.neg))
  hs := by
    intro τ x
    exact (H.hasDerivAt_w_s τ (H.Y + x)).sub ((H.hasDerivAt_w_s τ H.Y).mul_const _)
  hx := by
    intro τ x
    have h1 := (H.hasDerivAt_w_y τ (H.Y + x)).comp x ((hasDerivAt_id' x).const_add H.Y)
    have h2 := ((hasDerivAt_neg' x).exp).const_mul (wU U τ H.Y)
    unfold om omX
    exact (h1.sub h2).congr_deriv (by ring)
  hxx := by
    intro τ x
    have h1 := (H.hasDerivAt_wY_y τ (H.Y + x)).comp x ((hasDerivAt_id' x).const_add H.Y)
    have h2 := ((hasDerivAt_neg' x).exp).const_mul (wU U τ H.Y)
    unfold omX omXX
    exact (h1.add h2).congr_deriv (by ring)
  pde := fun τ x => by ring
  zero := fun τ => by simp [om]
  grow := by
    intro τ x hx
    unfold om
    have hY := H.Y_nonneg
    have hkp := H.kp_nonneg
    have a1 := H.w_le (s := τ) (y := H.Y + x) (by linarith [H.y1_le_Y])
    have a2 := H.w_le (s := τ) (y := H.Y) H.y1_le_Y
    have a3 := H.w_nonneg τ (H.Y + x)
    have a4 := H.w_nonneg τ H.Y
    have he : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have he0 := Real.exp_pos (-x)
    have hCg : 3 * H.kp * (1 + H.Y) ≤ H.Cg := by
      have := H.Cg_nonneg; unfold Cg
      have : 0 ≤ 8 * H.kp ^ 2 * Real.exp ((1 + H.Y) / 2) := by positivity
      have : 0 ≤ 3 * |H.M| * Real.exp H.Y := by positivity
      have : 0 ≤ Real.exp H.Y * (1 + |H.M|) := by positivity
      linarith
    rw [abs_le]
    constructor
    · have : wU U τ H.Y * Real.exp (-x) ≤ H.kp * (1 + H.Y) := by nlinarith
      nlinarith
    · have : H.kp * (1 + (H.Y + x)) ≤ H.kp * (1 + H.Y) * (1 + x) := by
        nlinarith [mul_nonneg hkp (mul_nonneg hY hx)]
      nlinarith
  gx := by
    intro τ x hx
    unfold omX wY
    have hY := H.Y_nonneg
    have hkp := H.kp_nonneg
    have a2 := H.w_le (s := τ) (y := H.Y) H.y1_le_Y
    have a4 := H.w_nonneg τ H.Y
    have hU := H.h01 τ (2 * τ + (H.Y + x))
    have hz := (H.hM τ (2 * τ + (H.Y + x))).2
    have he : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have he1 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have hexp : Real.exp (H.Y + x) = Real.exp H.Y * Real.exp x := Real.exp_add _ _
    have hCg : Real.exp H.Y * (1 + |H.M|) + H.kp * (1 + H.Y) ≤ H.Cg := by
      unfold Cg
      have : 0 ≤ 8 * H.kp ^ 2 * Real.exp ((1 + H.Y) / 2) := by positivity
      have : 0 ≤ 3 * |H.M| * Real.exp H.Y := by positivity
      nlinarith
    have hzM : |H.Uz τ (2 * τ + (H.Y + x))| ≤ |H.M| := hz.trans (le_abs_self _)
    have t1 : |Real.exp (H.Y + x) * (U τ (2 * τ + (H.Y + x)) + H.Uz τ (2 * τ + (H.Y + x)))| ≤
        Real.exp H.Y * (1 + |H.M|) * Real.exp x := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), hexp]
      have : |U τ (2 * τ + (H.Y + x)) + H.Uz τ (2 * τ + (H.Y + x))| ≤ 1 + |H.M| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg hU.1]; linarith [hU.2]
      have := Real.exp_pos H.Y; have := Real.exp_pos x
      calc Real.exp H.Y * Real.exp x * |U τ (2 * τ + (H.Y + x)) + H.Uz τ (2 * τ + (H.Y + x))|
          ≤ Real.exp H.Y * Real.exp x * (1 + |H.M|) := by gcongr
        _ = _ := by ring
    have t2 : |wU U τ H.Y * Real.exp (-x)| ≤ H.kp * (1 + H.Y) * Real.exp x := by
      rw [abs_of_nonneg (mul_nonneg a4 (Real.exp_pos _).le)]
      have : wU U τ H.Y * Real.exp (-x) ≤ H.kp * (1 + H.Y) := by nlinarith [Real.exp_pos (-x)]
      have : H.kp * (1 + H.Y) ≤ H.kp * (1 + H.Y) * Real.exp x := by
        have : 0 ≤ H.kp * (1 + H.Y) := by positivity
        nlinarith
      linarith
    refine (abs_add_le _ _).trans ?_
    have := Real.exp_pos x
    nlinarith
  gF := by
    intro τ x hx
    have hY := H.Y_nonneg
    have hkp := H.kp_nonneg
    -- the reaction term
    have hpde := H.pde τ (2 * τ + (H.Y + x))
    have eF : H.omS τ x - H.omXX τ x =
        -(Real.exp (H.Y + x) * U τ (2 * τ + (H.Y + x)) ^ 2) - H.wS τ H.Y * Real.exp (-x) +
          wU U τ H.Y * Real.exp (-x) := by
      unfold omS omXX wS wYY
      rw [hpde]; ring
    rw [eF]
    have hy1 : H.y1 ≤ H.Y + x := by linarith [H.y1_le_Y]
    have hU := H.h01 τ (2 * τ + (H.Y + x))
    have hup := (H.htail τ (H.Y + x) hy1).2
    -- e^y U² ≤ kp² (1+y)² e^{-y}
    have r1 : Real.exp (H.Y + x) * U τ (2 * τ + (H.Y + x)) ^ 2 ≤
        H.kp ^ 2 * (1 + (H.Y + x)) ^ 2 * Real.exp (-(H.Y + x)) := by
      have h0 : 0 ≤ U τ (2 * τ + (H.Y + x)) := hU.1
      have hsq : U τ (2 * τ + (H.Y + x)) ^ 2 ≤ (H.kp * (1 + (H.Y + x)) * Real.exp (-(H.Y + x))) ^ 2 :=
        pow_le_pow_left₀ h0 hup 2
      have e : Real.exp (H.Y + x) * (H.kp * (1 + (H.Y + x)) * Real.exp (-(H.Y + x))) ^ 2 =
          H.kp ^ 2 * (1 + (H.Y + x)) ^ 2 * Real.exp (-(H.Y + x)) := by
        have : Real.exp (H.Y + x) * Real.exp (-(H.Y + x)) = 1 := by
          rw [← Real.exp_add]; simp
        calc Real.exp (H.Y + x) * (H.kp * (1 + (H.Y + x)) * Real.exp (-(H.Y + x))) ^ 2
            = H.kp ^ 2 * (1 + (H.Y + x)) ^ 2 * Real.exp (-(H.Y + x)) *
                (Real.exp (H.Y + x) * Real.exp (-(H.Y + x))) := by ring
          _ = _ := by rw [this, mul_one]
      rw [← e]
      exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    -- (1+Y+x)² ≤ 8 e^{(1+Y)/2} e^{x/2}
    have r2 : (1 + (H.Y + x)) ^ 2 ≤ 8 * Real.exp ((1 + H.Y) / 2) * Real.exp (x / 2) := by
      have := Real.pow_div_factorial_le_exp ((1 + (H.Y + x)) / 2) (by linarith) 2
      simp only [Nat.factorial] at this
      have e : Real.exp ((1 + H.Y) / 2) * Real.exp (x / 2) = Real.exp ((1 + (H.Y + x)) / 2) := by
        rw [← Real.exp_add]; ring_nf
      rw [mul_assoc, e]
      nlinarith
    have r3 : H.kp ^ 2 * (1 + (H.Y + x)) ^ 2 * Real.exp (-(H.Y + x)) ≤
        8 * H.kp ^ 2 * Real.exp ((1 + H.Y) / 2) * Real.exp (-(x / 2)) := by
      have e1 : Real.exp (-(H.Y + x)) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
      have e2 : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-(x / 2)) := by
        rw [← Real.exp_add]; ring_nf
      have hk2 : 0 ≤ H.kp ^ 2 := sq_nonneg _
      calc H.kp ^ 2 * (1 + (H.Y + x)) ^ 2 * Real.exp (-(H.Y + x))
          ≤ H.kp ^ 2 * (8 * Real.exp ((1 + H.Y) / 2) * Real.exp (x / 2)) * Real.exp (-x) := by
            gcongr
        _ = 8 * H.kp ^ 2 * Real.exp ((1 + H.Y) / 2) * (Real.exp (x / 2) * Real.exp (-x)) := by
            ring
        _ = _ := by rw [e2]
    have hreac0 : 0 ≤ Real.exp (H.Y + x) * U τ (2 * τ + (H.Y + x)) ^ 2 := by positivity
    have hxe : Real.exp (-x) ≤ Real.exp (-(x / 2)) := Real.exp_le_exp.2 (by linarith)
    have hb1 := H.wS_bound τ H.Y
    have a2 := H.w_le (s := τ) (y := H.Y) H.y1_le_Y
    have a4 := H.w_nonneg τ H.Y
    have hE := Real.exp_pos (-x)
    have hE2 := Real.exp_pos (-(x / 2))
    have t2 : |H.wS τ H.Y * Real.exp (-x)| ≤ 3 * |H.M| * Real.exp H.Y * Real.exp (-(x / 2)) := by
      rw [abs_mul, abs_of_pos hE]
      have : 0 ≤ 3 * |H.M| * Real.exp H.Y := by positivity
      calc |H.wS τ H.Y| * Real.exp (-x) ≤ 3 * |H.M| * Real.exp H.Y * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right hb1 hE.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hxe this
    have t3 : |wU U τ H.Y * Real.exp (-x)| ≤ H.kp * (1 + H.Y) * Real.exp (-(x / 2)) := by
      rw [abs_of_nonneg (mul_nonneg a4 hE.le)]
      have : 0 ≤ H.kp * (1 + H.Y) := by positivity
      calc wU U τ H.Y * Real.exp (-x) ≤ H.kp * (1 + H.Y) * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right a2 hE.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hxe this
    have hCg : 8 * H.kp ^ 2 * Real.exp ((1 + H.Y) / 2) + 3 * |H.M| * Real.exp H.Y +
        H.kp * (1 + H.Y) ≤ H.Cg := by
      unfold Cg
      have : 0 ≤ Real.exp H.Y * (1 + |H.M|) := by positivity
      have : 0 ≤ H.kp * (1 + H.Y) := by positivity
      linarith
    have habs1 : |-(Real.exp (H.Y + x) * U τ (2 * τ + (H.Y + x)) ^ 2)| ≤
        8 * H.kp ^ 2 * Real.exp ((1 + H.Y) / 2) * Real.exp (-(x / 2)) := by
      rw [abs_neg, abs_of_nonneg hreac0]; linarith
    calc |-(Real.exp (H.Y + x) * U τ (2 * τ + (H.Y + x)) ^ 2) - H.wS τ H.Y * Real.exp (-x) +
          wU U τ H.Y * Real.exp (-x)|
        ≤ |-(Real.exp (H.Y + x) * U τ (2 * τ + (H.Y + x)) ^ 2)| +
            |H.wS τ H.Y * Real.exp (-x)| + |wU U τ H.Y * Real.exp (-x)| := by
          have := abs_sub (-(Real.exp (H.Y + x) * U τ (2 * τ + (H.Y + x)) ^ 2))
            (H.wS τ H.Y * Real.exp (-x))
          have := abs_add_le (-(Real.exp (H.Y + x) * U τ (2 * τ + (H.Y + x)) ^ 2) -
            H.wS τ H.Y * Real.exp (-x)) (wU U τ H.Y * Real.exp (-x))
          linarith
      _ ≤ (8 * H.kp ^ 2 * Real.exp ((1 + H.Y) / 2) + 3 * |H.M| * Real.exp H.Y +
            H.kp * (1 + H.Y)) * Real.exp (-(x / 2)) := by nlinarith
      _ ≤ H.Cg * Real.exp (-(x / 2)) := mul_le_mul_of_nonneg_right hCg hE2.le

/-- **Uniform asymptotic slope of U.** -/
theorem uniform_slope : ∃ α > 0, ∀ η > 0, ∃ Y0, ∀ s, ∀ y ≥ Y0,
    (α - η) * y ≤ Real.exp y * U s (2 * s + y) ∧ Real.exp y * U s (2 * s + y) ≤ (α + η) * y := by
  obtain ⟨α, hα⟩ := H.green.slope
  set A := 3 * π * H.Cg with hA
  have hA0 : 0 ≤ A := by have := H.Cg_nonneg; positivity
  have hY := H.Y_nonneg
  have hkp := H.kp_nonneg
  set B0 := H.kp * (1 + H.Y) + H.Y * |α| with hB0
  have hB00 : 0 ≤ B0 := by positivity
  -- quantitative closeness
  have hclose : ∀ s, ∀ x ≥ 1, |wU U s (H.Y + x) / (H.Y + x) - α| ≤ A / Real.sqrt x + B0 / (H.Y + x) := by
    intro s x hx
    have hx0 : 0 < x := by linarith
    have hyx : 0 < H.Y + x := by linarith
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have h1 := hα s x hx
    have hgreen : H.green.C = H.Cg := rfl
    rw [hgreen] at h1
    have e : wU U s (H.Y + x) = H.om s x + wU U s H.Y * Real.exp (-x) := by unfold om; ring
    have hb : |wU U s H.Y * Real.exp (-x)| ≤ H.kp * (1 + H.Y) := by
      rw [abs_of_nonneg (mul_nonneg (H.w_nonneg _ _) (Real.exp_pos _).le)]
      have := H.w_le (s := s) (y := H.Y) H.y1_le_Y
      have : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      nlinarith [H.w_nonneg s H.Y]
    have hom : |H.om s x - α * x| ≤ A * Real.sqrt x := by
      have : |H.om s x / x - α| * x = |H.om s x - α * x| := by
        rw [← abs_of_pos hx0, ← abs_mul, abs_of_pos hx0]; congr 1; field_simp
      rw [← this]
      have h2 : |H.om s x / x - α| * x ≤ 3 * π * H.Cg * (1 / Real.sqrt x) * x :=
        mul_le_mul_of_nonneg_right h1 hx0.le
      have e2 : 3 * π * H.Cg * (1 / Real.sqrt x) * x = A * Real.sqrt x := by
        simp only [hA]
        rw [mul_assoc, one_div_mul_eq_div, Real.div_sqrt]
      linarith
    rw [e]
    have e3 : (H.om s x + wU U s H.Y * Real.exp (-x)) / (H.Y + x) - α =
        ((H.om s x - α * x) + (wU U s H.Y * Real.exp (-x) - α * H.Y)) / (H.Y + x) := by
      field_simp; ring
    rw [e3, abs_div, abs_of_pos hyx, div_le_iff₀ hyx]
    have h4 : |wU U s H.Y * Real.exp (-x) - α * H.Y| ≤ B0 := by
      have h7 : |α * H.Y| = |α| * H.Y := by rw [abs_mul, abs_of_nonneg hY]
      have := abs_sub (wU U s H.Y * Real.exp (-x)) (α * H.Y)
      simp only [hB0]; linarith
    have h5 : A * Real.sqrt x ≤ A / Real.sqrt x * (H.Y + x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsx]
      have := Real.mul_self_sqrt hx0.le
      nlinarith
    have h6 : (A / Real.sqrt x + B0 / (H.Y + x)) * (H.Y + x) =
        A / Real.sqrt x * (H.Y + x) + B0 := by field_simp
    rw [h6]
    calc |H.om s x - α * x + (wU U s H.Y * Real.exp (-x) - α * H.Y)|
        ≤ |H.om s x - α * x| + |wU U s H.Y * Real.exp (-x) - α * H.Y| := abs_add_le _ _
      _ ≤ A * Real.sqrt x + B0 := by linarith
      _ ≤ _ := by linarith
  -- uniform convergence
  have hconv : ∀ η > 0, ∃ Y0, ∀ s, ∀ y ≥ Y0, |wU U s y / y - α| ≤ η := by
    intro η hη
    set X := max 1 ((2 * A / η) ^ 2 + 2 * B0 / η + 1) with hX
    refine ⟨H.Y + X, fun s y hy => ?_⟩
    have hX1 : 1 ≤ X := le_max_left _ _
    have hxX : X ≤ y - H.Y := by linarith
    have hc := hclose s (y - H.Y) (by linarith)
    rw [show H.Y + (y - H.Y) = y by ring] at hc
    refine hc.trans ?_
    have hx0 : 0 < y - H.Y := by linarith
    have hsx : 0 < Real.sqrt (y - H.Y) := Real.sqrt_pos.2 hx0
    have t1 : A / Real.sqrt (y - H.Y) ≤ η / 2 := by
      rw [div_le_iff₀ hsx]
      have hge : 2 * A / η ≤ Real.sqrt (y - H.Y) := by
        rw [show 2 * A / η = Real.sqrt ((2 * A / η) ^ 2) by
          rw [Real.sqrt_sq (by positivity)]]
        apply Real.sqrt_le_sqrt
        have : (2 * A / η) ^ 2 ≤ X := by
          have : 0 ≤ 2 * B0 / η := by positivity
          exact le_trans (by linarith) (le_max_right _ _)
        linarith
      have := mul_le_mul_of_nonneg_left hge hη.le
      have e : η * (2 * A / η) = 2 * A := by field_simp
      nlinarith
    have t2 : B0 / y ≤ η / 2 := by
      have hy0 : 0 < y := by linarith
      rw [div_le_iff₀ hy0]
      have : 2 * B0 / η ≤ y := by
        have : 2 * B0 / η ≤ X := by
          have : 0 ≤ (2 * A / η) ^ 2 := sq_nonneg _
          exact le_trans (by linarith) (le_max_right _ _)
        linarith
      have := mul_le_mul_of_nonneg_left this hη.le
      have e : η * (2 * B0 / η) = 2 * B0 := by field_simp
      nlinarith
    linarith
  -- α ≥ km > 0
  have hαpos : 0 < α := by
    have hle : H.km ≤ α := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      obtain ⟨Y0, hY0⟩ := hconv η hη
      set y := max (max Y0 H.y1) 1
      have hy1 : H.y1 ≤ y := (le_max_right _ _).trans (le_max_left _ _)
      have hy0 : 0 < y := lt_of_lt_of_le one_pos (le_max_right _ _)
      have h1 := hY0 0 y ((le_max_left _ _).trans (le_max_left _ _))
      have h2 := H.w_ge (s := 0) hy1
      have : H.km ≤ wU U 0 y / y := by rw [le_div_iff₀ hy0]; linarith
      have := (abs_le.1 h1).2
      linarith
    exact lt_of_lt_of_le H.hkm hle
  refine ⟨α, hαpos, fun η hη => ?_⟩
  obtain ⟨Y0, hY0⟩ := hconv η hη
  refine ⟨max Y0 1, fun s y hy => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hy)
  have h := abs_le.1 (hY0 s y ((le_max_left _ _).trans hy))
  have e1 := h.1
  have e2 := h.2
  rw [le_sub_iff_add_le, ← sub_eq_neg_add, le_div_iff₀ hy0] at e1
  rw [sub_le_iff_le_add, div_le_iff₀ hy0] at e2
  unfold wU at e1 e2
  constructor <;> linarith

end SlopeHyp

end GrowingHost.SatLiou
