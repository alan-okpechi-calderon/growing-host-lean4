-- NOTE: this file compiles only against tag v1.0.0 of this repository (it documents the v1.0.0
-- inconsistency). It does not compile against v1.1.0, where `jumpSol` is no longer an FKPPSol.
/-
  Audit demonstration (not part of the published library).
  Shows that the published v1.0.0 sorry'd lemma `ode_washout_ceiling` is false as stated,
  because `FKPPSol` does not tie the t = 0 values to the solution for t > 0.
  Consequence: `False` is derivable from the sorry'd statements of v1.0.0.
-/
import GrowingHost.Deep

open Real Set Filter Topology MeasureTheory

noncomputable section
namespace GrowingHost.AuditDemo

/-- g ≡ 1 (no growth). -/
def constLaw : GrowthLaw where
  g := fun _ => 1
  g' := fun _ => 0
  g_zero := rfl
  g_pos := fun _ _ => one_pos
  hasDeriv := fun t _ => hasDerivAt_const t (1 : ℝ)
  g'_nonneg := fun _ _ => le_rfl
  g'_cont := continuousOn_const

/-- 0 at t = 0 and the steady state 1 for t ≠ 0. -/
def jump (_y t : ℝ) : ℝ := if t = 0 then 0 else 1

/-- `jump` satisfies every field of the v1.0.0 `FKPPSol`. -/
def jumpSol : FKPPSol constLaw 1 where
  uHat := jump
  nonneg := by intro y _ t _; unfold jump; split_ifs <;> norm_num
  bdd := ⟨1, one_pos, by intro y _ t _; unfold jump; split_ifs <;> norm_num⟩
  uHat_t := fun _ _ => 0
  uHat_y := fun _ _ => 0
  uHat_yy := fun _ _ => 0
  hasDeriv_t := by
    intro y _ t ht
    have h : (fun τ => jump y τ) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds ht] with τ hτ
      simp [jump, hτ.ne']
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq h
  hasDeriv_y := by
    intro y _ t ht
    have h : (fun r => jump r t) = fun _ => (1 : ℝ) := by
      funext r; simp [jump, ht.ne']
    rw [h]; exact hasDerivWithinAt_const _ _ _
  hasDeriv_yy := fun y _ _ _ => hasDerivAt_const y (0 : ℝ)
  pde := by
    intro y _ t ht
    simp [jump, ht.ne', constLaw, GrowthLaw.gamma]
  neumann := fun _ _ => rfl

/-- The published sorry'd lemma `ode_washout_ceiling` proves `False`. -/
theorem false_of_ode_washout_ceiling : False := by
  have h := ode_washout_ceiling constLaw 1 jumpSol (m0 := 1 / 2) (by norm_num)
    (by intro y _; simp [jumpSol, jump]) 0 le_rfl 1 zero_le_one
  have hGd : ∀ τ, constLaw.Gd 1 τ = τ := by
    intro τ; simp [GrowthLaw.Gd, constLaw]
  simp only [jumpSol, jump, one_ne_zero, if_false, hGd] at h
  rw [integral_exp, Real.exp_zero] at h
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
  rw [le_div_iff₀ (by nlinarith)] at h
  nlinarith

end GrowingHost.AuditDemo

end
#print axioms GrowingHost.AuditDemo.false_of_ode_washout_ceiling
