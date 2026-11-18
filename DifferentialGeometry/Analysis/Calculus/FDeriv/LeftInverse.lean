module

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp

@[expose] public section

noncomputable section

namespace ContinuousLinearMap

theorem comp_fderiv_eq_id_of_comp_eq_id
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : F →L[ℝ] E) {Φ : E → F} (hP : ∀ u, P (Φ u) = u) {u : E}
    (hΦ : DifferentiableAt ℝ Φ u) :
    P.comp (fderiv ℝ Φ u) = ContinuousLinearMap.id ℝ E := by
  have hcomp : (fun z => P (Φ z)) = id := funext hP
  have h := fderiv_comp u P.differentiableAt hΦ
  rw [ContinuousLinearMap.fderiv] at h
  have h2 : fderiv ℝ (fun z => P (Φ z)) u = ContinuousLinearMap.id ℝ E := by
    rw [hcomp, fderiv_id]
  rw [← h]
  change fderiv ℝ (fun z => P (Φ z)) u = ContinuousLinearMap.id ℝ E
  exact h2

end ContinuousLinearMap

namespace DifferentialGeometry.Analysis

theorem norm_le_fderiv_apply_of_left_inverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} {P : F →L[ℝ] E} {a : E}
    (hΦ : DifferentiableAt ℝ Φ a) (hP : ∀ z, ‖P z‖ ≤ ‖z‖)
    (hleft : ∀ x, P (Φ x) = x) (z : E) :
    ‖z‖ ≤ ‖fderiv ℝ Φ a z‖ := by
  have hcomp := ContinuousLinearMap.comp_fderiv_eq_id_of_comp_eq_id P hleft hΦ
  have hz : z = P (fderiv ℝ Φ a z) := by
    have h := congrArg (fun L : E →L[ℝ] E => L z) hcomp
    simpa using h.symm
  calc
    ‖z‖ = ‖P (fderiv ℝ Φ a z)‖ := congrArg norm hz
    _ ≤ ‖fderiv ℝ Φ a z‖ := hP _

theorem leftInverse_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : F →L[ℝ] E) {Φ : E → F} (hP : ∀ u, P (Φ u) = u) {u : E}
    (hΦ : DifferentiableAt ℝ Φ u) (v : E) : P (fderiv ℝ Φ u v) = v := by
  have h := ContinuousLinearMap.comp_fderiv_eq_id_of_comp_eq_id P hP hΦ
  exact congrArg (fun L : E →L[ℝ] E => L v) h

end DifferentialGeometry.Analysis
