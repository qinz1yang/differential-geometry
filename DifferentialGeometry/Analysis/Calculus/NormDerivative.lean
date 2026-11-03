module

public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem hasFDerivAt_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : E}
    (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) ((‖x‖)⁻¹ • innerSL ℝ x) x := by
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  have hcoe : ((2 : ℕ) • innerSL ℝ x : E →L[ℝ] ℝ) = (2 : ℝ) • innerSL ℝ x := by
    rw [two_nsmul, two_smul]
  have hs : HasFDerivAt (fun v : E => ‖v‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    rw [← hcoe]
    exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (ne_of_gt hpos)
  have h := hsqrt.comp_hasFDerivAt x hs
  have hval : Real.sqrt (‖x‖ ^ 2) = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
  rw [hval] at h
  have hder : (1 / (2 * ‖x‖)) • ((2 : ℝ) • innerSL ℝ x) = (‖x‖)⁻¹ • innerSL ℝ x := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [hder] at h
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h

theorem contDiffOn_normalize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiffOn ℝ ∞ (fun x : E => (‖x‖)⁻¹ • x) {x | x ≠ 0} := by
  have hnorm : ContDiffOn ℝ ∞ (fun x : E => ‖x‖) {x | x ≠ 0} := by
    simpa only [id_eq] using
      (contDiffOn_id (𝕜 := ℝ) (E := E) (s := {x : E | x ≠ 0})).norm ℝ (fun x hx => hx)
  have hinv : ContDiffOn ℝ ∞ (fun x : E => (‖x‖)⁻¹) {x | x ≠ 0} :=
    hnorm.inv (fun x hx => norm_ne_zero_iff.mpr hx)
  exact hinv.smul contDiffOn_id

end DifferentialGeometry.Analysis
