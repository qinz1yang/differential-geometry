module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.Diffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Topology

theorem exists_closedDisk_homeomorph_of_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : E ≃ₘ[ℝ] E)
    (hΦ : Φ '' Metric.closedBall 0 1 = Metric.closedBall 0 1) :
    ∃ φ : Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1,
      (∀ z : Metric.closedBall (0 : E) 1, Φ z = (φ z : E)) ∧ (∃ K : ℝ≥0, LipschitzWith K φ) ∧
      ∃ L : ℝ≥0, LipschitzWith L φ.symm := by
  have hmem : ∀ z : E, z ∈ Metric.closedBall (0 : E) 1 →
      Φ z ∈ Metric.closedBall (0 : E) 1 :=
    fun z hz => hΦ ▸ mem_image_of_mem Φ hz
  have hmem' : ∀ z : E, z ∈ Metric.closedBall (0 : E) 1 →
      Φ.symm z ∈ Metric.closedBall (0 : E) 1 := by
    intro z hz
    rw [← hΦ] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    simpa using hx
  have hlip : ∀ F : E → E, ContDiff ℝ ∞ F → ∃ K : ℝ≥0,
      LipschitzOnWith K F (Metric.closedBall (0 : E) 1) := fun F hF =>
    hF.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall _ _)
      (isCompact_closedBall _ _)
  let φ : Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1 :=
    { toFun := fun z => ⟨Φ z, hmem z z.property⟩
      invFun := fun z => ⟨Φ.symm z, hmem' z z.property⟩
      left_inv := fun z => Subtype.ext (Φ.symm_apply_apply z)
      right_inv := fun z => Subtype.ext (Φ.apply_symm_apply z)
      continuous_toFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨φ, fun z => rfl, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := hlip Φ Φ.contMDiff.contDiff
    exact ⟨K, (hK.to_restrict).subtype_mk _⟩
  · obtain ⟨L, hL⟩ := hlip Φ.symm Φ.symm.contMDiff.contDiff
    exact ⟨L, (hL.to_restrict).subtype_mk _⟩

end DifferentialGeometry.Topology
