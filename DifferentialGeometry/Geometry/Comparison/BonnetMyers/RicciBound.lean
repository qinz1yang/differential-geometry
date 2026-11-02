import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciRiemannNorm

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

def RicciBoundedBelow (g : SmoothRiemannianMetric I M) (κ : ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), κ * (g.inner x v v : ℝ) ≤ ricciTensor (I := I) g x v v

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciLower_of_rm
    (g : SmoothRiemannianMetric I M) {Rm : ℝ}
    (hRm : ∀ x : M,
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 4
        (metricRm04At (I := I) (M := M) g x)) ≤ Rm) :
    RicciBoundedBelow (I := I) g
      (-((Module.finrank ℝ E : ℝ) ^ 2 * Rm)) := by
  intro x v
  have h := abs_ricciTensor_le_of_riemann_tensor_norm_le (I := I) g hRm x v
  simpa [neg_mul] using (abs_le.mp h).1

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem ricciBoundedBelow_of_open_restrictions
    (g : SmoothRiemannianMetric I M) {κ : ℝ}
    (h : ∀ x : M, ∃ U : TopologicalSpace.Opens M, x ∈ U ∧
      RicciBoundedBelow (I := I) (g.restrictOpen U) κ) :
    RicciBoundedBelow (I := I) g κ := by
  intro x v
  obtain ⟨U, hxU, hU⟩ := h x
  let vU : TangentSpace I (⟨x, hxU⟩ : U) := v
  have hpoint := hU ⟨x, hxU⟩ vU
  have hinner : (((g.restrictOpen U).inner ⟨x, hxU⟩) vU) vU = ((g.inner x) v) v :=
    SmoothRiemannianMetric.restrictOpen_inner g U ⟨x, hxU⟩ vU vU
  have hric : (((ricciTensor (g.restrictOpen U) ⟨x, hxU⟩)) vU) vU =
      ((ricciTensor g x) v) v := by
    rw [ricciTensor_restrictOpen,
      DifferentialGeometry.mfderiv_subtype_val (I := I) U ⟨x, hxU⟩]
    rfl
  rw [hinner, hric] at hpoint
  exact hpoint

end BonnetMyers
end Riemannian
end Geometry
end DifferentialGeometry

end
