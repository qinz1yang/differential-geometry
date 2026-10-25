import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Topology.Manifold.OpenSubtype

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metricPathELength_restrictOpen (g : SmoothRiemannianMetric I M)
    (U : Opens M) (gamma : ℝ → U)
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma) :
    metricPathELength (g.restrictOpen U) gamma 0 1 =
      metricPathELength g ((Subtype.val : U → M) ∘ gamma) 0 1 := by
  rw [metricPathELength_eq, metricPathELength_eq]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro s _
  dsimp only
  rw [mfderiv_comp_apply s
    ((contMDiff_subtype_val (I := I) (n := ∞) (U := U)).mdifferentiableAt (by simp))
    (hgamma.mdifferentiableAt (by norm_num))]
  rw [DifferentialGeometry.mfderiv_subtype_val]
  rfl

end DifferentialGeometry
