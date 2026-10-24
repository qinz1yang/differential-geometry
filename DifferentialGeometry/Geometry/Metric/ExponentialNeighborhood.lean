import DifferentialGeometry.Geometry.Exponential.Variation.Smoothness
import DifferentialGeometry.Geometry.Exponential.Smoothness

noncomputable section

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

theorem exists_smooth_exp_neighborhood (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) (p : M) :
    ∃ W : Set (TangentBundle I M), IsOpen W ∧ TotalSpace.mk' E p 0 ∈ W ∧
      ContMDiffOn I.tangent I ∞ (fun u : TangentBundle I M =>
        expMapIntrinsic (I := I) g hg u.proj u.2) W := by
  obtain ⟨W, hW, hzero, hs⟩ :=
    exists_contMDiffOn_expMapIntrinsic_zeroSection (I := I) g hg
  exact ⟨W, hW, hzero p, hs⟩

theorem exists_smooth_exp_zeroSection_neighborhood (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) :
    ∃ W : Set (TangentBundle I M), IsOpen W ∧ (∀ p, TotalSpace.mk' E p 0 ∈ W) ∧
      ContMDiffOn I.tangent I ∞ (fun u : TangentBundle I M =>
        expMapIntrinsic (I := I) g hg u.proj u.2) W :=
  exists_contMDiffOn_expMapIntrinsic_zeroSection (I := I) g hg

end DifferentialGeometry.Geometry
