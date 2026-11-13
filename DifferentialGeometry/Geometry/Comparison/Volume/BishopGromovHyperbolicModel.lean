module

public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovSectionalThree
public import DifferentialGeometry.Geometry.Hyperbolic.CurvatureRadius

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Hyperbolic
open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal NNReal Manifold Topology
open DifferentialGeometry.RicciFlow.LongTime
universe u
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

theorem bishopGromov_model (H : FiniteVolumeHyperbolicModel.{u}) (p : H.Carrier) {s R : ℝ}
    (hs : 0 < s) (hsR : s ≤ R) :
    DifferentialGeometry.Geometry.Collapse.ballVolume H.metric p R * ENNReal.ofReal (modelVolume (-(1 / 4 : ℝ)) 3 s) ≤
      ENNReal.ofReal (modelVolume (-(1 / 4 : ℝ)) 3 R) * DifferentialGeometry.Geometry.Collapse.ballVolume H.metric p s := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨by simp⟩
  let : IsManifold (𝓡 3) 1 H.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace H.Carrier := Manifold.metrizableSpace (𝓡 3) H.Carrier
  let : RiemannianBundle (fun x : H.Carrier => TangentSpace (𝓡 3) x) :=
    ⟨H.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (fun x : H.Carrier => TangentSpace (𝓡 3) x) :=
    ⟨H.metric.inner, H.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace H.Carrier := EMetricSpace.ofRiemannianMetric (𝓡 3) H.Carrier
  have : CompleteSpace H.Carrier := H.complete.complete
  have : IsRiemannianManifold (𝓡 3) H.Carrier := ⟨fun _ _ => rfl⟩
  have : T2Space (TangentBundle (𝓡 3) H.Carrier) := inferInstance
  have hEnorm : IsMetricNorm (I := 𝓡 3) H.metric :=
    isMetricNorm_of_riemannianBundle (I := 𝓡 3) H.metric
  have hcross := localBishopGromov_cross_endpoint_sectional_three H.metric hEnorm (by simp) p
    (κ := 1 / 4) (by norm_num) hs hsR (fun q _ => sectionalBoundedBelowAt_neg_quarter H q)
  rwa [← collapseBallVolume_eq_comparison H.metric hEnorm,
    ← collapseBallVolume_eq_comparison H.metric hEnorm] at hcross

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
