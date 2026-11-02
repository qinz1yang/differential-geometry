import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromov
import DifferentialGeometry.Geometry.Comparison.Volume.LocalRicci
import DifferentialGeometry.Geometry.Comparison.Volume.Model
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M] [CompleteSpace M]

theorem localBishopGromov_cross_of_distanceToBoundary
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {K s R : ℝ} (hK : K ≤ 0) (hs : 0 < s) (hsR : s ≤ R)
    (hRic : ∀ q ∈ riemannianBallOf g p R, ∀ v : TangentSpace I q,
      ((((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) * g.inner q v v) ≤
        ricciTensor g q v v) :
    ballVolume g p R * ENNReal.ofReal (modelVolume K (Module.finrank ℝ E) s) ≤
      ENNReal.ofReal (modelVolume K (Module.finrank ℝ E) R) * ballVolume g p s := by
  have hRic' : ricciBoundedBelowOn g
      {q : M | riemannianEDist I p q < ENNReal.ofReal R}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) := by
    intro q hq v
    exact hRic q (by
      simpa only [riemannianBallOf, mem_ofPred_eq,
        riemannianEDistOf_eq_riemannianEDist g hEnorm] using hq) v
  have hcross := localBishopGromov_cross (I := I) g hEnorm p K
    ⟨ENNReal.ofReal R, ENNReal.ofReal_pos.mpr (hs.trans_le hsR)⟩ hRic' hs hsR
    (by
      rw [bishopGromovRadius_of_nonpos hK])
  simpa only [ballVolume] using hcross

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
