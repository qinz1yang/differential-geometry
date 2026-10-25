import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CoefficientFields
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.CovariantDerivativePathIntegral
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.PathIntegralFibreNorm
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JetIntegral
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JetBounds
import DifferentialGeometry.Analysis.Integration.L2.Parametric.PathIntegralJet

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise)

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

section

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
theorem termField_pathIntegral_jetL2_perOrder_le
    (g₀ : SmoothRiemannianMetric I M) (r : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r 2) {δ δ' : ℝ}
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization.metricPerturbationPathDomain
      (δ := δ) (δ' := δ'))
    (hSopen : IsOpen (DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization.metricPerturbationPathDomain (δ := δ)
      (δ' := δ')))
    (hjoint : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r Φ (δ := δ) (δ' := δ'))
    (i : ℕ) {B : ℝ}
    (hΦjet : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedCovGrad (I := I) g₀ r 2 i (Φ s)‖ ^ 2 ≤ B ^ 2) :
    ‖iteratedCovGrad (I := I) g₀ r 2 i
        (pathIntegralCoeffField (I := I) (M := M) g₀ r 2 Φ
          (DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization.metricPerturbationPathDomain (δ := δ) (δ' := δ'))
            hSopen hSI hjoint)‖ ^ 2 ≤ B ^ 2 := by
  classical
  set S : Set ℝ :=
    DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization.metricPerturbationPathDomain
      (δ := δ) (δ' := δ')
  have hjointC : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r 2 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r 2 ℝ E)
        (E := fun z : M => TensorRSSpace r 2 I z) q.1 ((Φ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S) := hjoint
  exact DifferentialGeometry.Integral.L2.norm_iteratedCovGrad_pathIntegralCoeffField_sq_le_of_forall_sq_le
    (I := I) (M := M) g₀ r 2 i Φ hSopen hSI hjointC hΦjet


end

end Spectral
end Analysis
end DifferentialGeometry

end
