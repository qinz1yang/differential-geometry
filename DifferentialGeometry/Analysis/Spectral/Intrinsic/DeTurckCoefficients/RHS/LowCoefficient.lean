module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.CoefficientFields
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.FiberOperators

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Bundle Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.LowCoefficient

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Geometry.Metric.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
  [BoundarylessManifold I M]

def ricciDeTurckRemainderZeroOrderCoefficient
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ}
    (hδ' : gFibreOpBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (s : ℝ) : SmoothCcTensor g₀ 2 2 :=
  (-2 : ℝ) • linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s +
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg +
      lieCorrectionZeroField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.LowCoefficient
