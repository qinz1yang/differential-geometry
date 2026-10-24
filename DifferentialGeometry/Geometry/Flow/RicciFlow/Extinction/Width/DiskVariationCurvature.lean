import Mathlib.Analysis.InnerProductSpace.PiL2
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.ChartComponentFrameTrace
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalSecondDerivativeFormula
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalizedFrame.Coordinates
import DifferentialGeometry.Analysis.Elliptic.Operator.ChartLocalLaplacian
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.SmoothExtensionExpansion
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.LocalSecondCovariantDerivativeProjection
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.SmoothExtensionComponent
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Family
import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.Completeness
import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.CompletenessLp
import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.Defs
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Multiply
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.JinvContinuity
import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.NormComparison
import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Metric.InverseGramLowerBound
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.CurvatureCommutation
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSSecondCovariantDerivative
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
import DifferentialGeometry.Geometry.Connection.TensorNabla.Curvature.TensorRS
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Linearity
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Weitzenbock
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity
import DifferentialGeometry.Geometry.Curvature.Components.LocalFrame
import DifferentialGeometry.Geometry.Curvature.Components.RicciIdentity
import DifferentialGeometry.Geometry.Curvature.Components.RicciTrace
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi
import DifferentialGeometry.Geometry.Curvature.DiskSectionalDensity
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ConformalEnergy
import DifferentialGeometry.Geometry.MinimalSurface.Variation.DiskMetricVariation
import DifferentialGeometry.Geometry.Curvature.Riemann.DiskVariationCurvature

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M]

variable {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {t : ℝ} {U : ℂ → M} {z : ℂ}

namespace Curvature

private theorem ricciTensor_smul_smul (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (s : ℝ) (X Y : TangentSpace 𝓘(ℝ, E) x) :
    ricciTensor (I := 𝓘(ℝ, E)) g x (s • X) (s • Y) =
      s * s * ricciTensor (I := 𝓘(ℝ, E)) g x X Y := by
  rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem inner_smul_smul (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (s : ℝ) (X Y : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x (s • X) (s • Y) = s * s * g.inner x X Y := by
  rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul]
  ring

private theorem neg_ricciTrace_eq_neg_sectional_and_half_scalar
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (v w : TangentSpace 𝓘(ℝ, E) x)
    (hvw : g.inner x v w = 0) (heq : g.inner x v v = g.inner x w w) :
    -(ricciTensor (I := 𝓘(ℝ, E)) g x v v + ricciTensor (I := 𝓘(ℝ, E)) g x w w) =
      -(sectionalCurvature (I := 𝓘(ℝ, E)) g x v w * g.inner x v v +
        metricScalarAt (I := 𝓘(ℝ, E)) g x * g.inner x v v / 2) := by
  have hnonneg : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · have hv : v = 0 := by
      by_contra hv
      have hp := g.pos x v hv
      rw [← hzero] at hp
      exact absurd hp (lt_irrefl 0)
    have hw : w = 0 := by
      by_contra hw
      have hp := g.pos x w hw
      rw [← heq, ← hzero] at hp
      exact absurd hp (lt_irrefl 0)
    rw [hv, hw]
    simp
  · let c := Real.sqrt (g.inner x v v)
    have hc : c ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
    have hcc : c * c = g.inner x v v := by
      rw [← pow_two, Real.sq_sqrt hpos.le]
    let e1 := c⁻¹ • v
    let e2 := c⁻¹ • w
    have hv_eq : c • e1 = v := by
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hw_eq : c • e2 = w := by
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    have he1 : g.inner x e1 e1 = 1 := by
      rw [inner_smul_smul, ← hcc]
      field_simp
    have he2 : g.inner x e2 e2 = 1 := by
      rw [inner_smul_smul, ← heq, ← hcc]
      field_simp
    have he12 : g.inner x e1 e2 = 0 := by
      rw [inner_smul_smul, hvw, mul_zero]
    have hpair := ricciTensor_add_eq_sectionalCurvature_add_half_metricScalarAt_of_orthonormal
      g x hdim e1 e2 he1 he2 he12
    have hK : sectionalCurvature (I := 𝓘(ℝ, E)) g x v w =
        sectionalCurvature (I := 𝓘(ℝ, E)) g x e1 e2 := by
      rw [← hv_eq, ← hw_eq]
      exact sectionalCurvature_smul_smul (I := 𝓘(ℝ, E)) g x hc hc e1 e2
    have hRv : ricciTensor (I := 𝓘(ℝ, E)) g x v v =
        g.inner x v v * ricciTensor (I := 𝓘(ℝ, E)) g x e1 e1 := by
      conv_lhs => rw [← hv_eq]
      rw [ricciTensor_smul_smul, hcc]
    have hRw : ricciTensor (I := 𝓘(ℝ, E)) g x w w =
        g.inner x v v * ricciTensor (I := 𝓘(ℝ, E)) g x e2 e2 := by
      conv_lhs => rw [← hw_eq]
      rw [ricciTensor_smul_smul, hcc]
    have hRic : ricciTensor (I := 𝓘(ℝ, E)) g x v v +
          ricciTensor (I := 𝓘(ℝ, E)) g x w w =
        g.inner x v v * (ricciTensor (I := 𝓘(ℝ, E)) g x e1 e1 +
          ricciTensor (I := 𝓘(ℝ, E)) g x e2 e2) := by
      rw [hRv, hRw]
      ring
    rw [hRic, hK, hpair]
    ring

end Curvature

theorem diskMapMetricVariationDensity_eq_neg_sectionalDensity_and_half_scalar_mul
    (hdim : Module.finrank ℝ E = 3)
    (hconf : DiskMapConformalAt (G t) U z)
    (hderiv : ∀ X Y : E, HasDerivAt (fun r : ℝ => (G r).inner (U z) X Y)
      (-2 * ricciTensor (I := 𝓘(ℝ, E)) (G t) (U z) X Y) t) :
    diskMapMetricVariationDensity G t U z =
      -(diskMapSectionalDensity (G t) U z +
        metricScalarAt (I := 𝓘(ℝ, E)) (G t) (U z) *
          diskMapConformalCoefficient (G t) U z / 2) := by
  rw [diskMapMetricVariationDensity_eq_neg_ricciTrace_of_hasDerivAt
    (Ric := fun y X Y => ricciTensor (I := 𝓘(ℝ, E)) (G t) y X Y) hderiv]
  rw [Curvature.neg_ricciTrace_eq_neg_sectional_and_half_scalar (G t) (U z) hdim _ _
    hconf.1 hconf.2]
  rw [diskMapSectionalDensity, diskMapConformalCoefficient]

open DifferentialGeometry.RicciFlow (SolutionOn IsSolutionOn metricDerivAt) in
theorem diskMapMetricVariationDensity_eq_neg_ricciTrace_of_isSolutionOn
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    (hS : IsSolutionOn (I := 𝓘(ℝ, E)) S)
    (t : RealTimeInterval.RegularTime D) (U : ℂ → M) (z : ℂ) :
    diskMapMetricVariationDensity S.family.metric (t : ℝ) U z =
      -((S.ricciAt (t : ℝ) (U z)) (vec2 (diskMapPartial U z 1) (diskMapPartial U z 1)) +
        (S.ricciAt (t : ℝ) (U z))
          (vec2 (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I))) :=
  diskMapMetricVariationDensity_eq_neg_ricciTrace_of_hasDerivAt
    (Ric := fun y X Y => (S.ricciAt (t : ℝ) y) (vec2 X Y))
    (fun X Y => metricDerivAt (I := 𝓘(ℝ, E)) S hS t (U z) X Y)

end DifferentialGeometry.Geometry
