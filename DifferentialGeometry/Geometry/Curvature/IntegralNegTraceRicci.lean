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
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSSecondCovariantDerivative
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
import DifferentialGeometry.Geometry.Connection.TensorNabla.Curvature.TensorRS
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Linearity
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Weitzenbock
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity
import DifferentialGeometry.Geometry.Curvature.Components.LocalFrame
import DifferentialGeometry.Geometry.Curvature.Components.RicciIdentity
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi
import DifferentialGeometry.Geometry.Curvature.GaussBonnetMorrey
import DifferentialGeometry.Geometry.Curvature.NegTraceRicci
import DifferentialGeometry.Geometry.Measure.Area.SpanningCompetitors
import DifferentialGeometry.Geometry.Metric.CompactSourceCurves
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDiskTrace
import DifferentialGeometry.Topology.LoopSpace.UniformSmoothing
import DifferentialGeometry.Geometry.Curvature.Riemann.DiskVariationCurvature

set_option autoImplicit false

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory Filter
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

theorem integral_neg_trace_ricci_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hdim : Module.finrank ℝ E = 3)
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    (hconf : ∀ q ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt g U q)
    (hharm : ∀ q ∈ Metric.ball (0 : ℂ) 1, diskMapTension g U q = 0)
    (hnon : ¬ ∃ c : M, ∀ z : closedDisk, u z = c)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ)
    {ρ : ℝ} (hρ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ρ ≤ metricScalarAt (I := 𝓘(ℝ, E)) g (U z)) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
        -(ricciTensor (I := 𝓘(ℝ, E)) g (U z) (diskMapPartial U z 1) (diskMapPartial U z 1) +
          ricciTensor (I := 𝓘(ℝ, E)) g (U z) (diskMapPartial U z Complex.I)
            (diskMapPartial U z Complex.I))) ≤
      -(ρ / 2) * riemannianDiskArea g u - 2 * Real.pi +
        ∫ θ in -Real.pi..Real.pi, diskMapTraceBoundaryDensity g U γ φ θ := by
  have hgb := hu.curvature_inequality g hconf hharm hnon hγ hi hφ hm htrace
  obtain ⟨hUeq, N, hN, hDN, hUN⟩ := hu
  have hD : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  have hsd : IntegrableOn (diskMapSectionalDensity g U) (Metric.closedBall (0 : ℂ) 1) :=
    integrableOn_diskMapSectionalDensity g hN hUN hD hDN hconf
  have hRc : Continuous (fun x : M => metricScalarAt (I := 𝓘(ℝ, E)) g x) :=
    (metricScalar_smooth (I := 𝓘(ℝ, E)) (M := M) g).continuous
  have hUc : ContinuousOn U N := hUN.continuousOn
  have hac : ContinuousOn (diskMapConformalCoefficient g U) N :=
    (contDiffOn_diskMapConformalCoefficient g hN hUN).continuousOn
  have hRa : IntegrableOn (fun z => metricScalarAt (I := 𝓘(ℝ, E)) g (U z) *
      diskMapConformalCoefficient g U z) (Metric.closedBall (0 : ℂ) 1) :=
    ((hRc.comp_continuousOn (hUc.mono hDN)).mul (hac.mono hDN)).integrableOn_compact hD
  have haint : IntegrableOn (diskMapConformalCoefficient g U) (Metric.closedBall (0 : ℂ) 1) :=
    (hac.mono hDN).integrableOn_compact hD
  have hArea : (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapConformalCoefficient g U z) =
      riemannianDiskArea g u := by
    rw [riemannianDiskArea_eq_of_extension g u U hUeq, riemannianArea]
    refine setIntegral_congr_fun measurableSet_closedBall (fun z hz => ?_)
    exact ((hconf z hz).areaDensity_eq_energy.trans (hconf z hz).coefficient_eq_energy.symm).symm
  have hT : (∫ z in Metric.closedBall (0 : ℂ) 1,
        -(ricciTensor (I := 𝓘(ℝ, E)) g (U z) (diskMapPartial U z 1) (diskMapPartial U z 1) +
          ricciTensor (I := 𝓘(ℝ, E)) g (U z) (diskMapPartial U z Complex.I)
            (diskMapPartial U z Complex.I))) =
      -((∫ z in Metric.closedBall (0 : ℂ) 1, diskMapSectionalDensity g U z) +
        (∫ z in Metric.closedBall (0 : ℂ) 1, metricScalarAt (I := 𝓘(ℝ, E)) g (U z) *
          diskMapConformalCoefficient g U z) / 2) := by
    rw [setIntegral_congr_fun measurableSet_closedBall
      (fun z hz => diskMap_neg_ricci_trace_eq g hdim (hconf z hz)) (g := fun z =>
        -(diskMapSectionalDensity g U z + metricScalarAt (I := 𝓘(ℝ, E)) g (U z) *
          diskMapConformalCoefficient g U z / 2))]
    rw [integral_neg, integral_add hsd (hRa.div_const 2), integral_div]
  have hmono : (∫ z in Metric.closedBall (0 : ℂ) 1, ρ * diskMapConformalCoefficient g U z) ≤
      ∫ z in Metric.closedBall (0 : ℂ) 1, metricScalarAt (I := 𝓘(ℝ, E)) g (U z) *
        diskMapConformalCoefficient g U z :=
    setIntegral_mono_on (haint.const_mul ρ) hRa measurableSet_closedBall
      (fun z hz => mul_le_mul_of_nonneg_right (hρ z hz) (diskMapConformalCoefficient_nonneg g U z))
  rw [integral_const_mul, hArea] at hmono
  rw [hT]
  linarith

theorem integral_neg_trace_ricci_le_scalarShift
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {t c : ℝ} (hdim : Module.finrank ℝ E = 3)
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    (hconf : ∀ q ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt g U q)
    (hharm : ∀ q ∈ Metric.ball (0 : ℂ) 1, diskMapTension g U q = 0)
    (hnon : ¬ ∃ c : M, ∀ z : closedDisk, u z = c)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ)
    (hR : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      -3 / (2 * (t + c)) ≤ metricScalarAt (I := 𝓘(ℝ, E)) g (U z)) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
        -(ricciTensor (I := 𝓘(ℝ, E)) g (U z) (diskMapPartial U z 1) (diskMapPartial U z 1) +
          ricciTensor (I := 𝓘(ℝ, E)) g (U z) (diskMapPartial U z Complex.I)
            (diskMapPartial U z Complex.I))) ≤
      3 * riemannianDiskArea g u / (4 * (t + c)) - 2 * Real.pi +
        ∫ θ in -Real.pi..Real.pi, diskMapTraceBoundaryDensity g U γ φ θ := by
  have h := integral_neg_trace_ricci_le g hdim hu hconf hharm hnon hγ hi hφ hm htrace hR
  have hcalc : -(-3 / (2 * (t + c)) / 2) * riemannianDiskArea g u =
      3 * riemannianDiskArea g u / (4 * (t + c)) := by
    by_cases hs : t + c = 0
    · simp [hs]
    · field_simp
      ring
  rw [hcalc] at h
  exact h

theorem integral_metricVariationDensity_le
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {t : ℝ} (hdim : Module.finrank ℝ E = 3)
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    (hderiv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ X Y : E,
      HasDerivAt (fun r : ℝ => (G r).inner (U z) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, E)) (G t) (U z) X Y) t)
    (hconf : ∀ q ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (G t) U q)
    (hharm : ∀ q ∈ Metric.ball (0 : ℂ) 1, diskMapTension (G t) U q = 0)
    (hnon : ¬ ∃ c : M, ∀ z : closedDisk, u z = c)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ)
    {ρ : ℝ}
    (hρ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ρ ≤ metricScalarAt (I := 𝓘(ℝ, E)) (G t) (U z)) :
    (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity G t U z) ≤
      -(ρ / 2) * riemannianDiskArea (G t) u - 2 * Real.pi +
        ∫ θ in -Real.pi..Real.pi, diskMapTraceBoundaryDensity (G t) U γ φ θ := by
  have h := integral_neg_trace_ricci_le (G t) hdim hu hconf hharm hnon hγ hi hφ hm htrace hρ
  rw [setIntegral_congr_fun measurableSet_closedBall (fun z hz =>
    diskMapMetricVariationDensity_eq_neg_ricciTrace_of_hasDerivAt
      (Ric := fun y X Y => ricciTensor (I := 𝓘(ℝ, E)) (G t) y X Y) (hderiv z hz))]
  exact h

theorem integral_metricVariationDensity_le_scalarShift
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {t c : ℝ} (hdim : Module.finrank ℝ E = 3)
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    (hderiv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ X Y : E,
      HasDerivAt (fun r : ℝ => (G r).inner (U z) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, E)) (G t) (U z) X Y) t)
    (hconf : ∀ q ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (G t) U q)
    (hharm : ∀ q ∈ Metric.ball (0 : ℂ) 1, diskMapTension (G t) U q = 0)
    (hnon : ¬ ∃ c : M, ∀ z : closedDisk, u z = c)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ)
    (hR : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      -3 / (2 * (t + c)) ≤ metricScalarAt (I := 𝓘(ℝ, E)) (G t) (U z)) :
    (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity G t U z) ≤
      3 * riemannianDiskArea (G t) u / (4 * (t + c)) - 2 * Real.pi +
        ∫ θ in -Real.pi..Real.pi, diskMapTraceBoundaryDensity (G t) U γ φ θ := by
  have h := integral_metricVariationDensity_le G hdim hu hderiv hconf hharm hnon hγ hi hφ hm
    htrace hR
  have hcalc : -(-3 / (2 * (t + c)) / 2) * riemannianDiskArea (G t) u =
      3 * riemannianDiskArea (G t) u / (4 * (t + c)) := by
    by_cases hs : t + c = 0
    · simp [hs]
    · field_simp
      ring
  rw [hcalc] at h
  exact h

theorem IsMorreyDisk.integral_metricVariationDensity_le_scalarShift
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {t c : ℝ} (hdim : Module.finrank ℝ E = 3)
    {γ₀ : freeLoop M} {u : C(closedDisk, M)} (hM : IsMorreyDisk (G t) γ₀ u)
    {U : ℂ → M} (hU : SmoothDiskExtension (E := E) u U)
    (hA : 0 < riemannianDiskArea (G t) u)
    (hderiv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ X Y : E,
      HasDerivAt (fun r : ℝ => (G r).inner (U z) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, E)) (G t) (U z) X Y) t)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ)
    (hR : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      -3 / (2 * (t + c)) ≤ metricScalarAt (I := 𝓘(ℝ, E)) (G t) (U z)) :
    (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity G t U z) ≤
      3 * riemannianDiskArea (G t) u / (4 * (t + c)) - 2 * Real.pi +
        ∫ θ in -Real.pi..Real.pi, diskMapTraceBoundaryDensity (G t) U γ φ θ :=
  DifferentialGeometry.Geometry.integral_metricVariationDensity_le_scalarShift G hdim hU
    hderiv (hM.conformal_of_extension_closedBall hU) (hM.tension_eq_zero_of_extension hU)
    (not_exists_const_of_riemannianDiskArea_pos (G t) hA) hγ hi hφ hm htrace hR

end DifferentialGeometry.Geometry
