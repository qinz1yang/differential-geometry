module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.ExponentCongruence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Time.LowOrderOperators

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

abbrev SecondOrder.metricThirdOrderSobolevToMetricH2 (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g :=
  tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
    (by norm_num)

theorem lowRadialHs_eq_self
    (g : SmoothRiemannianMetric I M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {v : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g}
    (hsymm : symmHs (I := I) (M := M) g (by norm_num : (0 : ℝ) ≤ 2) v = v)
    (hv : ‖v‖ ≤ ρ) :
    lowRadialHs (I := I) (M := M) g ρ v = v := by
  refine (lowRadialHs_eq (I := I) (M := M) g hρ v).trans ?_
  refine Eq.trans (congrArg (ballRetraction ρ) hsymm) ?_
  exact ballRetraction_eq_self_of_mem hv

theorem lowRadialH3_eq_self
    (g : SmoothRiemannianMetric I M) {ρ : ℝ} (hρ : 0 < ρ)
    {u : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g}
    (hsymm : symmHs (I := I) (M := M) g (by norm_num : (0 : ℝ) ≤ 3) u = u)
    (hu : ‖SecondOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g u‖ ≤ ρ) :
    lowRadialH3 (I := I) (M := M) g ρ u = u := by
  refine (lowRadialH3_eq (I := I) (M := M) g hρ u).trans ?_
  refine Eq.trans
    (congrArg (lowScaleCutoff (SecondOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g) ρ) hsymm) ?_
  exact lowScaleCutoff_eq_self _
    (tensorHsInclusion_injective (I := I) (M := M) (g := g)
      (r := 0) (s := 2) (by norm_num)) hu

theorem low_radial_retractions_eq_self_almost_everywhere
    (g : SmoothRiemannianMetric I M) {T ρ R : ℝ} (hρ : 0 < ρ) (hRρ : R ≤ ρ)
    {u : ℝ → DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g}
    (hsymm : ∀ᵐ t ∂timeMeasure T,
      symmHs (I := I) (M := M) g (by norm_num : (0 : ℝ) ≤ 3) (u t) = u t)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖SecondOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g (u t)‖ ≤ R) :
    (∀ᵐ t ∂timeMeasure T,
        lowRadialH3 (I := I) (M := M) g ρ (u t) = u t) ∧
      (∀ᵐ t ∂timeMeasure T,
        lowRadialHs (I := I) (M := M) g ρ
            (SecondOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g (u t)) =
          SecondOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g (u t)) := by
  constructor
  · filter_upwards [hsymm, hball] with t hs hb
    exact lowRadialH3_eq_self (I := I) (M := M) g hρ hs (hb.trans hRρ)
  · filter_upwards [hsymm, hball] with t hs hb
    refine lowRadialHs_eq_self (I := I) (M := M) g hρ.le ?_ (hb.trans hRρ)
    have hcomm := DFunLike.congr_fun
      (symmHs_incl (I := I) (M := M) g
        (τ := (2 : ℝ)) (σ := (3 : ℝ))
        (by norm_num) (by norm_num) (by norm_num)) (u t)
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    refine hcomm.symm.trans ?_
    exact congrArg (SecondOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g) hs

end DifferentialGeometry.RicciFlow.IntrinsicSpectral

end
