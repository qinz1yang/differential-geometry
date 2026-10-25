import Mathlib
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.ChartLocalPicard
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.ChartOverlapUniqueness
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.Selection
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.ChartBridge
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.ManifoldFlowFamily
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Regularity.IntegralCurveFromJointC1
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.GlobalClosedManifold
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothInSpace.Basic
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.EigenCombination
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.DeTurckNonlinearity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import DifferentialGeometry.Geometry.Flow.RicciFlow.DeTurck.PullbackEvaluationChainRule
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Bijective.GlobalGluing

open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow

open Bundle Filter
open scoped _root_.Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.RicciFlow.DeTurck
open DifferentialGeometry.RicciFlow.Pullback
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem interior_local_flow_existence
    (X_DT : ℝ → ∀ x : M, TangentSpace I x) (α : M)
    (hCont : ContinuousOn (Function.uncurry (fun t x => X_DT t x))
      (Set.univ : Set (ℝ × M)))
    (hLip : ∃ L K r : ℝ, 0 < L ∧ 0 < r ∧ 0 ≤ K ∧
      ∀ t ∈ Set.Icc (0 : ℝ) L,
        LipschitzOnWith (Real.toNNReal K)
          (fun y : E => (X_DT t ((chartAt H α).symm (I.symm y)) : E))
          (Metric.ball (I ((chartAt H α) α)) r)) :
    ∃ T : ℝ, 0 < T ∧ ∃ r' : ℝ, 0 < r' ∧
      ∃ flow : E → ℝ → E,
        (∀ y ∈ Metric.closedBall (I ((chartAt H α) α)) r',
          flow y 0 = y ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            HasDerivWithinAt (flow y)
              ((X_DT t ((chartAt H α).symm (I.symm (flow y t)))) : E)
              (Set.Icc (0 : ℝ) T) t) :=
  time_dependent_vf_chart_local_picard_with_lipschitz (I := I) X_DT α hCont hLip

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem chartCover_orbit_hasMFDerivWithinAt
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (T : ℝ) (Φcc : ℝ → M → M)
    (hper : ∀ α : M, ChartLocalPicardData (I := I) X α)
    (hTle : ∀ α : M, T ≤ (hper α).T)
    (hrepr : ∀ x : M, ∃ α : M, x ∈ (hper α).U ∧ ∀ s : ℝ, Φcc s x =
      (chartAt H α).symm (I.symm ((hper α).flow (I ((chartAt H α) x)) s)))
    (hconf : ∀ x : M, ∀ α : M, x ∈ (hper α).U →
      ∀ t : ℝ, 0 < t → t < T →
        ((hper α).flow (I ((chartAt H α) x))) ⁻¹' (Set.range I) ∈
          𝓝[Set.Icc (0 : ℝ) (hper α).T] t)
    (htgt : ∀ x : M, ∀ α : M, x ∈ (hper α).U →
      ∀ t : ℝ, 0 < t → t < T →
        (hper α).flow (I ((chartAt H α) x)) t ∈ (extChartAt I α).target) :
    ∀ t : ℝ, 0 < t → t < T → ∀ x : M, ∃ α : M, x ∈ (hper α).U ∧
      (∀ s : ℝ, Φcc s x =
        (chartAt H α).symm (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) ∧
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φcc s x)
        (Set.Icc (0 : ℝ) (hper α).T) t
        ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (Set.range I)
            ((hper α).flow (I ((chartAt H α) x)) t)) ∘L
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (X t (Φcc t x)))) := by
  exact DifferentialGeometry.Analysis.ODE.chartCover_orbit_hasMFDerivWithinAt (I := I)
    X T Φcc hper hTle hrepr hconf htgt

private structure ChartFlowEngineInputs
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hper : ∀ α : M, ChartLocalPicardData (I := I) X α)
    (hperNeg : ∀ α : M, ChartLocalPicardData (I := I) (fun t x => -(X t x)) α) where
  localFwd : ∀ (Φ : ℝ → M → M) (T : ℝ), 0 < T →
      (∀ x : M, ∃ α : M, x ∈ (hper α).U ∧
        ∀ s : ℝ, Φ s x = (chartAt H α).symm
          (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) →
      ∀ x : M, ∃ (ρ : ℝ) (_ : 0 < ρ) (flow : E → ℝ → E),
        ContDiffOn ℝ ∞ (Function.uncurry flow)
          (Metric.ball (I ((chartAt H x) x)) ρ ×ˢ Set.Ioo 0 T) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ y ∈ (chartAt H x).source,
          I ((chartAt H x) y) ∈ Metric.ball (I ((chartAt H x) x)) ρ →
          Φ s y = (chartAt H x).symm (I.symm (flow (I ((chartAt H x) y)) s))) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) T,
          I.symm (flow (I ((chartAt H x) x)) t) ∈ (chartAt H x).target)
  localRev : ∀ (Ψ : ℝ → M → M) (T : ℝ), 0 < T →
      (∀ x : M, ∃ α : M, x ∈ (hperNeg α).U ∧
        ∀ s : ℝ, Ψ s x = (chartAt H α).symm
          (I.symm ((hperNeg α).flow (I ((chartAt H α) x)) s))) →
      ∀ x : M, ∃ (ρ : ℝ) (_ : 0 < ρ) (flow : E → ℝ → E),
        ContDiffOn ℝ ∞ (Function.uncurry flow)
          (Metric.ball (I ((chartAt H x) x)) ρ ×ˢ Set.Ioo 0 T) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ y ∈ (chartAt H x).source,
          I ((chartAt H x) y) ∈ Metric.ball (I ((chartAt H x) x)) ρ →
          Ψ s y = (chartAt H x).symm (I.symm (flow (I ((chartAt H x) y)) s))) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) T,
          I.symm (flow (I ((chartAt H x) x)) t) ∈ (chartAt H x).target)
  bijPerChart : ∀ (Φ Ψ : ℝ → M → M),
      (∀ x, Φ 0 x = x) → (∀ x, Ψ 0 x = x) →
      (∀ x : M, ∃ α : M, ∀ s : ℝ,
        Φ s x = (chartAt H α).symm
          (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) →
      (∀ x : M, ∃ α : M, ∀ s : ℝ,
        Ψ s x = (chartAt H α).symm
          (I.symm ((hperNeg α).flow (I ((chartAt H α) x)) s))) →
      ∀ α : M,
        ∃ S_α : ℝ, 0 < S_α ∧
          ∀ x ∈ (hper α).U ∩ (hperNeg α).U,
            ∀ s ∈ Set.Ico (0 : ℝ) S_α,
              Ψ s (Φ s x) = x ∧ Φ s (Ψ s x) = x

private noncomputable def flowBijectiveHorizon
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hper : ∀ α : M, ChartLocalPicardData (I := I) X α)
    (hperNeg : ∀ α : M, ChartLocalPicardData (I := I) (fun t x => -(X t x)) α)
    (hinputs : ChartFlowEngineInputs (I := I) X hper hperNeg) : ℝ :=
  DifferentialGeometry.Analysis.ODE.flowBijectiveHorizon (I := I) X hper hperNeg
    hinputs.bijPerChart

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem interior_flow_uniqueness_glue
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (T : ℝ) (hT : 0 < T)
    (hper : ∀ α : M, ChartLocalPicardData (I := I) X α)
    (hperNeg : ∀ α : M, ChartLocalPicardData (I := I) (fun t x => -(X t x)) α)
    (hTle : ∀ α : M, T ≤ (hper α).T)
    (hinputs : ChartFlowEngineInputs (I := I) X hper hperNeg)
    (hThoriz : T ≤ flowBijectiveHorizon (I := I) X hper hperNeg hinputs)
    (hconf : ∀ x : M, ∀ α : M, x ∈ (hper α).U →
      ∀ t : ℝ, 0 < t → t < T →
        ((hper α).flow (I ((chartAt H α) x))) ⁻¹' (Set.range I) ∈
          𝓝[Set.Icc (0 : ℝ) (hper α).T] t)
    (htgt : ∀ x : M, ∀ α : M, x ∈ (hper α).U →
      ∀ t : ℝ, 0 < t → t < T →
        (hper α).flow (I ((chartAt H α) x)) t ∈ (extChartAt I α).target) :
    ∃ Φcc : ℝ → M → M, (∀ x : M, Φcc 0 x = x) ∧
      (∀ x : M, ∃ α : M, ∀ s : ℝ, Φcc s x =
        (chartAt H α).symm (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) T, ∃ d : M ≃ₘ⟮I, I⟯ M, ∀ x : M, d x = Φcc t x) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∃ α : M, x ∈ (hper α).U ∧
        (∀ s : ℝ, Φcc s x =
          (chartAt H α).symm (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) ∧
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φcc s x)
          (Set.Icc (0 : ℝ) (hper α).T) t
          ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (Set.range I)
              ((hper α).flow (I ((chartAt H α) x)) t)) ∘L
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (X t (Φcc t x))))) := by
  exact DifferentialGeometry.Analysis.ODE.exists_globalFlow_of_chartLocalFlows (I := I)
    X T hT hper hperNeg hTle hinputs.localFwd hinputs.localRev hinputs.bijPerChart
    hconf htgt hThoriz

end DifferentialGeometry.RicciFlow
