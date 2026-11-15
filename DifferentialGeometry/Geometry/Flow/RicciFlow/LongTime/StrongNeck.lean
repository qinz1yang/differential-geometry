module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongNeckTrace

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian Set Filter
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem strong_neck_of_strong_neck_on_window (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hStrong2 : ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier,
      ∀ hR : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
      ∃ W : Geometry.Neck.SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 x,
        W.capTubeHasNeckChart Hp.epsilon ∧
        ∀ nk, W.alternative = Geometry.Neck.SpatialCanonicalAlternative.neck nk →
          ∃ (U : TopologicalSpace.Opens s.stage.Carrier) (hxU : x ∈ U)
            (a : Icc (0 : ℝ) s.history.horizon)
            (E : RegularOpenBackwardTraceWithCrossings s.history (s.history.activeStage a) U)
            (S : SolutionOn (I := ThreeModel) (M := U)
              (RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
                (sub_le_self _ (inv_nonneg.mpr
                  (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le)))),
            (a : ℝ) = s.time - (metricScalarAt s.metric x)⁻¹ ∧
            IsSolutionOn S ∧
            (∀ v : Icc (0 : ℝ) s.history.horizon, ∀ hav : a ≤ v,
              S.base.metric v =
                localPullMetric (s.history.stageMetric (s.history.activeStage v) v)
                  (E.atStage (s.history.activeStage v) (s.history.activeStage_mono hav)
                    (Fin.le_last _))
                  (E.atStage_isLocalDiffeomorph _ _ _)) ∧
            S.base.metric s.time = s.metric.restrictOpen U ∧
            Nonempty (StrongNeck S Hp.epsilon ⟨x, hxU⟩ s.time))
    :
    ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier,
      ∀ hR : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
      ∃ W : Geometry.Neck.SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 x,
        W.capTubeHasNeckChart Hp.epsilon ∧
        ∀ nk, W.alternative = Geometry.Neck.SpatialCanonicalAlternative.neck nk →
          ∃ (U : TopologicalSpace.Opens s.stage.Carrier) (hxU : x ∈ U)
            (S : SolutionOn (I := ThreeModel) (M := U)
              (RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
                (sub_le_self _ (inv_nonneg.mpr
                  (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le)))),
            IsSolutionOn S ∧ S.base.metric s.time = s.metric.restrictOpen U ∧
            Nonempty (StrongNeck S Hp.epsilon ⟨x, hxU⟩ s.time) := by
  obtain ⟨T, hT⟩ := hStrong2
  refine ⟨T, fun s hs x hR => ?_⟩
  obtain ⟨W, hchart, hnk⟩ := hT s hs x hR
  refine ⟨W, hchart, fun nk hnk' => ?_⟩
  obtain ⟨U, hxU, _a, _E, S, -, hS, -, hterm, hneck⟩ := hnk nk hnk'
  exact ⟨U, hxU, S, hS, hterm, hneck⟩

end DifferentialGeometry.RicciFlow.LongTime
