module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongChainRestrictInv
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongSupplyPackMain

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery
open Set Filter TopologicalSpace
open scoped Topology NNReal ContDiff Manifold

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hfull_of_stateStrong {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (S : History.PreparedSpatialChain pBase C P g)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower) (q : CutoffParameters)
    (hpref : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
      q.neckRadius t = (S.observation n).parameters.neckRadius t)
    (C1 C2 : ℝ)
    (hstrong : ∀ n : ℕ, ∀ t : Icc (0 : ℝ) (S.state n).history.toHistory.horizon,
      (t : ℝ) < preparedSpatialHorizon n →
      (S.state n).history.time ((S.state n).history.toHistory.activeStage t) < (t : ℝ) →
      ∀ x : ((S.state n).history.toHistory.stageAt t).Carrier,
        ((S.state n).parameters.neckRadius t ^ 2)⁻¹ < metricScalarAt
          ((S.state n).history.toHistory.stageMetric
            ((S.state n).history.toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((S.state n).history.toHistory.stageMetric
            ((S.state n).history.toHistory.activeStage t) t) C.epsilon C1 C2 x,
          W.capTubeHasNeckChart C.epsilon ∧
          ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
            ∃ (s' : ℝ) (G : ((S.state n).history.stage
                ((S.state n).history.toHistory.activeStage t)).IncomingSlab
                ((S.state n).history.time ((S.state n).history.toHistory.activeStage t)) s'),
              (∀ τ ∈ Icc ((S.state n).history.time
                  ((S.state n).history.toHistory.activeStage t)) (t : ℝ),
                G.flow.metric τ = (S.state n).history.toHistory.stageMetric
                  ((S.state n).history.toHistory.activeStage t) τ) ∧
              (S.state n).history.toHistory.HistoryStrongNeckFull
                ((S.state n).history.toHistory.activeStage t) G C.epsilon x t) :
    ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier, (q.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric C.epsilon C1 C2 x,
        W.capTubeHasNeckChart C.epsilon ∧
        ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
          ∃ (s' : ℝ)
            (G : s.stage.IncomingSlab (s.history.time (Fin.last s.history.eventCount)) s'),
            (∀ τ ∈ Icc (s.history.time (Fin.last s.history.eventCount)) s.time,
              G.flow.metric τ = s.history.stageMetric (Fin.last s.history.eventCount) τ) ∧
            s.history.HistoryStrongNeckFull (Fin.last s.history.eventCount) G C.epsilon x
              s.time := by
  obtain ⟨Ftower, Fctrl⟩ := F
  change Ftower = S.tower at hTower
  subst hTower
  refine ⟨0, fun s _ x hR => ?_⟩
  have htN : s.time ≤ ((⌈s.time⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hNlt : ((⌈s.time⌉₊ : ℕ) : ℝ) < (3 : ℝ) ^ ⌈s.time⌉₊ := DifferentialGeometry.Analysis.Calculus.nat_lt_three_pow _
  let H := (S.state (⌈s.time⌉₊ + 1)).history
  have hHhor : H.toHistory.horizon = (3 : ℝ) ^ ⌈s.time⌉₊ := (S.state _).horizon_eq
  let a : Icc (0 : ℝ) H.toHistory.horizon := S.observationTime ⌈s.time⌉₊
  let t' : Icc (0 : ℝ) (H.toHistory.restrict a).horizon := ⟨s.time, s.positive.le, htN⟩
  let tH : Icc (0 : ℝ) H.toHistory.horizon := ⟨t'.1, t'.2.1, t'.2.2.trans a.2.2⟩
  have R1 : (H.toHistory.restrict tH).SamePresentation s.history :=
    (H.toHistory.restrict_restrict a t').symm
  have hcast : Fin.cast (congrArg (· + 1) R1.count_eq)
      (Fin.last (H.toHistory.restrict tH).eventCount) = Fin.last s.history.eventCount :=
    Fin.ext R1.count_eq
  have hstage : (H.toHistory.restrict tH).stage (Fin.last _) = s.stage :=
    (R1.stage_eq _).trans (congrArg s.history.stage hcast)
  have htime : (H.toHistory.restrict tH).time (Fin.last _) =
      s.history.time (Fin.last s.history.eventCount) :=
    (R1.time_eq _).trans (congrArg s.history.time hcast)
  have hdom : s.time ∈ (H.toHistory.restrict tH).stageDomain (Fin.last _) := by
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last]
    exact ⟨(H.toHistory.restrict tH).time_le_horizon, le_rfl⟩
  have hmetric : HEq (H.toHistory.stageMetric (H.toHistory.activeStage tH) s.time) s.metric := by
    have h1 := H.toHistory.restrict_stageMetric tH (Fin.last _) s.time hdom
    have h2 := R1.metric_heq (Fin.last _) s.time hdom
    rw [hcast] at h2
    exact h1.symm.trans h2
  let xH : (H.toHistory.stageAt tH).Carrier := DifferentialGeometry.RicciFlow.LongTime.castPoint hstage.symm x
  have hxH : HEq xH x := s16d_castPoint_heq hstage.symm x
  have hscal := SpatialCanonicalWitness.metricScalarAt_eq_of_heq hstage hmetric hxH
  have hρ : q.neckRadius s.time = (S.state (⌈s.time⌉₊ + 1)).parameters.neckRadius s.time :=
    hpref _ s.time ⟨s.positive.le, htN⟩
  have hthr : ((S.state (⌈s.time⌉₊ + 1)).parameters.neckRadius tH ^ 2)⁻¹ < metricScalarAt
      (H.toHistory.stageMetric (H.toHistory.activeStage tH) tH) xH := by
    change ((S.state (⌈s.time⌉₊ + 1)).parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt
      (H.toHistory.stageMetric (H.toHistory.activeStage tH) s.time) xH
    rw [← hρ]
    exact hR.trans_eq hscal.symm
  have hE : (tH : ℝ) < preparedSpatialHorizon (⌈s.time⌉₊ + 1) := by
    change s.time < (3 : ℝ) ^ ⌈s.time⌉₊
    linarith
  have hreg : H.time (H.toHistory.activeStage tH) < (tH : ℝ) := by
    change (H.toHistory.restrict tH).time (Fin.last _) < s.time
    rw [htime]
    exact s.preceding
  obtain ⟨W, hW, hneck⟩ := hstrong (⌈s.time⌉₊ + 1) tH hE hreg xH hthr
  obtain ⟨W', hW', hrefl⟩ := s16d_witness_transport hstage hmetric hxH W hW
  refine ⟨W', hW', fun nk' hnk' => ?_⟩
  obtain ⟨nk, hnk⟩ := hrefl nk' hnk'
  obtain ⟨s', G, hGa, hGf⟩ := hneck nk hnk
  have hK := H.toHistory.historyStrongNeckFull_restrict tH (Fin.last _) G hGf
  have hGK := H.toHistory.incomingAgree_restrict_last tH G (t := s.time) le_rfl hGa
  refine ⟨s', castSlab hstage htime G, ?_, ?_⟩
  · exact EventData.ObservedHistory.incomingAgree_of_samePresentation_last R1
      (s16d_castSlab_heq hstage htime G) le_rfl hGK
  · exact EventData.ObservedHistory.HistoryStrongNeckFull.of_samePresentation R1 R1.count_eq
      (s16d_castSlab_heq hstage htime G) hxH hK

theorem strongCanonicalSupply_of_stateStrong {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : History.PreparedSpatialChain pBase C P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) (q : CutoffParameters)
    (hpref : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
      q.neckRadius t = (S.observation n).parameters.neckRadius t)
    (C1 C2 : ℝ)
    (hstrong : ∀ n : ℕ, ∀ t : Icc (0 : ℝ) (S.state n).history.toHistory.horizon,
      (t : ℝ) < preparedSpatialHorizon n →
      (S.state n).history.time ((S.state n).history.toHistory.activeStage t) < (t : ℝ) →
      ∀ x : ((S.state n).history.toHistory.stageAt t).Carrier,
        ((S.state n).parameters.neckRadius t ^ 2)⁻¹ < metricScalarAt
          ((S.state n).history.toHistory.stageMetric
            ((S.state n).history.toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((S.state n).history.toHistory.stageMetric
            ((S.state n).history.toHistory.activeStage t) t) C.epsilon C1 C2 x,
          W.capTubeHasNeckChart C.epsilon ∧
          ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
            ∃ (s' : ℝ) (G : ((S.state n).history.stage
                ((S.state n).history.toHistory.activeStage t)).IncomingSlab
                ((S.state n).history.time ((S.state n).history.toHistory.activeStage t)) s'),
              (∀ τ ∈ Icc ((S.state n).history.time
                  ((S.state n).history.toHistory.activeStage t)) (t : ℝ),
                G.flow.metric τ = (S.state n).history.toHistory.stageMetric
                  ((S.state n).history.toHistory.activeStage t) τ) ∧
              (S.state n).history.toHistory.HistoryStrongNeckFull
                ((S.state n).history.toHistory.activeStage t) G C.epsilon x t) :
    strongCanonicalSupply F q.neckRadius C.epsilon C1 C2 :=
  strongCanonicalSupply_of_pointwise_full
    (hfull_of_stateStrong S F hTower q hpref C1 C2 hstrong)

theorem exists_w1_params_strong {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (S : History.PreparedSpatialChain pBase C P g)
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u})
    (hstrong : ∀ n : ℕ, ∀ t : Icc (0 : ℝ) (S.state n).history.toHistory.horizon,
      (t : ℝ) < preparedSpatialHorizon n →
      (S.state n).history.time ((S.state n).history.toHistory.activeStage t) < (t : ℝ) →
      ∀ x : ((S.state n).history.toHistory.stageAt t).Carrier,
        ((S.state n).parameters.neckRadius t ^ 2)⁻¹ < metricScalarAt
          ((S.state n).history.toHistory.stageMetric
            ((S.state n).history.toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((S.state n).history.toHistory.stageMetric
            ((S.state n).history.toHistory.activeStage t) t) C.epsilon (max C.C1s C.Cbirth)
            (max C.C2s (max C.Cbirth (C.Cgrad : ℝ))) x,
          W.capTubeHasNeckChart C.epsilon ∧
          ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
            ∃ (s' : ℝ) (G : ((S.state n).history.stage
                ((S.state n).history.toHistory.activeStage t)).IncomingSlab
                ((S.state n).history.time ((S.state n).history.toHistory.activeStage t)) s'),
              (∀ τ ∈ Icc ((S.state n).history.time
                  ((S.state n).history.toHistory.activeStage t)) (t : ℝ),
                G.flow.metric τ = (S.state n).history.toHistory.stageMetric
                  ((S.state n).history.toHistory.activeStage t) τ) ∧
              (S.state n).history.toHistory.HistoryStrongNeckFull
                ((S.state n).history.toHistory.activeStage t) G C.epsilon x t) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
      (records : CutoffRecords F q) (ε C1 C2 : ℝ),
      F.tower = S.tower ∧ ε = C.epsilon ∧
      (q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
        q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy) ∧
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t) ∧
      CanonicalConstantsSupply ε C1 C2 ∧ (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
      AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
      HistoryCanonicalSupply F q.neckRadius ε C1 C2 ∧
      (∀ n i b, ((records n i).static b).hasCanonicalWindow) ∧
      (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (F.tower.history n).NoncollapsedBefore (κ t) ε t) ∧
      Tendsto q.delta atTop (𝓝 0) ∧ RecentCutoffSupply records ∧
      CollarWindowSupply.{u} q ∧ ModelConstraintsSupply q εProf.{u} ∧
      ConeEpsilonSupply ε ∧ strongCanonicalSupply F q.neckRadius ε C1 C2 := by
  obtain ⟨F, q, κ, records, hTower, hstatic, hκ, hκanti, hδanti, hρanti, hpref, -, hcan, hwin,
    hnc, -, hδlim, hrecent⟩ := S.exists_surgery_with_spatial_control_and_decay
  obtain ⟨hfixed, hrad, hord, hacc, -⟩ := hstatic
  refine ⟨F, q, κ, records, C.epsilon, max C.C1s C.Cbirth,
    max C.C2s (max C.Cbirth (C.Cgrad : ℝ)), hTower, rfl, ⟨hfixed, hrad, hord, hacc⟩, fun t ht => ?_,
    canonicalConstantsSupply_of_closedBirthConstants C, hκ, hκanti, hδanti, hρanti,
    hcan, hwin, hnc, hδlim, hrecent, collarWindowSupply_of_static hfixed hrad hP3,
    modelConstraintsSupply_of_static hacc hord hrad hprof,
    coneEpsilonSupply_of_closedBirth C,
    strongCanonicalSupply_of_stateStrong S F hTower q (fun n t ht => (hpref n t ht).2.1)
      _ _ hstrong⟩
  change q.delta t = ((S.observation (Nat.ceil t)).parameters).delta t
  exact (hpref (Nat.ceil t) t ⟨ht, Nat.le_ceil t⟩).1

end DifferentialGeometry.RicciFlow.LongTime

end
