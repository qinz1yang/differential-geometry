module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ClosedBirthConstantsStrong
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.RecursionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.SurgeryDistance

public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.RicciFlow.Surgery.Topology

open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
universe u

theorem exists_prepared_spatial_chains_from_initial_with_distance_scalars :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧ ∃ C : Surgery.ClosedBirthConstants,
    C.epsilon ≤ DifferentialGeometry.RicciFlow.LongTime.εStrong.{u} ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric),
    ∃ (pBase : CutoffParameters) (base : PreparedSpatialState pBase C P g 0 1),
      base.history = RetainedCoreHistory.atZero P g ∧ base.radius ≤ 1 ∧
      base.DistanceData Cdist ∧
      ∀ (budget : ∀ (n : ℕ)
      (L : PreparedSpatialState pBase C P g (Surgery.preparedSpatialHorizon n) ((3 : ℝ) ^ n)),
      ClosedBirthPreparedClass pBase C
        (L.native.stage (Fin.last L.native.eventCount))
        (L.native.initialMetric (Fin.last L.native.eventCount))
        ((3 : ℝ) ^ (n + 1) - L.history.time (Fin.last L.history.eventCount)) → ℝ → ℝ),
      (∀ n L future r, 0 < budget n L future r) →
    ∃ S : PreparedSpatialChain pBase C P g,
      S.state 0 = base ∧ (∀ n, (S.state n).DistanceData Cdist) ∧
      ∀ n, ∃ (future : ClosedBirthPreparedClass pBase C
          ((S.state n).native.stage (Fin.last (S.state n).native.eventCount))
          ((S.state n).native.initialMetric (Fin.last (S.state n).native.eventCount))
          ((3 : ℝ) ^ (n + 1) -
            (S.state n).history.time (Fin.last (S.state n).history.eventCount))) (r : ℝ),
        0 < r ∧ (S.state (n + 1)).radius = r ∧
        HEq (S.state (n + 1)).prepared future ∧ S.accuracy n ≤ budget n (S.state n) future r := by
  obtain ⟨Cdist, hCdist, fixed, recenter, C, hεs, _, prepareClass, analytic, makeBase⟩ :=
    exists_closedBirthConstants_strong.{u} 1 1 one_pos one_pos
  refine ⟨Cdist, hCdist, C, hεs, ?_⟩
  intro P g
  obtain ⟨pBase, prepared, base, _, _, hfixed, hrc, _, _, hDistance, hS⟩ := makeBase P g
  rcases hS with ⟨hbase, _, _, _, _, _, _, _, _, _, hrbase, _, _⟩
  refine ⟨pBase, base, hbase, hrbase, hDistance, ?_⟩
  intro budget hbudget
  exact exists_prepared_spatial_chain_with_distance_scalars Cdist pBase C
    (by simpa only [hfixed, hrc] using prepareClass)
    analytic base hbase hDistance hrbase budget hbudget

theorem exists_prepared_spatial_chains_from_initial :
    ∃ C : Surgery.ClosedBirthConstants,
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric),
    ∃ (pBase : CutoffParameters) (base : PreparedSpatialState pBase C P g 0 1),
      base.history = RetainedCoreHistory.atZero P g ∧ base.radius ≤ 1 ∧
      ∀ (budget : ∀ (n : ℕ)
      (L : PreparedSpatialState pBase C P g (Surgery.preparedSpatialHorizon n) ((3 : ℝ) ^ n)),
      ClosedBirthPreparedClass pBase C
        (L.native.stage (Fin.last L.native.eventCount))
        (L.native.initialMetric (Fin.last L.native.eventCount))
        ((3 : ℝ) ^ (n + 1) - L.history.time (Fin.last L.history.eventCount)) → ℝ → ℝ),
      (∀ n L future r, 0 < budget n L future r) →
    ∃ S : PreparedSpatialChain pBase C P g,
      S.state 0 = base ∧
      ∀ n, ∃ (future : ClosedBirthPreparedClass pBase C
          ((S.state n).native.stage (Fin.last (S.state n).native.eventCount))
          ((S.state n).native.initialMetric (Fin.last (S.state n).native.eventCount))
          ((3 : ℝ) ^ (n + 1) -
            (S.state n).history.time (Fin.last (S.state n).history.eventCount))) (r : ℝ),
        0 < r ∧ (S.state (n + 1)).radius = r ∧
        HEq (S.state (n + 1)).prepared future ∧ S.accuracy n ≤ budget n (S.state n) future r := by
  obtain ⟨_, _, distanceResult⟩ :=
    exists_prepared_spatial_chains_from_initial_with_distance_scalars.{u}
  obtain ⟨C, -, distanceProjectionh1⟩ := distanceResult
  refine ⟨C, ?_⟩
  intro P g
  have distanceProjectionh2 := @distanceProjectionh1 P g
  obtain ⟨pBase, base, distanceProjectionh3⟩ := distanceProjectionh2
  refine ⟨pBase, base, ?_⟩
  obtain ⟨distanceProjectionfield4, distanceProjectionfield5, distanceProjectionh6⟩ :=
    distanceProjectionh3
  refine ⟨distanceProjectionfield4, distanceProjectionfield5, ?_⟩
  intro budget distanceProjectionx7
  have distanceProjectionh8 := distanceProjectionh6.2 budget distanceProjectionx7
  obtain ⟨S, distanceProjectionh9⟩ := distanceProjectionh8
  refine ⟨S, ?_⟩
  obtain ⟨distanceProjectionfield10, distanceProjectionh11⟩ := distanceProjectionh9
  refine ⟨distanceProjectionfield10, ?_⟩
  exact (distanceProjectionh11.2)

section

open DifferentialGeometry.Geometry.Curvature

theorem exists_prepared_surgery_with_spatial_control_decay_and_distance_scalars :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧ ∃ C : Surgery.ClosedBirthConstants,
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric),
    ∃ (pBase : CutoffParameters) (base : PreparedSpatialState pBase C P g 0 1),
      base.history = RetainedCoreHistory.atZero P g ∧ base.radius ≤ 1 ∧
      base.DistanceData Cdist ∧
      ∀ (budget : ∀ (n : ℕ)
      (L : PreparedSpatialState pBase C P g (Surgery.preparedSpatialHorizon n) ((3 : ℝ) ^ n)),
      ClosedBirthPreparedClass pBase C
        (L.native.stage (Fin.last L.native.eventCount))
        (L.native.initialMetric (Fin.last L.native.eventCount))
        ((3 : ℝ) ^ (n + 1) - L.history.time (Fin.last L.history.eventCount)) → ℝ → ℝ),
      (∀ n L future r, 0 < budget n L future r) →
    ∃ (S : PreparedSpatialChain pBase C P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
      (records : ∀ n, ∀ i : Fin (F.tower.history n).eventCount,
        GeometricCutoffRecord (F.tower.history n).toHistory i q),
      S.state 0 = base ∧ (∀ n, (S.state n).DistanceData Cdist) ∧
      (∀ n, ∃ (future : ClosedBirthPreparedClass pBase C
          ((S.state n).native.stage (Fin.last (S.state n).native.eventCount))
          ((S.state n).native.initialMetric (Fin.last (S.state n).native.eventCount))
          ((3 : ℝ) ^ (n + 1) -
            (S.state n).history.time (Fin.last (S.state n).history.eventCount))) (r : ℝ),
        0 < r ∧ (S.state (n + 1)).radius = r ∧
        HEq (S.state (n + 1)).prepared future ∧ S.accuracy n ≤ budget n (S.state n) future r) ∧
      F.tower = S.tower ∧
      (∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount),
        ((F.tower.history n).toHistory.event i).HasUniformDistanceScalar Cdist) ∧
      (q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
        q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy ∧
        q.recenterConstant = pBase.recenterConstant) ∧
      (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
      AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
      (∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
        q.delta t = (S.observation n).parameters.delta t ∧
        q.neckRadius t = (S.observation n).parameters.neckRadius t ∧
        q.protectedRadius t = (S.observation n).parameters.protectedRadius t) ∧
      (∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
        (j : Fin (S.observation n).history.eventCount), i.val = j.val →
        HEq (records n i).nominalRadius ((S.observation n).records j).nominalRadius ∧
        HEq (records n i).delta ((S.observation n).records j).delta ∧
        HEq (records n i).order ((S.observation n).records j).order ∧
        HEq (records n i).neck ((S.observation n).records j).neck ∧
        HEq (records n i).static ((S.observation n).records j).static) ∧
      (∀ (n : ℕ) (t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
        (x : ((F.tower.history n).toHistory.stageAt t).Carrier),
        (q.neckRadius t ^ 2)⁻¹ < metricScalarAt
          ((F.tower.history n).toHistory.stageMetric
            ((F.tower.history n).toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          ((F.tower.history n).toHistory.stageMetric
            ((F.tower.history n).toHistory.activeStage t) t)
          C.epsilon (max C.C1s C.Cbirth) (max C.C2s (max C.Cbirth (C.Cgrad : ℝ))) x,
          W.capTubeHasNeckChart C.epsilon) ∧
      (∀ n i b, ((records n i).static b).hasCanonicalWindow) ∧
      (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (F.tower.history n).NoncollapsedBefore (κ t) C.epsilon t) ∧
      (∃ hc : Monotone (fun n => (F.tower.history n).eventCount),
        ∀ (m n : ℕ) (hmn : m ≤ n),
          (F.tower.initial m).IsPrefixOf (F.tower.initial n) ∧
          ∀ i : Fin (F.tower.history m).eventCount,
            HEq (records n (i.castLE (hc hmn))).nominalRadius (records m i).nominalRadius ∧
            HEq (records n (i.castLE (hc hmn))).delta (records m i).delta ∧
            HEq (records n (i.castLE (hc hmn))).order (records m i).order ∧
            HEq (records n (i.castLE (hc hmn))).neck (records m i).neck ∧
            HEq (records n (i.castLE (hc hmn))).static (records m i).static) ∧
      Filter.Tendsto q.delta Filter.atTop (nhds (0 : ℝ)) ∧
      ∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
        ∀ t : ℝ, T ≤ t → ∀ n : ℕ,
        ∀ i : Fin (F.tower.history n).eventCount,
          (F.tower.history n).time i.succ ∈ Icc (t / 2) t →
          ∀ h, (records n i).nominalRadius h ≤ η * q.neckRadius t := by
  obtain ⟨Cdist, hCdist, C, -, makeBase⟩ :=
    exists_prepared_spatial_chains_from_initial_with_distance_scalars.{u}
  refine ⟨Cdist, hCdist, C, ?_⟩
  intro P g
  obtain ⟨pBase, base, hBase, hRadius, hBaseDistance, makeChain⟩ := makeBase P g
  refine ⟨pBase, base, hBase, hRadius, hBaseDistance, ?_⟩
  intro budget hbudget
  obtain ⟨S, hInitial, hDistance, hBudget⟩ := makeChain budget hbudget
  obtain ⟨F, q, κ, records, hFlow⟩ :=
    S.exists_surgery_with_spatial_control_and_decay_with_distance_scalars hDistance
  exact ⟨S, F, q, κ, records, hInitial, hDistance, hBudget, hFlow⟩

end

end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
