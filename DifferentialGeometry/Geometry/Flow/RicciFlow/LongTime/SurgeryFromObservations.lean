module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgeryWithDecayingAccuracy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalWindowsSupply
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryCanonicalSupply
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoncollapseProfile
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RadiusAntitone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RecentCutoffSupply
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordAccuracy
public import DifferentialGeometry.Analysis.Calculus.PrefixCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter
open scoped Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem tower_time_le {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ) (i : Fin (F.tower.history n).eventCount) :
    (F.tower.history n).toHistory.time i.succ ≤ (n : ℝ) := by
  have h := (F.tower.history n).toHistory.time_le_horizon_at i.succ
  change _ ≤ (F.tower.history n).horizon at h
  rw [F.tower.horizon_eq] at h
  exact h

theorem diagonal_scale (p : ℕ → CutoffParameters)
    (hcompat : ∀ m k : ℕ, m ≤ k → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).delta t = (p k).delta t ∧ (p m).neckRadius t = (p k).neckRadius t ∧
      (p m).protectedRadius t = (p k).protectedRadius t)
    (hscale : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → 2 * u ≤ (n : ℝ) →
      (p n).delta u ^ 2 * (p n).neckRadius u < (p n).neckRadius (2 * u) / (u + 1)) :
    ∀ u : ℝ, 0 ≤ u → (CutoffParameters.diagonal p).delta u ^ 2 *
      (CutoffParameters.diagonal p).neckRadius u <
        (CutoffParameters.diagonal p).neckRadius (2 * u) / (u + 1) := by
  intro u hu
  have h2u : 2 * u ≤ (Nat.ceil (2 * u) : ℝ) := Nat.le_ceil _
  have hu' := CutoffParameters.diagonal_eq_on_prefix p hcompat (Nat.ceil (2 * u))
    (show u ∈ Icc (0 : ℝ) (Nat.ceil (2 * u) : ℝ) from ⟨hu, by linarith⟩)
  have h2u' := CutoffParameters.diagonal_eq_on_prefix p hcompat (Nat.ceil (2 * u))
    (show 2 * u ∈ Icc (0 : ℝ) (Nat.ceil (2 * u) : ℝ) from ⟨by linarith, h2u⟩)
  rw [hu'.1, hu'.2.1, h2u'.2.1]
  exact hscale _ u hu h2u

theorem hflow_of_obs {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (p : ℕ → CutoffParameters)
    (old : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i (p n))
    (ε C1 C2 : ℝ) (κ : ℕ → ℝ)
    (hconst : CanonicalConstantsSupply ε C1 C2)
    (hstatic : ∀ n, (p n).fixed = (p 0).fixed ∧ (p n).modelRadius = (p 0).modelRadius ∧
      (p n).modelOrder = (p 0).modelOrder ∧ (p n).modelAccuracy = (p 0).modelAccuracy ∧
      (p n).recenterConstant = (p 0).recenterConstant)
    (hcompat : ∀ m k : ℕ, m ≤ k → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).delta t = (p k).delta t ∧ (p m).neckRadius t = (p k).neckRadius t ∧
      (p m).protectedRadius t = (p k).protectedRadius t)
    (hδanti : ∀ n : ℕ, AntitoneOn (p n).delta (Icc (0 : ℝ) (n : ℝ)))
    (hρanti : ∀ n : ℕ, AntitoneOn (p n).neckRadius (Icc (0 : ℝ) (n : ℝ)))
    (hδsmall : ∀ η : ℝ, 0 < η → ∃ n : ℕ, (p n).delta n < η)
    (hscale : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → 2 * u ≤ (n : ℝ) →
      (p n).delta u ^ 2 * (p n).neckRadius u < (p n).neckRadius (2 * u) / (u + 1))
    (hwin : ∀ n i b, ((old n i).static b).hasCanonicalWindow)
    (hobs : ∀ (n : ℕ) (t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
      (x : ((F.tower.history n).toHistory.stageAt t).Carrier),
      ((p n).neckRadius t ^ 2)⁻¹ < metricScalarAt
        ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage t) t) x →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
        ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage t) t) ε C1 C2 x,
        W.capTubeHasNeckChart ε)
    (hlev : ∀ n : ℕ, 0 < κ n ∧ (F.tower.history n).NoncollapsedBefore (κ n) ε n)
    (hP6 : LargerBallScalarLargeSupply F (CutoffParameters.diagonal p).delta
      (diagonalAccuracy (CutoffParameters.diagonal p).delta)) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
      (records : CutoffRecords F q) (ε C1 C2 : ℝ),
      CanonicalConstantsSupply ε C1 C2 ∧ (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
      AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
      HistoryCanonicalSupply F q.neckRadius ε C1 C2 ∧
      (∀ n i b, ((records n i).static b).hasCanonicalWindow) ∧
      (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (F.tower.history n).NoncollapsedBefore (κ t) ε t) ∧
      Tendsto q.delta atTop (𝓝 0) ∧ RecentCutoffSupply records ∧
      LargerBallScalarLargeSupply F q.delta (diagonalAccuracy q.delta) := by
  let q := CutoffParameters.diagonal p
  let records := diagonalRecords F p old hstatic hcompat (tower_time_le F)
  have hqanti : AntitoneOn q.delta (Ici 0) :=
    DifferentialGeometry.RicciFlow.Surgery.Topology.CutoffParameters.diagonal_delta_antitone p (fun m k hmk t ht => (hcompat m k hmk t ht).1) hδanti
  have hS1 : AccuracyDecaySupply q.delta := by
    refine accuracyDecaySupply_of_small_values hqanti fun η hη => ?_
    obtain ⟨n, hn⟩ := hδsmall η hη
    refine ⟨n, Nat.cast_nonneg n, ?_⟩
    change (p (Nat.ceil (n : ℝ))).delta n < η
    rw [Nat.ceil_natCast]
    exact hn
  have hS2 : RadiusAntitoneSupply q :=
    radiusAntitoneSupply_diagonal p (fun m k hmk t ht => (hcompat m k hmk t ht).2.1)
      hρanti
  obtain ⟨κ', -, hκpos, hκanti, hnc⟩ := noncollapseSupply_of_levels F κ ε hlev
  refine ⟨F, q, κ', records, ε, C1, C2, hconst, hκpos, hκanti, hqanti, hS2,
    historyCanonicalSupply_of_diagonal F p hcompat hobs,
    canonicalWindowsSupply_of_diagonal F p old hwin hstatic hcompat
      (tower_time_le F), hnc,
    tendsto_of_accuracyDecaySupply (fun t ht => q.delta_pos t ht) hS1,
    recentCutoffSupply_of_accuracy records hS2 (diagonal_scale p hcompat hscale),
    hP6⟩

theorem exists_surgery_with_decaying_accuracy_of_observations
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (p : ℕ → CutoffParameters)
    (old : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i (p n))
    (ε C1 C2 : ℝ) (κ : ℕ → ℝ)
    (hconst : CanonicalConstantsSupply ε C1 C2)
    (hstatic : ∀ n, (p n).fixed = (p 0).fixed ∧ (p n).modelRadius = (p 0).modelRadius ∧
      (p n).modelOrder = (p 0).modelOrder ∧ (p n).modelAccuracy = (p 0).modelAccuracy ∧
      (p n).recenterConstant = (p 0).recenterConstant)
    (hcompat : ∀ m k : ℕ, m ≤ k → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).delta t = (p k).delta t ∧ (p m).neckRadius t = (p k).neckRadius t ∧
      (p m).protectedRadius t = (p k).protectedRadius t)
    (hδanti : ∀ n : ℕ, AntitoneOn (p n).delta (Icc (0 : ℝ) (n : ℝ)))
    (hρanti : ∀ n : ℕ, AntitoneOn (p n).neckRadius (Icc (0 : ℝ) (n : ℝ)))
    (hδsmall : ∀ η : ℝ, 0 < η → ∃ n : ℕ, (p n).delta n < η)
    (hscale : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → 2 * u ≤ (n : ℝ) →
      (p n).delta u ^ 2 * (p n).neckRadius u < (p n).neckRadius (2 * u) / (u + 1))
    (hwin : ∀ n i b, ((old n i).static b).hasCanonicalWindow)
    (hobs : ∀ (n : ℕ) (t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
      (x : ((F.tower.history n).toHistory.stageAt t).Carrier),
      ((p n).neckRadius t ^ 2)⁻¹ < metricScalarAt
        ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage t) t) x →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
        ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage t) t) ε C1 C2 x,
        W.capTubeHasNeckChart ε)
    (hlev : ∀ n : ℕ, 0 < κ n ∧ (F.tower.history n).NoncollapsedBefore (κ n) ε n)
    (hP6 : LargerBallScalarLargeSupply F (CutoffParameters.diagonal p).delta
      (diagonalAccuracy (CutoffParameters.diagonal p).delta)) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ :=
  exists_surgery_with_decaying_accuracy_of_largerBallSupply P g
    (hflow_of_obs F p old ε C1 C2 κ hconst hstatic hcompat hδanti hρanti hδsmall hscale
      hwin hobs hlev hP6)

end DifferentialGeometry.RicciFlow.LongTime
