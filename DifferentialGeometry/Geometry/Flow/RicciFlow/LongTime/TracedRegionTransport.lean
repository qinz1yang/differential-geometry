module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MacroWholeBallFromBufferedTrace
public import DifferentialGeometry.Topology.ThreeManifold.EventData.BallTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceSeeds

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Comparison.Volume.Model

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Restrict

variable (H : EventData.ObservedHistory.{u}) (cut : Icc (0 : ℝ) H.horizon)

theorem tracedFamily_to_restrict
    {a t : Icc (0 : ℝ) (H.restrict cut).horizon} (hat : a ≤ t)
    {x : ((H.restrict cut).stageAt t).Carrier} {ρ τ K : ℝ}
    (X' : BackwardPointTrace H (H.activeStage (restrictTime H cut a))
      (H.activeStage (restrictTime H cut t))
      (H.activeStage_mono (show restrictTime H cut a ≤ restrictTime H cut t from hat))
      (restrictPoint H cut t x))
    (hfam : ∀ (u : Icc (0 : ℝ) H.horizon) (hau : restrictTime H cut a ≤ u)
      (hut : u ≤ restrictTime H cut t),
      H.isTracedRegion u (X'.point (H.activeStage u) (H.activeStage_mono hau)
        (H.activeStage_mono hut)) ρ τ K) :
    ∃ X : BackwardPointTrace (H.restrict cut) ((H.restrict cut).activeStage a)
        ((H.restrict cut).activeStage t) ((H.restrict cut).activeStage_mono hat) x,
      ∀ (u : Icc (0 : ℝ) (H.restrict cut).horizon) (hau : a ≤ u) (hut : u ≤ t),
        (H.restrict cut).isTracedRegion u (X.point ((H.restrict cut).activeStage u)
          ((H.restrict cut).activeStage_mono hau) ((H.restrict cut).activeStage_mono hut))
          ρ τ K := by
  refine ⟨traceAtToRestriction H cut (hat := hat) X', fun u hau hut => ?_⟩
  rw [isTracedRegion_restrict_iff_of_observedHistory]
  have hX : traceAtOfRestriction H cut (hat := hat)
      (traceAtToRestriction H cut (hat := hat) X') = X' := Subsingleton.elim _ _
  have h1 := traceAtOfRestriction_point_heq H cut (hat := hat)
    (traceAtToRestriction H cut (hat := hat) X') u hau hut
  rw [hX] at h1
  have h2 := eq_of_heq ((restrictPoint_heq H cut u _).trans h1.symm)
  rw [h2]
  exact hfam (restrictTime H cut u) hau hut

end Restrict

section Heq

private theorem sectional_heq {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {h : Q.Metric}
    (hPQ : P = Q) (hgh : HEq g h) {p : P.Carrier} {q : Q.Carrier} (hpq : HEq p q) {c : ℝ} :
    SectionalBoundedBelowAt g p c ↔ SectionalBoundedBelowAt h q c := by
  subst Q
  cases hgh
  cases hpq
  rfl

end Heq

section Slice

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem tracedFamily_slice_of_tower (s : RegularSlice F.observation)
    {x0 : (s.history.stageAt (sliceTop s)).Carrier} {ρ τ K c : ℝ}
    (a : Icc (0 : ℝ) s.history.horizon) (hat : a ≤ sliceTop s) (ha : (a : ℝ) = c)
    (X' : BackwardPointTrace (sliceTowerHistory s)
      ((sliceTowerHistory s).activeStage
        (restrictTime (sliceTowerHistory s) (sliceTowerTime s) a))
      ((sliceTowerHistory s).activeStage
        (restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)))
      ((sliceTowerHistory s).activeStage_mono
        (show restrictTime (sliceTowerHistory s) (sliceTowerTime s) a ≤
          restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)
          from hat))
      (restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) x0))
    (hfam : ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
      (hau : restrictTime (sliceTowerHistory s) (sliceTowerTime s) a ≤ u)
      (hut : u ≤ restrictTime (sliceTowerHistory s) (sliceTowerTime s)
        (sliceTop s)),
      (sliceTowerHistory s).isTracedRegion u
        (X'.point ((sliceTowerHistory s).activeStage u)
          ((sliceTowerHistory s).activeStage_mono hau)
          ((sliceTowerHistory s).activeStage_mono hut)) ρ τ K) :
    ∃ (a : Icc (0 : ℝ) s.history.horizon) (hat : a ≤ sliceTop s)
      (X : BackwardPointTrace s.history (s.history.activeStage a)
        (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hat) x0),
      (a : ℝ) = c ∧ ∀ (u : Icc (0 : ℝ) s.history.horizon) (hau : a ≤ u)
        (hut : u ≤ sliceTop s),
        s.history.isTracedRegion u (X.point (s.history.activeStage u)
          (s.history.activeStage_mono hau) (s.history.activeStage_mono hut)) ρ τ K := by
  obtain ⟨X, hX⟩ := tracedFamily_to_restrict (sliceTowerHistory s)
    (sliceTowerTime s) hat X' hfam
  exact ⟨a, hat, X, ha, hX⟩

theorem sectional_slice_to_tower (s : RegularSlice F.observation)
    (t : Icc (0 : ℝ) s.history.horizon) (x0 : (s.history.stageAt t).Carrier) (r c : ℝ)
    (hsec : ∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage t) t) x0 r,
      SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage t) t) q c) :
    ∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage
          (restrictTime (sliceTowerHistory s) (sliceTowerTime s) t))
        (restrictTime (sliceTowerHistory s) (sliceTowerTime s) t))
        (restrictPoint (sliceTowerHistory s) (sliceTowerTime s) t x0) r,
      SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage
          (restrictTime (sliceTowerHistory s) (sliceTowerTime s) t))
        (restrictTime (sliceTowerHistory s) (sliceTowerTime s) t)) q c := by
  intro q hq
  set H := sliceTowerHistory s
  set cut := sliceTowerTime s
  obtain ⟨q', rfl⟩ := restrictPoint_surjective H cut t q
  have hq' := (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.metricBall_heq (H.restrict_stageAt cut t) (H.restrict_sliceMetric cut t)
    (restrictPoint_heq H cut t x0).symm (restrictPoint_heq H cut t q').symm r).mpr hq
  exact (sectional_heq (H.restrict_stageAt cut t) (H.restrict_sliceMetric cut t)
    (restrictPoint_heq H cut t q').symm).mp (hsec q' hq')

theorem volume_slice_to_tower (s : RegularSlice F.observation)
    (t : Icc (0 : ℝ) s.history.horizon) (x0 : (s.history.stageAt t).Carrier) (r ε : ℝ)
    (hvol : ∀ z ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage t) t) x0 r,
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
        ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric (s.history.activeStage t) t) z ρ) :
    ∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage
          (restrictTime (sliceTowerHistory s) (sliceTowerTime s) t))
        (restrictTime (sliceTowerHistory s) (sliceTowerTime s) t))
        (restrictPoint (sliceTowerHistory s) (sliceTowerTime s) t x0) r,
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
        ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage
              (restrictTime (sliceTowerHistory s) (sliceTowerTime s) t))
            (restrictTime (sliceTowerHistory s) (sliceTowerTime s) t)) z ρ := by
  intro z hz ρ hρ hρr
  set H := sliceTowerHistory s
  set cut := sliceTowerTime s
  obtain ⟨z', rfl⟩ := restrictPoint_surjective H cut t z
  have hz' := (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.metricBall_heq (H.restrict_stageAt cut t) (H.restrict_sliceMetric cut t)
    (restrictPoint_heq H cut t x0).symm (restrictPoint_heq H cut t z').symm r).mpr hz
  exact (hvol z' hz' ρ hρ hρr).trans_eq (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ballVolume_heq (H.restrict_stageAt cut t)
    (H.restrict_sliceMetric cut t) (restrictPoint_heq H cut t z').symm ρ)

end Slice

end DifferentialGeometry.RicciFlow.LongTime
