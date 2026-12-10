module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalNeighborhoodScalarSpread
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceCurvatureNormFromScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceSeeds

public section

section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem slice_canonical {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ) (s : RegularSlice F.observation)
    (v : Icc (0 : ℝ) s.history.horizon) :
    ∀ x, (Hp.parameters.neckRadius v ^ 2)⁻¹ <
        metricScalarAt (s.history.stageMetric (s.history.activeStage v) v) x →
      Nonempty (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (s.history.stageMetric (s.history.activeStage v) v)
        Hp.epsilon Hp.C1 Hp.C2 x) := by
  have hv0 : (0 : ℝ) ≤ v := v.2.1
  have hvs : (v : ℝ) ≤ s.time := v.2.2
  let t : Icc (0 : ℝ) (v : ℝ) := ⟨v, hv0, le_rfl⟩
  have hst := F.observation.observe_slice_stage v s.time hv0 s.positive.le hvs t
  have hmet := F.observation.observe_slice_metric v s.time hv0 s.positive.le hvs t
  obtain ⟨hs0, hm0⟩ := postStage_eq_observe F.observation v hv0
  have hlast : (F.observation.observe v hv0).activeStage t =
      Fin.last (F.observation.observe v hv0).eventCount :=
    (F.observation.observe v hv0).activeStage_at_horizon
  have hst' : postStage F.observation v = s.history.stageAt v := by
    refine hs0.trans ?_
    have h1 : (F.observation.observe v hv0).stageAt t =
        (F.observation.observe v hv0).stage (Fin.last _) := by
      change (F.observation.observe v hv0).stage ((F.observation.observe v hv0).activeStage t) = _
      rw [hlast]
    exact h1.symm.trans hst
  have hm' : HEq (postMetric F.observation v)
      (s.history.stageMetric (s.history.activeStage v) v) := by
    refine hm0.trans ?_
    refine (EventData.ObservedHistory.stageMetric_heq_of_idx _ hlast.symm (v : ℝ)).trans ?_
    exact hmet
  exact stageMetric_transport hst' hm'
    (fun Q m => ∀ x : Q.Carrier, (Hp.parameters.neckRadius v ^ 2)⁻¹ < metricScalarAt m x →
      Nonempty (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness m Hp.epsilon Hp.C1 Hp.C2 x))
    (fun x hx => by
      obtain ⟨W, -⟩ := Hp.canonical v hv0 x hx
      exact ⟨W⟩)

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem canonical_prefix_core {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ) (s : RegularSlice F.observation)
    (v : Icc (0 : ℝ) s.history.horizon) :
    ∀ x : ((sliceTowerHistory s).stage ((sliceTowerHistory s).activeStage
        (restrictTime (sliceTowerHistory s) (sliceTowerTime s) v))).Carrier,
      (Hp.parameters.neckRadius v ^ 2)⁻¹ <
        metricScalarAt ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage
          (restrictTime (sliceTowerHistory s) (sliceTowerTime s) v))
          (restrictTime (sliceTowerHistory s) (sliceTowerTime s) v)) x →
      Nonempty (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage
          (restrictTime (sliceTowerHistory s) (sliceTowerTime s) v))
        (restrictTime (sliceTowerHistory s) (sliceTowerTime s) v))
        Hp.epsilon Hp.C1 Hp.C2 x) := by
  set N := sliceTowerHistory s
  set cut := sliceTowerTime s
  have hst : s.history.stage (s.history.activeStage v) =
      N.stage (N.activeStage (restrictTime N cut v)) := N.restrict_stageAt cut v
  have hm : HEq (s.history.stageMetric (s.history.activeStage v) v)
      (N.stageMetric (N.activeStage (restrictTime N cut v)) (restrictTime N cut v)) :=
    N.restrict_sliceMetric cut v
  exact stageMetric_transport hst hm
    (fun Q m => ∀ x : Q.Carrier, (Hp.parameters.neckRadius v ^ 2)⁻¹ < metricScalarAt m x →
      Nonempty (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness m Hp.epsilon Hp.C1 Hp.C2 x))
    (slice_canonical Hp s v)

theorem canonical_prefix {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ) (s : RegularSlice F.observation)
    (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hvs : (v : ℝ) ≤ s.time) :
    ∀ x : ((sliceTowerHistory s).stage ((sliceTowerHistory s).activeStage v)).Carrier,
      (Hp.parameters.neckRadius v ^ 2)⁻¹ <
        metricScalarAt ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage v) v) x →
      Nonempty (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) Hp.epsilon Hp.C1 Hp.C2 x) := by
  obtain ⟨v1, h0, h1⟩ := v
  exact canonical_prefix_core Hp s ⟨v1, h0, hvs⟩

theorem rm_bound_prefix {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : RegularSlice F.observation)
      (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon), (v : ℝ) ≤ s.time →
      ∀ (x : ((sliceTowerHistory s).stage ((sliceTowerHistory s).activeStage v)).Carrier)
        (Mb : ℝ), 1 ≤ Mb →
      metricScalarAt ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) x ≤ Mb →
      Real.sqrt (normSq0S ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) x 4
        (metricRm04At ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage v) v) x)) ≤ C * Mb := by
  obtain ⟨C, hC, hb⟩ := slice_rm_bound_of_scalar Hp
  refine ⟨C, hC, fun s v hvs => ?_⟩
  obtain ⟨v1, h0, h1⟩ := v
  set N := sliceTowerHistory s
  set cut := sliceTowerTime s
  let v' : Icc (0 : ℝ) s.history.horizon := ⟨v1, h0, hvs⟩
  have hst : s.history.stage (s.history.activeStage v') =
      N.stage (N.activeStage (restrictTime N cut v')) := N.restrict_stageAt cut v'
  have hm : HEq (s.history.stageMetric (s.history.activeStage v') v')
      (N.stageMetric (N.activeStage (restrictTime N cut v')) (restrictTime N cut v')) :=
    N.restrict_sliceMetric cut v'
  exact stageMetric_transport hst hm
    (fun Q m => ∀ (x : Q.Carrier) (Mb : ℝ), 1 ≤ Mb → metricScalarAt m x ≤ Mb →
      Real.sqrt (normSq0S m x 4 (metricRm04At m x)) ≤ C * Mb)
    (hb s v' hvs)

end DifferentialGeometry.RicciFlow.LongTime

end
end

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem rm_ball_bound {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ) {C : ℝ}
    (hCrm : ∀ (s : RegularSlice F.observation)
      (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon), (v : ℝ) ≤ s.time →
      ∀ (x : ((sliceTowerHistory s).stage ((sliceTowerHistory s).activeStage v)).Carrier)
        (Mb : ℝ), 1 ≤ Mb →
      metricScalarAt ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) x ≤ Mb →
      Real.sqrt (normSq0S ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) x 4
        (metricRm04At ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage v) v) x)) ≤ C * Mb)
    (s : RegularSlice F.observation) (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
    (hvs : (v : ℝ) ≤ s.time) {Mb r : ℝ} (hMb : 1 ≤ Mb)
    (hNM : (Hp.parameters.neckRadius v ^ 2)⁻¹ ≤ Mb)
    (hr : 20 * r ≤ (Real.sqrt (2 * Hp.C2 * Mb))⁻¹)
    (x : ((sliceTowerHistory s).stage ((sliceTowerHistory s).activeStage v)).Carrier)
    (hx : metricScalarAt ((sliceTowerHistory s).stageMetric
      ((sliceTowerHistory s).activeStage v) v) x ≤ Mb) :
    ∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) x (20 * r),
      Real.sqrt (normSq0S ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) q 4
        (metricRm04At ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage v) v) q)) ≤ C * (2 * Hp.C2 * Mb) := by
  intro q hq
  have hq' := riemannianBallOf_mono _ _ hr hq
  have hlt := cn_scalar_spread _ Hp.C2_ge_one (canonical_prefix Hp s v hvs) x
    (by linarith) hNM hx q hq'
  exact hCrm s v hvs q (2 * Hp.C2 * Mb) (by nlinarith [Hp.C2_ge_one]) hlt.le

theorem window_event (H : EventData.ObservedHistory.{u}) {a₂ u : Icc (0 : ℝ) H.horizon}
    (i : Fin H.eventCount) (hf : H.activeStage a₂ ≤ i.castSucc) (hl : i.succ ≤ H.activeStage u) :
    (a₂ : ℝ) < H.time i.succ ∧ H.time i.succ ≤ (u : ℝ) := by
  refine ⟨?_, (H.time_strictMono.monotone hl).trans (H.activeStage_time_le u)⟩
  by_contra hn
  rw [not_lt] at hn
  have h1 : i.succ ≤ H.activeStage a₂ := H.le_activeStage a₂ _ hn
  exact absurd (hf.trans_lt (Fin.castSucc_lt_succ (i := i))) (not_lt.mpr h1)

end DifferentialGeometry.RicciFlow.LongTime
