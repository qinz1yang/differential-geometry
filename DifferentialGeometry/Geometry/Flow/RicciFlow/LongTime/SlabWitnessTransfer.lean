module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BufferedTransfer
public import DifferentialGeometry.Analysis.Calculus.LeftBadLocalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PostCoverLeftShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerInductionStep
public import DifferentialGeometry.Analysis.Calculus.FiniteMonotone

public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


theorem fineMargin_iff_heq {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (hPQ : P = Q) {g : P.Metric}
    {g' : Q.Metric} (hg : HEq g g') {x : P.Carrier} {x' : Q.Carrier} (hx : HEq x x')
    {eps C1 C2 m : ℝ} :
    (∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x, W.capTubeHasNeckChart eps ∧ W.HasMargins m) ↔
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g' eps C1 C2 x',
        W.capTubeHasNeckChart eps ∧ W.HasMargins m := by
  subst hPQ
  cases eq_of_heq hg
  cases eq_of_heq hx
  exact Iff.rfl

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.mem_Icc_of_mem_slab (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount) {t : ℝ}
    (ht : t ∈ Ioo (H.time i.castSucc) (H.time i.succ)) : t ∈ Icc (0 : ℝ) H.horizon := by
  exact DifferentialGeometry.Analysis.Calculus.mem_Icc_of_mem_Ioo_of_strictMono_fin
    H.time_strictMono H.time_zero H.time_le_horizon ht

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_witness_with_margins_slab_iff {H : EventData.ObservedHistory.{u}} (i : Fin H.eventCount)
    {t : Icc (0 : ℝ) H.horizon} (h0 : H.time i.castSucc ≤ t) (h1 : (t : ℝ) < H.time i.succ)
    {z : (H.stageAt t).Carrier} {z' : (H.stage i.castSucc).Carrier} (hz : HEq z z')
    {eps C1 C2 m : ℝ} :
    (∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage t) t) eps C1 C2 z,
        W.capTubeHasNeckChart eps ∧ W.HasMargins m) ↔
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H.event i).incoming.flow.metric t) eps C1 C2 z',
        W.capTubeHasNeckChart eps ∧ W.HasMargins m := by
  have hact := H.activeStage_eq_castSucc i t h0 h1
  have hg : HEq (H.stageMetric (H.activeStage t) t) ((H.event i).incoming.flow.metric t) :=
    (EventData.ObservedHistory.stageMetric_heq_of_idx H hact _).trans (heq_of_eq (EventData.ObservedHistory.stageMetric_castSucc_apply i _))
  exact fineMargin_iff_heq (congrArg H.stage hact) hg hz

end ObservedHistory

namespace GeometricCutoffRecord
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : Surgery.Topology.CutoffParameters}

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.exists_left_witness_with_margins_bad_of_not_time_control (R : Surgery.Topology.GeometricCutoffRecord H i p)
    {ηfine ηout C1 C2 m C1out C2out : ℝ} {k : ℕ} {Ctime : ℝ≥0}
    (h1 : 2 * C1 ≤ C1out) (h2 : 1000 * C2 ≤ C2out) (hle : ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2))
    (hcapW : ∀ (b : (H.event i).RetainedBoundaryIndex) (x : Topology.Manifold.ThreeBall),
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.event i).outputMetric ηout C1out C2out
        ((R.static b).inclusion ((R.static b).witness.cap x)), W.capTubeHasNeckChart ηout)
    {y : (H.stageAt (H.stageTime i.succ)).Carrier}
    (hfoot : ∀ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier), HEq y q →
      (H.event i).RegularCrossing p' q →
      Nonempty ((H.event i).BufferedFootprintData p' q ηout C1 C2 m k))
    (hsel : ¬ H.HasSpatialCanonicalTimeControl ηout C1out C2out Ctime (H.stageTime i.succ) y) :
    LeftBadAt (fun v : Icc (0 : ℝ) H.horizon => (v : ℝ))
      (fun v z => ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) ηfine C1 C2 z,
        W.capTubeHasNeckChart ηfine ∧ W.HasMargins m) (H.time i.succ) := by
  have hP : H.stageAt (H.stageTime i.succ) = H.stage i.succ :=
    congrArg H.stage (H.activeStage_stageTime i.succ)
  obtain ⟨q, hq⟩ : ∃ q : (H.stage i.succ).Carrier, HEq y q :=
    ⟨cast (congrArg DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.Carrier hP) y, (cast_heq _ _).symm⟩
  have hg : HEq (H.stageMetric (H.activeStage (H.stageTime i.succ)) (H.stageTime i.succ))
      (H.event i).outputMetric :=
    (EventData.ObservedHistory.stageMetric_heq_of_idx H (H.activeStage_stageTime i.succ) _).trans
      (heq_of_eq ((H.stageMetric_initial i.succ).trans (H.event_output i).symm))
  rcases R.postCover q with ⟨b, x, hbx⟩ | ⟨p', hcross⟩
  · exact (R.false_of_stage_cap hcapW b x (hq.trans (heq_of_eq hbx)) hsel).elim
  by_cases hbad : LeftBadAt (fun v : Icc (0 : ℝ) H.horizon => (v : ℝ))
      (fun v z => ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) ηfine C1 C2 z,
        W.capTubeHasNeckChart ηfine ∧ W.HasMargins m) (H.time i.succ)
  · exact hbad
  exfalso
  obtain ⟨δ, hδ, hgood⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ v : Icc (0 : ℝ) H.horizon,
      H.time i.succ - δ < v → (v : ℝ) < H.time i.succ → ∀ z : (H.stageAt v).Carrier,
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) ηfine C1 C2 z,
          W.capTubeHasNeckChart ηfine ∧ W.HasMargins m := by
    unfold LeftBadAt at hbad
    push Not at hbad
    obtain ⟨δ, hδ, h⟩ := hbad
    exact ⟨δ, hδ, fun v hv1 hv2 z => h v z hv1 hv2⟩
  obtain ⟨D⟩ := hfoot p' q hq hcross
  have hfine : ∀ᶠ n in atTop, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
      ((H.event i).incoming.flow.metric (D.v n)) ηfine C1 C2 p',
        W.capTubeHasNeckChart ηfine ∧ W.HasMargins m := by
    filter_upwards [D.v_tendsto.eventually (lt_mem_nhds (sub_lt_self (H.time i.succ) hδ))]
      with n hn
    have hIcc := H.mem_Icc_of_mem_slab i (D.v_mem n)
    let t : Icc (0 : ℝ) H.horizon := ⟨D.v n, hIcc⟩
    have ht0 : H.time i.castSucc ≤ t := (D.v_mem n).1.le
    have ht1 : (t : ℝ) < H.time i.succ := (D.v_mem n).2
    have hact := H.activeStage_eq_castSucc i t ht0 ht1
    have hPt : H.stageAt t = H.stage i.castSucc := congrArg H.stage hact
    obtain ⟨z, hz⟩ : ∃ z : (H.stageAt t).Carrier, HEq z p' :=
      ⟨cast (congrArg DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.Carrier hPt).symm p', cast_heq _ _⟩
    exact (EventData.ObservedHistory.exists_witness_with_margins_slab_iff i ht0 ht1 hz).mp (hgood t hn ht1 z)
  obtain ⟨W, hW⟩ := EventData.MetricCutCapEvent.spatialWitness_of_bufferedTransfer
    (EventData.MetricCutCapEvent.BufferedTransferData.ofFootprint D hle hfine) h1 h2
  exact hsel ((EventData.ObservedHistory.hasSpatialCanonicalTimeControl_iff_of_boundary
    (Or.inl (H.boundary_of_stageTime i.succ))).mpr
      ((EventData.ObservedHistory.spatial_iff_heq hP hg hq).mpr ⟨W, hW⟩))

end GeometricCutoffRecord

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {Kh : ℕ → EventData.ObservedHistory.{u}} {i : ∀ n, Fin (Kh n).eventCount}
  {pp : ℕ → Surgery.Topology.CutoffParameters}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.stage_class_left_bad_eventually
    (R : ∀ n, Surgery.Topology.GeometricCutoffRecord (Kh n) (i n) (pp n))
    {ηfine ηout C1 C2 m C1out C2out : ℝ} {k : ℕ} {Ctime : ℝ≥0}
    (h1 : 2 * C1 ≤ C1out) (h2 : 1000 * C2 ≤ C2out) (hle : ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2))
    (hcapW : ∀ n (b : ((Kh n).event (i n)).RetainedBoundaryIndex) (x : Topology.Manifold.ThreeBall),
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((Kh n).event (i n)).outputMetric ηout C1out C2out
        (((R n).static b).inclusion (((R n).static b).witness.cap x)), W.capTubeHasNeckChart ηout)
    (y : ∀ n, ((Kh n).stageAt ((Kh n).stageTime (i n).succ)).Carrier)
    (hfoot : ∀ᶠ n in atTop, ∀ (p' : ((Kh n).stage (i n).castSucc).Carrier)
      (q : ((Kh n).stage (i n).succ).Carrier), HEq (y n) q →
      ((Kh n).event (i n)).RegularCrossing p' q →
      Nonempty (((Kh n).event (i n)).BufferedFootprintData p' q ηout C1 C2 m k))
    (hsel : ∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl ηout C1out C2out Ctime
      ((Kh n).stageTime (i n).succ) (y n)) :
    ∀ᶠ n in atTop, LeftBadAt (fun v : Icc (0 : ℝ) (Kh n).horizon => (v : ℝ))
      (fun v z => ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((Kh n).stageMetric ((Kh n).activeStage v) v)
        ηfine C1 C2 z, W.capTubeHasNeckChart ηfine ∧ W.HasMargins m) ((Kh n).time (i n).succ) :=
  hfoot.mono fun n hn =>
    (R n).exists_left_witness_with_margins_bad_of_not_time_control h1 h2 hle (hcapW n) hn (hsel n)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.stage_class_left_bad_subseq
    (R : ∀ n, Surgery.Topology.GeometricCutoffRecord (Kh n) (i n) (pp n))
    {ηfine ηout C1 C2 m C1out C2out : ℝ} {k : ℕ} {Ctime : ℝ≥0}
    (h1 : 2 * C1 ≤ C1out) (h2 : 1000 * C2 ≤ C2out) (hle : ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2))
    (hcapW : ∀ n (b : ((Kh n).event (i n)).RetainedBoundaryIndex) (x : Topology.Manifold.ThreeBall),
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((Kh n).event (i n)).outputMetric ηout C1out C2out
        (((R n).static b).inclusion (((R n).static b).witness.cap x)), W.capTubeHasNeckChart ηout)
    (y : ∀ n, ((Kh n).stageAt ((Kh n).stageTime (i n).succ)).Carrier)
    (hfoot : ∃ᶠ n in atTop, ∀ (p' : ((Kh n).stage (i n).castSucc).Carrier)
      (q : ((Kh n).stage (i n).succ).Carrier), HEq (y n) q →
      ((Kh n).event (i n)).RegularCrossing p' q →
      Nonempty (((Kh n).event (i n)).BufferedFootprintData p' q ηout C1 C2 m k))
    (hsel : ∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl ηout C1out C2out Ctime
      ((Kh n).stageTime (i n).succ) (y n)) {Q : ℕ → ℝ} (hQ : ∀ n, 0 < Q n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (v : ∀ n, Icc (0 : ℝ) (Kh (φ n)).horizon) (z : ∀ n, ((Kh (φ n)).stageAt (v n)).Carrier),
        (∀ n, (Kh (φ n)).time (i (φ n)).castSucc < (v n : ℝ) ∧
          (v n : ℝ) < (Kh (φ n)).time (i (φ n)).succ ∧
          ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((Kh (φ n)).stageMetric ((Kh (φ n)).activeStage (v n))
            (v n)) ηfine C1 C2 (z n), W.capTubeHasNeckChart ηfine ∧ W.HasMargins m) ∧
        Tendsto (fun n => Q (φ n) * ((Kh (φ n)).time (i (φ n)).succ - (v n : ℝ))) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hfoot
  refine ⟨φ, hφ, ?_⟩
  exact scaled_left_bad_sequence
    (fun n => (R (φ n)).exists_left_witness_with_margins_bad_of_not_time_control h1 h2 hle (hcapW (φ n)) (hφP n) (hsel (φ n)))
    (fun n => (Kh (φ n)).time_strictMono (Fin.castSucc_lt_succ (i := i (φ n))))
    (fun n => hQ (φ n))

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime
