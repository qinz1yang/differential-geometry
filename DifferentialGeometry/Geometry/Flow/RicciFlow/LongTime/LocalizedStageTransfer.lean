module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SlabWitnessTransfer

public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false


open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


section Recovery

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
  {x : M}

theorem hasMargins_mono {eps C1 C2 m m' : ℝ} {W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x}
    (h : W.HasMargins m') (hm : m ≤ m') : W.HasMargins m := by
  obtain ⟨hshape, hrad, hin, hout, hdeep⟩ := h
  have hsq : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr W.Q_pos
  have hr : 0 ≤ W.radius := (inv_pos.mpr hsq).le.trans W.radius_lower
  refine ⟨hshape, ?_, ?_, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_right (by linarith) hsq.le).trans hrad
  · exact (riemannianBallOf_mono g x (mul_le_mul_of_nonneg_right (by linarith) hr)).trans hin
  · exact hout.trans (riemannianBallOf_mono g x (mul_le_mul_of_nonneg_right (by linarith) hr))
  · intro c d hcd y hy
    exact (div_le_div_of_nonneg_right (by linarith) hsq.le).trans (hdeep c d hcd y hy)

theorem fineMargin_of_recovery {ηrec ηbad C1r C2r C1 C2 m m' : ℝ} (hη : ηrec ≤ ηbad)
    (hsmall : ηbad < 1 / 11) (hC1 : C1r ≤ C1) (hC2 : C2r ≤ C2) (hm : m ≤ m')
    {W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ηrec C1r C2r x} (hc : W.capTubeHasNeckChart ηrec)
    (hW : W.HasMargins m') :
    ∃ W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ηbad C1 C2 x,
      W'.capTubeHasNeckChart ηbad ∧ W'.HasMargins m :=
  ⟨(W.monoEps hη hsmall).enlargeConstants hC1 hC2,
    (hc.mono_eps hη hsmall hη hsmall).enlarge_constants hC1 hC2,
    (hasMargins_monoEps (hasMargins_mono hW hm) hη hsmall).enlarge_constants hC1 hC2⟩

end Recovery

namespace MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {p : P.Carrier} {q : Q.Carrier} {ηfine ηout C1 C2 m : ℝ} {k : ℕ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.frequently_not_fineMargin (D : E.BufferedFootprintData p q ηout C1 C2 m k)
    (hle : ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2)) {C1out C2out : ℝ} (h1 : 2 * C1 ≤ C1out)
    (h2 : 1000 * C2 ≤ C2out)
    (hnot : ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness E.outputMetric ηout C1out C2out q,
      W.capTubeHasNeckChart ηout) :
    ∃ᶠ n in atTop, ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (E.incoming.flow.metric (D.v n)) ηfine
      C1 C2 p, W.capTubeHasNeckChart ηfine ∧ W.HasMargins m := by
  intro h
  exact hnot (EventData.MetricCutCapEvent.spatialWitness_of_bufferedTransfer
    (EventData.MetricCutCapEvent.BufferedTransferData.ofFootprint D hle (h.mono fun _ hn => not_not.mp hn)) h1 h2)

end MetricCutCapEvent

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.stageMetric_slab_heq {H : EventData.ObservedHistory.{u}} (i : Fin H.eventCount)
    {t : Icc (0 : ℝ) H.horizon} (h0 : H.time i.castSucc ≤ t) (h1 : (t : ℝ) < H.time i.succ) :
    HEq (H.stageMetric (H.activeStage t) t) ((H.event i).incoming.flow.metric t) :=
  (EventData.ObservedHistory.stageMetric_heq_of_idx H (H.activeStage_eq_castSucc i t h0 h1) _).trans
    (heq_of_eq (EventData.ObservedHistory.stageMetric_castSucc_apply i _))

end ObservedHistory

namespace GeometricCutoffRecord
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : Surgery.Topology.CutoffParameters}

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.stage_class_localizedBad (R : Surgery.Topology.GeometricCutoffRecord H i p)
    {ηfine ηout C1 C2 m C1out C2out : ℝ} {k : ℕ} {Ctime : ℝ≥0}
    (h1 : 2 * C1 ≤ C1out) (h2 : 1000 * C2 ≤ C2out) (hle : ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2))
    (hcapW : ∀ (b : (H.event i).RetainedBoundaryIndex) (x : Topology.Manifold.ThreeBall),
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.event i).outputMetric ηout C1out C2out
        ((R.static b).inclusion ((R.static b).witness.cap x)), W.capTubeHasNeckChart ηout)
    {y : (H.stageAt (H.stageTime i.succ)).Carrier}
    (seed : ∀ t : Icc (0 : ℝ) H.horizon, (H.stageAt t).Carrier) {L : ℝ} {D0 : ℝ≥0∞}
    (hfoot : ∀ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier), HEq y q →
      (H.event i).RegularCrossing p' q →
      ∃ D : (H.event i).BufferedFootprintData p' q ηout C1 C2 m k, ∀ᶠ n in atTop,
        ∀ (t : Icc (0 : ℝ) H.horizon) (z : (H.stageAt t).Carrier), (t : ℝ) = D.v n →
          HEq z p' →
          riemannianEDistOf (H.stageMetric (H.activeStage t) t) (seed t) z ≤
            D0 + ENNReal.ofReal (L / (4 * Real.sqrt (metricScalarAt
              (H.stageMetric (H.activeStage (H.stageTime i.succ)) (H.stageTime i.succ)) y))))
    (hsel : ¬ H.HasSpatialCanonicalTimeControl ηout C1out C2out Ctime (H.stageTime i.succ) y) :
    LeftLocalizedBadAt (fun t : Icc (0 : ℝ) H.horizon => (t : ℝ))
      (fun t z => ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage t) t) ηfine C1 C2 z,
        W.capTubeHasNeckChart ηfine ∧ W.HasMargins m)
      (fun t z => metricScalarAt (H.stageMetric (H.activeStage t) t) z)
      (fun t z => riemannianEDistOf (H.stageMetric (H.activeStage t) t) (seed t) z)
      (H.time i.succ)
      (metricScalarAt (H.stageMetric (H.activeStage (H.stageTime i.succ)) (H.stageTime i.succ)) y)
      L D0 := by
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
  obtain ⟨D, hD⟩ := hfoot p' q hq hcross
  have hnot : ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.event i).outputMetric ηout C1out C2out q,
      W.capTubeHasNeckChart ηout := fun hW =>
    hsel ((EventData.ObservedHistory.hasSpatialCanonicalTimeControl_iff_of_boundary
      (Or.inl (H.boundary_of_stageTime i.succ))).mpr
        ((EventData.ObservedHistory.spatial_iff_heq hP hg hq).mpr hW))
  have hfreq := EventData.MetricCutCapEvent.frequently_not_fineMargin D hle h1 h2 hnot
  have hRy := DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.metricScalarAt_eq_of_heq hP hg hq
  intro δ hδ ε hε
  have hratio : ∀ᶠ n in atTop, |metricScalarAt ((H.event i).incoming.flow.metric (D.v n)) p' /
      metricScalarAt (H.event i).outputMetric q - 1| < ε := by
    filter_upwards [Metric.tendsto_nhds.mp D.ratio_tendsto_one ε hε] with n hn
    rwa [Real.dist_eq] at hn
  obtain ⟨n, hbad, hn1, hn2, hn3⟩ := (hfreq.and_eventually ((D.v_tendsto.eventually
    (lt_mem_nhds (sub_lt_self (H.time i.succ) hδ))).and (hratio.and hD))).exists
  have hIcc := H.mem_Icc_of_mem_slab i (D.v_mem n)
  let t : Icc (0 : ℝ) H.horizon := ⟨D.v n, hIcc⟩
  have ht0 : H.time i.castSucc ≤ t := (D.v_mem n).1.le
  have ht1 : (t : ℝ) < H.time i.succ := (D.v_mem n).2
  have hPt : H.stageAt t = H.stage i.castSucc :=
    congrArg H.stage (H.activeStage_eq_castSucc i t ht0 ht1)
  obtain ⟨z, hz⟩ : ∃ z : (H.stageAt t).Carrier, HEq z p' :=
    ⟨cast (congrArg DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.Carrier hPt).symm p', cast_heq _ _⟩
  have hsc := DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.metricScalarAt_eq_of_heq hPt (EventData.ObservedHistory.stageMetric_slab_heq i ht0 ht1) hz
  refine ⟨t, z, hn1, ht1, fun hW => hbad ((EventData.ObservedHistory.exists_witness_with_margins_slab_iff i ht0 ht1
    hz).mp hW), ?_, hn3 t z rfl hz⟩
  change |metricScalarAt (H.stageMetric (H.activeStage t) t) z / _ - 1| < ε
  rw [hsc, hRy]
  exact hn2

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.LongTime
