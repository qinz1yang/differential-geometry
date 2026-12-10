module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Metric.Family.Regularity.DifferentialOperator
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Bundle Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem stageMetric_smoothUpTo (H : EventData.ObservedHistory.{u}) (j : Fin (H.eventCount + 1))
    (hj : j = Fin.last H.eventCount → H.time j < H.horizon) :
    (H.stage j).MetricSmoothUpTo (H.stageMetric j) (H.stageDomain j) := by
  cases j using Fin.lastCases with
  | last =>
    have h := hj rfl
    have hm : H.stageMetric (Fin.last H.eventCount) = (H.finalSlab h).flow.metric := by
      simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_left h]
    have hd : H.stageDomain (Fin.last H.eventCount) =
        Icc (H.time (Fin.last H.eventCount)) H.horizon := by
      simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last]
    rw [hm, hd]
    exact (H.finalSlab h).smoothUpTo
  | cast i =>
    have hm : H.stageMetric i.castSucc = (H.event i).incoming.flow.metric := by
      simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc]
    have hd : H.stageDomain i.castSucc = Ico (H.time i.castSucc) (H.time i.succ) := by
      simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc]
    rw [hm, hd]
    exact (H.event i).incoming.smoothUpTo

theorem exists_open_right_stageDomain (H : EventData.ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) {v : ℝ} (hv : v ∈ H.stageDomain j) :
    ∃ O : Set ℝ, IsOpen O ∧ v ∈ O ∧
      ∀ w, v ≤ w → w ≤ H.horizon → w ∈ O → w ∈ H.stageDomain j := by
  cases j using Fin.lastCases with
  | last =>
    have hd : H.stageDomain (Fin.last H.eventCount) =
        Icc (H.time (Fin.last H.eventCount)) H.horizon := by
      simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last]
    rw [hd] at hv ⊢
    exact ⟨univ, isOpen_univ, mem_univ _, fun w hvw hwh _ => ⟨hv.1.trans hvw, hwh⟩⟩
  | cast i =>
    have hd : H.stageDomain i.castSucc = Ico (H.time i.castSucc) (H.time i.succ) := by
      simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc]
    rw [hd] at hv ⊢
    exact ⟨Iio (H.time i.succ), isOpen_Iio, hv.2, fun w hvw _ hwO => ⟨hv.1.trans hvw, hwO⟩⟩

theorem stageDomain_ordConnected (H : EventData.ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) : (H.stageDomain j).OrdConnected := by
  cases j using Fin.lastCases with
  | last =>
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last]
    exact ordConnected_Icc
  | cast i =>
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc]
    exact ordConnected_Ico

theorem commonFlow_closedGram (H : EventData.ObservedHistory.{u})
    {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t) (hlt : (a : ℝ) < t)
    (hpos : H.time (H.activeStage t) < t)
    {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    [T2Space M]
    (f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → M → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed a.val t.val hat))
    (hmetric : ∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
      ∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain j.val →
        S.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j))
    (x₀ : M) (i k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric q.1) x₀ q.2 i k)
      (Icc a.val t.val ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x₀).baseSet) := by
  classical
  set B := (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x₀).baseSet with hB
  have piece : ∀ jj : H.StageInterval (H.activeStage a) (H.activeStage t),
      (jj.val = Fin.last H.eventCount → H.time jj.val < H.horizon) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric q.1) x₀ q.2 i k)
        ((Icc a.val t.val ∩ H.stageDomain jj.val) ×ˢ B) := by
    intro jj hjj
    let S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage jj.val).Carrier) := { metric := H.stageMetric jj.val }
    have hsm := stageMetric_smoothUpTo H jj.val hjj
    have hpb := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.localPullback_chartGramMatrix_joint_contMDiffOn S' (f jj) (hf jj)
      (H.stageDomain jj.val)
      (fun y₀ i' k' => DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn (H.stageMetric jj.val)
        (H.stageDomain jj.val) hsm.jointContMDiffOn y₀ i' k') x₀ i k
    refine (hpb.mono (prod_mono inter_subset_right subset_rfl)).congr ?_
    intro q hq
    change DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric q.1) x₀ q.2 i k =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
        (localPullMetric (H.stageMetric jj.val q.1) (f jj) (hf jj)) x₀ q.2 i k
    rw [hmetric jj q.1 hq.1.1 hq.1.2]
  have hint : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric q.1) x₀ q.2 i k)
      (Ioo a.val t.val ×ˢ B) :=
    hS.smoothMetric.chartGramMatrix_contDiffOn (G := (S.family (Analysis.TimeInterval.RealTimeInterval.closed a.val t.val hat))) (fun _ h => h) x₀ i k
  let ja : H.StageInterval (H.activeStage a) (H.activeStage t) :=
    ⟨H.activeStage a, le_rfl, H.activeStage_mono hat⟩
  let jt : H.StageInterval (H.activeStage a) (H.activeStage t) :=
    ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩
  have hja : ja.val = Fin.last H.eventCount → H.time ja.val < H.horizon := fun _ =>
    (H.activeStage_time_le a).trans_lt (hlt.trans_le t.2.2)
  have hjt : jt.val = Fin.last H.eventCount → H.time jt.val < H.horizon := fun _ =>
    hpos.trans_le t.2.2
  have hstart : H.time (H.activeStage t) ∈ H.stageDomain (H.activeStage t) := by
    have h := H.activeStage_mem (H.stageTime (H.activeStage t))
    rw [H.activeStage_stageTime] at h
    exact h
  refine DifferentialGeometry.Geometry.Metric.Family.contMDiffOn_chartGramMatrix_of_closedWindow
    (B := B) S.metric x₀ i k hint ?_ ?_
  · obtain ⟨O, hO, haO, hOsub⟩ := exists_open_right_stageDomain H (H.activeStage a)
      (H.activeStage_mem a)
    refine ⟨O, hO, haO, (piece ja hja).mono (prod_mono ?_ subset_rfl)⟩
    intro r hr
    exact ⟨hr.1, hOsub r hr.1.1 (hr.1.2.trans t.2.2) hr.2⟩
  · refine ⟨Ioi (H.time (H.activeStage t)), isOpen_Ioi, hpos,
      (piece jt hjt).mono (prod_mono ?_ subset_rfl)⟩
    intro r hr
    exact ⟨hr.1, (stageDomain_ordConnected H (H.activeStage t)).out hstart
      (H.activeStage_mem t) ⟨le_of_lt hr.2, hr.1.2⟩⟩

end DifferentialGeometry.RicciFlow.LongTime
