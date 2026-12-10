module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PostMetricSmooth
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WindowMetricExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StageLift

public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem activeStage_eq_of_no_event_right (O : ObservationTower P g) (n : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t t' : ℝ}
    (ht : t ∈ Ico a b) (ht' : t' ∈ Ico a b) (htt : t ≤ t') (ht0 : 0 ≤ t) (ht'0 : 0 ≤ t')
    (htn : t ≤ n) (ht'n : t' ≤ n) :
    (O.history n).activeStage (timeIn O n ht0 htn) =
      (O.history n).activeStage (timeIn O n ht'0 ht'n) := by
  refine le_antisymm ((O.history n).activeStage_mono htt) ?_
  refine (O.history n).le_activeStage _ _ ?_
  by_contra hlt
  rw [not_le] at hlt
  have hj := (O.history n).activeStage_time_le (timeIn O n ht'0 ht'n)
  generalize (O.history n).activeStage (timeIn O n ht'0 ht'n) = j at hlt hj
  cases j using Fin.cases with
  | zero =>
    rw [(O.history n).time_zero] at hlt
    exact absurd (ha.trans ht.1) (not_le.mpr hlt)
  | succ i =>
    have hmem : (O.history n).time i.succ ∈ O.eventTimes := Set.mem_iUnion.2 ⟨n, i, rfl⟩
    exact hno _ hmem ⟨ht.1.trans_lt hlt, hj.trans_lt ht'.2⟩

theorem postStage_eq_of_no_event_right (O : ObservationTower P g) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t t' : ℝ} (ht : t ∈ Ico a b)
    (ht' : t' ∈ Ico a b) : postStage O t = postStage O t' := by
  have key : ∀ {t t' : ℝ}, t ∈ Ico a b → t' ∈ Ico a b → t ≤ t' →
      postStage O t = postStage O t' := by
    intro t t' ht ht' htt
    have ht0 : 0 ≤ t := ha.trans ht.1
    have ht'0 : 0 ≤ t' := ha.trans ht'.1
    have htn : t ≤ (⌈b⌉₊ : ℕ) := ht.2.le.trans (Nat.le_ceil b)
    have ht'n : t' ≤ (⌈b⌉₊ : ℕ) := ht'.2.le.trans (Nat.le_ceil b)
    rw [postStage_eq_history O ⌈b⌉₊ ht0 htn, postStage_eq_history O ⌈b⌉₊ ht'0 ht'n,
      activeStage_eq_of_no_event_right O ⌈b⌉₊ ha hno ht ht' htt ht0 ht'0 htn ht'n]
  rcases le_total t t' with h | h
  · exact key ht ht' h
  · exact (key ht' ht h).symm

theorem postStage_eq_outgoing (O : ObservationTower P g) (n : ℕ)
    (i : Fin (O.history n).eventCount)
    (hn : (O.history n).time i.succ ≤ (O.history n).horizon) :
    postStage O ((O.history n).time i.succ) = (O.history n).stage i.succ := by
  have h := postStage_eq_activeStage O n
    ⟨(O.history n).time i.succ, (O.history n).time_nonneg _, hn⟩
  exact h.trans (congrArg (O.history n).stage ((O.history n).activeStage_at_time i.succ))

theorem postMetric_heq_outgoing_initial (O : ObservationTower P g) (n : ℕ)
    (i : Fin (O.history n).eventCount)
    (hn : (O.history n).time i.succ ≤ (O.history n).horizon) :
    HEq (postMetric O ((O.history n).time i.succ)) ((O.history n).initialMetric i.succ) := by
  have h := DifferentialGeometry.RicciFlow.LongTime.postMetric_heq_stageMetric O n
    ⟨(O.history n).time i.succ, (O.history n).time_nonneg _, hn⟩
  have hact := (O.history n).activeStage_at_time i.succ
  have key : ∀ j : Fin ((O.history n).eventCount + 1), j = i.succ →
      HEq ((O.history n).stageMetric j ((O.history n).time i.succ))
        ((O.history n).initialMetric i.succ) := by
    intro j hj
    subst hj
    exact heq_of_eq (EventData.ObservedHistory.stageMetric_initial (O.history n) _)
  exact h.trans (key _ hact)

theorem postMetric_heq_outputMetric (O : ObservationTower P g) (n : ℕ)
    (i : Fin (O.history n).eventCount)
    (hn : (O.history n).time i.succ ≤ (O.history n).horizon) :
    HEq (postMetric O ((O.history n).time i.succ)) ((O.history n).event i).outputMetric := by
  rw [(O.history n).event_output i]
  exact postMetric_heq_outgoing_initial O n i hn

theorem exists_contDiffAt_ext_inner (Q : ThreeManifold.EventData.OrientedThreeStage.{u}) (m : ℝ → Q.Metric)
    (J : Set ℝ) (hsm : Q.MetricSmoothUpTo m J) {t₁ : ℝ} (ht₁ : t₁ ∈ J) (x : Q.Carrier)
    (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    ∃ F : ℝ → ℝ, ContDiffAt ℝ ∞ F t₁ ∧ ∀ᶠ s in 𝓝 t₁, s ∈ J → (m s).inner x v w = F s := by
  obtain ⟨U, hU, hxU, hbase, V, hV, ht₁V, A, hA, heq⟩ := hsm x t₁ ht₁
  have hA' : ∀ i j : Fin 3, ContDiffAt ℝ ∞ (fun s : ℝ => A (s, x) i j) t₁ := by
    intro i j
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞ (fun z => A z i j) (t₁, x) :=
      (hA i j).contMDiffAt ((hV.prod hU).mem_nhds ⟨ht₁V, hxU⟩)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) ∞ (fun s : ℝ => (s, x)) t₁ :=
      contMDiffAt_id.prodMk contMDiffAt_const
    exact contMDiffAt_iff_contDiffAt.mp (h1.comp t₁ h2)
  refine ⟨fun s : ℝ => ∑ i : Fin 3, ∑ j : Fin 3,
      ((trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x).continuousLinearMapAt ℝ x v i) *
      ((trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x).continuousLinearMapAt ℝ x w j) *
        A (s, x) i j,
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => contDiffAt_const.mul (hA' i j), ?_⟩
  filter_upwards [hV.mem_nhds ht₁V] with s hs hsJ
  rw [inner_eq_sum_chartVector Q x x (hbase hxU) (m s) v w]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [heq s ⟨hs, hsJ⟩ x hxU i j]

theorem hasDerivWithinAt_ricci_right {Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := Q.Carrier)) (hS : IsSolutionOn S D)
    (hsm : Q.MetricSmoothUpTo S.metric D.carrier) {a b : ℝ} (hab : a < b)
    (hcar : Ico a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) (x : Q.Carrier)
    (A B : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    HasDerivWithinAt (fun r : ℝ => (S.metric r).inner x A B)
      (-2 * ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.metric a) x A B) (Ici a) a := by
  have haD : a ∈ D.carrier := hcar ⟨le_rfl, hab⟩
  obtain ⟨F, hF, hev⟩ := exists_contDiffAt_ext_inner Q S.metric D.carrier hsm haD x A B
  have hFd : HasDerivAt F (deriv F a) a := (hF.differentiableAt (by simp)).hasDerivAt
  have hIco : Ico a b ∈ 𝓝[Ici a] a := Ico_mem_nhdsGE hab
  have hevw : (fun r : ℝ => (S.metric r).inner x A B) =ᶠ[𝓝[Ici a] a] F := by
    have h1 : ∀ᶠ s in 𝓝[Ici a] a, s ∈ D.carrier → (S.metric s).inner x A B = F s :=
      nhdsWithin_le_nhds hev
    filter_upwards [h1, hIco] with s hs hsI using hs (hcar hsI)
  have hfa : (S.metric a).inner x A B = F a := hev.self_of_nhds haD
  have h2 : deriv F a = -2 * ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.metric a) x A B := by
    have hcontF : ContinuousAt (deriv F) a := (hF.derivWithin (m := 0) (by simp)).continuousAt
    have T1 : Tendsto (deriv F) (𝓝[>] a) (𝓝 (deriv F a)) :=
      hcontF.tendsto.mono_left nhdsWithin_le_nhds
    have hRic := (hS.continuousOn_ricciTensor x A B).continuousWithinAt haD
    have hIoo : Ioo a b ∈ 𝓝[>] a := Ioo_mem_nhdsGT hab
    have hsub : 𝓝[>] a ≤ 𝓝[D.carrier] a :=
      nhdsWithin_le_iff.2 (mem_of_superset hIoo fun s hs => hcar ⟨hs.1.le, hs.2⟩)
    have T2 : Tendsto (fun s => -2 * ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.metric s) x A B)
        (𝓝[>] a) (𝓝 (-2 * ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.metric a) x A B)) :=
      (hRic.tendsto.const_mul (-2)).mono_left hsub
    obtain ⟨O, hOsub, hOo, haO⟩ := mem_nhds_iff.1 hev
    have T3 : ∀ᶠ s in 𝓝[>] a,
        deriv F s = -2 * ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.metric s) x A B := by
      filter_upwards [hIoo, mem_nhdsWithin_of_mem_nhds (hOo.mem_nhds haO)] with s hs hsO
      have hd := (hS.equation ⟨s, hreg hs⟩ x A B).hasDerivAt
        (D.regular_mem_nhds (hreg hs))
      have hric : DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) S.ricciAt s x A B =
          ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.metric s) x A B :=
        DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) _ x A B
      rw [hric] at hd
      have hFe : F =ᶠ[𝓝 s] fun r : ℝ => (S.metric r).inner x A B := by
        filter_upwards [(hOo.inter isOpen_Ioo).mem_nhds (show s ∈ O ∩ Ioo a b from ⟨hsO, hs⟩)]
          with r hr
        exact (hOsub hr.1 (hcar ⟨hr.2.1.le, hr.2.2⟩)).symm
      exact (hd.congr_of_eventuallyEq hFe).deriv
    exact tendsto_nhds_unique T1 (T2.congr' (T3.mono fun s hs => hs.symm))
  rw [← h2]
  exact hFd.hasDerivWithinAt.congr_of_eventuallyEq hevw hfa

theorem exists_stage_flow_right (H : EventData.ObservedHistory.{u}) (j : Fin (H.eventCount + 1))
    {a b : ℝ} (hab : a < b) (hj : H.time j ≤ a)
    (hnext : ∀ i : Fin H.eventCount, j = i.castSucc → b ≤ H.time i.succ)
    (hlast : j = Fin.last H.eventCount → b ≤ H.horizon) :
    ∃ (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage j).Carrier)),
      IsSolutionOn S D ∧ (H.stage j).MetricSmoothUpTo S.metric D.carrier ∧
        Ico a b ⊆ D.carrier ∧ Ioo a b ⊆ D.regular ∧
        ∀ s ∈ Ico a b, S.metric s = H.stageMetric j s := by
  cases j using Fin.lastCases with
  | last =>
    have h : H.time (Fin.last H.eventCount) < H.horizon :=
      lt_of_le_of_lt hj (lt_of_lt_of_le hab (hlast rfl))
    refine ⟨Analysis.TimeInterval.RealTimeInterval.closed _ _ h.le, (H.finalSlab h).flow, (H.finalSlab h).equation,
      (H.finalSlab h).smoothUpTo, ?_, ?_, ?_⟩
    · intro s hs
      exact ⟨hj.trans hs.1, hs.2.le.trans (hlast rfl)⟩
    · intro s hs
      exact ⟨hj.trans_lt hs.1, hs.2.trans_le (hlast rfl)⟩
    · intro s _
      simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_left h]
  | cast i =>
    refine ⟨Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ (H.time_strictMono (Fin.castSucc_lt_succ (i := i))),
      (H.event i).incoming.flow, (H.event i).incoming.equation, (H.event i).incoming.smoothUpTo,
      ?_, ?_, ?_⟩
    · intro s hs
      exact ⟨hj.trans hs.1, hs.2.trans_le (hnext i rfl)⟩
    · intro s hs
      exact ⟨hj.trans_lt hs.1, hs.2.trans_le (hnext i rfl)⟩
    · intro s _
      simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc]

theorem exists_flow_transfer_right {Q Q' : ThreeManifold.EventData.OrientedThreeStage.{u}} (e : Q = Q')
    (J R : Set ℝ) (m : ℝ → Q.Metric) (m' : ℝ → Q'.Metric) (hm : ∀ s ∈ J, HEq (m s) (m' s)) :
    (∃ (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := Q'.Carrier)),
      IsSolutionOn S D ∧ Q'.MetricSmoothUpTo S.metric D.carrier ∧ J ⊆ D.carrier ∧
        R ⊆ D.regular ∧ ∀ s ∈ J, S.metric s = m' s) →
    (∃ (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := Q.Carrier)),
      IsSolutionOn S D ∧ Q.MetricSmoothUpTo S.metric D.carrier ∧ J ⊆ D.carrier ∧
        R ⊆ D.regular ∧ ∀ s ∈ J, S.metric s = m s) := by
  subst e
  rintro ⟨D, S, hS, hsm, hJ, hR, hmeq⟩
  exact ⟨D, S, hS, hsm, hJ, hR, fun s hs => (hmeq s hs).trans (eq_of_heq (hm s hs)).symm⟩

theorem exists_stageFlow_right_of_no_event (O : ObservationTower P g) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) :
    ∃ (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (postStage O a).Carrier)),
      IsSolutionOn S D ∧ DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D S.metric ∧
      (postStage O a).MetricSmoothUpTo S.metric D.carrier ∧
      Ico a b ⊆ D.carrier ∧ Ioo a b ⊆ D.regular ∧
      (∀ s ∈ Ico a b, S.metric s = postMetricAt O a s) ∧
      S.metric a = postMetric O a ∧
      (∀ s ∈ Ioo a b, ∀ (x : (postStage O a).Carrier) (A B : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
        HasDerivAt (fun r : ℝ => (S.metric r).inner x A B)
          (-2 * ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.metric s) x A B) s) ∧
      (∀ (x : (postStage O a).Carrier) (A B : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
        HasDerivWithinAt (fun r : ℝ => (S.metric r).inner x A B)
          (-2 * ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.metric a) x A B) (Ici a) a) := by
  have han : a ≤ (⌈b⌉₊ : ℕ) := hab.le.trans (Nat.le_ceil b)
  set j₀ := (O.history ⌈b⌉₊).activeStage (timeIn O ⌈b⌉₊ ha han) with hj₀
  have hpost : postStage O a = (O.history ⌈b⌉₊).stage j₀ :=
    postStage_eq_history O ⌈b⌉₊ ha han
  have hj : (O.history ⌈b⌉₊).time j₀ ≤ a :=
    (O.history ⌈b⌉₊).activeStage_time_le (timeIn O ⌈b⌉₊ ha han)
  have hnext : ∀ i : Fin (O.history ⌈b⌉₊).eventCount, j₀ = i.castSucc →
      b ≤ (O.history ⌈b⌉₊).time i.succ := by
    intro i hi
    by_contra hlt
    rw [not_le] at hlt
    by_cases hle : (O.history ⌈b⌉₊).time i.succ ≤ a
    · have h1 : i.succ ≤ j₀ :=
        (O.history ⌈b⌉₊).le_activeStage (timeIn O ⌈b⌉₊ ha han) i.succ hle
      rw [hi] at h1
      exact absurd h1 (not_le.mpr (Fin.castSucc_lt_succ (i := i)))
    · exact hno _ (Set.mem_iUnion.2 ⟨⌈b⌉₊, i, rfl⟩) ⟨not_le.mp hle, hlt⟩
  have hlast : j₀ = Fin.last (O.history ⌈b⌉₊).eventCount → b ≤ (O.history ⌈b⌉₊).horizon := by
    intro _
    rw [O.horizon_eq]
    exact Nat.le_ceil b
  have hflow := exists_stage_flow_right (O.history ⌈b⌉₊) j₀ hab hj hnext hlast
  obtain ⟨D, S, hS, hsm, hcar, hreg, hmeq⟩ :=
    exists_flow_transfer_right hpost (Ico a b) (Ioo a b) (postMetricAt O a)
      (fun s => (O.history ⌈b⌉₊).stageMetric j₀ s)
      (fun s hs => by
        have hps : postStage O a = postStage O s :=
          postStage_eq_of_no_event_right O ha hno ⟨le_rfl, hab⟩ hs
        have h := postMetric_heq_history_gen O ⌈b⌉₊ (ha.trans hs.1)
          (hs.2.le.trans (Nat.le_ceil b))
        have hact := activeStage_eq_of_no_event_right O ⌈b⌉₊ ha hno ⟨le_rfl, hab⟩ hs hs.1
          ha (ha.trans hs.1) han (hs.2.le.trans (Nat.le_ceil b))
        rw [← hact] at h
        exact (heq_postMetricAt O hps).trans h) hflow
  refine ⟨D, S, hS, hS.smoothMetric, hsm, hcar, hreg, hmeq,
    (hmeq a ⟨le_rfl, hab⟩).trans (postMetricAt_self O a), ?_, ?_⟩
  · intro s hs x A B
    have hd := (hS.equation ⟨s, hreg hs⟩ x A B).hasDerivAt (D.regular_mem_nhds (hreg hs))
    have hric : DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) S.ricciAt s x A B =
        ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.metric s) x A B :=
      DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) _ x A B
    rw [hric] at hd
    exact hd
  · intro x A B
    exact hasDerivWithinAt_ricci_right S hS hsm hab hcar hreg x A B

theorem exists_noEvent_right_interval (O : ObservationTower P g) (t₀ : ℝ) :
    ∃ b : ℝ, t₀ < b ∧ ∀ s ∈ O.eventTimes, s ∉ Ioo t₀ b := by
  have hfin : ((O.eventTimes ∩ Icc t₀ (t₀ + 1)) \ {t₀}).Finite :=
    (O.eventTimes_finite_Icc t₀ (t₀ + 1)).subset Set.sdiff_subset
  have ht₀ : t₀ ∈ ((O.eventTimes ∩ Icc t₀ (t₀ + 1)) \ {t₀})ᶜ := fun h => h.2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t₀ ht₀
  refine ⟨t₀ + min ε 1, by linarith [lt_min hε one_pos], ?_⟩
  intro s hs hI
  have hd : dist s t₀ < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hI.1, hI.2, min_le_left ε 1]
  exact hball hd ⟨⟨hs, hI.1.le, by linarith [hI.2, min_le_right ε 1]⟩, fun h => hI.1.ne' h⟩

end DifferentialGeometry.RicciFlow.LongTime
