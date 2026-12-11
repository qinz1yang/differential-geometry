module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.FinitePrefix
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.CommonScaffoldExtensionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedDistanceDataPort

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff BigOperators NNReal
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem rawPrefix_trans {H J K : RetainedCoreHistory.{u}}
    (I : RawInitialPrefix H J) (I' : RawInitialPrefix J K) : RawInitialPrefix H K where
  count_le := I.count_le.trans I'.count_le
  time_eq j := (I'.time_eq (j.castLE (Nat.succ_le_succ I.count_le))).trans (I.time_eq j)
  stage_eq j := (I'.stage_eq (j.castLE (Nat.succ_le_succ I.count_le))).trans (I.stage_eq j)
  event_heq j := (I'.event_heq (j.castLE I.count_le)).trans (I.event_heq j)

private theorem prefix_cast_point_heq {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : P = Q)
    (x : P.Carrier) : HEq (h ▸ x) x := by
  cases h
  exact HEq.rfl

private theorem prefix_crossing_iff
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (E : RetainedCoreEvent P Q a s) (E' : RetainedCoreEvent P' Q' a' s')
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s) (hE : HEq E' E)
    {x : P.Carrier} {y : Q.Carrier} {x' : P'.Carrier} {y' : Q'.Carrier}
    (hx : HEq x x') (hy : HEq y y') :
    E'.toMetricCutCapEvent.RegularCrossing x' y' ↔
      E.toMetricCutCapEvent.RegularCrossing x y := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  cases eq_of_heq hx
  cases eq_of_heq hy
  rfl

def prefixPullTrace {H J : RetainedCoreHistory.{u}} (I : RawInitialPrefix H J)
    {first last : Fin (H.eventCount + 1)} (hle : first ≤ last)
    {y : (J.stage (last.castLE (Nat.succ_le_succ I.count_le))).Carrier}
    (B : BackwardPointTrace J.toHistory
      (first.castLE (Nat.succ_le_succ I.count_le))
      (last.castLE (Nat.succ_le_succ I.count_le)) hle y) :
    BackwardPointTrace H.toHistory first last hle
      (((I.stage_eq last) ▸ y : (H.stage last).Carrier)) where
  point j hf hl :=
    ((I.stage_eq j) ▸ B.point (j.castLE (Nat.succ_le_succ I.count_le)) hf hl :
      (H.stage j).Carrier)
  endpoint_eq := by
    apply eq_of_heq
    exact (prefix_cast_point_heq _ _).trans
      ((heq_of_eq B.endpoint_eq).trans (prefix_cast_point_heq _ _).symm)
  crossing i hf hl := by
    apply (prefix_crossing_iff (H.coreEvent i) (J.coreEvent (i.castLE I.count_le))
      (I.stage_eq i.castSucc) (I.stage_eq i.succ)
      (I.time_eq i.castSucc) (I.time_eq i.succ) (I.event_heq i)
      (prefix_cast_point_heq _ _) (prefix_cast_point_heq _ _)).mp
    exact B.crossing (i.castLE I.count_le) hf hl

theorem prefixPullTrace_point_heq {H J : RetainedCoreHistory.{u}}
    (I : RawInitialPrefix H J) {first last : Fin (H.eventCount + 1)} (hle : first ≤ last)
    {y : (J.stage (last.castLE (Nat.succ_le_succ I.count_le))).Carrier}
    (B : BackwardPointTrace J.toHistory
      (first.castLE (Nat.succ_le_succ I.count_le))
      (last.castLE (Nat.succ_le_succ I.count_le)) hle y)
    (j : Fin (H.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ last) :
    HEq ((prefixPullTrace I hle B).point j hf hl)
      (B.point (j.castLE (Nat.succ_le_succ I.count_le)) hf hl) :=
  prefix_cast_point_heq _ _

private theorem prefix_label_of_event_heq
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (E : RetainedCoreEvent P Q a s) (E' : RetainedCoreEvent P' Q' a' s')
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s) (hE : HEq E' E)
    {p : CutoffParameters}
    (S : ∀ b : E.toMetricCutCapEvent.RetainedBoundaryIndex,
      E.toMetricCutCapEvent.PresentedStaticCap p.fixed p.modelRadius p.modelOrder p.modelAccuracy b)
    (S' : ∀ b : E'.toMetricCutCapEvent.RetainedBoundaryIndex,
      E'.toMetricCutCapEvent.PresentedStaticCap p.fixed p.modelRadius p.modelOrder p.modelAccuracy b)
    (hS : HEq S' S)
    (ell : Nonempty E.transition.trace.tubes.Index → ℝ)
    (ell' : Nonempty E'.transition.trace.tubes.Index → ℝ) (hell : HEq ell' ell)
    (b' : E'.toMetricCutCapEvent.RetainedBoundaryIndex) :
    ∃ b : E.toMetricCutCapEvent.RetainedBoundaryIndex,
      HEq b b' ∧ (∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius,
        HEq ((S b).window z) ((S' b').window z)) ∧
      (S b).neck.scale = (S' b').neck.scale ∧ ell ⟨b.val.1⟩ = ell' ⟨b'.val.1⟩ := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  cases eq_of_heq hS
  cases eq_of_heq hell
  exact ⟨b', HEq.rfl, fun _ => HEq.rfl, rfl, rfl⟩

theorem prefix_fine_cap_label {H J : RetainedCoreHistory.{u}} (I : RawInitialPrefix H J)
    {i : Fin H.eventCount} {p : CutoffParameters}
    (R : GeometricCutoffRecord H.toHistory i p)
    (b' : (J.toHistory.event (i.castLE I.count_le)).RetainedBoundaryIndex) :
    ∃ b : (H.toHistory.event i).RetainedBoundaryIndex,
      HEq b b' ∧ (∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius,
        HEq ((R.static b).window z) (((I.transportRecord R).static b').window z)) ∧
      (R.static b).neck.scale = ((I.transportRecord R).static b').neck.scale ∧
      R.nominalRadius ⟨b.val.1⟩ = (I.transportRecord R).nominalRadius ⟨b'.val.1⟩ := by
  have hpres := I.transportRecord_preserves R
  exact prefix_label_of_event_heq (H.coreEvent i) (J.coreEvent (i.castLE I.count_le))
    (I.stage_eq i.castSucc) (I.stage_eq i.succ)
    (I.time_eq i.castSucc) (I.time_eq i.succ) (I.event_heq i)
    R.static (I.transportRecord R).static hpres.2.2.2.2
    R.nominalRadius (I.transportRecord R).nominalRadius hpres.1 b'

theorem prefix_part_of_fine_cap_trace
    {H J : RetainedCoreHistory.{u}} (I : RawInitialPrefix H J)
    {i : Fin H.eventCount} {p : CutoffParameters}
    (R : GeometricCutoffRecord H.toHistory i p)
    (k : Fin (H.eventCount + 1)) (hik : i.succ ≤ k)
    (last : Fin (J.eventCount + 1))
    (hklast : k.castLE (Nat.succ_le_succ I.count_le) ≤ last)
    {y : (J.stage last).Carrier}
    (B : BackwardPointTrace J.toHistory (i.castLE I.count_le).succ last
      ((show (i.castLE I.count_le).succ ≤ k.castLE (Nat.succ_le_succ I.count_le) from hik).trans hklast) y)
    (b' : (J.toHistory.event (i.castLE I.count_le)).RetainedBoundaryIndex)
    (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius)
    (hanchor : B.point (i.castLE I.count_le).succ le_rfl ((show (i.castLE I.count_le).succ ≤ k.castLE (Nat.succ_le_succ I.count_le) from hik).trans hklast) =
      ((I.transportRecord R).static b').window z) :
    ∃ (x : (H.stage k).Carrier) (B0 : BackwardPointTrace H.toHistory i.succ k hik x)
      (b : (H.toHistory.event i).RetainedBoundaryIndex),
      HEq x (B.point (k.castLE (Nat.succ_le_succ I.count_le)) hik hklast) ∧
      HEq b b' ∧ B0.point i.succ le_rfl hik = (R.static b).window z ∧
      (∀ j (hf : i.succ ≤ j) (hl : j ≤ k),
        HEq (B0.point j hf hl)
          (B.point (j.castLE (Nat.succ_le_succ I.count_le)) hf ((show j.castLE (Nat.succ_le_succ I.count_le) ≤ k.castLE (Nat.succ_le_succ I.count_le) from hl).trans hklast))) ∧
      (R.static b).neck.scale = ((I.transportRecord R).static b').neck.scale ∧
      R.nominalRadius ⟨b.val.1⟩ = (I.transportRecord R).nominalRadius ⟨b'.val.1⟩ ∧
      ∀ t : ℝ, t - J.time (i.castLE I.count_le).succ = t - H.time i.succ := by
  let Bcut := B.restrictLast hik hklast
  let B0 := prefixPullTrace I hik Bcut
  obtain ⟨b, hb, hwindow, hscale, hell⟩ := prefix_fine_cap_label I R b'
  refine ⟨_, B0, b, prefix_cast_point_heq _ _, hb, ?_, ?_, hscale, hell, ?_⟩
  · apply eq_of_heq
    exact (prefixPullTrace_point_heq I hik Bcut i.succ le_rfl hik).trans
      ((heq_of_eq hanchor).trans (hwindow z).symm)
  · intro j hf hl
    exact prefixPullTrace_point_heq I hik Bcut j hf hl
  · intro t
    rw [show J.time (i.castLE I.count_le).succ = H.time i.succ from I.time_eq i.succ]

private theorem prefix_before_of_event_heq
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (E : RetainedCoreEvent P Q a s) (E' : RetainedCoreEvent P' Q' a' s')
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s) (hE : HEq E' E)
    (C : ℝ≥0) (q T : ℝ) :
    (E'.incoming.DerivativeBoundBefore C q T ↔ E.incoming.DerivativeBoundBefore C q T) ∧
    (E'.incoming.GradientBoundBefore C q T ↔ E.incoming.GradientBoundBefore C q T) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem prefix_incoming_before_iff {H J : RetainedCoreHistory.{u}} (I : RawInitialPrefix H J)
    (i : Fin H.eventCount) (C : ℝ≥0) (q T : ℝ) :
    ((J.toHistory.event (i.castLE I.count_le)).incoming.DerivativeBoundBefore C q T ↔
      (H.toHistory.event i).incoming.DerivativeBoundBefore C q T) ∧
    ((J.toHistory.event (i.castLE I.count_le)).incoming.GradientBoundBefore C q T ↔
      (H.toHistory.event i).incoming.GradientBoundBefore C q T) :=
  prefix_before_of_event_heq (H.coreEvent i) (J.coreEvent (i.castLE I.count_le))
    (I.stage_eq i.castSucc) (I.stage_eq i.succ)
    (I.time_eq i.castSucc) (I.time_eq i.succ) (I.event_heq i) C q T

theorem exists_uniform_expiry_of_original_fine_prefix
    (H : RetainedCoreHistory.{u}) (parameters : Fin H.eventCount → CutoffParameters)
    (records : ∀ i, GeometricCutoffRecord H.toHistory i (parameters i)) (θ : ℝ) :
    ∃ T : ℝ, H.horizon < T ∧ 0 < T ∧
      ∀ (J : RetainedCoreHistory.{u}) (I : RawInitialPrefix H J) (t : ℝ), T ≤ t →
      ∀ (i : Fin H.eventCount)
        (b' : (J.toHistory.event (i.castLE I.count_le)).RetainedBoundaryIndex),
        θ * (((I.transportRecord (records i)).static b').neck.scale)⁻¹ <
          t - J.time (i.castLE I.count_le).succ := by
  classical
  let labels := Σ i : Fin H.eventCount, (H.toHistory.event i).RetainedBoundaryIndex
  let expiry : labels → ℝ := fun a =>
    H.time a.1.succ + θ * ((records a.1).static a.2).neck.scale⁻¹
  let S : ℝ := ∑ a : labels, |expiry a|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let T := 1 + |H.horizon| + S
  refine ⟨T, ?_, ?_, ?_⟩
  · dsimp only [T]
    linarith [le_abs_self H.horizon]
  · dsimp only [T]
    positivity
  · intro J I t ht i b'
    obtain ⟨b, _, _, hscale, _⟩ := prefix_fine_cap_label I (records i) b'
    have he : expiry ⟨i, b⟩ ≤ S := (le_abs_self _).trans
      (Finset.single_le_sum (fun a _ => abs_nonneg (expiry a)) (Finset.mem_univ (⟨i, b⟩ : labels)))
    change H.time i.succ + θ * ((records i).static b).neck.scale⁻¹ ≤ S at he
    rw [← hscale, show J.time (i.castLE I.count_le).succ = H.time i.succ from I.time_eq i.succ]
    dsimp only [T] at ht
    linarith [abs_nonneg H.horizon]

theorem rawPrefix_of_le {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (step : ∀ n, RawInitialPrefix (F.tower.history n) (F.tower.history (n + 1)))
    (m n : ℕ) (hmn : m ≤ n) : RawInitialPrefix (F.tower.history m) (F.tower.history n) := by
  exact Nat.leRec (motive := fun n _ =>
    RawInitialPrefix (F.tower.history m) (F.tower.history n))
    (RawInitialPrefix.refl _) (fun {_n} _ ih => rawPrefix_trans ih (step _n)) hmn

end DifferentialGeometry.RicciFlow.Surgery

end

end

section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem History._proof_1_1
    {H J : EventData.ObservedHistory.{u}} (hprefix : H.IsPrefixOf J) (j : Fin J.eventCount)
    (hcount : (J.activeStage
      ⟨H.horizon, H.horizon_nonneg, hprefix.horizon_le⟩).val = H.eventCount)
    (hindex : j.val + 1 ≤
      (J.activeStage ⟨H.horizon, H.horizon_nonneg, hprefix.horizon_le⟩).val)
    (hnot : ¬ j.val < H.eventCount) : False :=
  hnot (Nat.lt_of_succ_le (by
    simpa only [Nat.succ_eq_add_one] using hindex.trans_eq hcount))

theorem exists_unique_original_event_of_birth_le_prefix_horizon
    {H J : RetainedCoreHistory.{u}} (I : RawInitialPrefix H J)
    (hprefix : H.toHistory.IsPrefixOf J.toHistory)
    (j : Fin J.eventCount) (hj : J.time j.succ ≤ H.horizon) :
    ∃! i : Fin H.eventCount, i.castLE I.count_le = j := by
  let i : Fin H.eventCount :=
    ⟨j.val, DifferentialGeometry.RicciFlow.Surgery.History.event_index_lt_of_isPrefix hprefix j hj⟩
  refine ⟨i, Fin.ext rfl, ?_⟩
  intro i' hi'
  apply Fin.ext
  have hval := congrArg Fin.val hi'
  exact hval

private theorem metric_data_of_retained_event_heq
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (E : RetainedCoreEvent P Q a s) (E' : RetainedCoreEvent P' Q' a' s')
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s) (hE : HEq E' E) :
    (∀ v : ℝ, HEq (E'.incoming.flow.metric v) (E.incoming.flow.metric v)) ∧
    HEq E'.terminal.metric E.terminal.metric ∧ HEq E'.outputMetric E.outputMetric := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  exact ⟨fun _ => HEq.rfl, HEq.rfl, HEq.rfl⟩

theorem raw_prefix_incoming_metric_data
    {H J : RetainedCoreHistory.{u}} (I : RawInitialPrefix H J)
    (i : Fin H.eventCount) :
    (∀ v : ℝ, HEq ((J.toHistory.event (i.castLE I.count_le)).incoming.flow.metric v)
      ((H.toHistory.event i).incoming.flow.metric v)) ∧
    HEq (J.toHistory.event (i.castLE I.count_le)).terminal.metric
      (H.toHistory.event i).terminal.metric ∧
    HEq (J.toHistory.event (i.castLE I.count_le)).outputMetric
      (H.toHistory.event i).outputMetric := by
  exact metric_data_of_retained_event_heq
    (H.coreEvent i) (J.coreEvent (i.castLE I.count_le))
    (I.stage_eq i.castSucc) (I.stage_eq i.succ)
    (I.time_eq i.castSucc) (I.time_eq i.succ) (I.event_heq i)

theorem raw_prefix_original_event_data
    {H J : RetainedCoreHistory.{u}} (I : RawInitialPrefix H J)
    (i : Fin H.eventCount) {p : CutoffParameters}
    (R : GeometricCutoffRecord H.toHistory i p) :
    J.time (i.castLE I.count_le).castSucc = H.time i.castSucc ∧
    J.time (i.castLE I.count_le).succ = H.time i.succ ∧
    J.stage (i.castLE I.count_le).castSucc = H.stage i.castSucc ∧
    J.stage (i.castLE I.count_le).succ = H.stage i.succ ∧
    (∀ v : ℝ, HEq ((J.toHistory.event (i.castLE I.count_le)).incoming.flow.metric v)
      ((H.toHistory.event i).incoming.flow.metric v)) ∧
    HEq (J.toHistory.event (i.castLE I.count_le)).terminal.metric
      (H.toHistory.event i).terminal.metric ∧
    HEq (J.toHistory.event (i.castLE I.count_le)).outputMetric
      (H.toHistory.event i).outputMetric ∧
    HEq (I.transportRecord R).nominalRadius R.nominalRadius ∧
    HEq (I.transportRecord R).delta R.delta ∧
    HEq (I.transportRecord R).order R.order ∧
    HEq (I.transportRecord R).neck R.neck ∧
    HEq (I.transportRecord R).static R.static := by
  obtain ⟨hincoming, hterminal, houtput⟩ := raw_prefix_incoming_metric_data I i
  exact ⟨I.time_eq i.castSucc, I.time_eq i.succ, I.stage_eq i.castSucc,
    I.stage_eq i.succ, hincoming, hterminal, houtput, I.transportRecord_preserves R⟩

theorem exists_fixed_history_for_bounded_event_queries
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (step : ∀ n, RawInitialPrefix (F.tower.history n) (F.tower.history (n + 1)))
    (Tmax : ℝ) :
    ∃ N : ℕ, Tmax < (N : ℝ) ∧
      ∀ (n : ℕ) (hNn : N ≤ n),
        let I := rawPrefix_of_le F step N n hNn;
        ∀ (j : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time j.succ ≤ Tmax →
          ∃! i : Fin (F.tower.history N).eventCount, i.castLE I.count_le = j := by
  have hmono : ∀ m n, m ≤ n →
      (F.tower.history m).toHistory.IsPrefixOf (F.tower.history n).toHistory := by
    intro m n hmn
    have hh : (F.tower.history m).toHistory.horizon ≤
        (F.tower.history n).toHistory.horizon := by
      change (F.tower.history m).horizon ≤ (F.tower.history n).horizon
      rw [F.tower.horizon_eq, F.tower.horizon_eq]
      exact_mod_cast hmn
    refine ⟨hh, ?_⟩
    have ht : (⟨(F.tower.history m).toHistory.horizon,
        (F.tower.history m).toHistory.horizon_nonneg, hh⟩ :
        Icc (0 : ℝ) (F.tower.history n).toHistory.horizon) =
        ⟨(m : ℝ), Nat.cast_nonneg m, by
          change (m : ℝ) ≤ (F.tower.history n).horizon
          rw [F.tower.horizon_eq]
          exact_mod_cast hmn⟩ := Subtype.ext (F.tower.horizon_eq m)
    rw [ht]
    exact F.tower.toObservationTower.integer_restrict m n hmn
  have hhorizon : ∀ n : ℕ, (F.tower.history n).toHistory.horizon = (n : ℝ) :=
    fun n => F.tower.horizon_eq n
  obtain ⟨N, hTN, hprefix⟩ :=
    DifferentialGeometry.RicciFlow.Surgery.History.exists_prefix_containing_events_before
      hmono hhorizon Tmax
  refine ⟨N, hTN, ?_⟩
  intro n hNn
  dsimp only
  intro j hj
  obtain ⟨i, hi, huniq⟩ := hprefix n hNn j hj
  refine ⟨i, ?_, ?_⟩
  · apply Fin.ext
    simpa using congrArg Fin.val hi
  · intro i' hi'
    exact huniq i' (by
      apply Fin.ext
      simpa using congrArg Fin.val hi')

end DifferentialGeometry.RicciFlow.Surgery

end

end

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem splice_event_bounds
    {H K J : RetainedCoreHistory.{u}}
    (A : AffineEventPrefix K J (H.time (Fin.last H.eventCount)) H.eventCount
      (Fin.last K.eventCount)) (I : RawInitialPrefix H J)
    (hp : H.toHistory.IsPrefixOf J.toHistory)
    (p pK : CutoffParameters) (δb ρb : ℝ)
    (hOld : ∀ i : Fin H.eventCount,
      p.delta (H.time i.succ) ≤ δb ∧ p.neckRadius (H.time i.succ) ≤ ρb)
    (hNew : ∀ i : Fin K.eventCount,
      pK.delta (K.time i.succ) ≤ δb ∧ pK.neckRadius (K.time i.succ) ≤ ρb) :
    let q := p.spliceAfter
      (translateCutoffParameters pK (H.time (Fin.last H.eventCount))) H.horizon
    ∀ j : Fin J.eventCount,
      q.delta (J.time j.succ) ≤ δb ∧ q.neckRadius (J.time j.succ) ≤ ρb := by
  let c := H.time (Fin.last H.eventCount)
  let pT := translateCutoffParameters pK c
  intro q j
  by_cases hj : J.time j.succ ≤ H.horizon
  · let i : Fin H.eventCount :=
      ⟨j.val, DifferentialGeometry.RicciFlow.Surgery.History.event_index_lt_of_isPrefix hp j hj⟩
    have hi : i.castLE I.count_le = j := Fin.ext rfl
    have htime : J.time j.succ = H.time i.succ := by
      rw [← hi]
      exact I.time_eq i.succ
    have he := p.spliceAfter_eval_of_le pT hj
    exact ⟨(he.1.trans (congrArg p.delta htime)).le.trans (hOld i).1,
      (he.2.1.trans (congrArg p.neckRadius htime)).le.trans (hOld i).2⟩
  · have hcount := A.count_eq
    have hjold : H.eventCount ≤ j.val := by
      by_contra h
      have hi : j.val < H.eventCount := by omega
      let i : Fin H.eventCount := ⟨j.val, hi⟩
      have he : i.castLE I.count_le = j := Fin.ext rfl
      have ht : J.time j.succ = H.time i.succ := by
        rw [← he]
        exact I.time_eq i.succ
      exact hj (ht.trans_le (H.toHistory.time_le_horizon_at i.succ))
    let i : Fin K.eventCount := ⟨j.val - H.eventCount, by omega⟩
    have hi : A.eventIndex i = j := by
      apply Fin.ext
      change H.eventCount + (j.val - H.eventCount) = j.val
      omega
    have htime : J.time j.succ = K.time i.succ + c := by
      rw [← hi]
      exact A.time_eq i.succ
    have he := p.spliceAfter_eval_of_lt pT (lt_of_not_ge hj)
    have ht := translateCutoffParameters_eval pK c (K.time i.succ)
      (K.toHistory.time_nonneg _)
    have hδ : q.delta (J.time j.succ) = pK.delta (K.time i.succ) := by
      rw [he.1, htime]
      exact ht.1
    have hρ : q.neckRadius (J.time j.succ) = pK.neckRadius (K.time i.succ) := by
      rw [he.2.1, htime]
      exact ht.2.1
    exact ⟨hδ.le.trans (hNew i).1, hρ.le.trans (hNew i).2⟩

theorem exists_common_prepared_geometric_observation_extension_before_quality_with_distance_scalars :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter : ℝ),
    (4 ≤ recenter ∧ ∃ (A : ℝ) (hA : 0 < A),
      fixed = DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold.ofCollarLength A hA ∧
      StandardCap.StaticCollarAdmits.{0, 0, u} A hA) ∧
      PreparedDistanceClassProvider.{u} fixed recenter Cdist := by
  classical
  obtain ⟨Cdist, hCdist, fixed, recenter, hrec, extend⟩ :=
    exists_common_scaffold_extension_with_raw_prefix_with_distance_scalars.{u}
  refine ⟨Cdist, hCdist, fixed, recenter, hrec, ?_⟩
  intro P g B hB
  obtain ⟨εbar, hεbar, prepare⟩ := exists_regular_observation_noncollapsed P g
  let ε := min (1 / 22 : ℝ) εbar
  have hε : 0 < ε := lt_min (by norm_num) hεbar
  have hε11 : ε < 1 / 11 := (min_le_left _ _).trans_lt (by norm_num)
  have hrecpos : 0 < recenter := by linarith
  obtain ⟨δN, ρN, εN, DN, mN, κ,
    hδN, hρN, hεN, hDN, hκ, hnc⟩ :=
    prepare (B + 1) ε recenter (by linarith) hε hε11
      (min_le_right _ _) hrecpos
  refine ⟨ε, κ, hε, hε11, hκ, ?_⟩
  intro δcap ρcap εcapRequest DcapRequest mcapRequest hδcap hρcap hεcapRequest hDcapRequest
  let δb := min δN (min δcap (2 * recenter)⁻¹)
  let ρb := min ρN ρcap
  have hδb : 0 < δb := lt_min hδN (lt_min hδcap (by positivity))
  have hρb : 0 < ρb := lt_min hρN hρcap
  let p₀ : CutoffParameters := {
    delta := fun _ => 1 / 2
    neckRadius := fun _ => 1
    protectedRadius := fun _ => 1
    delta_pos := fun _ _ => by norm_num
    delta_lt_one := fun _ _ => by norm_num
    neckRadius_pos := fun _ _ => one_pos
    protectedRadius_pos := fun _ _ => one_pos
    fixed := fixed
    modelRadius := max DcapRequest (max DN (DifferentialGeometry.Geometry.Neck.standardCapL + 1))
    modelRadius_pos := hDcapRequest.trans_le (le_max_left _ _)
    modelOrder := max mN mcapRequest
    modelAccuracy := min εN (min εcapRequest (1 / 2))
    modelAccuracy_pos := lt_min hεN (lt_min hεcapRequest (by norm_num))
    recenterConstant := recenter
    recenterConstant_ge_four := hrec.1 }
  have hmodel : DifferentialGeometry.Geometry.Neck.standardCapL + 1 ≤ p₀.modelRadius :=
    (le_max_right DN (DifferentialGeometry.Geometry.Neck.standardCapL + 1)).trans (le_max_right _ _)
  have hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < p₀.modelRadius + 1 := by
    have h := hmodel
    rw [DifferentialGeometry.Geometry.Neck.standardCapL_eq_transitionEnd] at h
    linarith
  have hδrec : p₀.recenterConstant * δb ≤ 1 / 2 := by
    have hd : δb ≤ (2 * recenter)⁻¹ :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hm : δb * (2 * recenter) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 2 * recenter)).mp (by simpa only [one_div] using hd)
    change recenter * δb ≤ 1 / 2
    nlinarith
  have hnoncollapse (L : RetainedCoreHistory.{u})
      (IL : InitialIdentification P g L.toHistory) (pL : CutoffParameters)
      (R : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pL)
      (hLB : L.horizon ≤ B) (hclass : L.IsCanonicalCutoffRecordFamily p₀ δb ρb R) :
      L.NoncollapsedBefore κ ε L.horizon :=
    hnc p₀ δb ρb (min_le_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
      (min_le_left _ _) (min_le_left _ _) le_rfl
      L IL pL R (by linarith) hclass
  refine ⟨p₀, δb, ρb, rfl, rfl, hδb, (min_le_right _ _).trans (min_le_left _ _),
    hρb, min_le_right _ _, (min_le_right _ _).trans (min_le_left _ _),
    le_max_left _ _, le_max_right _ _,
    (min_le_right _ _).trans (min_le_right _ _), hmodel, hcap, hδrec, hnoncollapse, ?_⟩
  intro H IH p old hHB hold hcontrol
  have hfixed : p.fixed = fixed := hold.1
  have hrc : p.recenterConstant = recenter := hold.2.2.2.2.1
  have hcapH : DifferentialGeometry.Geometry.Neck.transitionEnd < p.modelRadius + 1 := by
    rw [hold.2.1]
    exact hcap
  have hncH := hnoncollapse H IH p old hHB.le hold
  obtain ⟨εK, κK, κJ, hεK, hεK11, hκK, hκJ, make⟩ :=
    extend P g H IH p old hfixed hrc hcapH hcontrol hold.2.2.2.2.2.1
      ε κ hε hκ hncH B hHB
  refine ⟨εK, κK, κJ, hεK, hεK11, hκK, hκJ, ?_⟩
  intro δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  obtain ⟨K, IK, pB, pF, δbound, ρbound, v, native,
    hKB, hIK, hDistanceK, hcontrolK, hncK, hfixedF, hrcF, hacc, hrad, hord,
    hδbound, hδ, hρbound, hρ, hrecF, hv, hfamily, hdebit,
    hwin, hrecK, hD, hm, haccOld, join⟩ :=
    make (min δb δcut) (min ρb ρcut) εcut Dcut mcut
      (lt_min hδb hδcut) (lt_min hρb hρcut) hεcut hDcut
  refine ⟨K, IK, pB, pF, δbound, ρbound, v, native,
    hKB, hIK, hDistanceK, hcontrolK, hncK, hfixedF.trans hfixed.symm, hrcF.trans hrc.symm, hacc, hrad, hord,
    hδbound, hδ.trans (min_le_right _ _), hρbound, hρ.trans (min_le_right _ _),
    hrecF, hv, hfamily, hdebit, hwin, hrecK, hD, hm, haccOld, ?_⟩
  let c := H.time (Fin.last H.eventCount)
  let pC := pF.withModelWindow p.modelRadius p.modelOrder p.modelAccuracy
    p.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccOld)
  let q := p.spliceAfter (translateCutoffParameters pC c) H.horizon
  obtain ⟨J, A, I, hn, records, hp, IJ, hIJ, hJB, hcontrolJ, hncJ,
    hstaticJ, hmetric, hpast, hwinJ, hOld, hTail⟩ := join
  have hbudget := splice_event_bounds A I hp p pC δb ρb
    (fun i => ⟨hold.2.2.2.2.2.2.1 i, hold.2.2.2.2.2.2.2 i⟩)
    (fun i => ⟨(hfamily.2.2.2.2.2.2.1 i).trans
        (hδ.trans (min_le_left _ _)),
      (hfamily.2.2.2.2.2.2.2 i).trans (hρ.trans (min_le_left _ _))⟩)
  have hclassJ : J.IsCanonicalCutoffRecordFamily p₀ δb ρb records :=
    ⟨hstaticJ.1.trans hold.1, hstaticJ.2.1.trans hold.2.1,
      hstaticJ.2.2.1.trans hold.2.2.1, hstaticJ.2.2.2.1.trans hold.2.2.2.1,
      hstaticJ.2.2.2.2.trans hold.2.2.2.2.1, hwinJ,
      fun j => (hbudget j).1, fun j => (hbudget j).2⟩
  have hncSame := hnoncollapse J IJ q records hJB.le hclassJ
  rw [hJB] at hncSame
  exact ⟨J, A, I, hn, records, hp, IJ, hIJ, hJB, hcontrolJ, hncJ,
    hclassJ, hncSame, hstaticJ, hmetric, hpast, hwinJ, hOld, hTail⟩

theorem exists_common_prepared_geometric_observation_extension_before_quality :
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter : ℝ), 4 ≤ recenter ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
    ∃ ε κ : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧
    ∀ (δcap ρcap εcapRequest DcapRequest : ℝ) (mcapRequest : ℕ),
      0 < δcap → 0 < ρcap → 0 < εcapRequest → 0 < DcapRequest →
    ∃ (p₀ : CutoffParameters) (δb ρb : ℝ),
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenter ∧
      0 < δb ∧ δb ≤ δcap ∧ 0 < ρb ∧ ρb ≤ ρcap ∧
      p₀.modelAccuracy ≤ εcapRequest ∧ DcapRequest ≤ p₀.modelRadius ∧
      mcapRequest ≤ p₀.modelOrder ∧
      DifferentialGeometry.Geometry.Neck.transitionEnd < p₀.modelRadius + 1 ∧
      p₀.recenterConstant * δb ≤ 1 / 2 ∧
      (∀ (L : RetainedCoreHistory.{u}) (_IL : InitialIdentification P g L.toHistory)
        (pL : CutoffParameters)
        (R : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pL),
        L.horizon ≤ B → L.IsCanonicalCutoffRecordFamily p₀ δb ρb R →
        L.NoncollapsedBefore κ ε L.horizon) ∧
      PreparedGeometricObservationExtension P g B ε κ p₀ δb ρb := by
  obtain ⟨_, _, nativeResult⟩ :=
    exists_common_prepared_geometric_observation_extension_before_quality_with_distance_scalars.{u}
  obtain ⟨fixed, recenter, nativeProjectionh1⟩ := nativeResult
  refine ⟨fixed, recenter, ?_⟩
  obtain ⟨nativeProjectionfield2, nativeProjectionh3⟩ := nativeProjectionh1
  refine ⟨nativeProjectionfield2.1, ?_⟩
  intro P g B nativeProjectionx4
  have nativeProjectionh5 := @nativeProjectionh3 P g B nativeProjectionx4
  obtain ⟨ε, κ, nativeProjectionh6⟩ := nativeProjectionh5
  refine ⟨ε, κ, ?_⟩
  obtain ⟨nativeProjectionfield7, nativeProjectionfield8, nativeProjectionfield9,
    nativeProjectionh10⟩ := nativeProjectionh6
  refine ⟨nativeProjectionfield7, nativeProjectionfield8, nativeProjectionfield9, ?_⟩
  intro δcap ρcap εcapRequest DcapRequest mcapRequest nativeProjectionx11 nativeProjectionx12
    nativeProjectionx13 nativeProjectionx14
  have nativeProjectionh15 := @nativeProjectionh10 δcap ρcap εcapRequest DcapRequest mcapRequest
    nativeProjectionx11 nativeProjectionx12 nativeProjectionx13 nativeProjectionx14
  obtain ⟨p₀, δb, ρb, nativeProjectionh16⟩ := nativeProjectionh15
  refine ⟨p₀, δb, ρb, ?_⟩
  obtain ⟨nativeProjectionfield17, nativeProjectionfield18, nativeProjectionfield19,
    nativeProjectionfield20, nativeProjectionfield21, nativeProjectionfield22,
    nativeProjectionfield23, nativeProjectionfield24, nativeProjectionfield25, nativeProjectionh26⟩
    := nativeProjectionh16
  refine ⟨nativeProjectionfield17, nativeProjectionfield18, nativeProjectionfield19,
    nativeProjectionfield20, nativeProjectionfield21, nativeProjectionfield22,
    nativeProjectionfield23, nativeProjectionfield24, nativeProjectionfield25, ?_⟩
  obtain ⟨nativeProjectionfield27, nativeProjectionfield28, nativeProjectionfield29,
    nativeProjectionh30⟩ := ((nativeProjectionh26.2).2)
  refine ⟨nativeProjectionfield27, nativeProjectionfield28, nativeProjectionfield29, ?_⟩
  exact PreparedGeometricObservationExtensionWithDistance.forget nativeProjectionh30

theorem exists_prepared_geometric_observation_extension_before_quality
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ) (hB : 0 < B) :
    ∃ ε κ : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧
    ∀ (δcap ρcap εcapRequest DcapRequest : ℝ) (mcapRequest : ℕ),
      0 < δcap → 0 < ρcap → 0 < εcapRequest → 0 < DcapRequest →
    ∃ (p₀ : CutoffParameters) (δb ρb : ℝ),
      0 < δb ∧ δb ≤ δcap ∧ 0 < ρb ∧ ρb ≤ ρcap ∧
      p₀.modelAccuracy ≤ εcapRequest ∧ DcapRequest ≤ p₀.modelRadius ∧
      mcapRequest ≤ p₀.modelOrder ∧
      DifferentialGeometry.Geometry.Neck.transitionEnd < p₀.modelRadius + 1 ∧
      p₀.recenterConstant * δb ≤ 1 / 2 ∧
    ∀ (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
      (p : CutoffParameters)
      (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
      H.horizon < B → H.IsCanonicalCutoffRecordFamily p₀ δb ρb old →
      HistoryEventControl H →
    ∃ εK κK κJ : ℝ, 0 < εK ∧ εK < 1 / 11 ∧ 0 < κK ∧ 0 < κJ ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (K : RetainedCoreHistory.{u})
      (IK : InitialIdentification (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount)) K.toHistory)
      (pB pF : CutoffParameters) (δbound ρbound v : ℝ)
      (fine : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pF),
      K.horizon = B - H.time (Fin.last H.eventCount) ∧
      (InitialIdentification.atZero (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount))).IsPrefixOf IK ∧
      HistoryEventControl K ∧ K.NoncollapsedBefore κK εK K.horizon ∧
      pF.fixed = p.fixed ∧ pF.recenterConstant = p.recenterConstant ∧
      pF.modelAccuracy ≤ εcut ∧ Dcut ≤ pF.modelRadius ∧ mcut ≤ pF.modelOrder ∧
      0 < δbound ∧ δbound ≤ δcut ∧ 0 < ρbound ∧ ρbound ≤ ρcut ∧
      pB.recenterConstant * δbound ≤ 1 / 2 ∧ 0 < v ∧
      K.IsCanonicalCutoffRecordFamily pB δbound ρbound fine ∧
      (∀ i : Fin K.eventCount,
        ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
              (K.coreEvent i).outputMetric univ +
            ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
            (K.coreEvent i).terminal.metric F) ∧
      ∃ (hwin : ∀ i b, ((fine i).static b).hasLinkedCanonicalWindow)
        (_hrecK : RecordHypFar (5 / 4) K fine)
        (hD : p.modelRadius ≤ pF.modelRadius)
        (hm : p.modelOrder ≤ pF.modelOrder)
        (hacc : pF.modelAccuracy ≤ p.modelAccuracy),
        let c := H.time (Fin.last H.eventCount)
        let pC := pF.withModelWindow p.modelRadius p.modelOrder p.modelAccuracy
          p.modelRadius_pos (pF.modelAccuracy_pos.trans_le hacc)
        let coarse : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pC :=
          fun i => (fine i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
              p.modelRadius_pos hD hm hacc
        let q := p.spliceAfter (translateCutoffParameters pC c) H.horizon
        ∃ (J : RetainedCoreHistory.{u})
          (A : AffineEventPrefix K J c H.eventCount (Fin.last K.eventCount))
          (_I : RawInitialPrefix H J)
          (hn : H.eventCount ≤ J.eventCount)
          (records : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i q)
          (_hp : H.toHistory.IsPrefixOf J.toHistory)
          (IJ : InitialIdentification P g J.toHistory),
          IH.IsPrefixOf IJ ∧ J.horizon = B ∧ HistoryEventControl J ∧
          J.NoncollapsedBefore κJ ε B ∧
          J.IsCanonicalCutoffRecordFamily p₀ δb ρb records ∧
          J.NoncollapsedBefore κ ε B ∧
          (q.fixed = p.fixed ∧ q.modelRadius = p.modelRadius ∧
            q.modelOrder = p.modelOrder ∧ q.modelAccuracy = p.modelAccuracy ∧
            q.recenterConstant = p.recenterConstant) ∧
          (∀ t : ℝ, HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + c))
            (K.toHistory.stageMetric (Fin.last K.eventCount) t)) ∧
          (∀ t : ℝ, t ≤ H.horizon → q.delta t = p.delta t ∧
            q.neckRadius t = p.neckRadius t ∧ q.protectedRadius t = p.protectedRadius t) ∧
          (∀ i b, ((records i).static b).hasCanonicalWindow) ∧
          (∀ i : Fin H.eventCount,
            HEq (records (i.castLE hn)).nominalRadius (old i).nominalRadius ∧
            HEq (records (i.castLE hn)).delta (old i).delta ∧
            HEq (records (i.castLE hn)).order (old i).order ∧
            HEq (records (i.castLE hn)).neck (old i).neck ∧
            HEq (records (i.castLE hn)).static (old i).static) ∧
          ∀ i : Fin K.eventCount,
            HEq (records (A.eventIndex i)).nominalRadius (fine i).nominalRadius ∧
            HEq (records (A.eventIndex i)).delta (fine i).delta ∧
            HEq (records (A.eventIndex i)).order (fine i).order ∧
            HEq (records (A.eventIndex i)).neck (fine i).neck ∧
            HEq (records (A.eventIndex i)).static
              (fun b => translatePresentedStaticCap (K.coreEvent i) c ((coarse i).static b)) := by
  obtain ⟨fixed, recenter, _, prepare⟩ :=
    exists_common_prepared_geometric_observation_extension_before_quality.{u}
  obtain ⟨ε, κ, hε, hε11, hκ, make⟩ := prepare P g B hB
  refine ⟨ε, κ, hε, hε11, hκ, ?_⟩
  intro δcap ρcap εcapRequest DcapRequest mcapRequest hδcap hρcap hεcapRequest hDcapRequest
  obtain ⟨p₀, δb, ρb, _, _, hδb, hδcap', hρb, hρcap', hacc, hD, hm,
    hcap, hrec, _, extend⟩ :=
    make δcap ρcap εcapRequest DcapRequest mcapRequest
      hδcap hρcap hεcapRequest hDcapRequest
  exact ⟨p₀, δb, ρb, hδb, hδcap', hρb, hρcap', hacc, hD, hm, hcap, hrec, extend⟩

theorem exists_geometric_observation_extension_with_fine_quality
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ) (hB : 0 < B) :
    ∃ (p₀ : CutoffParameters) (δb ρb ε κ : ℝ),
      0 < δb ∧ 0 < ρb ∧ 0 < ε ∧ 0 < κ ∧
      DifferentialGeometry.Geometry.Neck.transitionEnd < p₀.modelRadius + 1 ∧
    ∀ (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
      (p : CutoffParameters)
      (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
      H.horizon < B → H.IsCanonicalCutoffRecordFamily p₀ δb ρb old →
      HistoryEventControl H →
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (J : RetainedCoreHistory.{u}) (IJ : InitialIdentification P g J.toHistory)
      (K : RetainedCoreHistory.{u})
      (A : AffineEventPrefix K J (H.time (Fin.last H.eventCount)) H.eventCount
        (Fin.last K.eventCount))
      (I : RawInitialPrefix H J) (q pFine : CutoffParameters)
      (records : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i q)
      (fine : ∀ i : Fin K.eventCount,
        GeometricCutoffRecord J.toHistory (A.eventIndex i) pFine),
      J.horizon = B ∧ IH.IsPrefixOf IJ ∧ HistoryEventControl J ∧
      J.IsCanonicalCutoffRecordFamily p₀ δb ρb records ∧
      J.NoncollapsedBefore κ ε B ∧
      (∀ t : ℝ, t ≤ H.horizon → q.delta t = p.delta t ∧
        q.neckRadius t = p.neckRadius t ∧ q.protectedRadius t = p.protectedRadius t) ∧
      (∀ i : Fin H.eventCount,
        HEq (records (i.castLE I.count_le)).nominalRadius (old i).nominalRadius ∧
        HEq (records (i.castLE I.count_le)).delta (old i).delta ∧
        HEq (records (i.castLE I.count_le)).order (old i).order ∧
        HEq (records (i.castLE I.count_le)).neck (old i).neck ∧
        HEq (records (i.castLE I.count_le)).static (old i).static) ∧
      pFine.fixed = p₀.fixed ∧ pFine.recenterConstant = p₀.recenterConstant ∧
      pFine.modelAccuracy ≤ εcut ∧ Dcut ≤ pFine.modelRadius ∧
      mcut ≤ pFine.modelOrder ∧
      (∀ i b, ((fine i).static b).hasCanonicalWindow) ∧
      (∀ i : Fin K.eventCount,
        pFine.delta (J.time (A.eventIndex i).succ) ≤ δcut ∧
        pFine.neckRadius (J.time (A.eventIndex i).succ) ≤ ρcut) ∧
      ∀ i : Fin K.eventCount,
        HEq (records (A.eventIndex i)).nominalRadius (fine i).nominalRadius ∧
        HEq (records (A.eventIndex i)).delta (fine i).delta ∧
        HEq (records (A.eventIndex i)).order (fine i).order ∧
        HEq (records (A.eventIndex i)).neck (fine i).neck := by
  classical
  obtain ⟨ε, κ, hε, _, hκ, prepare⟩ :=
    exists_prepared_geometric_observation_extension_before_quality P g B hB
  obtain ⟨p₀, δb, ρb, hδb, _, hρb, _, _, _, _, hcap, _, extend⟩ :=
    prepare 1 1 1 1 0 one_pos one_pos one_pos one_pos
  refine ⟨p₀, δb, ρb, ε, κ, hδb, hρb, hε, hκ, hcap, ?_⟩
  intro H IH p old hHB hold hcontrol δcut ρcut εcut Dcut mcut
    hδcut hρcut hεcut hDcut
  obtain ⟨εK, κK, κJ, _, _, _, _, make⟩ := extend H IH p old hHB hold hcontrol
  obtain ⟨K, IK, pB, pF, δbound, ρbound, v, native,
    hKB, _, hcontrolK, hncK, hfixedF, hrcF, hacc, hrad, hord,
    hδbound, hδ, hρbound, hρ, hrecF, hv, hfamily, hdebit,
    hwin, hrecK, hD, hm, haccOld, join⟩ :=
    make δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  let c := H.time (Fin.last H.eventCount)
  let pC := pF.withModelWindow p.modelRadius p.modelOrder p.modelAccuracy
    p.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccOld)
  let q := p.spliceAfter (translateCutoffParameters pC c) H.horizon
  obtain ⟨J, A, I, hn, records, hp, IJ, hIJ, hJB, hcontrolJ, hncJ,
    hclassJ, hncSame, hstaticJ, hmetric, hpast, hwinJ, hOld, hTail⟩ := join
  have hc : 0 ≤ c := H.toHistory.time_nonneg _
  let pFine := translateCutoffParameters pF c
  let fine := fun i : Fin K.eventCount => A.translateRecord hc (native i)
  refine ⟨J, IJ, K, A, I, q, pFine, records, fine,
    hJB, hIJ, hcontrolJ, hclassJ, hncSame, hpast, hOld,
    hfixedF.trans hold.1, hrcF.trans hold.2.2.2.2.1, hacc, hrad, hord, ?_, ?_, ?_⟩
  · intro i
    exact A.translateRecord_canonical hc (native i) (fun b => (hwin i b).hasCanonicalWindow)
  · intro i
    have ht : J.time (A.eventIndex i).succ = K.time i.succ + c := A.time_eq i.succ
    have he := translateCutoffParameters_eval pF c (K.time i.succ)
      (K.toHistory.time_nonneg _)
    have hδi : pFine.delta (J.time (A.eventIndex i).succ) = pF.delta (K.time i.succ) := by
      rw [ht]
      exact he.1
    have hρi : pFine.neckRadius (J.time (A.eventIndex i).succ) =
        pF.neckRadius (K.time i.succ) := by
      rw [ht]
      exact he.2.1
    exact ⟨hδi.le.trans ((hfamily.2.2.2.2.2.2.1 i).trans hδ),
      hρi.le.trans ((hfamily.2.2.2.2.2.2.2 i).trans hρ)⟩
  · intro i
    exact ⟨(hTail i).1.trans (A.translateRecord_nominalRadius_heq hc (native i)).symm,
      (hTail i).2.1.trans (A.translateRecord_delta_heq hc (native i)).symm,
      (hTail i).2.2.1.trans (A.translateRecord_order_heq hc (native i)).symm,
      (hTail i).2.2.2.1.trans (A.translateRecord_neck_heq hc (native i)).symm⟩

end DifferentialGeometry.RicciFlow.Surgery
