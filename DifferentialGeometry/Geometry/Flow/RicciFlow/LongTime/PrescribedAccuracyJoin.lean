module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargerBallAccuracy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordAccuracy
public import DifferentialGeometry.Analysis.Calculus.PrefixCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology Set

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def constDeltaAfter (q : CutoffParameters) {d : ℝ} (hd : 0 < d) (hdone : d < 1) :
    CutoffParameters :=
  { q with
    delta := fun _ => d
    delta_pos := fun _ _ => hd
    delta_lt_one := fun _ _ => hdone }

def prescribedAccuracy (q : CutoffParameters) (T : ℝ) {d : ℝ} (hd : 0 < d)
    (hdone : d < 1) : CutoffParameters :=
  q.spliceAfter (constDeltaAfter q hd hdone) T

theorem exists_prescribed_accuracy_records {J : EventData.ObservedHistory.{u}} (q : CutoffParameters)
    {T d : ℝ} (hd : 0 < d) (hdone : d < 1)
    (hanti : AntitoneOn q.delta (Icc 0 T)) (hjoin : d ≤ q.delta T)
    (hcut : ∀ i : Fin J.eventCount, T < J.time i.succ → q.delta (J.time i.succ) ≤ d) :
    AntitoneOn (prescribedAccuracy q T hd hdone).delta (Ici 0) ∧
      (prescribedAccuracy q T hd hdone).neckRadius = q.neckRadius ∧
      (prescribedAccuracy q T hd hdone).protectedRadius = q.protectedRadius ∧
      (∀ t : ℝ, t ≤ T → (prescribedAccuracy q T hd hdone).delta t = q.delta t ∧
        (prescribedAccuracy q T hd hdone).neckRadius t = q.neckRadius t ∧
        (prescribedAccuracy q T hd hdone).protectedRadius t = q.protectedRadius t) ∧
      (∀ t : ℝ, T < t → (prescribedAccuracy q T hd hdone).delta t = d) ∧
      ∀ R : ∀ i : Fin J.eventCount, GeometricCutoffRecord J i q,
        (∀ i b, ((R i).static b).hasCanonicalWindow) →
        ∃ S : ∀ i : Fin J.eventCount,
            GeometricCutoffRecord J i (prescribedAccuracy q T hd hdone),
          (∀ i, (S i).nominalRadius = (R i).nominalRadius ∧ (S i).delta = (R i).delta ∧
            (S i).order = (R i).order ∧ HEq (S i).neck (R i).neck ∧
            HEq (S i).backward (R i).backward ∧ HEq (S i).static (R i).static) ∧
          ∀ i b, ((S i).static b).hasCanonicalWindow := by
  classical
  let future := constDeltaAfter q hd hdone
  let p := prescribedAccuracy q T hd hdone
  have hneck : p.neckRadius = q.neckRadius := by
    funext t
    simp only [p, prescribedAccuracy, constDeltaAfter,
      CutoffParameters.spliceAfter, ite_self]
  have hprotected : p.protectedRadius = q.protectedRadius := by
    funext t
    simp only [p, prescribedAccuracy, constDeltaAfter,
      CutoffParameters.spliceAfter, ite_self]
  refine ⟨_root_.DifferentialGeometry.RicciFlow.Surgery.Topology.CutoffParameters.spliceAfter_delta_antitone q future T hanti
    (fun _ _ _ _ _ => le_rfl) hjoin, hneck, hprotected, ?_, ?_, ?_⟩
  · intro t ht
    exact q.spliceAfter_eval_of_le future ht
  · intro t ht
    exact (q.spliceAfter_eval_of_lt future ht).1
  · intro R hwin
    have hbudget : ∀ i : Fin J.eventCount,
        q.delta (J.time i.succ) ≤ p.delta (J.time i.succ) := by
      intro i
      by_cases hi : J.time i.succ ≤ T
      · exact ((q.spliceAfter_eval_of_le future hi).1).symm.le
      · have hfuture := lt_of_not_ge hi
        have h := (q.spliceAfter_eval_of_lt future hfuture).1
        change q.delta (J.time i.succ) ≤ (q.spliceAfter future T).delta (J.time i.succ)
        rw [h]
        exact hcut i hfuture
    have hnew := fun i => (R i).exists_of_delta_le_of_neckRadius_le (q := p)
      (hbudget i) (congrFun hneck _).symm.le (congrFun hprotected _).symm
      rfl rfl rfl rfl rfl
    choose S hS using hnew
    refine ⟨S, hS, ?_⟩
    intro i
    exact EventData.MetricCutCapEvent.PresentedStaticCap.hasCanonicalWindow_of_family_heq
      rfl rfl rfl rfl HEq.rfl rfl rfl rfl rfl
      (R i).static (S i).static (hS i).2.2.2.2.2 (hwin i)

theorem quadParameters_prescribed {J : EventData.ObservedHistory.{u}}
    (R : ∀ i : Fin J.eventCount, GeometricCutoffRecord J i quadParameters)
    (hwin : ∀ i b, ((R i).static b).hasCanonicalWindow) :
    ∃ p : CutoffParameters, AntitoneOn p.delta (Ici 0) ∧
      (∀ t : ℝ, 1 < t → p.delta t = 1 / 8) ∧ p.neckRadius = quadParameters.neckRadius ∧
      ∃ S : ∀ i : Fin J.eventCount, GeometricCutoffRecord J i p,
        (∀ i, HEq (S i).static (R i).static) ∧ ∀ i b, ((S i).static b).hasCanonicalWindow := by
  have hd : (0 : ℝ) < 1 / 8 := by norm_num
  have hdone : (1 / 8 : ℝ) < 1 := by norm_num
  have hanti : AntitoneOn quadParameters.delta (Icc 0 1) := fun s hs t ht hst =>
    quadParameters_antitone (mem_Ici.2 hs.1) (mem_Ici.2 ht.1) hst
  have hjoin : (1 / 8 : ℝ) ≤ quadParameters.delta 1 := by
    change (1 / 8 : ℝ) ≤ 1 / (2 * (1 + 1) ^ 2)
    norm_num
  have hcut : ∀ i : Fin J.eventCount, 1 < J.time i.succ →
      quadParameters.delta (J.time i.succ) ≤ 1 / 8 := by
    intro i hi
    have h1 := quadParameters_antitone (mem_Ici.2 zero_le_one)
      (mem_Ici.2 (zero_le_one.trans hi.le)) hi.le
    refine h1.trans ?_
    change 1 / (2 * (1 + 1) ^ 2) ≤ (1 / 8 : ℝ)
    norm_num
  obtain ⟨hanti', hneck, -, -, hafter, hrec⟩ :=
    exists_prescribed_accuracy_records (J := J) quadParameters hd hdone hanti hjoin
      hcut
  obtain ⟨S, hS, hSwin⟩ := hrec R hwin
  exact ⟨_, hanti', hafter, hneck, S, fun i => (hS i).2.2.2.2.2, hSwin⟩

end DifferentialGeometry.RicciFlow.LongTime
