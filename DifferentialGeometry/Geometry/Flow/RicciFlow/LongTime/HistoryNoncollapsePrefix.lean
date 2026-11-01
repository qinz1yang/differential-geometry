import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsePrefix.Basic
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private def castPoint_C11RO {P Q : OrientedThreeStage.{u}} (h : P = Q) (p : P.Carrier) :
    Q.Carrier := h ▸ p

private theorem castPoint_heq_C11RO {P Q : OrientedThreeStage.{u}} (h : P = Q)
    (p : P.Carrier) : HEq (castPoint_C11RO h p) p := by
  cases h
  exact HEq.rfl

private theorem ball_mem_iff_of_metric_heq_C11RO
    {P Q : OrientedThreeStage.{u}} (hP : P = Q) (g : P.Metric) (h : Q.Metric)
    (hg : HEq g h) {p x : P.Carrier} {p' x' : Q.Carrier}
    (hp : HEq p p') (hx : HEq x x') {r : ℝ} :
    x ∈ riemannianBallOf g p r ↔ x' ∈ riemannianBallOf h p' r := by
  cases hP
  cases eq_of_heq hg
  cases eq_of_heq hp
  cases eq_of_heq hx
  rfl

private theorem ball_volume_eq_of_metric_heq_C11RO
    {P Q : OrientedThreeStage.{u}} (hP : P = Q) (g : P.Metric) (h : Q.Metric)
    (hg : HEq g h) {p : P.Carrier} {p' : Q.Carrier} (hp : HEq p p') (r : ℝ) :
    riemannianVolumeMeasure ThreeModel P.Carrier g (riemannianBallOf g p r) =
      riemannianVolumeMeasure ThreeModel Q.Carrier h (riemannianBallOf h p' r) := by
  cases hP
  cases eq_of_heq hg
  cases eq_of_heq hp
  rfl

private def liftRestrictedTime_C11RO (H : ObservedHistory.{u})
    (a : Icc (0 : ℝ) H.horizon) (t : Icc (0 : ℝ) (H.restrict a).horizon) :
    Icc (0 : ℝ) H.horizon := ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩

private def restrictTrace_C11RO (H : ObservedHistory.{u}) (a : Icc (0 : ℝ) H.horizon)
    (s t : Icc (0 : ℝ) (H.restrict a).horizon) (hst : s ≤ t)
    {x : ((H.restrict a).stageAt t).Carrier}
    {x' : (H.stageAt (liftRestrictedTime_C11RO H a t)).Carrier} (hx : HEq x x')
    (A : BackwardPointTrace H (H.activeStage (liftRestrictedTime_C11RO H a s))
      (H.activeStage (liftRestrictedTime_C11RO H a t))
      (H.activeStage_mono (by exact hst)) x') :
    BackwardPointTrace (H.restrict a) ((H.restrict a).activeStage s)
      ((H.restrict a).activeStage t) ((H.restrict a).activeStage_mono hst) x := by
  let cast : Fin ((H.restrict a).eventCount + 1) → Fin (H.eventCount + 1) :=
    Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (H.activeStage a).isLt) 1)
  have hs : cast ((H.restrict a).activeStage s) =
      H.activeStage (liftRestrictedTime_C11RO H a s) := H.restrict_activeStage a s
  have ht : cast ((H.restrict a).activeStage t) =
      H.activeStage (liftRestrictedTime_C11RO H a t) := H.restrict_activeStage a t
  have hfirst (j : Fin ((H.restrict a).eventCount + 1))
      (hj : (H.restrict a).activeStage s ≤ j) :
      H.activeStage (liftRestrictedTime_C11RO H a s) ≤ cast j := by
    rw [← hs]
    exact hj
  have hlast (j : Fin ((H.restrict a).eventCount + 1))
      (hj : j ≤ (H.restrict a).activeStage t) :
      cast j ≤ H.activeStage (liftRestrictedTime_C11RO H a t) := by
    rw [← ht]
    exact hj
  refine {
    point := fun j hf hl => A.point (cast j) (hfirst j hf) (hlast j hl)
    endpoint_eq := ?_
    crossing := ?_ }
  · exact eq_of_heq ((backwardPointTrace_point_heq_of_index_eq A ht
      (hfirst _ ((H.restrict a).activeStage_mono hst)) (hlast _ le_rfl)
      (H.activeStage_mono (by exact hst)) le_rfl).trans
      ((heq_of_eq A.endpoint_eq).trans hx.symm))
  · intro i hf hl
    exact A.crossing (Fin.castLE (Nat.le_of_lt_succ (H.activeStage a).isLt) i)
      (hfirst i.castSucc hf) (hlast i.succ hl)

private theorem restrictTrace_controlled_C11RO (H : ObservedHistory.{u})
    (a : Icc (0 : ℝ) H.horizon) (s t : Icc (0 : ℝ) (H.restrict a).horizon) (hst : s ≤ t)
    {x : ((H.restrict a).stageAt t).Carrier}
    {x' : (H.stageAt (liftRestrictedTime_C11RO H a t)).Carrier} (hx : HEq x x')
    (A : BackwardPointTrace H (H.activeStage (liftRestrictedTime_C11RO H a s))
      (H.activeStage (liftRestrictedTime_C11RO H a t))
      (H.activeStage_mono (by exact hst)) x')
    {r : ℝ}
    (hA : A.isRmControlled (a := liftRestrictedTime_C11RO H a s)
      (t := liftRestrictedTime_C11RO H a t) (hat := by exact hst) r) :
    (restrictTrace_C11RO H a s t hst hx A).isRmControlled (a := s) (t := t) (hat := hst) r := by
  let B := restrictTrace_C11RO H a s t hst hx A
  let cast : Fin ((H.restrict a).eventCount + 1) → Fin (H.eventCount + 1) :=
    Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (H.activeStage a).isLt) 1)
  constructor
  · intro v hsv hvt
    have hp : HEq
        (B.point ((H.restrict a).activeStage v)
          ((H.restrict a).activeStage_mono hsv) ((H.restrict a).activeStage_mono hvt))
        (A.point (H.activeStage (liftRestrictedTime_C11RO H a v))
          (H.activeStage_mono (by exact hsv)) (H.activeStage_mono (by exact hvt))) :=
      backwardPointTrace_point_heq_of_index_eq A (H.restrict_activeStage a v)
        (by rw [H.restrict_activeStage a v]; exact H.activeStage_mono (by exact hsv))
        (by rw [H.restrict_activeStage a v]; exact H.activeStage_mono (by exact hvt))
        (H.activeStage_mono (by exact hsv)) (H.activeStage_mono (by exact hvt))
    have hm := curvature_normSq_eq_of_metric_heq (H.restrict_stageAt a v)
      ((H.restrict a).stageMetric ((H.restrict a).activeStage v) v)
      (H.stageMetric (H.activeStage (liftRestrictedTime_C11RO H a v)) v)
      (H.restrict_sliceMetric a v) hp
    change r ^ 4 * normSq0S ((H.restrict a).stageMetric ((H.restrict a).activeStage v) v)
      (B.point ((H.restrict a).activeStage v)
        ((H.restrict a).activeStage_mono hsv) ((H.restrict a).activeStage_mono hvt)) 4
      (metricRm04At ((H.restrict a).stageMetric ((H.restrict a).activeStage v) v)
        (B.point ((H.restrict a).activeStage v)
          ((H.restrict a).activeStage_mono hsv) ((H.restrict a).activeStage_mono hvt))) ≤ 1
    rw [hm]
    exact hA.1 (liftRestrictedTime_C11RO H a v) hsv hvt
  · intro i hf hl
    have hs : cast ((H.restrict a).activeStage s) =
        H.activeStage (liftRestrictedTime_C11RO H a s) := H.restrict_activeStage a s
    have ht : cast ((H.restrict a).activeStage t) =
        H.activeStage (liftRestrictedTime_C11RO H a t) := H.restrict_activeStage a t
    have hf' : H.activeStage (liftRestrictedTime_C11RO H a s) ≤ cast i.castSucc := by
      rw [← hs]
      exact hf
    have hl' : cast i.succ ≤ H.activeStage (liftRestrictedTime_C11RO H a t) := by
      rw [← ht]
      exact hl
    exact hA.2 (Fin.castLE (Nat.le_of_lt_succ (H.activeStage a).isLt) i) hf' hl'

private theorem restrictedControlledBall_C11RO (H : ObservedHistory.{u})
    (a : Icc (0 : ℝ) H.horizon) (t : Icc (0 : ℝ) (H.restrict a).horizon)
    (p : ((H.restrict a).stageAt t).Carrier)
    (p' : (H.stageAt (liftRestrictedTime_C11RO H a t)).Carrier) (hp : HEq p p')
    {r : ℝ}
    (hball : H.isParabolicallyRmControlledBall (liftRestrictedTime_C11RO H a t) p' r) :
    (H.restrict a).isParabolicallyRmControlledBall t p r := by
  obtain ⟨hr, s, hst, hleft, htraces⟩ := hball
  let s' : Icc (0 : ℝ) (H.restrict a).horizon :=
    ⟨s.1, s.2.1, hst.trans t.2.2⟩
  have hs't : s' ≤ t := hst
  refine ⟨hr, s', hs't, hleft, ?_⟩
  intro x hx
  let x' := castPoint_C11RO (H.restrict_stageAt a t) x
  have hxx' : HEq x x' := (castPoint_heq_C11RO (H.restrict_stageAt a t) x).symm
  have hx' : x' ∈ riemannianBallOf
      (H.stageMetric (H.activeStage (liftRestrictedTime_C11RO H a t)) t) p' r :=
    (ball_mem_iff_of_metric_heq_C11RO (H.restrict_stageAt a t)
      ((H.restrict a).stageMetric ((H.restrict a).activeStage t) t)
      (H.stageMetric (H.activeStage (liftRestrictedTime_C11RO H a t)) t)
      (H.restrict_sliceMetric a t) hp hxx' (r := r)).mp hx
  obtain ⟨A, hA⟩ := htraces x' hx'
  exact ⟨restrictTrace_C11RO H a s' t hs't hxx' A,
    restrictTrace_controlled_C11RO H a s' t hs't hxx' A hA⟩

namespace RetainedCoreHistory

theorem noncollapsedBefore_iff_of_samePresentation_C11RO
    {H K : RetainedCoreHistory.{u}} (R : H.toHistory.SamePresentation K.toHistory)
    {κ ρ t₀ : ℝ} : H.NoncollapsedBefore κ ρ t₀ ↔ K.NoncollapsedBefore κ ρ t₀ :=
  ⟨noncollapsedBefore_of_samePresentation R,
    noncollapsedBefore_of_samePresentation R.symm⟩

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
