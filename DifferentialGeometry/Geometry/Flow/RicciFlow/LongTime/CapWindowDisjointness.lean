module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgeryNoShortcutDisjoint

public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent.PresentedStaticCap

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : Neck.StaticCap.StaticCapScaffold} {D η : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.window_mem_cases (S : E.PresentedStaticCap fixed D m η b)
    (y : Neck.StaticCap.standardCapWindow D) :
    (∃ r : Neck.StaticCap.neckRetainedCollar S.delta, E.transition.trace.presentation
        (E.transition.trace.capping.coreInclusion (S.retainedPoint r).1) =
          Sum.inl (S.window y)) ∨
      ∃ k : Topology.Manifold.ThreeBall, E.transition.trace.presentation (E.transition.trace.capping.cap b.1 k) =
        Sum.inl (S.window y) := by
  have hmem : S.witness.window y ∈ Set.range S.witness.retained ∪ Set.range S.witness.cap := by
    rw [S.witness.cover]
    exact Set.mem_univ _
  rcases hmem with ⟨r, hr⟩ | ⟨k, hk⟩
  · refine Or.inl ⟨r, ?_⟩
    rw [S.retained_eq r, hr]
    rfl
  · refine Or.inr ⟨k, ?_⟩
    rw [S.cap_eq k, hk]
    rfl

end MetricCutCapEvent.PresentedStaticCap

namespace GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

theorem retainedPoint_mem_neck (b : (H.event i).RetainedBoundaryIndex)
    (r : Neck.StaticCap.neckRetainedCollar (G.static b).delta) :
    ∃ w, ((G.neck b.1.1).chart w).1 = ((G.static b).retainedPoint r).1.1 := by
  have hr : r.1 ∈ Neck.StaticCap.neckBuffer (G.static b).delta := by
    have := inv_pos.mpr (G.static b).neck.delta_pos
    constructor <;> linarith [r.2.1, r.2.2]
  have h := G.staticNeckChart_eq_neckChart b ⟨r.1, hr⟩
  exact ⟨_, h.symm.trans ((G.static b).retained_point_eq r hr).symm⟩

theorem coreBoundarySphere_mem_neck (β : (H.event i).transition.trace.tubes.Boundary)
    (ζ : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    ∃ w, ((G.neck β.1).chart w).1 =
      ((H.event i).transition.trace.tubes.coreBoundarySphere β ζ).1 := by
  have h := G.tube_eq β.1 (ζ, DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel β.2)
    (G.tube_in_buffer β.1 (ζ, DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel β.2))
  exact ⟨_, h.symm⟩

theorem static_window_ne {b b' : (H.event i).RetainedBoundaryIndex} (hbb : b ≠ b')
    (y z : Neck.StaticCap.standardCapWindow parameters.modelRadius) :
    (G.static b).window y ≠ (G.static b').window z := by
  intro heq
  have hidx : b.1.1 ≠ b'.1.1 := by
    intro hidx
    have hb : (H.event i).RetainedBoundary (b.1.1, b.1.2) := b.2
    have hside : b.1.2 = b'.1.2 := G.retainedBoundary_side_eq (α := b'.1.1) (hidx ▸ hb) b'.2
    exact hbb (Subtype.ext (Prod.ext hidx hside))
  have hb1 : b.1 ≠ b'.1 := fun h => hbb (Subtype.ext h)
  have hnk : ∀ w w', ((G.neck b.1.1).chart w).1 ≠ ((G.neck b'.1.1).chart w').1 := by
    intro w w' h
    exact Set.disjoint_left.mp (G.buffer_disjoint hidx) (Set.mem_range_self w)
      ⟨w', Subtype.ext h.symm⟩
  have hP := (H.event i).transition.trace.presentation.injective
  have hC := (H.event i).transition.trace.capping.coreEmbedding.injective
  rcases (G.static b).window_mem_cases y with ⟨r, hr⟩ | ⟨k, hk⟩ <;>
    rcases (G.static b').window_mem_cases z with ⟨r', hr'⟩ | ⟨k', hk'⟩
  · have hAB : (H.event i).transition.trace.presentation
          ((H.event i).transition.trace.capping.coreInclusion ((G.static b).retainedPoint r).1) =
        (H.event i).transition.trace.presentation
          ((H.event i).transition.trace.capping.coreInclusion
            ((G.static b').retainedPoint r').1) := by
      rw [hr, heq, hr']
    have h1 := hC (hP hAB)
    obtain ⟨w, hw⟩ := G.retainedPoint_mem_neck b r
    obtain ⟨w', hw'⟩ := G.retainedPoint_mem_neck b' r'
    exact hnk w w' (hw.trans ((congrArg Subtype.val h1).trans hw'.symm))
  · have h1 : (H.event i).transition.trace.capping.coreInclusion
        ((G.static b).retainedPoint r).1 = (H.event i).transition.trace.capping.cap b'.1 k' :=
      hP (by rw [hr, heq, hk'])
    have hmem : (H.event i).transition.trace.capping.coreInclusion
        ((G.static b).retainedPoint r).1 ∈
          Set.range (H.event i).transition.trace.capping.coreInclusion ∩
            Set.range ((H.event i).transition.trace.capping.cap b'.1) :=
      ⟨⟨_, rfl⟩, ⟨k', h1.symm⟩⟩
    rw [(H.event i).transition.trace.capping.core_cap_intersection] at hmem
    obtain ⟨ζ, hζ⟩ := hmem
    have h2 := hC hζ
    obtain ⟨w, hw⟩ := G.retainedPoint_mem_neck b r
    obtain ⟨w', hw'⟩ := G.coreBoundarySphere_mem_neck b'.1 ζ
    exact hnk w w' (hw.trans ((congrArg Subtype.val h2).symm.trans hw'.symm))
  · have h1 : (H.event i).transition.trace.capping.coreInclusion
        ((G.static b').retainedPoint r').1 = (H.event i).transition.trace.capping.cap b.1 k :=
      hP (by rw [hr', ← heq, hk])
    have hmem : (H.event i).transition.trace.capping.coreInclusion
        ((G.static b').retainedPoint r').1 ∈
          Set.range (H.event i).transition.trace.capping.coreInclusion ∩
            Set.range ((H.event i).transition.trace.capping.cap b.1) :=
      ⟨⟨_, rfl⟩, ⟨k, h1.symm⟩⟩
    rw [(H.event i).transition.trace.capping.core_cap_intersection] at hmem
    obtain ⟨ζ, hζ⟩ := hmem
    have h2 := hC hζ
    obtain ⟨w, hw⟩ := G.coreBoundarySphere_mem_neck b.1 ζ
    obtain ⟨w', hw'⟩ := G.retainedPoint_mem_neck b' r'
    exact hnk w w' (hw.trans ((congrArg Subtype.val h2).trans hw'.symm))
  · have hAB : (H.event i).transition.trace.presentation
          ((H.event i).transition.trace.capping.cap b.1 k) =
        (H.event i).transition.trace.presentation
          ((H.event i).transition.trace.capping.cap b'.1 k') := by
      rw [hk, heq, hk']
    have h1 := hP hAB
    exact Set.disjoint_left.mp ((H.event i).transition.trace.capping.cap_disjoint hb1)
      ⟨k, rfl⟩ ⟨k', h1.symm⟩

theorem hdisj : ∀ b b' : (H.event i).RetainedBoundaryIndex, b ≠ b' →
    ∀ y z : Neck.StaticCap.standardCapWindow parameters.modelRadius,
      ‖z.val‖ ≤ Neck.transitionEnd + 10 → (G.static b).window y ≠ (G.static b').window z :=
  fun _ _ hbb y z _ => G.static_window_ne hbb y z

end GeometricCutoffRecord

namespace ObservedHistory

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.surgery_no_shortcut_buffer_of_record (H : EventData.ObservedHistory.{u})
    (e : Fin H.eventCount) {params : CutoffParameters} (G : GeometricCutoffRecord H e params)
    (hcan : ∀ b, (G.static b).hasCanonicalWindow) (hε : params.modelAccuracy ≤ 1 / 2)
    (hD : Neck.transitionEnd + 10 < params.modelRadius)
    {pm qm : (H.stage e.castSucc).Carrier} {pp qp : (H.stage e.succ).Carrier}
    (hp : (H.event e).RegularCrossing pm pp) (hq : (H.event e).RegularCrossing qm qp)
    (hpb : (∀ b, pp ∉ (G.static b).window ''
        {y : Neck.StaticCap.standardCapWindow params.modelRadius | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow params.modelRadius),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (G.static b₀).window x = pp)
    (hqb : (∀ b, qp ∉ (G.static b).window ''
        {y : Neck.StaticCap.standardCapWindow params.modelRadius | ‖y.val‖ ≤ Neck.transitionEnd + 10}) ∨
      ∃ (b₀ : (H.event e).RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow params.modelRadius),
        Neck.transitionEnd < ‖x.val‖ ∧ ‖x.val‖ ≤ Neck.transitionEnd + 10 ∧
        (G.static b₀).window x = qp)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] H.time e.succ,
      riemannianEDistOf (H.stageMetric e.castSucc t) pm qm ≤
        ENNReal.ofReal (max (1 + 4 * (22 / min (1 / (2 * (Neck.transitionEnd + 11)))
          ((params.modelRadius - (Neck.transitionEnd + 10)) /
            (Neck.transitionEnd + 11) ^ 2)))
          (4 * (Neck.transitionEnd + 11) * (Neck.transitionEnd + 13))) *
          riemannianEDistOf (H.stageMetric e.succ (H.time e.succ)) pp qp + ENNReal.ofReal δ :=
  EventData.ObservedHistory.surgery_no_shortcut_buffer_of_disj H e G.static G.old_eq_retained hcan hε hD
    G.hdisj hp hq hpb hqb hδ

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
