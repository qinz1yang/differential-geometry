module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactCanonicalClassification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedCanonicalCoverage
public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Geometry.Neck.CompactCapClassification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurgeryEventRealization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCorePresentation
public import DifferentialGeometry.Topology.ThreeManifold.CutCapUncutCappingRealization
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SphericalCappingCompletion

public section

noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

attribute [local instance] OrientedThreeStage.component_compact

theorem TerminalLimitMetric.exists_late_component_canonical_neighborhoods_with_cap_neck_charts
    (g : G.TerminalLimitMetric) {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) :
    ∃ C L : ℝ, 1 ≤ C ∧ 0 < L ∧
      ∀ c : ConnectedComponents P.Carrier,
        (∀ x : G.terminalRegularOpen, ConnectedComponents.mk x.val = c →
          L < metricScalarAt g.metric x) →
        ∃ d ∈ Ico a s, ∀ t ∈ Ioo d s,
          ∃ W : ∀ x : P.componentOpen c,
              CanonicalWitness (G.componentTimeShift c)
                (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 (s - a) (sub_pos.mpr G.lt)) eps C C x (t - a),
            ∀ x, (W x).capTubeHasNeckChart eps := by
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  obtain ⟨C, Q, hC, hQ, hcanonical⟩ :=
    G.exists_component_canonical_neighborhoods_with_cap_neck_charts heps hsmall
  obtain ⟨epsCan, hepsCan, hambient⟩ := G.exists_all_point_canonical_neighborhoods
  obtain ⟨C1, C2, Q0, _, hC2, hQ0, hW⟩ := hambient epsCan hepsCan le_rfl
  have hbound : ∀ x : P.Carrier, ∀ t ∈ Ioo a s, Q0 < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤
        (⟨C2, zero_le_one.trans hC2⟩ : ℝ≥0) * G.flow.scalar t x ^ 2 := by
    intro x t ht hhigh
    exact (hW x t ⟨ht.1.le, ht.2⟩ hhigh.le).some.time_derivative
  refine ⟨C, Q + 1, hC, by linarith, ?_⟩
  intro c hterminal
  obtain ⟨d, hd, hhigh⟩ := g.eventually_scalar_gt_on_closed_set hQ0 hbound hPhi hpinch
    (P.componentOpen_isClosed c) (show Q < Q + 1 from lt_add_one Q) hterminal
  refine ⟨d, hd, ?_⟩
  intro t ht
  choose W hchart using fun x : P.componentOpen c =>
    hcanonical c x t ⟨hd.1.trans ht.1.le, ht.2⟩ (hhigh t ht x.val x.property).le
  exact ⟨W, hchart⟩

theorem TerminalLimitMetric.exists_component_poincareStandard_threshold
    (g : G.TerminalLimitMetric) :
    ∃ L : ℝ, 0 < L ∧ ∀ c : ConnectedComponents P.Carrier,
      (∀ x : G.terminalRegularOpen, ConnectedComponents.mk x.val = c →
        L < metricScalarAt g.metric x) →
      isPoincareStandard (P.toClosedOrientedManifold.component c).Carrier := by
  obtain ⟨eta, heta, hclass⟩ := exists_compact_canonical_poincareStandard_tolerance.{u}
  let eps := min eta (1 / 22)
  have heps : 0 < eps := lt_min heta (by norm_num)
  have hsmall : eps < 1 / 11 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C, L, hC, hL, hlate⟩ :=
    g.exists_late_component_canonical_neighborhoods_with_cap_neck_charts G heps hsmall
  refine ⟨L, hL, ?_⟩
  intro c hterminal
  obtain ⟨d, hd, hW⟩ := hlate c hterminal
  obtain ⟨t, ht⟩ := exists_between hd.2
  obtain ⟨W, hchart⟩ := hW t ht
  exact hclass eps (min_le_left _ _) (P.toClosedOrientedManifold.component c)
    (G.componentTimeShift c) C C (t - a) W hchart

theorem exists_component_poincareStandard_tolerance_of_spatial_neighborhoods :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s)
        (g : G.TerminalLimitMetric) (q0 q R : ℝ) (C : ℝ≥0),
      0 < q0 → q < R →
      (∀ x : P.Carrier, ∀ t ∈ Ioo a s, q0 < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      ∀ c : ConnectedComponents P.Carrier,
      (∀ (t : ℝ), t ∈ Ioo a s →
        ∀ x : (P.toClosedOrientedManifold.component c).Carrier, q < G.flow.scalar t x.val →
        ¬ Nonempty (Geometry.Neck.SpatialNeck ((G.flow.metric t).restrictOpen (P.componentOpen c)) eps x) →
        Nonempty (Geometry.Neck.PositiveComponent (M := (P.toClosedOrientedManifold.component c).Carrier) univ) ∨
        admitsConstantPositiveSectionalCurvature (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
          (M := (P.toClosedOrientedManifold.component c).Carrier) ∨
        ∃ (K : Geometry.Neck.CompactDomain (P.toClosedOrientedManifold.component c).Carrier)
          (v : (P.toClosedOrientedManifold.component c).Carrier)
          (nk : Geometry.Neck.SpatialNeck ((G.flow.metric t).restrictOpen (P.componentOpen c)) eps v)
          (level : ℝ),
          0 < metricScalarAt ((G.flow.metric t).restrictOpen (P.componentOpen c)) x ∧
          Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧ |level| ≤ 4 ∧
          frontier K.carrier = range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (z, level)) ∧
          riemannianBallOf ((G.flow.metric t).restrictOpen (P.componentOpen c)) x
            (1000 / Real.sqrt (metricScalarAt ((G.flow.metric t).restrictOpen
              (P.componentOpen c)) x)) ⊆ interior K.carrier) →
      (∀ x : G.terminalRegularOpen, ConnectedComponents.mk x.val = c →
        R < metricScalarAt g.metric x) →
      isPoincareStandard (P.toClosedOrientedManifold.component c).Carrier := by
  obtain ⟨eta, heta, hclass⟩ := Geometry.Neck.exists_compact_spatial_poincareStandard_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps P a s G g q0 q R C hq0 hqR hderiv c hspatial hterminal
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  obtain ⟨d, hd, hhigh⟩ := g.eventually_scalar_gt_on_closed_set hq0 hderiv hPhi hpinch
    (P.componentOpen_isClosed c) hqR hterminal
  obtain ⟨t, ht⟩ := exists_between hd.2
  have htime : t ∈ Ioo a s := ⟨hd.1.trans_lt ht.1, ht.2⟩
  exact hclass eps heps (P.toClosedOrientedManifold.component c)
    ((G.flow.metric t).restrictOpen (P.componentOpen c))
    (fun x hx => hspatial t htime x (hhigh t ht x.val x.property) hx)

theorem exists_component_poincareStandard_tolerance_of_canonical_neighborhoods :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s)
        (g : G.TerminalLimitMetric) (C1 C2 q R : ℝ),
      0 < q → q < R →
      (∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
        ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps C1 C2 x t, W.capTubeHasNeckChart eps) →
      ∀ Ctime : ℝ≥0, (∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ Ctime * G.flow.scalar t x ^ 2) →
      ∀ c : ConnectedComponents P.Carrier,
        (∀ x : G.terminalRegularOpen, ConnectedComponents.mk x.val = c →
          R < metricScalarAt g.metric x) →
        isPoincareStandard (P.toClosedOrientedManifold.component c).Carrier := by
  obtain ⟨eta, heta, hclass⟩ := exists_component_poincareStandard_tolerance_of_spatial_neighborhoods.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps P a s G g C1 C2 q R hq hqR hcanonical Ctime hbound c hterminal
  apply hclass eps heps P a s G g q q R Ctime hq hqR hbound c ?_ hterminal
  intro t ht x hqx hx
  let U := P.componentOpen c
  let xU : U := ⟨x.val, x.property⟩
  let _ : CompactSpace U := (P.toClosedOrientedManifold.component c).compact
  let _ : SigmaCompactSpace U := inferInstance
  have hU : (U : Set P.Carrier) = connectedComponent (xU : P.Carrier) := by
    ext y
    change ConnectedComponents.mk y = c ↔ y ∈ connectedComponent (xU : P.Carrier)
    constructor
    · intro hy
      exact ConnectedComponents.coe_eq_coe'.mp (hy.trans xU.property.symm)
    · intro hy
      exact (ConnectedComponents.coe_eq_coe'.mpr hy).trans xU.property
  obtain ⟨W, hchart⟩ := hcanonical x.val t ht hqx
  rcases W.spatial_cap_or_whole_on_connectedComponent_of_not_spatial_neck
      U xU hU hchart hx with hp | hr | hc
  · exact Or.inl hp
  · obtain ⟨z, hr⟩ := hr
    exact Or.inr (Or.inl
      (admitsConstantPositiveSectionalCurvature_of_roundComponent
        (P.toClosedOrientedManifold.component c) hr.some))
  · exact Or.inr (Or.inr hc)

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

section UncutDiscardedClassificationMerge

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.exists_isPoincareStandard_discardedComponent_threshold_of_uncut
    (E : EventData.MetricCutCapEvent P Q a s) :
    ∃ L : ℝ, 0 < L ∧ ∀ (hc : ThreeManifold.Surgery.SmoothCutCapCompletion E.transition),
      let X := ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition E.transition hc
      ∀ (C : ConnectedComponents P.Carrier), X.cutIndices C = ∅ →
        ∀ (x : E.transition.trace.tubes.core), x ∈ X.coreComponentSet C →
          ∀ d : E.discarded.Carrier,
            E.transition.trace.presentation (E.transition.trace.capping.coreInclusion x) = Sum.inr d →
            (∀ y : E.incoming.terminalRegularOpen, ConnectedComponents.mk y.val = C →
              metricScalarAt E.terminal.metric y ≤ L →
              y.val ∈ Subtype.val '' E.transition.trace.retainedCore) →
            DifferentialGeometry.Topology.isPoincareStandard
              (E.discarded.toClosedOrientedManifold.component (ConnectedComponents.mk d)).Carrier := by
  obtain ⟨L, hL, hclass⟩ := E.terminal.exists_component_poincareStandard_threshold E.incoming
  refine ⟨L, hL, ?_⟩
  intro hc X C hC x hx d hxd hretain
  have hxd' : X.presentation (X.capping.coreInclusion x) = Sum.inr d := by
    exact (congrArg E.transition.presentation
      (ThreeManifold.Surgery.ofSmoothCutCapTransition_coreInclusion E.transition hc x)).trans
        ((congrFun E.transition.presentation_eq _).trans hxd)
  have hxnot : x ∉ E.transition.trace.retainedCore := by
    rintro ⟨q, hq⟩
    exact Sum.inr_ne_inl (hxd.symm.trans hq)
  have hstd := hclass C (by
    intro y hy
    have hyC : y.val ∈ P.toClosedOrientedManifold.componentSet C :=
      (DifferentialGeometry.Topology.ClosedOrientedManifold.mem_componentSet _ _ _).mpr hy
    have hycore : y.val ∈ E.transition.trace.tubes.core :=
      X.componentSet_subset_core_of_cutIndices_eq_empty C hC hyC
    let z : E.transition.trace.tubes.core := ⟨y.val, hycore⟩
    have hz : z ∈ X.coreComponentSet C := hyC
    have hn : z ∉ E.transition.trace.retainedCore :=
      E.transition.trace.connectedComponent_subset_compl_retainedCore x hxnot
        ((X.isPreconnected_coreComponentSet C hC).subset_connectedComponent hx hz)
    apply lt_of_not_ge
    intro hlow
    obtain ⟨w, hw, hwy⟩ := hretain y hy hlow
    exact hn ((Subtype.ext hwy : w = z) ▸ hw))
  exact X.isPoincareStandard_discardedComponent_of_cutIndices_eq_empty C hC x hx d hxd' hstd

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.exists_poincareStandardDiscarded_threshold_of_isEmpty_index
    (E : EventData.MetricCutCapEvent P Q a s) [IsEmpty E.transition.trace.tubes.Index] :
    ∃ L : ℝ, 0 < L ∧
      ((∀ x : E.incoming.terminalRegularOpen, metricScalarAt E.terminal.metric x ≤ L →
        x.val ∈ Subtype.val '' E.transition.trace.retainedCore) →
      E.poincareStandardDiscarded) := by
  obtain ⟨L, hL, hclass⟩ := E.exists_isPoincareStandard_discardedComponent_threshold_of_uncut
  refine ⟨L, hL, ?_⟩
  intro hretain c
  have hboundary : E.transition.boundaryFrameReversing := by
    intro b
    exact False.elim ((inferInstance : IsEmpty E.transition.trace.tubes.Index).false b.1)
  let hc := E.transition.toSmoothCutCapCompletion hboundary
  let X := ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition E.transition hc
  let _ : IsEmpty X.tubes.Index := inferInstanceAs (IsEmpty E.transition.trace.tubes.Index)
  obtain ⟨x, d, hd, hxd, hx, hcut⟩ :=
    X.exists_core_presentation_eq_inr_component_of_isEmpty_index c
  have hxd' : E.transition.trace.presentation (E.transition.trace.capping.coreInclusion x) =
      Sum.inr d := by
    exact (congrFun E.transition.presentation_eq _).symm.trans
      ((congrArg E.transition.presentation
        (ThreeManifold.Surgery.ofSmoothCutCapTransition_coreInclusion E.transition hc x)).symm.trans hxd)
  have hout := hclass hc (ConnectedComponents.mk x.val) hcut x hx d hxd' (fun y _ => hretain y)
  change ConnectedComponents.mk (α := E.discarded.Carrier) d = c at hd
  exact (congrArg (fun K : ConnectedComponents E.discarded.Carrier =>
    DifferentialGeometry.Topology.isPoincareStandard
      (E.discarded.toClosedOrientedManifold.component K).Carrier) hd).mp hout

theorem GeometricCutoffRecord.exists_isPoincareStandard_discardedComponent_threshold_of_uncut
    {H : EventData.ObservedHistory.{u}} (i : Fin H.eventCount) :
    ∃ L : ℝ, 0 < L ∧ ∀ (parameters : CutoffParameters),
      GeometricCutoffRecord H i parameters →
      ∀ (hc : ThreeManifold.Surgery.SmoothCutCapCompletion (H.event i).transition),
        let X := ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition (H.event i).transition hc
        ∀ (C : ConnectedComponents (H.stage i.castSucc).Carrier), X.cutIndices C = ∅ →
          ∀ (x : (H.event i).transition.trace.tubes.core), x ∈ X.coreComponentSet C →
            ∀ d : (H.event i).discarded.Carrier,
              (H.event i).transition.trace.presentation
                ((H.event i).transition.trace.capping.coreInclusion x) = Sum.inr d →
              L ≤ ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ →
              DifferentialGeometry.Topology.isPoincareStandard
                ((H.event i).discarded.toClosedOrientedManifold.component
                  (ConnectedComponents.mk d)).Carrier := by
  obtain ⟨L, hL, hstd⟩ :=
    (H.event i).exists_isPoincareStandard_discardedComponent_threshold_of_uncut
  refine ⟨L, hL, ?_⟩
  intro parameters R hc X C hC x hx d hd hscale
  apply hstd hc C hC x hx d hd
  intro y _ hy
  exact interior_subset (R.protected_interior y (hy.trans hscale))

theorem GeometricCutoffRecord.exists_poincareStandardDiscarded_threshold_of_isEmpty_index
    {H : EventData.ObservedHistory.{u}} (i : Fin H.eventCount)
    [IsEmpty (H.event i).transition.trace.tubes.Index] :
    ∃ L : ℝ, 0 < L ∧ ∀ parameters : CutoffParameters,
      GeometricCutoffRecord H i parameters →
      L ≤ ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ →
      (H.event i).poincareStandardDiscarded := by
  obtain ⟨L, hL, hstd⟩ :=
    (H.event i).exists_poincareStandardDiscarded_threshold_of_isEmpty_index
  refine ⟨L, hL, ?_⟩
  intro parameters R hscale
  apply hstd
  intro x hx
  exact interior_subset (R.protected_interior x (hx.trans hscale))

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end UncutDiscardedClassificationMerge
