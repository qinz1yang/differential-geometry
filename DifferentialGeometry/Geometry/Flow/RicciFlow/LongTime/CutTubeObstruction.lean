module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {pp : CutoffParameters}

theorem exists_retainedSide (Rc : GeometricCutoffRecord H i pp)
    (α : (H.event i).transition.trace.tubes.Index) :
    ∃ b : Bool, (H.event i).RetainedBoundary (α, b) := by
  by_cases h : (H.event i).RetainedBoundary (α, true)
  · exact ⟨true, h⟩
  · refine ⟨false, ?_⟩
    by_contra h'
    exact h ((Rc.one_retained_side α).mpr h')

theorem protected_component_meets_tube (Rc : GeometricCutoffRecord H i pp)
    (α : (H.event i).transition.trace.tubes.Index) :
    ∃ x : (H.event i).incoming.terminalRegularOpen,
      x.1 ∈ (H.event i).transition.trace.tubes.core ∧
      metricScalarAt (H.event i).terminal.metric x ≤
        ((pp.protectedRadius (H.time i.succ)) ^ 2)⁻¹ ∧
      x.1 ∈ interior (Subtype.val '' (H.event i).transition.trace.retainedCore) ∧
      ¬ Disjoint (connectedComponent x.1)
        (Set.range ((H.event i).transition.trace.tubes.tube α)) := by
  obtain ⟨b, hb⟩ := Rc.exists_retainedSide α
  obtain ⟨y⟩ : Nonempty (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  let T := (H.event i).transition.trace.tubes
  obtain ⟨z, hzdef⟩ : ∃ z : T.core, z = T.coreBoundarySphere (α, b) y := ⟨_, rfl⟩
  have hz : z ∈ (H.event i).transition.trace.retainedCore := hzdef ▸ hb y
  obtain ⟨x, hx, hmk, hsc⟩ := Rc.retained_meets_protected (ConnectedComponents.mk z) ⟨z, rfl, hz⟩
  refine ⟨x, hx, hsc, Rc.protected_interior x hsc, ?_⟩
  have h1 : (⟨x.1, hx⟩ : T.core) ∈ connectedComponent z :=
    ConnectedComponents.coe_eq_coe'.mp hmk
  have h2 : x.1 ∈ connectedComponent z.1 :=
    continuous_subtype_val.image_connectedComponent_subset z ⟨_, h1, rfl⟩
  rw [← connectedComponent_eq h2]
  refine Set.not_disjoint_iff.mpr ⟨z.1, mem_connectedComponent, ?_⟩
  subst hzdef
  exact ⟨(y, DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel b), rfl⟩

theorem htube_forces_noCrossing (Rc : GeometricCutoffRecord H i pp)
    (htube : ∀ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier),
      (H.event i).RegularCrossing p' q → ∀ j,
      Disjoint (connectedComponent p') (Set.range ((H.event i).transition.trace.tubes.tube j)))
    (α : (H.event i).transition.trace.tubes.Index) :
    ∃ x : (H.event i).incoming.terminalRegularOpen,
      x.1 ∈ (H.event i).transition.trace.tubes.core ∧
      metricScalarAt (H.event i).terminal.metric x ≤
        ((pp.protectedRadius (H.time i.succ)) ^ 2)⁻¹ ∧
      x.1 ∈ interior (Subtype.val '' (H.event i).transition.trace.retainedCore) ∧
      ∀ q, ¬ (H.event i).RegularCrossing x.1 q := by
  obtain ⟨x, hx, hsc, hint, hmeet⟩ := Rc.protected_component_meets_tube α
  exact ⟨x, hx, hsc, hint, fun q hc => hmeet (htube x.1 q hc α)⟩

theorem cutTubeDisjoint_iff_noCut (Rc : GeometricCutoffRecord H i pp)
    (hPC : ∀ x : (H.event i).incoming.terminalRegularOpen,
      x.1 ∈ (H.event i).transition.trace.tubes.core →
      metricScalarAt (H.event i).terminal.metric x ≤
        ((pp.protectedRadius (H.time i.succ)) ^ 2)⁻¹ →
      x.1 ∈ interior (Subtype.val '' (H.event i).transition.trace.retainedCore) →
      ∃ q, (H.event i).RegularCrossing x.1 q) :
    (∀ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier),
      (H.event i).RegularCrossing p' q → ∀ j,
      Disjoint (connectedComponent p') (Set.range ((H.event i).transition.trace.tubes.tube j))) ↔
      IsEmpty (H.event i).transition.trace.tubes.Index := by
  constructor
  · intro htube
    refine ⟨fun α => ?_⟩
    obtain ⟨x, hx, hsc, hint, hno⟩ := Rc.htube_forces_noCrossing htube α
    obtain ⟨q, hq⟩ := hPC x hx hsc hint
    exact hno q hq
  · intro hE _ _ _ j
    exact (IsEmpty.false j).elim

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology
