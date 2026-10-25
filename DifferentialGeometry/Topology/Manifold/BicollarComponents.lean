import DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation
import DifferentialGeometry.Topology.Collar.BicollarComponents

set_option autoImplicit false
open Set
open scoped Topology

namespace DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  {e : S → X} (h : TwoSidedCollar e)

theorem negative_component_ne_positive_of_disconnected
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] (hsep : ¬ IsConnected h.complement) :
    ConnectedComponents.mk h.negativePoint ≠ ConnectedComponents.mk h.positivePoint :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.negative_component_ne_positive_of_disconnected
    h hsep

theorem disjoint_negativeSide_positiveSide_of_disconnected
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] (hsep : ¬ IsConnected h.complement) :
    Disjoint h.negativeSide h.positiveSide :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.disjoint_negativeSide_positiveSide_of_disconnected
    h hsep

theorem compl_negativeSide_union_zeroSlice_of_disconnected
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] (hsep : ¬ IsConnected h.complement) :
    (h.negativeSide ∪ Set.range e)ᶜ = h.positiveSide :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.compl_negativeSide_union_zeroSlice_of_disconnected
    h hsep

theorem compl_positiveSide_union_zeroSlice_of_disconnected
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] (hsep : ¬ IsConnected h.complement) :
    (h.positiveSide ∪ Set.range e)ᶜ = h.negativeSide :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.compl_positiveSide_union_zeroSlice_of_disconnected
    h hsep

theorem closure_negativeSide_of_disconnected
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] (hsep : ¬ IsConnected h.complement) :
    closure h.negativeSide = h.negativeSide ∪ Set.range e :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.closure_negativeSide_of_disconnected
    h hsep

theorem closure_positiveSide_of_disconnected
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] (hsep : ¬ IsConnected h.complement) :
    closure h.positiveSide = h.positiveSide ∪ Set.range e :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.closure_positiveSide_of_disconnected
    h hsep

theorem frontier_negativeSide_of_disconnected
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] (hsep : ¬ IsConnected h.complement) :
    frontier h.negativeSide = Set.range e :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.frontier_negativeSide_of_disconnected
    h hsep

theorem frontier_positiveSide_of_disconnected
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] (hsep : ¬ IsConnected h.complement) :
    frontier h.positiveSide = Set.range e :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.frontier_positiveSide_of_disconnected
    h hsep

theorem isConnected_negativeSide [Nonempty S] : IsConnected h.negativeSide :=
  isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn

theorem isConnected_positiveSide [Nonempty S] : IsConnected h.positiveSide :=
  isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn

section Separated
variable [CompactSpace S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
  [LocallyPathConnectedSpace X] (hsep : ¬ IsConnected h.complement)

include hsep

theorem toFun_mem_negativeSide_iff (s : S) (t : ℝ) :
    h.toFun (s, t) ∈ h.negativeSide ↔ t < 0 :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.toFun_mem_negativeSide_iff
    h hsep s t

theorem toFun_mem_positiveSide_iff (s : S) (t : ℝ) :
    h.toFun (s, t) ∈ h.positiveSide ↔ 0 < t :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.toFun_mem_positiveSide_iff
    h hsep s t

theorem toFun_mem_closure_negativeSide_iff (s : S) (t : ℝ) :
    h.toFun (s, t) ∈ closure h.negativeSide ↔ t ≤ 0 :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.toFun_mem_closure_negativeSide_iff
    h hsep s t

theorem toFun_mem_closure_positiveSide_iff (s : S) (t : ℝ) :
    h.toFun (s, t) ∈ closure h.positiveSide ↔ 0 ≤ t :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.toFun_mem_closure_positiveSide_iff
    h hsep s t

theorem closure_negativeSide_inter_closure_positiveSide :
    closure h.negativeSide ∩ closure h.positiveSide = Set.range e := by
  rw [h.closure_negativeSide_of_disconnected hsep,
    h.closure_positiveSide_of_disconnected hsep]
  ext x
  constructor
  · rintro ⟨hn | hz, hp | hz'⟩
    · exact (Set.disjoint_left.mp (h.disjoint_negativeSide_positiveSide_of_disconnected hsep)
        hn hp).elim
    · exact hz'
    · exact hz
    · exact hz
  · intro hz
    exact ⟨Or.inr hz, Or.inr hz⟩

theorem closure_negativeSide_union_closure_positiveSide :
    closure h.negativeSide ∪ closure h.positiveSide = Set.univ := by
  rw [h.closure_negativeSide_of_disconnected hsep,
    h.closure_positiveSide_of_disconnected hsep]
  have := h.complement_union_zeroSlice
  rw [h.complement_eq_negativeSide_union_positiveSide] at this
  convert this using 1
  ext x
  simp only [mem_union]
  tauto

def negativeHalfCollar (q : S × Set.Iic (0 : ℝ)) : closure h.negativeSide :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.negativeHalfCollar
    h hsep q

@[simp]
theorem negativeHalfCollar_coe (q : S × Set.Iic (0 : ℝ)) :
    (h.negativeHalfCollar hsep q : X) = h.toFun (q.1, q.2) := rfl

theorem range_negativeHalfCollar :
    Set.range (h.negativeHalfCollar hsep) =
      Subtype.val ⁻¹' h.range :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.range_negativeHalfCollar
    h hsep

theorem isOpenEmbedding_negativeHalfCollar :
    Topology.IsOpenEmbedding (h.negativeHalfCollar hsep) :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.isOpenEmbedding_negativeHalfCollar
    h hsep

noncomputable def negativeHalfCollarHomeomorph :
    S × Set.Iic (0 : ℝ) ≃ₜ Set.range (h.negativeHalfCollar hsep) :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.negativeHalfCollarHomeomorph
    h hsep

theorem negativeHalfCollar_zero (s : S) :
    (h.negativeHalfCollar hsep (s, ⟨0, by simp⟩) : X) = e s := h.zero_eq s

def positiveHalfCollar (q : S × Set.Ici (0 : ℝ)) : closure h.positiveSide :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.positiveHalfCollar
    h hsep q

@[simp]
theorem positiveHalfCollar_coe (q : S × Set.Ici (0 : ℝ)) :
    (h.positiveHalfCollar hsep q : X) = h.toFun (q.1, q.2) := rfl

theorem range_positiveHalfCollar :
    Set.range (h.positiveHalfCollar hsep) =
      Subtype.val ⁻¹' h.range :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.range_positiveHalfCollar
    h hsep

theorem isOpenEmbedding_positiveHalfCollar :
    Topology.IsOpenEmbedding (h.positiveHalfCollar hsep) :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.isOpenEmbedding_positiveHalfCollar
    h hsep

noncomputable def positiveHalfCollarHomeomorph :
    S × Set.Ici (0 : ℝ) ≃ₜ Set.range (h.positiveHalfCollar hsep) :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.positiveHalfCollarHomeomorph
    h hsep

theorem positiveHalfCollar_zero (s : S) :
    (h.positiveHalfCollar hsep (s, ⟨0, by simp⟩) : X) = e s := h.zero_eq s

theorem interior_closure_negativeSide :
    interior (closure h.negativeSide) = h.negativeSide :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.interior_closure_negativeSide
    h hsep

theorem interior_closure_positiveSide :
    interior (closure h.positiveSide) = h.positiveSide :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.interior_closure_positiveSide
    h hsep

theorem frontier_closure_negativeSide :
    frontier (closure h.negativeSide) = Set.range e :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.frontier_closure_negativeSide
    h hsep

theorem frontier_closure_positiveSide :
    frontier (closure h.positiveSide) = Set.range e :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.frontier_closure_positiveSide
    h hsep

noncomputable def negativeFrontierHomeomorph :
    S ≃ₜ frontier (closure h.negativeSide) :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.negativeFrontierHomeomorph
    h hsep

@[simp]
theorem negativeFrontierHomeomorph_coe (s : S) :
    (h.negativeFrontierHomeomorph hsep s : X) = e s := rfl

noncomputable def positiveFrontierHomeomorph :
    S ≃ₜ frontier (closure h.positiveSide) :=
  DifferentialGeometry.Topology.Collar.TwoSidedCollar.positiveFrontierHomeomorph
    h hsep

@[simp]
theorem positiveFrontierHomeomorph_coe (s : S) :
    (h.positiveFrontierHomeomorph hsep s : X) = e s := rfl

end Separated

theorem isCompact_closure_negativeSide [Nonempty S] [CompactSpace X] :
    IsCompact (closure h.negativeSide) := isClosed_closure.isCompact

theorem isCompact_closure_positiveSide [Nonempty S] [CompactSpace X] :
    IsCompact (closure h.positiveSide) := isClosed_closure.isCompact

end DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar
