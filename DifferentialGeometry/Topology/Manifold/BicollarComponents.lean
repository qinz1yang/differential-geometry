module

public import DifferentialGeometry.Topology.Collar.BicollarComponents

@[expose] public section

set_option autoImplicit false
open Set
open scoped Topology

namespace DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  {e : S → X} (h : TwoSidedCollar e)

theorem isConnected_negativeSide [Nonempty S] : IsConnected h.negativeSide :=
  isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn

theorem isConnected_positiveSide [Nonempty S] : IsConnected h.positiveSide :=
  isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn

section Separated
variable [CompactSpace S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
  [LocallyPathConnectedSpace X] (hsep : ¬ IsConnected ((Set.range e)ᶜ : Set X))

include hsep

theorem closure_negativeSide_inter_closure_positiveSide :
    closure h.negativeSide ∩ closure h.positiveSide = Set.range e := by
  rw [DifferentialGeometry.Topology.Collar.TwoSidedCollar.closure_negativeSide_of_disconnected h hsep,
    DifferentialGeometry.Topology.Collar.TwoSidedCollar.closure_positiveSide_of_disconnected h hsep]
  ext x
  constructor
  · rintro ⟨hn | hz, hp | hz'⟩
    · exact (Set.disjoint_left.mp
        (DifferentialGeometry.Topology.Collar.TwoSidedCollar.disjoint_negativeSide_positiveSide_of_disconnected
          h hsep) hn hp).elim
    · exact hz'
    · exact hz
    · exact hz
  · intro hz
    exact ⟨Or.inr hz, Or.inr hz⟩

theorem closure_negativeSide_union_closure_positiveSide :
    closure h.negativeSide ∪ closure h.positiveSide = Set.univ := by
  rw [DifferentialGeometry.Topology.Collar.TwoSidedCollar.closure_negativeSide_of_disconnected h hsep,
    DifferentialGeometry.Topology.Collar.TwoSidedCollar.closure_positiveSide_of_disconnected h hsep]
  have := complement_union_zeroSlice (e := e)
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
