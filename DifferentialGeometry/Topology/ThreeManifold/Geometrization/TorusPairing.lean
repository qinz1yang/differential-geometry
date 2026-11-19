module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Piece

@[expose] public section

open Set

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.TorusPairing

variable {C : CompactCarrier.{u}}

theorem range_leftCollar_halfZero (P : TorusPairing C) (j : Fin P.count) :
    (range fun t => P.leftCollar j (t, halfZero)) = P.gluing.left j := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    change P.leftCollar j (t, halfZero) ∈ P.gluing.left j
    rw [P.left_zero]
    exact (P.leftParam j t).property
  · intro hx
    refine ⟨(P.leftParam j).symm ⟨x, hx⟩, ?_⟩
    change P.leftCollar j ((P.leftParam j).symm ⟨x, hx⟩, halfZero) = x
    rw [P.left_zero]
    exact congrArg Subtype.val ((P.leftParam j).apply_symm_apply ⟨x, hx⟩)

theorem range_rightCollar_halfZero (P : TorusPairing C) (j : Fin P.count) :
    (range fun t => P.rightCollar j (t, halfZero)) = P.gluing.right j := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    change P.rightCollar j (t, halfZero) ∈ P.gluing.right j
    rw [P.right_zero]
    exact (P.rightParam j t).property
  · intro hx
    refine ⟨(P.rightParam j).symm ⟨x, hx⟩, ?_⟩
    change P.rightCollar j ((P.rightParam j).symm ⟨x, hx⟩, halfZero) = x
    rw [P.right_zero]
    exact congrArg Subtype.val ((P.rightParam j).apply_symm_apply ⟨x, hx⟩)

theorem matched_sides_equal (P : TorusPairing C) (j : Fin P.count) (t : Torus) :
    P.quotientMap (P.leftParam j t) = P.quotientMap (P.rightParam j (P.matching j t)) := by
  rw [← P.matching_eq]
  exact Quotient.sound' (P.gluing.rel_of_mem_left (P.leftParam j t).property)

theorem mdifferentiableAt_leftCollar (P : TorusPairing C) (i : Fin P.count) (t : Torus) :
    MDifferentiableAt halfCollarModel C.model (P.leftCollar i) (t, halfZero) :=
  (P.leftCollar i).mdifferentiableAt (by simp)
    (by rw [P.left_source]; exact zero_mem_halfCollarSource t)

theorem mdifferentiableAt_matchedRight (P : TorusPairing C) (i : Fin P.count) (t : Torus) :
    MDifferentiableAt halfCollarModel C.model
      (fun p : Torus × EuclideanHalfSpace 1 => P.rightCollar i (P.matching i p.1, p.2))
      (t, halfZero) := by
  have hm : (P.matching i t, halfZero) ∈ (P.rightCollar i).source := by
    rw [P.right_source]
    exact zero_mem_halfCollarSource _
  exact MDifferentiableAt.comp (I' := halfCollarModel) (t, halfZero)
    ((P.rightCollar i).mdifferentiableAt (by simp) hm)
    (((P.matching i).contMDiff.prodMap contMDiff_id).mdifferentiableAt (by simp)
      (x := (t, halfZero)))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.TorusPairing
