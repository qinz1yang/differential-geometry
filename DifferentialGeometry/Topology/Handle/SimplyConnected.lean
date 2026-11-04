module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import DifferentialGeometry.Topology.Handle.Attachment.Basic
public import DifferentialGeometry.Topology.Attachment.SimplyConnected

@[expose] public section

open scoped unitInterval

namespace DifferentialGeometry.Topology.Handle

private theorem one_cell_boundary_circle_eq_zero (u : CellBoundary 1) :
    (((u.1 0 + 1) / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  have hsq : (u.1 0) ^ 2 = 1 := by
    simpa [u.property] using (EuclideanSpace.real_norm_sq_eq u.1).symm
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h, AddCircle.coe_period]

private noncomputable def oneHandleCircleMap {X : Type*} [TopologicalSpace X] {l : ℕ}
    (φ : AttachingRegion 1 l → X) : C(AdjunctionSpace 1 l φ, AddCircle (1 : ℝ)) := by
  let F : StandardHandle 1 l ⊕ X → AddCircle (1 : ℝ) :=
    Sum.elim (fun z => (((z.1.1 0 + 1) / 2 : ℝ) : AddCircle (1 : ℝ))) (fun _ => 0)
  have hrel : ∀ a b, adjunctionRel (attachingInclusion 1 l) φ a b → F a = F b := by
    rintro a b ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact one_cell_boundary_circle_eq_zero u.1
    · exact (one_cell_boundary_circle_eq_zero u.1).symm
  refine ⟨Quot.lift F hrel, continuous_adjunction_lift _ _ hrel ?_⟩
  apply Continuous.sumElim
  · exact continuous_quotient_mk'.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
        (continuous_subtype_val.comp continuous_fst)).add continuous_const |>.div_const 2)
  · exact continuous_const

private theorem oneHandleCircleMap_cell {X : Type*} [TopologicalSpace X] {l : ℕ}
    (φ : AttachingRegion 1 l → X) (z : StandardHandle 1 l) :
    oneHandleCircleMap φ (cell φ z) = (((z.1.1 0 + 1) / 2 : ℝ) : AddCircle (1 : ℝ)) := rfl

private theorem oneHandleCircleMap_lower {X : Type*} [TopologicalSpace X] {l : ℕ}
    (φ : AttachingRegion 1 l → X) (x : X) : oneHandleCircleMap φ (lower φ x) = 0 := rfl

theorem not_simplyConnectedSpace_adjunction_of_joined_feet {X : Type*} [TopologicalSpace X]
    {l : ℕ} (φ : AttachingRegion 1 l → X) {u v : CellBoundary 1} (huv : u ≠ v)
    (hjoined : Joined (φ (u, closedCellCenter l)) (φ (v, closedCellCenter l))) :
    ¬ SimplyConnectedSpace (AdjunctionSpace 1 l φ) := by
  exact DifferentialGeometry.Topology.not_simplyConnectedSpace_adjunction_of_joined_feet
    φ (closedCellCenter l) huv hjoined

end DifferentialGeometry.Topology.Handle
