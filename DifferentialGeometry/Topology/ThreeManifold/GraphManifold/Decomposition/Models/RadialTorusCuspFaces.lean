module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusCusp

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

def cuspEnd (b : Bool) (t : Torus) : RadialTorusCusp.cuspSet := RadialTorusCusp.cuspProduct (t, GraphManifold.iccEnd b)

theorem cuspEnd_continuous (b : Bool) : Continuous (cuspEnd b) :=
  RadialTorusCusp.cuspProduct.continuous.comp (continuous_id.prodMk continuous_const)

theorem cuspEnd_height (b : Bool) (t : Torus) :
    cliffordHeight (cuspEnd b t).val = if b then -(1 / 4 : ℝ) else 0 := by
  change cliffordHeight (cliffordSeam.{0} (RadialTorusCusp.cuspProductParam (t, GraphManifold.iccEnd b))) = _
  rw [RadialTorusCusp.cuspProductPoint_height]
  have hval : (GraphManifold.iccEnd b).val = if b then 1 else 0 := by cases b <;> rfl
  rw [hval]
  cases b
  · change -((0 : ℝ) / 4) = 0
    simp
  · change -((1 : ℝ) / 4) = -(1 / 4)
    rfl

theorem cuspEnd_range (b : Bool) :
    range (cuspEnd b) = {p | cliffordHeight p.val = if b then -(1 / 4 : ℝ) else 0} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact cuspEnd_height b t
  · intro hp
    have ht : (RadialTorusCusp.cuspProductInv p).2 = GraphManifold.iccEnd b := by
      apply Subtype.ext
      change -4 * cliffordHeight p.val = (GraphManifold.iccEnd b).val
      rw [hp]
      have hval : (GraphManifold.iccEnd b).val = if b then 1 else 0 := by cases b <;> rfl
      rw [hval]
      cases b
      · change -4 * (0 : ℝ) = 0
        simp
      · norm_num
    refine ⟨(RadialTorusCusp.cuspProductInv p).1, ?_⟩
    change RadialTorusCusp.cuspProductMap ((RadialTorusCusp.cuspProductInv p).1, GraphManifold.iccEnd b) = p
    rw [← ht]
    exact RadialTorusCusp.cuspProduct_right_inv p

theorem cusp_boundary_eq_ends :
    (𝓡∂ 3).boundary RadialTorusCusp.cuspSet = range (cuspEnd false) ∪ range (cuspEnd true) := by
  rw [cuspEnd_range false, cuspEnd_range true]
  ext p
  change (𝓡∂ 3).IsBoundaryPoint p ↔ cliffordHeight p.val = 0 ∨
    cliffordHeight p.val = -(1 / 4 : ℝ)
  exact RadialTorusCusp.cusp_boundary_iff.trans or_comm

theorem cuspEnd_in_boundary (b : Bool) : range (cuspEnd b) ⊆ (𝓡∂ 3).boundary RadialTorusCusp.cuspSet := by
  rw [cusp_boundary_eq_ends]
  cases b
  · exact subset_union_left
  · exact subset_union_right

def cuspEndPoint (b : Bool) : RadialTorusCusp.cuspSet := cuspEnd b (1, 1)

theorem cuspEndPoint_height (b : Bool) :
    cliffordHeight (cuspEndPoint b).val = if b then -(1 / 4 : ℝ) else 0 :=
  cuspEnd_height b (1, 1)

theorem cuspEnd_component (b : Bool) :
    connectedComponentIn ((𝓡∂ 3).boundary RadialTorusCusp.cuspSet) (cuspEndPoint b) = range (cuspEnd b) := by
  have hlt41 : -(1 / 4 : ℝ) < -(1 / 8 : ℝ) := by norm_num
  have hlt80 : -(1 / 8 : ℝ) < 0 := by norm_num
  let C := connectedComponentIn ((𝓡∂ 3).boundary RadialTorusCusp.cuspSet) (cuspEndPoint b)
  have hpoint : cuspEndPoint b ∈ (𝓡∂ 3).boundary RadialTorusCusp.cuspSet :=
    cuspEnd_in_boundary b (mem_range_self (1, 1))
  have hmem : cuspEndPoint b ∈ C := mem_connectedComponentIn hpoint
  have hsub : C ⊆ (𝓡∂ 3).boundary RadialTorusCusp.cuspSet := connectedComponentIn_subset _ _
  have hcont : Continuous (fun p : RadialTorusCusp.cuspSet => cliffordHeight p.val) :=
    contMDiff_cliffordHeight.continuous.comp continuous_subtype_val
  have hcover : C ⊆ {p | cliffordHeight p.val < -(1 / 8 : ℝ)} ∪
      {p | -(1 / 8 : ℝ) < cliffordHeight p.val} := by
    intro p hp
    have hh := RadialTorusCusp.cusp_boundary_iff.mp (hsub hp)
    rcases hh with hh | hh
    · exact Or.inl (show cliffordHeight p.val < -(1 / 8 : ℝ) from hh.symm ▸ hlt41)
    · exact Or.inr (show -(1 / 8 : ℝ) < cliffordHeight p.val from hh.symm ▸ hlt80)
  have hdis : Disjoint {p : RadialTorusCusp.cuspSet | cliffordHeight p.val < -(1 / 8 : ℝ)}
      {p | -(1 / 8 : ℝ) < cliffordHeight p.val} := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    change cliffordHeight p.val < -(1 / 8 : ℝ) at hp
    change -(1 / 8 : ℝ) < cliffordHeight p.val at hq
    exact absurd (hp.trans hq) (lt_irrefl _)
  have hcases := (isPreconnected_connectedComponentIn : IsPreconnected C).subset_or_subset
    (isOpen_lt hcont continuous_const) (isOpen_lt continuous_const hcont) hdis hcover
  apply Set.Subset.antisymm
  · intro p hp
    rw [cuspEnd_range]
    have hh := RadialTorusCusp.cusp_boundary_iff.mp (hsub hp)
    cases b
    · have hx : cliffordHeight (cuspEndPoint false).val = 0 := cuspEndPoint_height false
      have hv : -(1 / 8 : ℝ) < cliffordHeight p.val := by
        rcases hcases with hl | hr
        · have hhx := hl hmem
          change cliffordHeight (cuspEndPoint false).val < -(1 / 8 : ℝ) at hhx
          rw [hx] at hhx
          exact absurd (hlt80.trans hhx) (lt_irrefl _)
        · exact hr hp
      rcases hh with hh | hh
      · rw [hh] at hv
        exact absurd (hlt41.trans hv) (lt_irrefl _)
      · exact hh
    · have hx : cliffordHeight (cuspEndPoint true).val = -(1 / 4 : ℝ) :=
        cuspEndPoint_height true
      have hv : cliffordHeight p.val < -(1 / 8 : ℝ) := by
        rcases hcases with hl | hr
        · exact hl hp
        · have hhx := hr hmem
          change -(1 / 8 : ℝ) < cliffordHeight (cuspEndPoint true).val at hhx
          rw [hx] at hhx
          exact absurd (hlt41.trans hhx) (lt_irrefl _)
      rcases hh with hh | hh
      · exact hh
      · rw [hh] at hv
        exact absurd (hlt80.trans hv) (lt_irrefl _)
  · exact (isPreconnected_range (cuspEnd_continuous b)).subset_connectedComponentIn
      (mem_range_self (1, 1)) (cuspEnd_in_boundary b)

def cuspModelFace (b : Bool) : ModelBoundaryFace RadialTorusCusp.cuspPiece :=
  ⟨range (cuspEnd b), cuspEndPoint b, cuspEnd_in_boundary b (mem_range_self (1, 1)),
    (cuspEnd_component b).symm⟩

theorem cuspModelFace_cases (F : ModelBoundaryFace RadialTorusCusp.cuspPiece) :
    F = cuspModelFace false ∨ F = cuspModelFace true := by
  obtain ⟨p, hp, hF⟩ := F.property
  rcases RadialTorusCusp.cusp_boundary_iff.mp hp with hh | hh
  · right
    apply Subtype.ext
    rw [hF]
    change connectedComponentIn ((𝓡∂ 3).boundary RadialTorusCusp.cuspSet) p = range (cuspEnd true)
    rw [← cuspEnd_component true]
    symm
    apply connectedComponentIn_eq
    rw [cuspEnd_component true, cuspEnd_range true]
    exact hh
  · left
    apply Subtype.ext
    rw [hF]
    change connectedComponentIn ((𝓡∂ 3).boundary RadialTorusCusp.cuspSet) p = range (cuspEnd false)
    rw [← cuspEnd_component false]
    symm
    apply connectedComponentIn_eq
    rw [cuspEnd_component false, cuspEnd_range false]
    exact hh

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
