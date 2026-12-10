/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.FundamentalGroup.BasepointChange
public import DifferentialGeometry.Topology.LoopSpace.FreeHomotopyInjection
public import DifferentialGeometry.Topology.LoopSpace.FreeHomotopySurjection

public section

open Set Topology

namespace DifferentialGeometry.Topology

universe u

namespace LoopSpace

variable {X : Type u} [TopologicalSpace X]

open Classical in
@[expose] noncomputable def basedRepresentative [PathConnectedSpace X] (γ : freeLoop X) (x : X) :
    basedCircleLoop x :=
  Classical.choose (exists_basedCircle_free_homotopic x γ)

theorem basedRepresentative_homotopic [PathConnectedSpace X] (γ : freeLoop X) (x : X) :
    (DifferentialGeometry.Topology.LoopSpace.basedRepresentative γ x).val.Homotopic γ :=
  Classical.choose_spec (exists_basedCircle_free_homotopic x γ)

open Classical in
@[expose] noncomputable def fundamentalGroupRepresentative [PathConnectedSpace X]
    (γ : freeLoop X) (x : X) : FundamentalGroup X x :=
  FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (circleToPath (DifferentialGeometry.Topology.LoopSpace.basedRepresentative γ x)))

open Classical in
@[expose] noncomputable def conjugacyClass [PathConnectedSpace X] (γ : freeLoop X) (x : X) :
    ConjClasses (FundamentalGroup X x) :=
  ConjClasses.mk (DifferentialGeometry.Topology.LoopSpace.fundamentalGroupRepresentative γ x)

end LoopSpace

@[expose] def basedCircleFundamentalGroupClass {X : Type u} [TopologicalSpace X] {x : X}
    (γ : basedCircleLoop x) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleToPath γ))

theorem isConj_circleToPath_of_freeHomotopic {X : Type u} [TopologicalSpace X] {x : X}
    (γ δ : basedCircleLoop x) (h : γ.val.Homotopic δ.val) :
    IsConj (basedCircleFundamentalGroupClass γ) (basedCircleFundamentalGroupClass δ) := by
  obtain ⟨H⟩ := h
  let r : FundamentalGroup X x :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (basedCircleHomotopyTrack γ δ H))
  have heq : r * basedCircleFundamentalGroupClass γ =
      basedCircleFundamentalGroupClass δ * r := CategoryTheory.End.ext
    (Path.Homotopic.Quotient.eq.mpr (basedCircleHomotopyTrack_commutes γ δ H))
  rw [isConj_iff]
  refine ⟨r, ?_⟩
  calc
    r * basedCircleFundamentalGroupClass γ * r⁻¹ =
        (basedCircleFundamentalGroupClass δ * r) * r⁻¹ :=
      congrArg (fun z => z * r⁻¹) heq
    _ = basedCircleFundamentalGroupClass δ := by
      rw [mul_assoc, mul_inv_cancel, mul_one]

theorem LoopSpace.conjugacyClass_eq_mk_circleToPath
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (γ : freeLoop X) (x : X) (δ : basedCircleLoop x)
    (hδ : δ.val.Homotopic γ) :
    DifferentialGeometry.Topology.LoopSpace.conjugacyClass γ x =
      ConjClasses.mk (basedCircleFundamentalGroupClass δ) := by
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  exact isConj_circleToPath_of_freeHomotopic (DifferentialGeometry.Topology.LoopSpace.basedRepresentative γ x) δ
    ((DifferentialGeometry.Topology.LoopSpace.basedRepresentative_homotopic γ x).trans hδ.symm)

theorem LoopSpace.conjugacyClass_eq_of_homotopic
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    {γ δ : freeLoop X} (h : γ.Homotopic δ) (x : X) :
    DifferentialGeometry.Topology.LoopSpace.conjugacyClass γ x = DifferentialGeometry.Topology.LoopSpace.conjugacyClass δ x := by
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  exact isConj_circleToPath_of_freeHomotopic (DifferentialGeometry.Topology.LoopSpace.basedRepresentative γ x)
    (DifferentialGeometry.Topology.LoopSpace.basedRepresentative δ x) ((DifferentialGeometry.Topology.LoopSpace.basedRepresentative_homotopic γ x).trans
      (h.trans (DifferentialGeometry.Topology.LoopSpace.basedRepresentative_homotopic δ x).symm))

open Classical in
@[expose] noncomputable def loopRepresentativeAlong
    {X : Type u} [TopologicalSpace X] {x y : X}
    (q : Path x y) (γ : basedCircleLoop y) : FundamentalGroup X x :=
  DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint q
    (basedCircleFundamentalGroupClass γ)

open Classical in
theorem loopRepresentativeAlong_pathToCircle
    {X : Type u} [TopologicalSpace X] {x y : X}
    (q : Path x y) (p : Path y y) :
    loopRepresentativeAlong q
        (⟨pathToCircle p, pathToCircle_zero p⟩ : basedCircleLoop y) =
      DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint q
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) := by
  unfold loopRepresentativeAlong basedCircleFundamentalGroupClass
  rw [show circleToPath
      (⟨pathToCircle p, pathToCircle_zero p⟩ : basedCircleLoop y) = p from
    (basedPathCircleHomeomorph y).left_inv p]

theorem loopRepresentativeAlong_connector
    {X : Type u} [TopologicalSpace X] {x y : X}
    (q q' : Path x y) (γ : basedCircleLoop y) :
    loopRepresentativeAlong q' γ =
      MulAut.conj (DifferentialGeometry.Topology.connectorLoop q q')⁻¹
        (loopRepresentativeAlong q γ) :=
  DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint_connector q q'
    (basedCircleFundamentalGroupClass γ)

theorem loopRepresentativeAlong_isConj
    {X : Type u} [TopologicalSpace X] {x y : X}
    (q q' : Path x y) (γ : basedCircleLoop y) :
    IsConj (loopRepresentativeAlong q γ) (loopRepresentativeAlong q' γ) := by
  rw [isConj_iff]
  refine ⟨(connectorLoop q q')⁻¹, ?_⟩
  rw [loopRepresentativeAlong_connector q q' γ, MulAut.conj_apply]

theorem LoopSpace.conjugacyClass_eq_mk_loopRepresentativeAlong
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    {x y : X} (q : Path x y) (γ : basedCircleLoop y) :
    DifferentialGeometry.Topology.LoopSpace.conjugacyClass γ.val x = ConjClasses.mk (loopRepresentativeAlong q γ) := by
  let p : Path x x := q.trans ((circleToPath γ).trans q.symm)
  let δ : basedCircleLoop x := basedPathCircleHomeomorph x p
  have hδ : δ.val.Homotopic γ.val := by
    change (pathToCircle p).Homotopic γ.val
    refine (pathToCircle_conjugate_homotopic q (circleToPath γ)).trans ?_
    rw [show pathToCircle (circleToPath γ) = γ.val from
      congrArg Subtype.val ((basedPathCircleHomeomorph y).apply_symm_apply γ)]
  calc
    DifferentialGeometry.Topology.LoopSpace.conjugacyClass γ.val x =
        ConjClasses.mk (basedCircleFundamentalGroupClass δ) :=
      DifferentialGeometry.Topology.LoopSpace.conjugacyClass_eq_mk_circleToPath γ.val x δ hδ
    _ = ConjClasses.mk (loopRepresentativeAlong q γ) := by
      congr 1
      rw [basedCircleFundamentalGroupClass,
        show circleToPath δ = p from (basedPathCircleHomeomorph x).left_inv p]
      unfold p loopRepresentativeAlong
      rw [fundamentalGroupChangeBasepoint_apply]
      apply CategoryTheory.End.ext
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      exact (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

@[expose] def conjugacyClassMeets {G : Type*} [Group G]
    (C : ConjClasses G) (N : Subgroup G) : Prop :=
  ∃ g, g ∈ C.carrier ∧ g ∈ N

theorem conjugacyClassMeets_iff_carrier_subset
    {G : Type*} [Group G] (C : ConjClasses G) (N : Subgroup G) [N.Normal] :
    conjugacyClassMeets C N ↔ C.carrier ⊆ (N : Set G) := by
  constructor
  · rintro ⟨g, hg, hgN⟩ h hh
    have hconj : IsConj g h := ConjClasses.mk_eq_mk_iff_isConj.mp
      ((ConjClasses.mem_carrier_iff_mk_eq.mp hg).trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp hh).symm)
    obtain ⟨c, hc⟩ := isConj_iff.mp hconj
    rw [← hc]
    exact ‹N.Normal›.conj_mem g hgN c
  · intro h
    obtain ⟨g, rfl⟩ := C.exists_rep
    refine ⟨g, ?_, h ?_⟩ <;> exact ConjClasses.mem_carrier_iff_mk_eq.mpr rfl

theorem conjugacyClass_subset_or_disjoint_normal
    {G : Type*} [Group G] (C : ConjClasses G) (N : Subgroup G) [N.Normal] :
    C.carrier ⊆ (N : Set G) ∨ Disjoint C.carrier (N : Set G) := by
  classical
  by_cases h : conjugacyClassMeets C N
  · exact Or.inl ((conjugacyClassMeets_iff_carrier_subset C N).mp h)
  · right
    exact Set.disjoint_left.mpr fun g hg hgN => h ⟨g, hg, hgN⟩

@[expose] def loopClassMeets {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (γ : freeLoop X) (x : X) (N : Subgroup (FundamentalGroup X x)) : Prop :=
  conjugacyClassMeets (DifferentialGeometry.Topology.LoopSpace.conjugacyClass γ x) N

theorem loopClassMeets_iff_carrier_subset
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (γ : freeLoop X) (x : X) (N : Subgroup (FundamentalGroup X x)) [N.Normal] :
    loopClassMeets γ x N ↔
      (DifferentialGeometry.Topology.LoopSpace.conjugacyClass γ x).carrier ⊆ (N : Set _) := by
  exact conjugacyClassMeets_iff_carrier_subset (DifferentialGeometry.Topology.LoopSpace.conjugacyClass γ x) N

theorem loopConjugacyClass_subset_or_disjoint_normal
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (γ : freeLoop X) (x : X) (N : Subgroup (FundamentalGroup X x)) [N.Normal] :
    (DifferentialGeometry.Topology.LoopSpace.conjugacyClass γ x).carrier ⊆ (N : Set _) ∨
      Disjoint (DifferentialGeometry.Topology.LoopSpace.conjugacyClass γ x).carrier (N : Set _) := by
  exact conjugacyClass_subset_or_disjoint_normal (DifferentialGeometry.Topology.LoopSpace.conjugacyClass γ x) N

end DifferentialGeometry.Topology
