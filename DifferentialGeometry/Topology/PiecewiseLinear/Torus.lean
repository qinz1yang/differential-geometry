/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Closure
public import DifferentialGeometry.Topology.FundamentalGroup.Circle
public import DifferentialGeometry.Topology.FundamentalGroup.CollaredCut
public import DifferentialGeometry.Topology.FundamentalGroup.Nullhomotopy
public import DifferentialGeometry.Topology.FundamentalGroup.Retraction
public import DifferentialGeometry.Topology.FundamentalGroup.Torus
public import DifferentialGeometry.Topology.Homology.FundamentalGroupRank
public import DifferentialGeometry.Topology.Homotopy.ConvexProduct
public import DifferentialGeometry.Topology.Manifold.ToroidalShell
public import DifferentialGeometry.Topology.PiecewiseLinear.BicollarEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsBallPairOfInteriorEssentialDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsCombinatorialTriangulation
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryGeneration
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.OrientableLoopTheorem
public import DifferentialGeometry.Topology.PiecewiseLinear.NontrivialKernelInSolidTorus
public import DifferentialGeometry.Topology.PiecewiseLinear.SpanningDiskCompression
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceEssentialDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceEulerParity
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSimplyConnected
public import DifferentialGeometry.Topology.PiecewiseLinear.ToroidalShell
public import DifferentialGeometry.Topology.PiecewiseLinear.TorusOfOrientableEulerCharZero

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section
variable {E : Type*} [TopologicalSpace E] {Y T₀ T₁ : Set E}

private theorem fundamentalGroup_map_slice_bijective
    {M : Type*} [TopologicalSpace M] (φ : (M × unitInterval) ≃ₜ Y)
    (t : unitInterval) {T : Set E}
    (hT : T = Subtype.val '' (φ '' {p | (p.2 : ℝ) = t})) (hTY : T ⊆ Y) (x : T) :
    Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hTY, continuous_inclusion hTY⟩ : C(T, Y)) x) := by
  let f : M → E := fun p => (φ (p, t) : E)
  have hf : _root_.Topology.IsEmbedding f :=
    _root_.Topology.IsEmbedding.subtypeVal.comp (φ.isEmbedding.comp (isEmbedding_prodMkLeft t))
  have hrange : Set.range f = T := by
    rw [hT]
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨φ (p, t), ⟨(p, t), rfl, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      have ht : p.2 = t := Subtype.ext hp
      exact ⟨p.1, by simp only [f, ← ht]⟩
  let eT := hf.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let e := (φ.symm.toHomotopyEquiv.trans
    (DifferentialGeometry.Topology.Homotopy.HomotopyEquiv.productConvex M (convex_Icc (0 : ℝ) 1) t)).trans
    eT.toHomotopyEquiv
  apply bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse e
  intro z
  apply Subtype.ext
  have hz : (z : E) ∈ Subtype.val '' (φ '' {p | (p.2 : ℝ) = t}) := by
    simpa only [← hT] using z.property
  obtain ⟨y, ⟨p, hp, rfl⟩, hpz⟩ := hz
  have hiz : Set.inclusion hTY z = φ p := Subtype.ext hpz.symm
  change (φ ((φ.symm (Set.inclusion hTY z)).1, t) : E) = z
  rw [hiz, φ.symm_apply_apply]
  have ht : p.2 = t := Subtype.ext hp
  simpa only [← ht, Prod.mk.eta] using hpz

theorem IsToroidalShell.fundamentalGroup_map_left_bijective
    (hY : IsToroidalShell Y T₀ T₁) (x : T₀) :
    Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hY.left_subset, continuous_inclusion hY.left_subset⟩ : C(T₀, Y)) x) := by
  obtain ⟨φ, h₀, _⟩ := hY
  exact fundamentalGroup_map_slice_bijective φ 0 h₀ _ x

theorem IsToroidalShell.fundamentalGroup_map_right_bijective
    (hY : IsToroidalShell Y T₀ T₁) (x : T₁) :
    Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hY.right_subset, continuous_inclusion hY.right_subset⟩ : C(T₁, Y)) x) := by
  obtain ⟨φ, _, h₁⟩ := hY
  exact fundamentalGroup_map_slice_bijective φ 1 h₁ _ x

theorem IsToroidalShell.nonempty_fundamentalGroup_mulEquiv_intProd
    (hY : IsToroidalShell Y T₀ T₁) (x : Y) :
    Nonempty (FundamentalGroup Y x ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  obtain ⟨φ, _, _⟩ := hY
  let p := φ.symm x
  let e := φ.symm.toHomotopyEquiv.trans
    (DifferentialGeometry.Topology.Homotopy.HomotopyEquiv.productConvex _ (convex_Icc (0 : ℝ) 1) p.2)
  exact ⟨(fundamentalGroupMulEquivOfHomotopyEquiv e x p.1 rfl).trans
    (fundamentalGroupTorusEquivIntProd p.1)⟩

theorem IsToroidalShell.isMulCommutative_fundamentalGroup
    (hY : IsToroidalShell Y T₀ T₁) (x : Y) : IsMulCommutative (FundamentalGroup Y x) := by
  obtain ⟨e⟩ := hY.nonempty_fundamentalGroup_mulEquiv_intProd x
  apply isMulCommutative_iff.mpr
  intro a b
  apply e.injective
  simp only [map_mul, mul_comm]

theorem IsToroidalShell.nonempty_fundamentalGroup_interior_mulEquiv_intProd
    {Y T₀ T₁ : Set (EuclideanSpace ℝ (Fin 3))} (hY : IsToroidalShell Y T₀ T₁)
    (x : interior Y) :
    Nonempty (FundamentalGroup (interior Y) x ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  obtain ⟨φ⟩ := hY.nonempty_homeomorph_interior
  let p := φ.symm x
  let e := φ.symm.toHomotopyEquiv.trans
    (DifferentialGeometry.Topology.Homotopy.HomotopyEquiv.productConvex _ (convex_Ioo (0 : ℝ) 1) p.2)
  exact ⟨(fundamentalGroupMulEquivOfHomotopyEquiv e x p.1 rfl).trans
    (fundamentalGroupTorusEquivIntProd p.1)⟩

theorem IsToroidalShell.isMulCommutative_fundamentalGroup_interior
    {Y T₀ T₁ : Set (EuclideanSpace ℝ (Fin 3))} (hY : IsToroidalShell Y T₀ T₁)
    (x : interior Y) : IsMulCommutative (FundamentalGroup (interior Y) x) := by
  obtain ⟨e⟩ := hY.nonempty_fundamentalGroup_interior_mulEquiv_intProd x
  apply isMulCommutative_iff.mpr
  intro a b
  apply e.injective
  simp only [map_mul, mul_comm]
end

section
open Set


theorem IsToroidalShell.not_separates_of_isPLSphere
    {Y T₀ T₁ S : Set (EuclideanSpace ℝ (Fin 3))} (hY : IsToroidalShell Y T₀ T₁)
    (hS : IsPLSphere 2 S) (hSY : S ⊆ interior Y) : ¬ Separates S T₀ T₁ := by
  intro hsep
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS.isPolyhedron.isCompact
  let _ : SimplyConnectedSpace S := hS.twoSimplyConnectedSpace
  let _ : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hY.isConnected
  let _ : LocallyPathConnectedSpace Y := hY.locallyPathConnectedSpace
  obtain ⟨D, hD, hfront, _, hcover, hdisj, hDi, hDo, _⟩ :=
    hS.exists_isPLBall_complement_components
  have hDc : IsClosed D := hD.isPolyhedron.isCompact.isClosed
  obtain ⟨x₀, hx₀⟩ := hY.isConnected_left.nonempty
  obtain ⟨x₁, hx₁⟩ := hY.isConnected_right.nonempty
  have hsides : (T₀ ⊆ interior D ∧ T₁ ⊆ Dᶜ) ∨ (T₀ ⊆ Dᶜ ∧ T₁ ⊆ interior D) := by
    rcases hY.isConnected_left.isPreconnected.subset_or_subset isOpen_interior
        hDc.isOpen_compl hdisj (hsep.left_subset_compl.trans hcover.subset) with h₀ | h₀ <;>
      rcases hY.isConnected_right.isPreconnected.subset_or_subset isOpen_interior
        hDc.isOpen_compl hdisj (hsep.right_subset_compl.trans hcover.subset) with h₁ | h₁
    · exact False.elim (hsep.not_mem_connectedComponentIn hx₀ hx₁
        (hDi.isPreconnected.subset_connectedComponentIn (h₀ hx₀)
          (subset_union_left.trans hcover.symm.subset) (h₁ hx₁)))
    · exact Or.inl ⟨h₀, h₁⟩
    · exact Or.inr ⟨h₀, h₁⟩
    · exact False.elim (hsep.not_mem_connectedComponentIn hx₀ hx₁
        (hDo.isPreconnected.subset_connectedComponentIn (h₀ hx₀)
          (subset_union_right.trans hcover.symm.subset) (h₁ hx₁)))
  have impossible {T A : Set (EuclideanSpace ℝ (Fin 3))} (hTY : T ⊆ Y) (x : T)
      (hsurj : Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hTY, continuous_inclusion hTY⟩ : C(T, Y)) x))
      (hTA : T ⊆ A) (_hA : SimplyConnectedSpace (((↑) : Y → _) ⁻¹' A)) : False := by
    let P := ((↑) : Y → EuclideanSpace ℝ (Fin 3)) ⁻¹' A
    let f : C(T, P) := ⟨fun t => ⟨⟨t, hTY t.property⟩, hTA t.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    let i : C(P, Y) := ⟨Subtype.val, continuous_subtype_val⟩
    have hfac : i.comp f = (⟨Set.inclusion hTY, continuous_inclusion hTY⟩ : C(T, Y)) := rfl
    have hnull (a : FundamentalGroup T x) :
        FundamentalGroup.map (⟨Set.inclusion hTY, continuous_inclusion hTY⟩ : C(T, Y)) x a = 1 := by
      rw [← hfac]
      apply CategoryTheory.End.ext
      change Path.Homotopic.Quotient.map a.toPath (i.comp f) = .refl _
      rw [Path.Homotopic.Quotient.map_comp]
      change (FundamentalGroup.map i (f x) (FundamentalGroup.map f x a)).asHom =
        (1 : FundamentalGroup Y _).asHom
      rw [Subsingleton.elim (FundamentalGroup.map f x a) 1, map_one]
    obtain ⟨e⟩ := hY.nonempty_fundamentalGroup_mulEquiv_intProd (Set.inclusion hTY x)
    obtain ⟨a, ha⟩ := hsurj (e.symm (Multiplicative.ofAdd (1 : ℤ), 1))
    have he := congrArg e (ha.symm.trans (hnull a))
    have hne : (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) ≠ 1 := by decide
    exact hne (by simpa only [e.apply_symm_apply, map_one] using he)
  obtain ⟨c⟩ := hS.isBicollared
  obtain ⟨s, hs⟩ := hS.isConnected.nonempty
  have hc := c.simplyConnectedSpace_or_preimage_of_isMulCommutative hDc hD.closure_interior
    hfront hSY ⟨s, hs⟩ (hY.isMulCommutative_fundamentalGroup _)
  rcases hsides with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rcases hc with hP | hQ
  · exact impossible hY.left_subset ⟨x₀, hx₀⟩
      (hY.fundamentalGroup_map_left_bijective _).2 (h₀.trans interior_subset) hP
  · exact impossible hY.right_subset ⟨x₁, hx₁⟩
      (hY.fundamentalGroup_map_right_bijective _).2
      (h₁.trans (compl_subset_compl.mpr interior_subset)) hQ
  · exact impossible hY.right_subset ⟨x₁, hx₁⟩
      (hY.fundamentalGroup_map_right_bijective _).2 (h₁.trans interior_subset) hP
  · exact impossible hY.left_subset ⟨x₀, hx₀⟩
      (hY.fundamentalGroup_map_left_bijective _).2
      (h₀.trans (compl_subset_compl.mpr interior_subset)) hQ

theorem IsToroidalShell.not_simplyConnectedSpace_of_separates
    {Y T₀ T₁ : Set (EuclideanSpace ℝ (Fin 3))} (hY : IsToroidalShell Y T₀ T₁)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hKY : K.space ⊆ interior Y)
    (hsep : Separates K.space T₀ T₁) : ¬ SimplyConnectedSpace K.space := by
  intro _h
  exact hY.not_separates_of_isPLSphere (hK.isPLSphere_two_of_simplyConnectedSpace K) hKY hsep
end

section
open Set Topology


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifold.exists_separating_surface_bettiOne_lt_of_fundamentalGroup_map_eq_one
    (h252 : OrientableLoopTheorem) (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hdim : Module.finrank ℝ E = 3)
    (hSc : IsConnected S.space) {U H T : Set E} (hU : IsOpen U) (hSU : S.space ⊆ U)
    (hH : IsPreconnected H) (hT : IsPreconnected T) (hHU : H ⊆ Uᶜ) (hTU : T ⊆ Uᶜ)
    (hsep : Separates S.space H T) (x : S.space) (g : FundamentalGroup S.space x)
    (hg : g ≠ 1) (hmap : FundamentalGroup.map
      (⟨Set.inclusion hSU, continuous_inclusion hSU⟩ : C(S.space, U)) x g = 1) :
    ∃ (P : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
      IsTwoSided P.space ∧ P.space ⊆ U ∧ Separates P.space H T ∧
      Homology.bettiOne P.space < Homology.bettiOne S.space := by
  obtain ⟨D, r, hr, hDU, hmeet, _, hnon⟩ :=
    hS.exists_essential_disk_in_neighborhood_of_fundamentalGroup_map_eq_one
      h252 S hdim hSc hU hSU x g hg hmap
  obtain ⟨N, W, D₀, D₁, _, ρ, r₀, r₁, hN, hNU, _, _, _, _, _, _, hwall, _, _, _,
    hρ, hzero, _, hr₀, hr₁, hdis, hfront, hmeet₀, hmeet₁, hbd₀, hbd₁⟩ :=
    hS.exists_compression_neighborhood_of_spanning_disk S hSc hdim hr hmeet hU hDU
  obtain ⟨P, hPfin, hP, hPc, hPo, hPt, hPsub, hPsep, hβ, _⟩ :=
    hS.exists_separating_component_bettiOne_lt_of_spanning_disk S hSc hdim
      hr hmeet hnon hρ hzero hN hwall hr₀ hr₁ hdis hfront hmeet₀ hmeet₁ hbd₀ hbd₁
      hH hT hsep (fun y hy hyN => hHU hy (hNU hyN))
      (fun y hy hyN => hTU hy (hNU hyN))
  have hremain : closure (S.space \ W) ⊆ U :=
    (closure_minimal sdiff_subset (isPolyhedron_space S).isClosed).trans hSU
  have hcaps : D₀ ∪ D₁ ⊆ U := by
    intro y hy
    apply hNU
    apply hN.isPolyhedron.isClosed.frontier_subset
    rw [hfront]
    exact hy.elim (fun h => Or.inl (Or.inr h)) Or.inr
  exact ⟨P, hPfin, hP, hPc, hPo, hPt,
    hPsub.trans (union_subset (union_subset hremain (subset_union_left.trans hcaps))
      (subset_union_right.trans hcaps)), hPsep, hβ⟩

theorem IsCombinatorialManifold.fundamentalGroup_map_injective_of_bettiOne_min
    (h252 : OrientableLoopTheorem) (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hdim : Module.finrank ℝ E = 3)
    (hSc : IsConnected S.space) {U H T : Set E} (hU : IsOpen U) (hSU : S.space ⊆ U)
    (hH : IsPreconnected H) (hT : IsPreconnected T) (hHU : H ⊆ Uᶜ) (hTU : T ⊆ Uᶜ)
    (hsep : Separates S.space H T)
    (hmin : ∀ (P : Geometry.SimplicialComplex ℝ E), P.faces.Finite →
      IsCombinatorialManifold 2 P → IsConnected P.space → P.space ⊆ U →
      Separates P.space H T → Homology.bettiOne S.space ≤ Homology.bettiOne P.space)
    (x : S.space) :
    Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hSU, continuous_inclusion hSU⟩ : C(S.space, U)) x) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  by_contra hne
  obtain ⟨P, hPfin, hP, hPc, _, _, hPU, hPsep, hβ⟩ :=
    hS.exists_separating_surface_bettiOne_lt_of_fundamentalGroup_map_eq_one
      h252 S hdim hSc hU hSU hH hT hHU hTU hsep x g hne hg
  exact (not_lt_of_ge (hmin P hPfin hP hPc hPU hPsep)) hβ
end

section
open Set


theorem IsToroidalShell.exists_connected_separating_surface_fundamentalGroup_map_injective
    (h252 : OrientableLoopTheorem) {Y T₀ T₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hY : IsToroidalShell Y T₀ T₁) :
    ∃ (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hSfin : S.faces.Finite),
      letI := hSfin.to_subtype
      IsCombinatorialManifold 2 S ∧ IsConnected S.space ∧ IsOrientable 2 S ∧
      IsTwoSided S.space ∧ Separates S.space T₀ T₁ ∧
      ∃ hSY : S.space ⊆ interior Y, ∀ x : S.space,
        Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion hSY, continuous_inclusion hSY⟩ : C(S.space, interior Y)) x) := by
  obtain ⟨S, hSfin, hS, hSc, hSo, hSt, hSY, hsep, hmin⟩ :=
    hY.exists_connected_separating_surface_bettiOne_min
  let _ : Finite S.faces := hSfin.to_subtype
  have havoid : T₀ ∪ T₁ ⊆ (interior Y)ᶜ := fun _ hx => (hY.frontier_eq.symm.subset hx).2
  refine ⟨S, hSfin, hS, hSc, hSo, hSt, hsep, hSY, ?_⟩
  intro x
  exact hS.fundamentalGroup_map_injective_of_bettiOne_min h252 S (by simp) hSc
    isOpen_interior hSY hY.isConnected_left.isPreconnected hY.isConnected_right.isPreconnected
    (subset_union_left.trans havoid) (subset_union_right.trans havoid) hsep
    (fun P hPfin hP hPc _ hPsep => hmin P hPfin hP hPc hPsep) x

theorem
    IsToroidalShell.exists_non_simply_connected_separating_surface_fundamentalGroup_map_injective
    (h252 : OrientableLoopTheorem) {Y T₀ T₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hY : IsToroidalShell Y T₀ T₁) :
    ∃ (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hSfin : S.faces.Finite),
      letI := hSfin.to_subtype
      IsCombinatorialManifold 2 S ∧ IsConnected S.space ∧ IsOrientable 2 S ∧
      IsTwoSided S.space ∧ Separates S.space T₀ T₁ ∧ ¬ SimplyConnectedSpace S.space ∧
      ∃ hSY : S.space ⊆ interior Y, ∀ x : S.space,
        Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion hSY, continuous_inclusion hSY⟩ : C(S.space, interior Y)) x) := by
  obtain ⟨S, hSfin, hS, hSc, hSo, hSt, hsep, hSY, hi⟩ :=
    hY.exists_connected_separating_surface_fundamentalGroup_map_injective h252
  let _ : Finite S.faces := hSfin.to_subtype
  exact ⟨S, hSfin, hS, hSc, hSo, hSt, hsep,
    hY.not_simplyConnectedSpace_of_separates S hS hSY hsep, hSY, hi⟩
end

section
variable {Y T₀ T₁ : Set (EuclideanSpace ℝ (Fin 3))}

theorem IsToroidalShell.bettiOne_eq_two_of_separates_of_fundamentalGroup_map_injective
    (hY : IsToroidalShell Y T₀ T₁)
    (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hSc : IsConnected S.space)
    (hSY : S.space ⊆ interior Y) (hsep : Separates S.space T₀ T₁) (x : S.space)
    (hi : Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hSY, continuous_inclusion hSY⟩ : C(S.space, interior Y)) x)) :
    Homology.bettiOne S.space = 2 := by
  let _ : PathConnectedSpace S.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace S hSc)
  obtain ⟨e⟩ := hY.nonempty_fundamentalGroup_interior_mulEquiv_intProd (Set.inclusion hSY x)
  let e' := e.trans (MulEquiv.prodMultiplicative ℤ ℤ).symm
  let f := e'.toMonoidHom.comp (FundamentalGroup.map
    (⟨Set.inclusion hSY, continuous_inclusion hSY⟩ : C(S.space, interior Y)) x)
  have hle := fieldSingularHomology_one_finrank_le_of_fundamentalGroup_injective
    (k := ℚ) x f (e'.injective.comp hi)
  change Homology.bettiOne S.space ≤ Module.finrank ℤ (ℤ × ℤ) at hle
  have hle₂ : Homology.bettiOne S.space ≤ 2 := by simpa using hle
  have ho := hS.isOrientable_of_finrank_eq_three S (by simp) hSc
  have hpos := hS.bettiOne_pos_of_isOrientable_of_eulerChar_ne_two S hSc ho
    (fun hχ => hY.not_separates_of_isPLSphere
      (hS.isPLSphere_two_of_faceEulerChar_eq_two S hSc hχ) hSY hsep)
  obtain ⟨m, hm⟩ := hS.even_bettiOne_of_finrank_eq_three S (by simp) hSc
  omega

theorem IsToroidalShell.eulerChar_eq_zero_of_separates_of_fundamentalGroup_map_injective
    (hY : IsToroidalShell Y T₀ T₁)
    (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hSc : IsConnected S.space)
    (hSY : S.space ⊆ interior Y) (hsep : Separates S.space T₀ T₁) (x : S.space)
    (hi : Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hSY, continuous_inclusion hSY⟩ : C(S.space, interior Y)) x)) :
    eulerChar S = 0 := by
  rw [hS.eulerChar_eq_two_sub_bettiOne_of_isOrientable S hSc
    (hS.isOrientable_of_finrank_eq_three S (by simp) hSc),
    hY.bettiOne_eq_two_of_separates_of_fundamentalGroup_map_injective S hS hSc hSY hsep x hi]
  norm_num

theorem IsToroidalShell.exists_separating_surface_bettiOne_eq_two
    (h252 : OrientableLoopTheorem) (hY : IsToroidalShell Y T₀ T₁) :
    ∃ (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hSfin : S.faces.Finite),
      letI := hSfin.to_subtype
      IsCombinatorialManifold 2 S ∧ IsConnected S.space ∧ IsOrientable 2 S ∧
      IsTwoSided S.space ∧ Separates S.space T₀ T₁ ∧ ¬ SimplyConnectedSpace S.space ∧
      Homology.bettiOne S.space = 2 ∧ eulerChar S = 0 ∧
      ∃ hSY : S.space ⊆ interior Y, ∀ x : S.space,
        Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion hSY, continuous_inclusion hSY⟩ : C(S.space, interior Y)) x) := by
  obtain ⟨S, hSfin, hS, hSc, ho, ht, hsep, hn, hSY, hi⟩ :=
    hY.exists_non_simply_connected_separating_surface_fundamentalGroup_map_injective h252
  let _ : Finite S.faces := hSfin.to_subtype
  obtain ⟨x, hx⟩ := hSc.nonempty
  have hb := hY.bettiOne_eq_two_of_separates_of_fundamentalGroup_map_injective
    S hS hSc hSY hsep ⟨x, hx⟩ (hi ⟨x, hx⟩)
  have hχ := hY.eulerChar_eq_zero_of_separates_of_fundamentalGroup_map_injective
    S hS hSc hSY hsep ⟨x, hx⟩ (hi ⟨x, hx⟩)
  exact ⟨S, hSfin, hS, hSc, ho, ht, hsep, hn, hb, hχ, hSY, hi⟩
end

section
open Set Topology
open scoped ContinuousMap


private theorem isCompact_of_isTopologicalSolidTorus
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsTopologicalSolidTorus S) : IsCompact S := by
  obtain ⟨φ⟩ := hS
  have : CompactSpace S := φ.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

private theorem isConnected_of_isTopologicalSolidTorus
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsTopologicalSolidTorus S) : IsConnected S := by
  obtain ⟨φ⟩ := hS
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank', finrank_euclideanSpace_fin]
    norm_num
  have hD : PathConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  have hC : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
  have : PathConnectedSpace S := φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  have : ConnectedSpace S := inferInstance
  have hrange : range (Subtype.val : S → EuclideanSpace ℝ (Fin 3)) = S := Subtype.range_val
  rw [← hrange]
  exact isConnected_range continuous_subtype_val

theorem subset_interior_of_nested_tori
    {S₁ S₂ T : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁ : IsTopologicalSolidTorus S₁) (hS₂ : IsTopologicalSolidTorus S₂)
    (h₁₂ : S₁ ⊆ interior S₂)
    (hshell : IsToroidalShell (closure (S₂ \ S₁)) (frontier S₁) (frontier S₂))
    (hT : T ⊆ interior (closure (S₂ \ S₁))) (hsep : Separates T (frontier S₁) (frontier S₂))
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hfront : frontier R.space = T)
    (hint : IsConnected (interior R.space)) (hext : IsConnected R.spaceᶜ) :
    S₁ ⊆ interior R.space ∧ R.space ⊆ interior S₂ := by
  have hRpoly : IsPolyhedron R.space := isPolyhedron_space R
  have hRcomp : IsCompact R.space := hRpoly.isCompact
  have hRclosed : IsClosed R.space := hRpoly.isClosed
  have hS₁comp : IsCompact S₁ := isCompact_of_isTopologicalSolidTorus hS₁
  have hS₁closed : IsClosed S₁ := hS₁comp.isClosed
  have hS₁conn : IsConnected S₁ := isConnected_of_isTopologicalSolidTorus hS₁
  have hS₂comp : IsCompact S₂ := isCompact_of_isTopologicalSolidTorus hS₂
  have hS₂closed : IsClosed S₂ := hS₂comp.isClosed
  have hdisj : Disjoint (interior R.space) R.spaceᶜ :=
    disjoint_compl_right.mono interior_subset subset_rfl
  have hTc : Tᶜ = interior R.space ∪ R.spaceᶜ := by
    rw [← hfront, compl_frontier_eq_union_interior, hRclosed.isOpen_compl.interior_eq]
  have subset_W_or_X {A : Set (EuclideanSpace ℝ (Fin 3))} (hAc : IsConnected A) (hAT : A ⊆ Tᶜ) :
      A ⊆ interior R.space ∨ A ⊆ R.spaceᶜ := by
    by_cases h : (A ∩ interior R.space).Nonempty
    · exact Or.inl (hAc.isPreconnected.subset_left_of_subset_union
        isOpen_interior hRclosed.isOpen_compl hdisj (hAT.trans hTc.subset) h)
    · refine Or.inr fun x hx => ?_
      rcases hTc.subset (hAT hx) with hxW | hxX
      · exact False.elim (h ⟨x, hx, hxW⟩)
      · exact hxX
  have hF₁_conn : IsConnected (frontier S₁) := hshell.isConnected_left
  have hF₂_conn : IsConnected (frontier S₂) := hshell.isConnected_right
  have hF₁_sub : frontier S₁ ⊆ Tᶜ := hsep.left_subset_compl
  have hF₂_sub : frontier S₂ ⊆ Tᶜ := hsep.right_subset_compl
  have hF₁_case := subset_W_or_X hF₁_conn hF₁_sub
  have hF₂_case := subset_W_or_X hF₂_conn hF₂_sub
  have not_both_W (h1 : frontier S₁ ⊆ interior R.space) (h2 : frontier S₂ ⊆ interior R.space) :
      False := by
    obtain ⟨x, hx⟩ := hF₁_conn.nonempty
    obtain ⟨y, hy⟩ := hF₂_conn.nonempty
    have hxW : x ∈ interior R.space := h1 hx
    have hyW : y ∈ interior R.space := h2 hy
    have hWsub : interior R.space ⊆ connectedComponentIn Tᶜ x :=
      hint.isPreconnected.subset_connectedComponentIn hxW
        (subset_union_left.trans hTc.symm.subset)
    exact hsep.not_mem_connectedComponentIn hx hy (hWsub hyW)
  have not_both_X (h1 : frontier S₁ ⊆ R.spaceᶜ) (h2 : frontier S₂ ⊆ R.spaceᶜ) :
      False := by
    obtain ⟨x, hx⟩ := hF₁_conn.nonempty
    obtain ⟨y, hy⟩ := hF₂_conn.nonempty
    have hxX : x ∈ R.spaceᶜ := h1 hx
    have hyX : y ∈ R.spaceᶜ := h2 hy
    have hXsub : R.spaceᶜ ⊆ connectedComponentIn Tᶜ x :=
      hext.isPreconnected.subset_connectedComponentIn hxX
        (subset_union_right.trans hTc.symm.subset)
    exact hsep.not_mem_connectedComponentIn hx hy (hXsub hyX)
  have not_swap (h1 : frontier S₁ ⊆ R.spaceᶜ) (h2 : frontier S₂ ⊆ interior R.space) :
      False := by
    have hsepS₂ : Separates (frontier S₂) (interior S₂) S₂ᶜ :=
      separates_frontier subset_rfl (by rw [hS₂closed.isOpen_compl.interior_eq])
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))).mp
      (hRcomp.union hS₂comp).isBounded
    let p : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (max r 0 + 1)
    have hdist : dist p 0 = max r 0 + 1 := by
      rw [dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg]
      linarith [le_max_right r 0]
    have hp_not : p ∉ Metric.closedBall 0 r := by
      rw [Metric.mem_closedBall, hdist]
      linarith [le_max_left r 0]
    have hpX : p ∈ R.spaceᶜ := fun hpR => hp_not (hr (Or.inl hpR))
    have hpS₂c : p ∈ S₂ᶜ := fun hpS => hp_not (hr (Or.inr hpS))
    have hmeetK : (S₂ᶜ ∩ R.spaceᶜ).Nonempty := ⟨p, hpS₂c, hpX⟩
    obtain ⟨x, hx⟩ := hF₁_conn.nonempty
    have hxint : x ∈ interior S₂ := h₁₂ (hS₁closed.frontier_subset hx)
    have hmeetH : (interior S₂ ∩ R.spaceᶜ).Nonempty := ⟨x, hxint, h1 hx⟩
    have hmeet : (frontier S₂ ∩ R.spaceᶜ).Nonempty :=
      hsepS₂.inter_nonempty_of_isPreconnected hext.isPreconnected hmeetH hmeetK
    obtain ⟨y, hyF₂, hyX⟩ := hmeet
    exact hyX (interior_subset (h2 hyF₂))
  have hF₁W : frontier S₁ ⊆ interior R.space := by
    rcases hF₁_case with h1 | h1
    · exact h1
    · rcases hF₂_case with h2 | h2
      · exact False.elim (not_swap h1 h2)
      · exact False.elim (not_both_X h1 h2)
  have hF₂X : frontier S₂ ⊆ R.spaceᶜ := by
    rcases hF₂_case with h2 | h2
    · rcases hF₁_case with h1 | h1
      · exact False.elim (not_both_W h1 h2)
      · exact False.elim (not_swap h1 h2)
    · exact h2
  have hdisj1 : Disjoint (interior S₁) (S₂ \ S₁) :=
    disjoint_left.mpr fun x hx ⟨_, hx₂⟩ => hx₂ (interior_subset hx)
  have hdisj2 : Disjoint (interior S₁) (closure (S₂ \ S₁)) :=
    hdisj1.closure_right isOpen_interior
  have hdisjT : Disjoint (interior S₁) T :=
    hdisj2.mono_right (hT.trans interior_subset)
  have hS₁T : Disjoint S₁ T := by
    rw [← hS₁closed.closure_eq, closure_eq_interior_union_frontier, disjoint_union_left]
    exact ⟨hdisjT, disjoint_left.mpr fun x hx hxT => hsep.left_subset_compl hx hxT⟩
  have hS₁_sub_Tc : S₁ ⊆ Tᶜ := disjoint_left.mp hS₁T
  have hS₁W : S₁ ⊆ interior R.space := by
    obtain ⟨x, hx⟩ := hF₁_conn.nonempty
    have hxS₁ : x ∈ S₁ := hS₁closed.frontier_subset hx
    have hxW : x ∈ interior R.space := hF₁W hx
    exact hS₁conn.isPreconnected.subset_left_of_subset_union
      isOpen_interior hRclosed.isOpen_compl hdisj (hS₁_sub_Tc.trans hTc.subset) ⟨x, hxS₁, hxW⟩
  have hT_S₂ : T ⊆ interior S₂ := by
    have hsub : S₂ \ S₁ ⊆ S₂ := sdiff_subset
    have hcl : closure (S₂ \ S₁) ⊆ S₂ :=
      closure_minimal hsub hS₂closed
    exact hT.trans (interior_mono hcl)
  have hW_S₂ : interior R.space ⊆ interior S₂ := by
    have hsepS₂ : Separates (frontier S₂) (interior S₂) S₂ᶜ :=
      separates_frontier subset_rfl (by rw [hS₂closed.isOpen_compl.interior_eq])
    by_contra hn
    have hmeetK : (S₂ᶜ ∩ interior R.space).Nonempty := by
      obtain ⟨x, hxW, hxS₂⟩ := not_subset.mp hn
      by_cases hx : x ∈ S₂
      · have hx_front : x ∈ frontier S₂ := by
          refine ⟨subset_closure hx, ?_⟩
          intro hx_int
          exact hxS₂ hx_int
        have hxX : x ∈ R.spaceᶜ := hF₂X hx_front
        exact False.elim ((disjoint_left.mp hdisj hxW) hxX)
      · exact ⟨x, hx, hxW⟩
    obtain ⟨x, hx⟩ := hF₁_conn.nonempty
    have hxint : x ∈ interior S₂ := h₁₂ (hS₁closed.frontier_subset hx)
    have hmeetH : (interior S₂ ∩ interior R.space).Nonempty := ⟨x, hxint, hF₁W hx⟩
    have hmeet : (frontier S₂ ∩ interior R.space).Nonempty :=
      hsepS₂.inter_nonempty_of_isPreconnected hint.isPreconnected hmeetH hmeetK
    obtain ⟨y, hyF₂, hyW⟩ := hmeet
    exact (disjoint_left.mp hdisj hyW) (hF₂X hyF₂)
  have hR_S₂ : R.space ⊆ interior S₂ := by
    rw [← hRclosed.closure_eq, closure_eq_interior_union_frontier, hfront]
    exact union_subset hW_S₂ hT_S₂
  exact ⟨hS₁W, hR_S₂⟩

private noncomputable def circleModelHomeomorph :
    Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ)
  refine
    { toFun := fun z =>
        ⟨e z, by
          apply mem_sphere_zero_iff_norm.mpr
          rw [e.norm_map]
          exact Circle.norm_coe z⟩
      invFun := fun y =>
        ⟨e.symm y, by
          change e.symm (y : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere (0 : ℂ) 1
          apply mem_sphere_zero_iff_norm.mpr
          rw [e.symm.norm_map]
          exact mem_sphere_zero_iff_norm.mp y.property⟩
      left_inv := by
        intro z
        apply Subtype.ext
        exact e.symm_apply_apply z
      right_inv := by
        intro y
        apply Subtype.ext
        exact e.apply_symm_apply y
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

private noncomputable def fundamentalGroupSolidTorusEquivInt
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsTopologicalSolidTorus S) (x : S) :
    FundamentalGroup S x ≃* Multiplicative ℤ := by
  let φ : S ≃ₜ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := Classical.choice hS
  let p : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨0, by simp⟩
  let e₁ : S ≃ₕ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := φ.toHomotopyEquiv
  let e₂ : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₕ
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (Homeomorph.prodComm _ _).toHomotopyEquiv
  let e₃ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₕ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    DifferentialGeometry.Topology.Homotopy.HomotopyEquiv.productConvex _
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) p
  let e₄ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₕ Circle :=
    circleModelHomeomorph.symm.toHomotopyEquiv
  let e := e₁.trans (e₂.trans (e₃.trans e₄))
  let q : Path (e x) (1 : Circle) := PathConnectedSpace.somePath _ _
  exact
    (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
        e x (e x) rfl).trans
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).trans
        DifferentialGeometry.Topology.fundamentalGroupCircleEquivInt)

theorem not_nullhomotopic_inclusion_of_nested_tori
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁ : IsTopologicalSolidTorus S₁) (hS₂ : IsTopologicalSolidTorus S₂)
    (h₁₂ : S₁ ⊆ interior S₂)
    (hshell : IsToroidalShell (closure (S₂ \ S₁)) (frontier S₁) (frontier S₂)) :
    ¬ (⟨Set.inclusion (h₁₂.trans interior_subset), continuous_inclusion _⟩ :
      C(S₁, S₂)).Nullhomotopic := by
  intro hnull
  have hclosed₁ : IsClosed S₁ := (isCompact_of_isTopologicalSolidTorus hS₁).isClosed
  have hclosed₂ : IsClosed S₂ := (isCompact_of_isTopologicalSolidTorus hS₂).isClosed
  let i₁₂ : C(S₁, S₂) :=
    ⟨Set.inclusion (h₁₂.trans interior_subset), continuous_inclusion _⟩
  obtain ⟨φ, hfront, _⟩ := hshell
  obtain ⟨eShell, heShell⟩ :=
    DifferentialGeometry.Topology.homotopyEquiv_inclusion_of_isShell
      hclosed₁ hclosed₂ h₁₂ φ hfront
  obtain ⟨x⟩ := (isConnected_of_isTopologicalSolidTorus hS₁).nonempty.to_subtype
  have hi₁₂ : Function.Injective (FundamentalGroup.map i₁₂ x) :=
    (DifferentialGeometry.Topology.bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eShell i₁₂ heShell x).1
  let eGroup : FundamentalGroup S₁ x ≃* Multiplicative ℤ :=
    fundamentalGroupSolidTorusEquivInt hS₁ x
  let g : FundamentalGroup S₁ x := eGroup.symm (Multiplicative.ofAdd 1)
  have hg1 : g ≠ 1 := by
    intro hg
    have heq : eGroup g = 1 := by rw [hg, map_one]
    rw [eGroup.apply_symm_apply] at heq
    have h1 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective (heq.trans ofAdd_zero.symm)
    exact one_ne_zero h1
  have hmap : FundamentalGroup.map i₁₂ x g = 1 :=
    fundamentalGroup_map_eq_one_of_nullhomotopic i₁₂ hnull x g
  have hg_one : g = 1 := by
    apply hi₁₂
    rw [hmap, map_one]
  exact hg1 hg_one
end


theorem toroidal_shell_contains_separating_pl_torus_of_orientable_loop_theorem (h252 : OrientableLoopTheorem) : ToroidalShellContainsSeparatingPLTorus := by
  intro Y T₀ T₁ hY
  obtain ⟨L, hLfin, hL, hLc, hLo, -, hsep, -, -, hχ, hLY, -⟩ :=
    hY.exists_separating_surface_bettiOne_eq_two h252
  let _ : Finite L.faces := hLfin.to_subtype
  exact ⟨L.space, ⟨isPolyhedron_space L,
    hL.nonempty_homeomorph_torus_of_isOrientable_of_eulerChar_eq_zero L hLc hLo hχ⟩,
    hLY, hsep⟩

theorem nested_solid_tori_contain_cylindrical_solid_torus_of_toroidal_shell (h306 : ToroidalShellContainsSeparatingPLTorus) (h252 : OrientableLoopTheorem) : NestedSolidToriContainCylindricalSolidTorus := by
  classical
  intro S₁ S₂ hS₁ hS₂ h₁₂ hshell
  obtain ⟨T, hT, hTshell, hsep⟩ := h306 _ _ _ hshell
  obtain ⟨L, hLfin, hL, hLc, hLT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite L.faces := hLfin.to_subtype
  subst T
  obtain ⟨R, hRfin, hR, -, hfront, hreg, hint, hext⟩ :=
    hL.exists_isCombinatorialManifoldWithBoundary_boundaryComplex L (by simp) hLc
  let _ : Finite R.faces := hRfin.to_subtype
  obtain ⟨h₁R, hR₂⟩ := subset_interior_of_nested_tori hS₁ hS₂ h₁₂ hshell hTshell hsep
    R hfront hint hext
  have hS₂compact : IsCompact S₂ := by
    obtain ⟨e⟩ := hS₂
    let _ : CompactSpace S₂ := e.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hT₂ : L.space ⊆ interior S₂ :=
    hTshell.trans (interior_mono (closure_minimal sdiff_subset hS₂compact.isClosed))
  obtain ⟨x, g, hg, hnull⟩ :=
    hT.exists_nontrivial_fundamentalGroup_kernel_in_solidTorus hS₂ hT₂
  obtain ⟨D, r, hr, hD₂, hmeet, hboundary, hess⟩ :=
    IsCombinatorialManifold.exists_essential_disk_in_neighborhood_of_fundamentalGroup_map_eq_one
      h252 L hL (by simp) hLc isOpen_interior hT₂ x g hg hnull
  have hmeetR : D ∩ frontier R.space = r '' stdSimplexBoundary 2 := by
    rwa [hfront]
  have hessR : ∃ hJ : r '' stdSimplexBoundary 2 ⊆ frontier R.space,
      ¬ (⟨Set.inclusion hJ, continuous_inclusion hJ⟩ :
        C(r '' stdSimplexBoundary 2, frontier R.space)).Nullhomotopic := by
    rw [hfront]
    exact ⟨hboundary, hess⟩
  have htorusR : IsPLTorus (frontier R.space) := hfront.symm ▸ hT
  have hside : D \ r '' stdSimplexBoundary 2 ⊆ interior R.space ∨
      D \ r '' stdSimplexBoundary 2 ⊆ R.spaceᶜ := by
    apply hr.isConnected_sdiff_image_stdSimplexBoundary.isPreconnected.subset_or_subset
      isOpen_interior (isPolyhedron_space R).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset)
    intro y hy
    by_cases hyR : y ∈ R.space
    · exact Or.inl ((mem_interior_iff_notMem_frontier hyR).mpr
        (fun hyfront => hy.2 (hmeetR.subset ⟨hy.1, hyfront⟩)))
    · exact Or.inr hyR
  rcases hside with hDin | hDout
  · have hDR : D ⊆ R.space := by
      intro y hy
      by_cases hybd : y ∈ r '' stdSimplexBoundary 2
      · exact (isPolyhedron_space R).isClosed.frontier_subset
          (hmeetR.symm.subset hybd).2
      · exact interior_subset (hDin ⟨hy, hybd⟩)
    obtain ⟨A, B, hAfin, hBfin, hA, hB, hunion, D₀, D₁, hD₀, hD₁, hdis,
      hD₀A, hD₁A, hD₀B, hD₁B, hinter⟩ :=
      exists_ball_pair_of_interior_essential_disk R hR htorusR hr hDR hmeetR hessR
    let _ : Finite A.faces := hAfin.to_subtype
    let _ : Finite B.faces := hBfin.to_subtype
    have hfrontA := frontier_space_eq_boundaryComplex_space_of_finrank
      (d := Classical.decEq _) (by simp) A hA.isCombinatorialManifoldWithBoundary
    have hfrontB := frontier_space_eq_boundaryComplex_space_of_finrank
      (d := Classical.decEq _) (by simp) B hB.isCombinatorialManifoldWithBoundary
    rw [hfrontA] at hD₀A hD₁A
    rw [hfrontB] at hD₀B hD₁B
    obtain ⟨g₀, hg₀⟩ := hD₀
    obtain ⟨f, hf, -⟩ := exists_cylindricalDiagram_of_ball_pair (isPLBall_stdSimplex 2)
      A B hA hB hD₁ hdis hD₀A hD₁A hD₀B hD₁B hinter hg₀
    exact ⟨R.space, ⟨f, hunion ▸ hf⟩, h₁R, hR₂⟩
  · obtain ⟨B, hB, hRB, hB₂⟩ := exists_isPLBall_superset_of_exterior_compression
      R hR htorusR isOpen_interior hR₂ hr hD₂ hmeetR hessR hDout
    have h₁B : S₁ ⊆ B :=
      (h₁R.trans interior_subset).trans (hRB.trans interior_subset)
    let i : C(S₁, B) := ⟨Set.inclusion h₁B, continuous_inclusion h₁B⟩
    let j : C(B, S₂) :=
      ⟨Set.inclusion (hB₂.trans interior_subset), continuous_inclusion _⟩
    let _ := hB.contractibleSpace
    have hnull : (j.comp i).Nullhomotopic :=
      ((id_nullhomotopic B).comp_right j).comp_left i
    have heq : j.comp i = (⟨Set.inclusion (h₁₂.trans interior_subset),
        continuous_inclusion _⟩ : C(S₁, S₂)) := by
      ext y
      rfl
    rw [heq] at hnull
    exact (not_nullhomotopic_inclusion_of_nested_tori hS₁ hS₂ h₁₂ hshell hnull).elim

theorem nested_solid_tori_contain_cylindrical_solid_torus_of_orientable_loop_theorem (h252 : OrientableLoopTheorem) : NestedSolidToriContainCylindricalSolidTorus := by
  exact nested_solid_tori_contain_cylindrical_solid_torus_of_toroidal_shell (toroidal_shell_contains_separating_pl_torus_of_orientable_loop_theorem h252) h252

theorem toroidal_shell_contains_separating_pl_torus : ToroidalShellContainsSeparatingPLTorus :=
  toroidal_shell_contains_separating_pl_torus_of_orientable_loop_theorem orientable_loop_theorem

theorem nested_solid_tori_contain_cylindrical_solid_torus : NestedSolidToriContainCylindricalSolidTorus :=
  nested_solid_tori_contain_cylindrical_solid_torus_of_orientable_loop_theorem orientable_loop_theorem

end DifferentialGeometry.Topology.PiecewiseLinear
