/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
public import DifferentialGeometry.Topology.Connected.CollaredCover
public import DifferentialGeometry.Topology.Homology.Algebra.PrimitiveSummand
public import DifferentialGeometry.Topology.Homology.MayerVietorisGeneration
public import DifferentialGeometry.Topology.Manifold.Boundary.InteriorHomology
public import Mathlib.Topology.Homotopy.Equiv
public import DifferentialGeometry.Topology.VanKampen.BoundaryCollarInjection
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBoundaryTopology
public import DifferentialGeometry.Topology.Homology.FirstHomologyProduct
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereTopHomology
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import DifferentialGeometry.Topology.Simplex.NormedBall
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereHomologyTopology
public import DifferentialGeometry.Topology.ThreeManifold.TorusCurve
public import DifferentialGeometry.Topology.PiecewiseLinear.SolidTorusComplementHomology

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {e : B → X} (c : TwoSidedCollar e)

theorem toFun_notMem_of_base_notMem {G : Set X} (hG : G ⊆ Set.range e)
    (p : (e ⁻¹' Gᶜ) × ℝ) : c.toFun (p.1.val, p.2) ∉ G := by
  intro hp
  obtain ⟨b, hb⟩ := hG hp
  have h := c.isOpenEmbedding_toFun.injective ((c.zero_eq b).trans hb)
  have he : b = p.1.val := congrArg Prod.fst h
  apply p.1.property
  rw [← he]
  exact hb.symm ▸ hp

def complementRestriction {G : Set X} (hGc : IsClosed G) (hG : G ⊆ Set.range e) :
    TwoSidedCollar (fun b : e ⁻¹' Gᶜ => (⟨e b.val, b.property⟩ : (Gᶜ : Set X))) where
  toFun p := ⟨c.toFun (p.1.val, p.2), c.toFun_notMem_of_base_notMem hG p⟩
  isOpenEmbedding_toFun := by
    have hbase := (hGc.isOpen_compl.preimage c.continuous_e).isOpenEmbedding_subtypeVal
    have hp := c.isOpenEmbedding_toFun.comp (hbase.prodMap .id)
    exact .of_isEmbedding_isOpenMap
      (hp.isEmbedding.codRestrict Gᶜ (c.toFun_notMem_of_base_notMem hG))
      (hp.isOpenMap.codRestrict (c.toFun_notMem_of_base_notMem hG))
  zero_eq b := Subtype.ext (c.zero_eq b.val)

theorem complementRestriction_toFun {G : Set X} (hGc : IsClosed G)
    (hG : G ⊆ Set.range e) (p : (e ⁻¹' Gᶜ) × ℝ) :
    ((c.complementRestriction hGc hG).toFun p : X) = c.toFun (p.1.val, p.2) := rfl

include c in
theorem exists_open_cover_of_deleted_closed_cover {P Q G : Set X}
    (hGc : IsClosed G) (hG : G ⊆ Set.range e) [ConnectedSpace (e ⁻¹' Gᶜ)]
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q) :
    ∃ d : TwoSidedCollar (fun b : e ⁻¹' Gᶜ =>
      (⟨e b.val, b.property⟩ : (Gᶜ : Set X))),
      (∀ p, d.toFun p ∈ Subtype.val ⁻¹' P ↔ p.2 ≤ 0) ∧
      (∀ p, d.reverse.toFun p ∈ Subtype.val ⁻¹' Q ↔ p.2 ≤ 0) ∧
      d.domainNeighborhood (Subtype.val ⁻¹' P) ∪
        d.reverse.domainNeighborhood (Subtype.val ⁻¹' Q) = univ ∧
      d.domainNeighborhood (Subtype.val ⁻¹' P) ∩
        d.reverse.domainNeighborhood (Subtype.val ⁻¹' Q) = d.range := by
  have hco := hGc.isOpen_compl.isOpenEmbedding_subtypeVal
  have hcover' : ((↑) : (Gᶜ : Set X) → X) ⁻¹' P ∪ Subtype.val ⁻¹' Q = univ := by
    rw [← preimage_union, hcover, preimage_univ]
  have hmeet' : ((↑) : (Gᶜ : Set X) → X) ⁻¹' P ∩ Subtype.val ⁻¹' Q =
      Set.range (fun b : e ⁻¹' Gᶜ => (⟨e b.val, b.property⟩ : (Gᶜ : Set X))) := by
    rw [← preimage_inter, hmeet]
    ext x
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨⟨b, show e b ∈ Gᶜ from hb.symm ▸ x.property⟩, Subtype.ext hb⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b.val, rfl⟩
  have hPcl' : closure (((↑) : (Gᶜ : Set X) → X) ⁻¹' P \ Subtype.val ⁻¹' Q) =
      Subtype.val ⁻¹' P := by
    rw [← preimage_sdiff, ← hco.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val, hPcl]
  have hQcl' : closure (((↑) : (Gᶜ : Set X) → X) ⁻¹' Q \ Subtype.val ⁻¹' P) =
      Subtype.val ⁻¹' Q := by
    rw [← preimage_sdiff, ← hco.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val, hQcl]
  obtain ⟨d, _, hdP, hdQ, hU, hI⟩ :=
    (c.complementRestriction hGc hG).exists_open_cover_of_closed_cover
      hcover' hmeet' hPcl' hQcl'
  exact ⟨d, hdP, hdQ, hU, hI⟩

end DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar

end

section

open Set

namespace DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
  {e : B → X} (c : TwoSidedCollar e)

include c in
theorem exists_integralFirstHomology_sum_of_collared_closed_cover [PathConnectedSpace B]
    {P Q : Set X} (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (a : integralSingularHomology 1 X) :
    ∃ p : integralSingularHomology 1 P, ∃ q : integralSingularHomology 1 Q,
      integralSingularHomologyMap 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X)) p +
        integralSingularHomologyMap 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, X)) q = a := by
  have hP : IsClosed P := hPcl ▸ isClosed_closure
  have hQ : IsClosed Q := hQcl ▸ isClosed_closure
  have hPf : frontier P = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hcover hPcl hQcl).trans hmeet
  have hQf : frontier Q = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq ((union_comm Q P).trans hcover) hQcl hPcl).trans
      ((inter_comm Q P).trans hmeet)
  obtain ⟨d, _, hdP, hdQ, hU, hI⟩ :=
    c.exists_open_cover_of_closed_cover hcover hmeet hPcl hQcl
  let U := d.domainNeighborhood P
  let V := d.reverse.domainNeighborhood Q
  let h := d.homeomorphRange.trans (Homeomorph.setCongr hI.symm)
  let _ : PathConnectedSpace (U ∩ V : Set X) :=
    h.surjective.pathConnectedSpace h.continuous
  obtain ⟨u, v, huv⟩ := exists_integralFirstHomology_sum_of_open_cover
    (d.isOpen_domainNeighborhood P) (d.reverse.isOpen_domainNeighborhood Q) hU a
  obtain ⟨p, hp⟩ :=
    (integralSingularHomologyHomotopyEquiv 1 (d.domainHomotopyEquiv hP hPf.subset hdP)).surjective u
  obtain ⟨q, hq⟩ :=
    (integralSingularHomologyHomotopyEquiv 1
      (d.reverse.domainHomotopyEquiv hQ hQf.subset hdQ)).surjective v
  refine ⟨p, q, ?_⟩
  have hp' : integralSingularHomologyMap 1 (d.domainInclusion hP hPf.subset) p = u := hp
  have hq' : integralSingularHomologyMap 1 (d.reverse.domainInclusion hQ hQf.subset) q = v := hq
  rw [← hp', ← hq'] at huv
  have hPmap : (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X)) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp
        (d.domainInclusion hP hPf.subset) := rfl
  have hQmap : (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, X)) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)).comp
        (d.reverse.domainInclusion hQ hQf.subset) := rfl
  simpa only [hPmap, hQmap, integralSingularHomologyMap_comp, LinearMap.comp_apply] using huv

include c in
theorem exists_integralFirstHomology_sum_of_deleted_collared_cover {P Q G : Set X}
    (hGc : IsClosed G) (hG : G ⊆ Set.range e) [PathConnectedSpace (e ⁻¹' Gᶜ)]
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (a : integralSingularHomology 1 (Gᶜ : Set X)) :
    ∃ p : integralSingularHomology 1 (((↑) : (Gᶜ : Set X) → X) ⁻¹' P),
      ∃ q : integralSingularHomology 1 (((↑) : (Gᶜ : Set X) → X) ⁻¹' Q),
        integralSingularHomologyMap 1 (⟨Subtype.val, continuous_subtype_val⟩ :
          C(((↑) : (Gᶜ : Set X) → X) ⁻¹' P, (Gᶜ : Set X))) p +
        integralSingularHomologyMap 1 (⟨Subtype.val, continuous_subtype_val⟩ :
          C(((↑) : (Gᶜ : Set X) → X) ⁻¹' Q, (Gᶜ : Set X))) q = a := by
  have hco := hGc.isOpen_compl.isOpenEmbedding_subtypeVal
  have hcover' : ((↑) : (Gᶜ : Set X) → X) ⁻¹' P ∪ Subtype.val ⁻¹' Q = univ := by
    rw [← preimage_union, hcover, preimage_univ]
  have hmeet' : ((↑) : (Gᶜ : Set X) → X) ⁻¹' P ∩ Subtype.val ⁻¹' Q =
      Set.range (fun b : e ⁻¹' Gᶜ => (⟨e b.val, b.property⟩ : (Gᶜ : Set X))) := by
    rw [← preimage_inter, hmeet]
    ext x
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨⟨b, show e b ∈ Gᶜ from hb.symm ▸ x.property⟩, Subtype.ext hb⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b.val, rfl⟩
  have hPcl' : closure (((↑) : (Gᶜ : Set X) → X) ⁻¹' P \ Subtype.val ⁻¹' Q) =
      Subtype.val ⁻¹' P := by
    rw [← preimage_sdiff, ← hco.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val, hPcl]
  have hQcl' : closure (((↑) : (Gᶜ : Set X) → X) ⁻¹' Q \ Subtype.val ⁻¹' P) =
      Subtype.val ⁻¹' Q := by
    rw [← preimage_sdiff, ← hco.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val, hQcl]
  exact (c.complementRestriction hGc hG).exists_integralFirstHomology_sum_of_collared_closed_cover
    hcover' hmeet' hPcl' hQcl' a

end DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCombinatorialSolidTorus.bijective_integralSingularHomologyMap_of_interior_subset
    {S A : Set E3} (hS : IsCombinatorialSolidTorus S) (n : ℕ)
    (hAi : interior S ⊆ A) (hAS : A ⊆ S) :
    Function.Bijective (integralSingularHomologyMap n
      (⟨inclusion hAS, continuous_inclusion hAS⟩ : C(A, S))) := by
  let _ : CompactSpace (frontier S) := isCompact_iff_compactSpace.mp
    (hS.isPolyhedron.isCompact.of_isClosed_subset isClosed_frontier
      hS.isPolyhedron.isClosed.frontier_subset)
  obtain ⟨c, _, _, _, _, hside, _⟩ := hS.exists_collared_exterior_cover
  have hfront : frontier S ⊆ Set.range (Subtype.val : frontier S → E3) := by
    rw [Subtype.range_coe]
  exact DifferentialGeometry.Topology.bijective_integralSingularHomologyMap_of_twoSidedCollar
    c hfront hside hAi hAS n

theorem IsCombinatorialSolidTorus.bijective_integralSingularHomologyMap_of_exterior_subset
    {S A : Set E3} (hS : IsCombinatorialSolidTorus S) (n : ℕ)
    (hAi : Sᶜ ⊆ A) (hAS : A ⊆ (interior S)ᶜ) :
    Function.Bijective (integralSingularHomologyMap n
      (⟨inclusion hAS, continuous_inclusion hAS⟩ : C(A, ((interior S)ᶜ : Set E3)))) := by
  let _ : CompactSpace (frontier S) := isCompact_iff_compactSpace.mp
    (hS.isPolyhedron.isCompact.of_isClosed_subset isClosed_frontier
      hS.isPolyhedron.isClosed.frontier_subset)
  obtain ⟨c, hcover, hmeet, hScl, hEcl, _, hside⟩ := hS.exists_collared_exterior_cover
  have hcover' := (union_comm (interior S)ᶜ S).trans hcover
  have hfront : frontier (interior S)ᶜ ⊆ Set.range (Subtype.val : frontier S → E3) := by
    rw [Subtype.range_coe]
    exact ((frontier_eq_inter_of_closure_sdiff_eq hcover' hEcl hScl).trans
      ((inter_comm _ _).trans hmeet)).subset
  have hint : interior (interior S)ᶜ = Sᶜ :=
    interior_eq_compl_of_closure_sdiff_eq hcover' hScl
  exact DifferentialGeometry.Topology.bijective_integralSingularHomologyMap_of_twoSidedCollar
    c.reverse hfront hside (hint ▸ hAi) hAS n

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear.NullMeridianComplementHomology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private def complementPreimageHomeomorph (P G : Set E3) :
    (((↑) : (Gᶜ : Set E3) → E3) ⁻¹' P) ≃ₜ ↥(P \ G) where
  toFun x := ⟨x.1.1, x.2, x.1.2⟩
  invFun x := ⟨⟨x.1, x.2.2⟩, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem pathConnectedSpace_frontier_complement {T G : Set E3}
    (hT : IsPLTorus T) (hG : IsPLSphere 1 G) (hGT : G ⊆ T)
    (hnonsep : IsPreconnected (T \ G)) :
    PathConnectedSpace (((↑) : T → E3) ⁻¹' Gᶜ) := by
  obtain ⟨e⟩ := hT.2
  let _ : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  let _ : LocallyPathConnectedSpace T := e.isOpenEmbedding.locallyPathConnectedSpace
  have ho : IsOpen (((↑) : T → E3) ⁻¹' Gᶜ) :=
    hG.isPolyhedron.isClosed.isOpen_compl.preimage continuous_subtype_val
  let _ := ho.locallyPathConnectedSpace
  have hp : IsPreconnected (((↑) : T → E3) ⁻¹' Gᶜ) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe]
    exact hnonsep
  have hn : (((↑) : T → E3) ⁻¹' Gᶜ).Nonempty := by
    obtain ⟨j, _⟩ := hT.exists_homotopic_inclusion_in_complement hG hGT hnonsep
    obtain ⟨x, hx⟩ := hG.isPathConnected_one.nonempty
    exact ⟨⟨j ⟨x, hx⟩, (j ⟨x, hx⟩).2.1⟩, (j ⟨x, hx⟩).2.2⟩
  let _ : ConnectedSpace (((↑) : T → E3) ⁻¹' Gᶜ) :=
    isConnected_iff_connectedSpace.mp ⟨hn, hp⟩
  exact PathConnectedSpace.of_locallyPathConnectedSpace

noncomputable def firstHomologyInclusion {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) :
    integralSingularHomology 1 A →ₗ[ℤ] integralSingularHomology 1 B :=
  integralSingularHomologyMap 1 ⟨inclusion hAB, continuous_inclusion hAB⟩

private theorem firstHomologyInclusion_comp {X : Type*} [TopologicalSpace X]
    {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (a : integralSingularHomology 1 A) :
    firstHomologyInclusion hBC (firstHomologyInclusion hAB a) =
      firstHomologyInclusion (hAB.trans hBC) a := by
  change (integralSingularHomologyMap 1
    (⟨inclusion hBC, continuous_inclusion hBC⟩ : C(B, C))).comp
      (integralSingularHomologyMap 1
        (⟨inclusion hAB, continuous_inclusion hAB⟩ : C(A, B))) a = _
  rw [← integralSingularHomologyMap_comp]
  rfl

theorem nonempty_solidTorus_homology_equiv_int {S : Set E3}
    (hS : IsTopologicalSolidTorus S) : Nonempty (integralSingularHomology 1 S ≃+ ℤ) := by
  obtain ⟨φ⟩ := hS
  let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let C := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let p : D := ⟨0, by simp [D]⟩
  let e : S ≃ₕ C := φ.toHomotopyEquiv.trans
    ((Homeomorph.prodComm D C).toHomotopyEquiv.trans
      (DifferentialGeometry.Topology.Homotopy.HomotopyEquiv.productConvex C (convex_closedBall _ _) p))
  exact ⟨((integralSingularHomologyHomotopyEquiv 1 e).trans
    (integralSphereTopHomologyEquiv 0 (EuclideanSpace ℝ (Fin 2)) (by simp))).toAddEquiv⟩

private theorem firstHomologyInclusion_eq_zero_of_null_piOne {S G : Set E3}
    (hG : IsPLSphere 1 G) (hGS : G ⊆ S)
    (htriv : ∀ (x : G) (g : FundamentalGroup G x),
      FundamentalGroup.map (⟨inclusion hGS, continuous_inclusion hGS⟩ : C(G, S)) x g = 1)
    (a : integralSingularHomology 1 G) : firstHomologyInclusion hGS a = 0 := by
  let _ : PathConnectedSpace G := isPathConnected_iff_pathConnectedSpace.mp hG.isPathConnected_one
  obtain ⟨x⟩ : Nonempty G := inferInstance
  obtain ⟨g, hg⟩ := hurewiczOne_surjective x (Multiplicative.ofAdd a)
  have ha : (hurewiczOne x g).toAdd = a := congrArg Multiplicative.toAdd hg
  rw [← ha]
  change integralSingularHomologyMap 1
    (⟨inclusion hGS, continuous_inclusion hGS⟩ : C(G, S)) (hurewiczOne x g).toAdd = 0
  rw [← hurewiczOne_map, htriv, map_one]
  rfl

private theorem surjective_meridian_of_homology_data {S G E : Set E3}
    (hS : IsCombinatorialSolidTorus S) (hG : IsPLSphere 1 G)
    (hGT : G ⊆ frontier S) (hTS : frontier S ⊆ S) (hTE : frontier S ⊆ E)
    (hIG : interior S ⊆ Gᶜ) (hnonsep : IsPreconnected (frontier S \ G))
    (htriv : ∀ (hsub : G ⊆ S) (x : G) (g : FundamentalGroup G x),
      FundamentalGroup.map (⟨inclusion hsub, continuous_inclusion hsub⟩ : C(G, S)) x g = 1)
    (hambient : Function.Bijective (fun a : integralSingularHomology 1 (frontier S) =>
      (firstHomologyInclusion hTS a, firstHomologyInclusion hTE a)))
    (hdelS : Function.Bijective
      (firstHomologyInclusion (sdiff_subset : S \ G ⊆ S)))
    (hdelE : Function.Bijective
      (firstHomologyInclusion (sdiff_subset : E \ G ⊆ E)))
    (hjoint : ∀ a : integralSingularHomology 1 (Gᶜ : Set E3),
      ∃ p : integralSingularHomology 1 (S \ G : Set E3),
      ∃ q : integralSingularHomology 1 (E \ G : Set E3),
        firstHomologyInclusion (fun _ (hx : _ ∈ S \ G) => hx.2) p +
          firstHomologyInclusion (fun _ (hx : _ ∈ E \ G) => hx.2) q = a)
    (hInt : Function.Surjective
      (firstHomologyInclusion (interior_subset : interior S ⊆ S))) :
    Function.Surjective (firstHomologyInclusion hIG) := by
  obtain ⟨eP, heP⟩ := hS.isPLTorus_frontier.exists_firstHomology_equiv_prod_of_nonseparating
    hG hGT hnonsep
  obtain ⟨eS⟩ := nonempty_solidTorus_homology_equiv_int hS.1
  let m := (firstHomologyInclusion hTS).prod (firstHomologyInclusion hTE)
  let eM := AddEquiv.ofBijective m.toAddMonoidHom hambient
  let e := (eP.symm.toAddEquiv.trans eM).trans
    (eS.prodCongr (AddEquiv.refl (integralSingularHomology 1 E)))
  have he (a : integralSingularHomology 1 G) :
      e (a, 0) = (0, firstHomologyInclusion (hGT.trans hTE) a) := by
    have hpinv : eP.symm (a, 0) = firstHomologyInclusion hGT a := by
      apply eP.injective
      rw [eP.apply_symm_apply]
      exact (heP a).symm
    change (eS (firstHomologyInclusion hTS (eP.symm (a, 0))),
      firstHomologyInclusion hTE (eP.symm (a, 0))) = _
    rw [hpinv, firstHomologyInclusion_comp, firstHomologyInclusion_comp,
      firstHomologyInclusion_eq_zero_of_null_piOne hG _ (htriv _), map_zero]
  have hGE : Function.Surjective (firstHomologyInclusion (hGT.trans hTE)) := by
    intro b
    obtain ⟨a, ha⟩ := DifferentialGeometry.surjective_snd_of_equiv_prod_fst_eq_zero
      e (fun a => congrArg Prod.fst (he a)) b
    exact ⟨a, (congrArg Prod.snd (he a)).symm.trans ha⟩
  obtain ⟨j, hj⟩ := hS.isPLTorus_frontier.exists_homotopic_inclusion_in_complement hG hGT hnonsep
  have hTGS : frontier S \ G ⊆ S \ G := fun _ hx => ⟨hTS hx.1, hx.2⟩
  have hTGE : frontier S \ G ⊆ E \ G := fun _ hx => ⟨hTE hx.1, hx.2⟩
  let jS : C(G, ↥(S \ G)) :=
    (⟨inclusion hTGS, continuous_inclusion hTGS⟩ : C(↥(frontier S \ G), ↥(S \ G))).comp j
  let jE : C(G, ↥(E \ G)) :=
    (⟨inclusion hTGE, continuous_inclusion hTGE⟩ : C(↥(frontier S \ G), ↥(E \ G))).comp j
  have hjS (a : integralSingularHomology 1 G) :
      firstHomologyInclusion sdiff_subset (integralSingularHomologyMap 1 jS a) = 0 := by
    have h := integralSingularHomologyMap_homotopic 1
      ((ContinuousMap.Homotopic.refl
        (⟨inclusion hTS, continuous_inclusion hTS⟩ : C(frontier S, S))).comp hj)
    change integralSingularHomologyMap 1 _ (integralSingularHomologyMap 1 jS a) = 0
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    exact (LinearMap.congr_fun h a).trans
      (firstHomologyInclusion_eq_zero_of_null_piOne hG (hGT.trans hTS)
        (htriv (hGT.trans hTS)) a)
  have hjE (a : integralSingularHomology 1 G) :
      firstHomologyInclusion sdiff_subset (integralSingularHomologyMap 1 jE a) =
        firstHomologyInclusion (hGT.trans hTE) a := by
    have h := integralSingularHomologyMap_homotopic 1
      ((ContinuousMap.Homotopic.refl
        (⟨inclusion hTE, continuous_inclusion hTE⟩ : C(frontier S, E))).comp hj)
    change integralSingularHomologyMap 1 _ (integralSingularHomologyMap 1 jE a) = _
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    exact LinearMap.congr_fun h a
  have hzero (q : integralSingularHomology 1 (E \ G : Set E3)) :
      firstHomologyInclusion (show E \ G ⊆ Gᶜ from fun _ hx => hx.2) q = 0 := by
    obtain ⟨a, ha⟩ := hGE (firstHomologyInclusion sdiff_subset q)
    have hqa : integralSingularHomologyMap 1 jE a = q := hdelE.1 ((hjE a).trans ha)
    have hsa : integralSingularHomologyMap 1 jS a = 0 :=
      hdelS.1 ((hjS a).trans (map_zero _).symm)
    rw [← hqa]
    have hmaps :
        (⟨inclusion (show E \ G ⊆ Gᶜ from fun _ hx => hx.2),
          continuous_inclusion _⟩ : C(↥(E \ G), ↥(Gᶜ))).comp jE =
        (⟨inclusion (show S \ G ⊆ Gᶜ from fun _ hx => hx.2),
          continuous_inclusion _⟩ : C(↥(S \ G), ↥(Gᶜ))).comp jS := by ext x; rfl
    change integralSingularHomologyMap 1 _ (integralSingularHomologyMap 1 jE a) = 0
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hmaps,
      integralSingularHomologyMap_comp, LinearMap.comp_apply, hsa, map_zero]
  intro a
  obtain ⟨p, q, hpq⟩ := hjoint a
  rw [hzero, add_zero] at hpq
  obtain ⟨i, hi⟩ := hInt (firstHomologyInclusion sdiff_subset p)
  have hIP : interior S ⊆ S \ G := fun x hx => ⟨interior_subset hx, hIG hx⟩
  have hip : firstHomologyInclusion hIP i = p := by
    apply hdelS.1
    rw [firstHomologyInclusion_comp]
    exact hi
  refine ⟨i, ?_⟩
  calc
    firstHomologyInclusion hIG i =
        firstHomologyInclusion (show S \ G ⊆ Gᶜ from fun _ hx => hx.2)
          (firstHomologyInclusion hIP i) := (firstHomologyInclusion_comp _ _ _).symm
    _ = a := by rw [hip]; exact hpq

theorem surjective_firstHomologyInclusion_of_nullhomotopic_meridian
    {S G : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsCombinatorialSolidTorus S) (hG : IsPLSphere 1 G)
    (hGS : G ⊆ frontier S) (hIG : interior S ⊆ Gᶜ)
    (hnonsep : IsPreconnected (frontier S \ G))
    (htriv : ∀ (hsub : G ⊆ S) (x : G) (g : FundamentalGroup G x),
      FundamentalGroup.map (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(G, S)) x g = 1) :
    Function.Surjective (firstHomologyInclusion hIG) := by
  have hTS : frontier S ⊆ S := hS.isPolyhedron.isClosed.frontier_subset
  have hTE : frontier S ⊆ (interior S)ᶜ := fun _ hx => hx.2
  apply surjective_meridian_of_homology_data hS hG hGS hTS hTE hIG hnonsep htriv
  · exact hS.bijective_integralSingularHomologyMap_frontier_pair
  · exact hS.bijective_integralSingularHomologyMap_of_interior_subset (A := S \ G) 1
      (fun _ hx => ⟨interior_subset hx, hIG hx⟩) sdiff_subset
  · exact hS.bijective_integralSingularHomologyMap_of_exterior_subset
      (A := (interior S)ᶜ \ G) 1
      (fun _ hx => ⟨fun hi => hx (interior_subset hi), fun hg => hx (hTS (hGS hg))⟩)
      sdiff_subset
  · intro a
    obtain ⟨c, hcover, hmeet, hScl, hEcl, _, _⟩ := hS.exists_collared_exterior_cover
    let _ := pathConnectedSpace_frontier_complement hS.isPLTorus_frontier hG hGS hnonsep
    have hGr : G ⊆ Set.range (Subtype.val : frontier S → E3) := by
      simpa only [Subtype.range_coe] using hGS
    have hmeet' : S ∩ (interior S)ᶜ = Set.range (Subtype.val : frontier S → E3) := by
      simpa only [Subtype.range_coe] using hmeet
    obtain ⟨p, q, hpq⟩ := c.exists_integralFirstHomology_sum_of_deleted_collared_cover
      hG.isPolyhedron.isClosed hGr hcover hmeet' hScl hEcl a
    let eP := complementPreimageHomeomorph S G
    let eQ := complementPreimageHomeomorph (interior S)ᶜ G
    refine ⟨integralSingularHomologyMap 1 (eP : C(_, _)) p,
      integralSingularHomologyMap 1 (eQ : C(_, _)) q, ?_⟩
    change integralSingularHomologyMap 1 _ (integralSingularHomologyMap 1 _ p) +
      integralSingularHomologyMap 1 _ (integralSingularHomologyMap 1 _ q) = a
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp,
      ← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    exact hpq
  · exact (hS.bijective_integralSingularHomologyMap_of_interior_subset 1
      subset_rfl interior_subset).2

end DifferentialGeometry.Topology.PiecewiseLinear.NullMeridianComplementHomology
