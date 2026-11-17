module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.LocalFacesOnOpen
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} {A : SmoothDecompositionGeometry W E}
  {D : CutChoice A} {R : CutRows A D}

theorem exists_cornerPatch_loc (F : JunctionFaceFacts A D R) (G : JunctionRimFacts A D R)
    (e : R.edge.EdgeEnd) (Ω : Set W.Carrier) (hΩ : IsOpen Ω) (hrim : R.edge.rim e.1 ⊆ Ω) :
    ∃ N : TopologicalSpace.Opens R.circle.Base, G.rimBase e.1 ∈ N ∧
      ∀ x : R.circle.domain, R.circle.proj x ∈ N → (x : W.Carrier) ∈ R.edge.source ∧
        (x : W.Carrier) ∈ R.slimPieces.residualNear (F.horizontal e) ∧ (x : W.Carrier) ∈ Ω := by
  have hcl : IsClosedMap R.circle.proj := isClosedMap_circleBundle_proj R.circleFacts
  let U : Set W.Carrier := (R.edge.source : Set W.Carrier) ∩
    (R.slimPieces.residualNear (F.horizontal e) : Set W.Carrier) ∩ Ω
  have hU : IsOpen U :=
    (R.edge.source.isOpen.inter (R.slimPieces.residualNear _).isOpen).inter hΩ
  have hfib : R.circle.proj ⁻¹' {G.rimBase e.1} ⊆ (Subtype.val ⁻¹' U : Set R.circle.domain) := by
    intro x hx
    have hxf : (x : W.Carrier) ∈ R.circle.fibre (G.rimBase e.1) := ⟨x, hx, rfl⟩
    rw [← G.rim_fibre e.1 (R.edge.frontier_cbase_subset e.2)] at hxf
    obtain ⟨z, ⟨hzp, hzh⟩, hzx⟩ := hxf
    refine ⟨⟨hzx ▸ z.2, ?_⟩, hrim ⟨z, ⟨hzp, hzh⟩, hzx⟩⟩
    have hd : (x : W.Carrier) ∈ R.edge.disk e.1 := ⟨z, ⟨hzp, le_of_eq hzh⟩, hzx⟩
    exact R.slimPieces.residualSet_subset_residualNear (F.horizontal e)
      (F.horizontal_disk e hd)
  obtain ⟨V, hV, hbV, -, hVsub⟩ := DifferentialGeometry.Topology.Ehresmann.exists_open_tube_subset hcl
    (N := (Subtype.val ⁻¹' U : Set R.circle.domain)) (hU.preimage continuous_subtype_val) hfib
    (V := Set.univ) isOpen_univ trivial
  exact ⟨⟨V, hV⟩, hbV, fun x hx => ⟨(hVsub hx).1.1, (hVsub hx).1.2, (hVsub hx).2⟩⟩

theorem exists_cornerDescent_loc (F : JunctionFaceFacts A D R)
    (G : JunctionRimFacts A D R) (e : R.edge.EdgeEnd) (Ω : Set W.Carrier) (hΩ : IsOpen Ω)
    (hrim : R.edge.rim e.1 ⊆ Ω)
    (hconstT : ∀ x y : R.circle.domain, (x : W.Carrier) ∈ R.edge.source →
      (y : W.Carrier) ∈ R.edge.source → R.circle.proj y = R.circle.proj x →
      R.cornerT x = R.cornerT y)
    (hconstH : ∀ x y : R.circle.domain,
      (x : W.Carrier) ∈ (R.slimPieces.residualNear (F.horizontal e) : Set W.Carrier) ∩ Ω →
      (y : W.Carrier) ∈ (R.slimPieces.residualNear (F.horizontal e) : Set W.Carrier) ∩ Ω →
      R.circle.proj y = R.circle.proj x →
      R.slimPieces.residualFn (F.horizontal e) x = R.slimPieces.residualFn (F.horizontal e) y) :
    Nonempty (CornerDescent F G e) := by
  obtain ⟨N, hN, hNsub⟩ := exists_cornerPatch_loc F G e Ω hΩ hrim
  obtain ⟨p, hp⟩ : ∃ p : R.circle.domain, R.circle.proj p = G.rimBase e.1 := by
    obtain ⟨_, p, hp, rfl⟩ := R.fibre_nonempty (G.rimBase e.1)
    exact ⟨p, hp⟩
  exact ⟨cornerDescent_ofFibreConst F G e N hN
    (fun x hx => ⟨(hNsub x hx).1, (hNsub x hx).2.1⟩)
    (fun x y hx hxy => hconstT x y (hNsub x hx).1
      (hNsub y (by rw [hxy]; exact hx)).1 hxy)
    (fun x y hx hxy => hconstH x y ⟨(hNsub x hx).2.1, (hNsub x hx).2.2⟩
      ⟨(hNsub y (by rw [hxy]; exact hx)).2.1, (hNsub y (by rw [hxy]; exact hx)).2.2⟩ hxy)
    ⟨p, hp⟩⟩

theorem exists_rims_of_primitives_loc (F : JunctionFaceFacts A D R)
    (cov : CutCoverFacts A D)
    (hKR : ∀ F : NeighbourFace A.zero A.cusp, neighbourSet F ∩ D.slimSet ⊆
      Topology.relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet)
    (rimBase : R.edge.Base → R.circle.Base)
    (hsm : ContMDiffOn (𝓡 1) (𝓡 2) ∞ rimBase R.edge.cbase)
    (hrim : ∀ c ∈ R.edge.cbase, R.edge.rim c = R.circle.fibre (rimBase c))
    (hreg : D.edgeSet ∩ D.M₃ = R.edge.vertical)
    (hconstT : ∀ x y : R.circle.domain, (x : W.Carrier) ∈ R.edge.source →
      (y : W.Carrier) ∈ R.edge.source → R.circle.proj y = R.circle.proj x →
      R.cornerT x = R.cornerT y)
    (Ω : R.slimPieces.ResidualFace → Set W.Carrier) (hΩ : ∀ Fl, IsOpen (Ω Fl))
    (hΩF : ∀ Fl, R.slimPieces.residualSet Fl ⊆ Ω Fl)
    (hconstH : ∀ (Fl : R.slimPieces.ResidualFace) (x y : R.circle.domain),
      (x : W.Carrier) ∈ (R.slimPieces.residualNear Fl : Set W.Carrier) ∩ Ω Fl →
      (y : W.Carrier) ∈ (R.slimPieces.residualNear Fl : Set W.Carrier) ∩ Ω Fl →
      R.circle.proj y = R.circle.proj x →
      R.slimPieces.residualFn Fl x = R.slimPieces.residualFn Fl y)
    (hprim : ∀ e : R.edge.EdgeEnd, ∃ (b : R.edge.Base → ℝ) (U : TopologicalSpace.Opens R.edge.Base),
      e.1 ∈ U ∧ ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e.1 ≠ 0 ∧
      R.edge.cbase ∩ U = {c | c ∈ U ∧ 0 ≤ b c} ∧
      ∃ N' : Set W.Carrier, IsOpen N' ∧ R.edge.rim e.1 ⊆ N' ∧ ∀ x ∈ N',
        ∃ hx : x ∈ R.edge.source,
          R.slimPieces.residualFn (F.horizontal e) x = b (R.edge.proj ⟨x, hx⟩)) :
    Nonempty (JunctionRimFacts A D R) :=
  ⟨{ rimBase := rimBase
     rimBase_smooth := hsm
     rim_fibre := hrim
     edge_region := hreg
     local_faces := R.localFaces_assemble_loc F cov hKR rimBase hrim hreg
       cov.edgeSet_subset_M₂ hconstT Ω hΩ hΩF hconstH hprim }⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
