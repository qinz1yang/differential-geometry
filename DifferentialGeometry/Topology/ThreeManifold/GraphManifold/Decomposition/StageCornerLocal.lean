module

public import DifferentialGeometry.Geometry.Collapse.EdgeDisk.CornerRelativeInterior
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerOpen
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CornerRankDescent
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CornerTubes
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.Collapse.EdgeDisk
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem relInt_open {X : Type*} [TopologicalSpace X] {Q : TopologicalSpace.Opens X}
    {M Ed : Set X} {x : Q} :
    (x : X) ∈ Topology.relInterior M Ed ↔
      x ∈ Topology.relInterior (Subtype.val ⁻¹' M : Set Q) (Subtype.val ⁻¹' Ed : Set Q) := by
  unfold Topology.relInterior
  rw [mem_image_interior_preimage_val_iff, mem_image_interior_preimage_val_iff]
  constructor
  · rintro ⟨hM, O, hO, hxO, hOE⟩
    exact ⟨hM, Subtype.val ⁻¹' O, hO.preimage continuous_subtype_val, hxO,
      fun y hy => hOE ⟨hy.1, hy.2⟩⟩
  · rintro ⟨hM, O', hO', hxO', hO'E⟩
    refine ⟨hM, Subtype.val '' O', Q.isOpen.isOpenMap_subtype_val O' hO', ⟨x, hxO', rfl⟩, ?_⟩
    rintro _ ⟨⟨y, hy, rfl⟩, hyM⟩
    exact hO'E ⟨hy, hyM⟩

theorem exists_cornerRank_descended_of_local {A : SmoothDecompositionGeometry W E}
    {D : CutChoice A} {R : CutRows A D} {F : JunctionFaceFacts A D R}
    {G : JunctionRimFacts A D R} (e : R.edge.EdgeEnd) (d : CornerDescent F G e)
    (hfib : ∃ p : R.circle.domain, R.circle.proj p = G.rimBase e.1)
    (b : R.edge.Base → ℝ) (U : TopologicalSpace.Opens R.edge.Base) (heU : e.1 ∈ U)
    (hb : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U) (hbreg : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e.1 ≠ 0)
    (N : Set R.circle.domain) (hN : IsOpen N)
    (hNfib : R.circle.proj ⁻¹' {G.rimBase e.1} ⊆ N)
    (hbuf : ∀ x ∈ N, (x : W.Carrier) ∈ R.edge.source ∧
      (x : W.Carrier) ∈ R.slimPieces.residualNear (F.horizontal e))
    (hNeq : ∀ x ∈ N, ∃ hx : (x : W.Carrier) ∈ R.edge.source,
      R.slimPieces.residualFn (F.horizontal e) x = b (R.edge.proj ⟨x, hx⟩))
    (hM2 : ∀ x ∈ N, (x : W.Carrier) ∈ D.M₂ ↔ 0 ≤ R.slimPieces.residualFn (F.horizontal e) x)
    (hE : ∀ x ∈ N, (x : W.Carrier) ∈ D.edgeSet ↔
      0 ≤ R.slimPieces.residualFn (F.horizontal e) x ∧ R.cornerT x ≤ 0)
    (hC : ∀ x ∈ N, ∀ hx : (x : W.Carrier) ∈ R.edge.source,
      (R.edge.proj ⟨x, hx⟩ ∈ e.component.1 ↔ 0 ≤ b (R.edge.proj ⟨x, hx⟩))) :
    ∃ K : CornerRank F G e, Nonempty (CornerDescended K) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hfib
  have hrank := cornerRank_surjective (F := F) (G := G) e p₀ hp₀ b U heU hb hbreg N hN
    (hNfib hp₀) hNeq
  have hEB : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hf : MDifferentiableAt W.model (𝓡 2) R.circle.proj p₀ :=
    (R.circle.proj_smooth p₀).mdifferentiableAt (by simp)
  obtain ⟨U₀, hU₀, hc₀U, hres⟩ := relInterior_of_wholeCornerTube (I := W.model)
    (IB := 𝓡 2) hEB R.circle.proj.continuous (isClosedMap_circleBundle_proj R.circleFacts)
    R.circle.isOpenMap_proj_JN74 d.rim_mem d.Tb_smooth d.hb_smooth d.desc d.center hp₀ hf hrank
    hN hNfib (M₂ := Subtype.val ⁻¹' D.M₂) (Medge := Subtype.val ⁻¹' D.edgeSet)
    (fun y hy => ⟨hM2 y hy, hE y hy⟩)
  have hside : ∀ x ∈ N ∩ R.circle.proj ⁻¹' U₀,
      ((x : W.Carrier) ∈ R.slimPieces.rowSet (R.slimPieces.residualOwner (F.horizontal e)) ↔
        R.slimPieces.residualFn (F.horizontal e) x ≤ 0) ∧
      ((x : W.Carrier) ∈ R.edge.wholeComponent e.component ↔
        0 ≤ R.slimPieces.residualFn (F.horizontal e) x ∧ R.cornerT x ≤ 0) ∧
      ((x : W.Carrier) ∈ R.circle.region ↔
        0 ≤ R.cornerT x ∧ 0 ≤ R.slimPieces.residualFn (F.horizontal e) x) := by
    intro x hx
    obtain ⟨hxS, hxb⟩ := hNeq x hx.1
    have hT : R.cornerT x = R.edge.height ⟨x, hxS⟩ - R.edge.level := by
      simp only [CutRows.cornerT, hxS, ↓reduceDIte]
    refine ⟨SlimPieces.vertexSide (S := R.slimPieces) (F := F.horizontal e)
      (hbuf x hx.1).2, ?_, ?_⟩
    · constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, hyx⟩
        have hy : y = ⟨x, hxS⟩ := Subtype.ext hyx
        subst hy
        refine ⟨?_, ?_⟩
        · rw [hxb]
          exact (hC x hx.1 hxS).1 hy1
        · rw [hT]
          exact sub_nonpos.2 hy2
      · rintro ⟨h1, h2⟩
        refine ⟨⟨x, hxS⟩, ⟨(hC x hx.1 hxS).2 (hxb ▸ h1), ?_⟩, rfl⟩
        rw [hT] at h2
        exact sub_nonpos.1 h2
    · have hreg := Set.ext_iff.1 (D.region_circleBundleOfCut_eq_M₃ R.circleFacts) (x : W.Carrier)
      have hrel := relInt_open (Q := R.circle.domain) (M := D.M₂) (Ed := D.edgeSet) (x := x)
      have hk := (hres x hx.2).2
      change x ∈ (Subtype.val ⁻¹' D.M₂ : Set R.circle.domain) \
        Topology.relInterior (Subtype.val ⁻¹' D.M₂ : Set R.circle.domain)
          (Subtype.val ⁻¹' D.edgeSet : Set R.circle.domain) ↔ _ at hk
      refine hreg.trans ?_
      refine Iff.trans ?_ hk
      change (x : W.Carrier) ∈ D.M₂ \ Topology.relInterior D.M₂ D.edgeSet ↔ _
      simp only [Set.mem_sdiff, mem_preimage]
      exact and_congr Iff.rfl (not_congr hrel)
  refine ⟨{ point := p₀
            point_proj := hp₀
            rank := hrank
            nbhd := N ∩ R.circle.proj ⁻¹' U₀
            nbhd_open := hN.inter (hU₀.preimage R.circle.proj.continuous)
            fibre_sub := fun p hp => ⟨hNfib hp, by
              change R.circle.proj p ∈ U₀
              rw [show R.circle.proj p = G.rimBase e.1 from hp]
              exact hc₀U⟩
            nbhd_buffer := fun x hx => hbuf x hx.1
            sign := hside }, ⟨?_⟩⟩
  exact
    { descended := b
      descended_smooth := ⟨U, heU, hb⟩
      descended_regular := hbreg
      descended_eq := fun x hx => hNeq x hx.1 }

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
