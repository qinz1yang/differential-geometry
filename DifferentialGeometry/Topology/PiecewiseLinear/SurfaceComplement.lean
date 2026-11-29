/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Topology.MetricSpace.Thickening
public import DifferentialGeometry.Topology.Connected.LocalSeparation
public import DifferentialGeometry.Topology.Connected.TwoSided
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcs
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleParametrization
public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldConnectivity
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPath
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularGeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.StarComponents
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSurfaceComponentTopology

@[expose] public section

section OneManifoldBoundary

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.mem_boundaryComplex_one_space_iff_degree_eq_one
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 1 K) (v : K.vertices) :
    (v : E) ∈ (boundaryComplex 1 K).space ↔
      ((SimplicialComplex.edgeGraph K).neighborSet v).ncard = 1 := by
  rw [mem_boundaryComplex_one_space_iff K (fun s hs => hK.card_le K hs),
    SimplicialComplex.ncard_neighborSet_edgeGraph, Set.ncard_eq_one]
  exact and_iff_right v.property

open Classical in
theorem IsCombinatorialManifoldWithBoundary.even_ncard_boundaryComplex_one_space
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 1 K) :
    Even (boundaryComplex 1 K).space.ncard := by
  let _ : Finite K.vertices := (SimplicialComplex.finite_vertices K).to_subtype
  let _ : Fintype K.vertices := Fintype.ofFinite _
  let G := SimplicialComplex.edgeGraph K
  have hdegree (v : K.vertices) : (G.neighborSet v).ncard = 1 ∨
      (G.neighborSet v).ncard = 2 := by
    rw [SimplicialComplex.ncard_neighborSet_edgeGraph]
    rcases (isCombinatorialManifoldWithBoundary_one_iff K).mp hK |>.2 v v.property with h | h
    · exact Or.inl (Set.ncard_eq_one.mpr h)
    · exact Or.inr (Set.ncard_eq_two.mpr h)
  have hodd (v : K.vertices) : Odd (G.degree v) ↔
      (v : E) ∈ (boundaryComplex 1 K).space := by
    rw [hK.mem_boundaryComplex_one_space_iff_degree_eq_one K,
      ← G.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
    rcases hdegree v with h | h <;> rw [h] <;> decide
  have himage : ((↑) : K.vertices → E) '' {v | Odd (G.degree v)} =
      (boundaryComplex 1 K).space := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hodd v).mp hv
    · intro hx
      have hxv : x ∈ K.vertices :=
        ((mem_boundaryComplex_one_space_iff K (fun s hs => hK.card_le K hs)).mp hx).1
      exact ⟨⟨x, hxv⟩, (hodd ⟨x, hxv⟩).mpr hx, rfl⟩
  rw [← himage, Set.ncard_image_of_injective _ Subtype.val_injective]
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] using
      G.even_card_odd_degree_vertices

open Classical in
theorem IsCombinatorialManifoldWithBoundary.boundaryComplex_one_space_ne_singleton
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 1 K) (x : E) :
    (boundaryComplex 1 K).space ≠ {x} := by
  intro h
  have heven := hK.even_ncard_boundaryComplex_one_space K
  rw [h, Set.ncard_singleton] at heven
  exact (by decide : ¬Even (1 : ℕ)) heven

end DifferentialGeometry.Topology.PiecewiseLinear

end OneManifoldBoundary

section PreimageBoundary

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
private theorem singleton_mem_preimage_faces_of_mem_boundary
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (φ : E → F) {m n : ℕ} (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdim : Module.finrank ℝ F = m + n + 1)
    (hcarrier : ∀ u ∈ G.faces, ∃ s ∈ K.faces, ∃ t ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (t : Set F))
    (hind : ∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => φ v))
    (htrans : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤)
    {x : E} (hx : x ∈ G.space) (hxB : x ∈ (boundaryComplex (m + 1) K).space) :
    {x} ∈ G.faces := by
  obtain ⟨u, hu, hxu⟩ := exists_face_mem_openSimplex G hx
  obtain ⟨s, hs, t, ht, hsub⟩ := hcarrier u hu
  obtain ⟨b, hb, hxb⟩ := (boundaryComplex (m + 1) K).mem_space_iff.mp hxB
  have hbK := boundaryComplex_faces_subset (m + 1) K hb
  have hxc := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull u hxu
  have hxw : x ∈ convexHull ℝ ((s ∩ b : Finset E) : Set E) := by
    simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs hbK ⟨(hsub hxc).1, hxb⟩
  have hwne : (s ∩ b).Nonempty := by
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [hempty, Finset.coe_empty, convexHull_empty, Set.mem_empty_iff_false] at hxw
  have hw := K.down_closed hs Finset.inter_subset_left hwne
  have huw : (u : Set E) ⊆ convexHull ℝ ((s ∩ b : Finset E) : Set E) :=
    subset_convexHull_of_mem_openSimplex (K.indep hs) Finset.inter_subset_left
      (fun z hz => (hsub (subset_convexHull ℝ _ hz)).1) hxu hxw
  have hbound := card_add_finrank_le_of_preimage_transverse_faces K L φ hw ht
    (G.indep hu) (G.nonempty_of_mem_faces hu) (hind _ hw)
    (fun z hz => ⟨huw hz, (hsub (subset_convexHull ℝ _ hz)).2⟩)
    (htrans _ hw _ ht ⟨simplicialMap K φ x,
      simplicialMap_mem_convexHull_image K φ hw hxw, (hsub hxc).2⟩)
  have hbcard := ((hK.mem_boundaryComplex_faces_iff K).mp hb).2.1
  have hwcard := Finset.card_le_card (Finset.inter_subset_right (s₁ := s) (s₂ := b))
  have htcard := hL.card_le L ht
  have hup := Finset.card_pos.mpr (G.nonempty_of_mem_faces hu)
  have hucard : u.card = 1 := by omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hucard
  have hxv : x = v := by
    simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] using hxc
  rwa [hxv]

open Classical in
theorem boundaryComplex_space_preimage_of_transverse_faces
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces] [Finite G.faces]
    (φ : E → F) {m n : ℕ} (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdim : Module.finrank ℝ F = m + n + 1)
    (hspace : G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ s ∈ K.faces, ∃ t ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (t : Set F))
    (hind : ∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => φ v))
    (htrans : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) :
    (boundaryComplex 1 G).space = (boundaryComplex (m + 1) K).space ∩
      simplicialMap K φ ⁻¹' L.space := by
  have hG := isCombinatorialManifoldWithBoundary_preimage_of_transverse_faces K L G φ
    hK hL hdim hspace hcarrier hind htrans
  have hcard : ∀ u ∈ G.faces, u.card ≤ 2 := fun u hu => hG.card_le G hu
  have hdegree := fun {x : E} (hx : {x} ∈ G.faces) =>
    neighbors_singleton_or_pair_of_preimage_transverse_faces K L G φ
      hK hL hdim hcard hspace hcarrier hind htrans hx
  ext x
  constructor
  · intro hx
    have hxspace := boundaryComplex_space_subset 1 G hx
    rw [hspace] at hxspace
    obtain ⟨hxv, hs⟩ := (mem_boundaryComplex_one_space_iff G hcard).mp hx
    refine ⟨?_, hxspace.2⟩
    rcases hdegree hxv with ⟨hxb, _⟩ | ⟨_, hp⟩
    · exact hxb
    · have h1 := Set.ncard_eq_one.mpr hs
      have h2 := Set.ncard_eq_two.mpr hp
      omega
  · rintro ⟨hxB, hxL⟩
    have hxG : x ∈ G.space := hspace.symm ▸
      ⟨boundaryComplex_space_subset (m + 1) K hxB, hxL⟩
    have hxv := singleton_mem_preimage_faces_of_mem_boundary K L G φ hK hL hdim
      hcarrier hind htrans hxG hxB
    apply (mem_boundaryComplex_one_space_iff G hcard).mpr
    refine ⟨hxv, ?_⟩
    rcases hdegree hxv with ⟨_, hs⟩ | ⟨hxb, _⟩
    · exact hs
    · exact (hxb hxB).elim

open Classical in
theorem even_ncard_boundary_preimage_of_transverse_faces
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (φ : E → F) {m n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdim : Module.finrank ℝ F = m + n + 1)
    (hind : ∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => φ v))
    (htrans : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) :
    Even ((boundaryComplex (m + 1) K).space ∩ simplicialMap K φ ⁻¹' L.space).ncard := by
  obtain ⟨G, hfinite, hspace, hcarrier⟩ := exists_triangulation_preimage_of_transverse_faces
    K L φ hind htrans
  let _ : Finite G.faces := hfinite.to_subtype
  have hcar : ∀ u ∈ G.faces, ∃ s ∈ K.faces, ∃ t ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (t : Set F) := by
    intro u hu
    obtain ⟨s, hs, t, ht, hsub, _⟩ := hcarrier u hu
    exact ⟨s, hs, t, ht, hsub⟩
  have hG := isCombinatorialManifoldWithBoundary_preimage_of_transverse_faces K L G φ
    hK hL hdim hspace hcar hind htrans
  rw [← boundaryComplex_space_preimage_of_transverse_faces K L G φ hK hL hdim
    hspace hcar hind htrans]
  exact hG.even_ncard_boundaryComplex_one_space G

open Classical in
theorem even_ncard_boundary_preimage_of_transverse_boundary
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (φ : E → F) {m n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdim : Module.finrank ℝ F = m + n + 1)
    (hB : ∀ s ∈ (boundaryComplex (m + 1) K).faces,
      AffineIndependent ℝ (fun v : s => φ v) ∧
        ∀ t ∈ L.faces,
          (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
            vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) :
    Even ((boundaryComplex (m + 1) K).space ∩ simplicialMap K φ ⁻¹' L.space).ncard := by
  obtain ⟨R, ψ, G, hR, hfinite, _, _, _, hfix, hgood, _⟩ :=
    exists_small_simplicialMap_preimage_manifold_relative K (boundaryComplex (m + 1) K) L
      (boundaryComplex_faces_subset (m + 1) K) hK hL hdim φ hB (by norm_num : (0 : ℝ) < 1)
  let _ : Finite R.faces := hfinite.to_subtype
  have heven := even_ncard_boundary_preimage_of_transverse_faces R L ψ
    (hK.of_isSubdivision hR) hL hdim (fun s hs => (hgood s hs).1)
    (fun s hs => (hgood s hs).2.2)
  have hboundary := boundaryComplex_space_of_isSubdivision K R hK hR
  rw [hboundary] at heven
  have heq : (boundaryComplex (m + 1) K).space ∩ simplicialMap R ψ ⁻¹' L.space =
      (boundaryComplex (m + 1) K).space ∩ simplicialMap K φ ⁻¹' L.space := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      exact ⟨hx, by simpa only [Set.mem_preimage, hfix hx] using hfx⟩
    · rintro ⟨hx, hfx⟩
      exact ⟨hx, by simpa only [Set.mem_preimage, hfix hx] using hfx⟩
  rwa [heq] at heven
end DifferentialGeometry.Topology.PiecewiseLinear

end PreimageBoundary

section PreimageBoundaryRelative

open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem even_ncard_boundary_preimage_of_transverse_subcomplex
    (K B : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (hBK : B.faces ⊆ K.faces) (φ : E → F) {m n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdim : Module.finrank ℝ F = m + n + 1)
    (hB : ∀ s ∈ B.faces, AffineIndependent ℝ (fun v : s => φ v) ∧
      ∀ t ∈ L.faces,
        (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
          vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤)
    (hout : ∀ s ∈ (boundaryComplex (m + 1) K).faces, s ∉ B.faces →
      MapsTo (simplicialMap K φ) (convexHull ℝ (s : Set E)) L.spaceᶜ) :
    Even ((boundaryComplex (m + 1) K).space ∩ simplicialMap K φ ⁻¹' L.space).ncard := by
  let J := (boundaryComplex (m + 1) K).faces \ B.faces
  let Q := ⋃ s ∈ J, convexHull ℝ (s : Set E)
  have hJ : J.Finite := (Set.toFinite K.faces).subset fun s hs =>
    boundaryComplex_faces_subset (m + 1) K hs.1
  have hQ : IsCompact Q := hJ.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have hQK : Q ⊆ K.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    exact K.convexHull_subset_space (boundaryComplex_faces_subset (m + 1) K hs.1) hxs
  have hQout : MapsTo (simplicialMap K φ) Q L.spaceᶜ := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    exact hout s hs.1 hs.2 hxs
  have himage : IsCompact (simplicialMap K φ '' Q) :=
    hQ.image_of_continuousOn ((isPiecewiseAffineOn_simplicialMap K φ).continuousOn.mono hQK)
  obtain ⟨ε, hε, hthick⟩ := himage.exists_thickening_subset_open
    (isPolyhedron_space L).isClosed.isOpen_compl hQout.image_subset
  obtain ⟨R, ψ, G, hR, hfinite, _, _, hclose, hfix, hgood, _⟩ :=
    exists_small_simplicialMap_preimage_manifold_relative K B L hBK hK hL hdim φ hB hε
  let _ : Finite R.faces := hfinite.to_subtype
  have hnewout : MapsTo (simplicialMap R ψ) Q L.spaceᶜ := by
    intro x hx
    exact hthick (mem_thickening_iff.mpr ⟨simplicialMap K φ x, ⟨x, hx, rfl⟩,
      hclose x (hQK hx)⟩)
  have hcover : ∀ x ∈ (boundaryComplex (m + 1) K).space, x ∈ B.space ∨ x ∈ Q := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := (boundaryComplex (m + 1) K).mem_space_iff.mp hx
    by_cases hsB : s ∈ B.faces
    · exact Or.inl (B.convexHull_subset_space hsB hxs)
    · exact Or.inr (mem_iUnion₂.mpr ⟨s, ⟨hs, hsB⟩, hxs⟩)
  have heq : (boundaryComplex (m + 1) K).space ∩ simplicialMap R ψ ⁻¹' L.space =
      (boundaryComplex (m + 1) K).space ∩ simplicialMap K φ ⁻¹' L.space := by
    ext x
    constructor
    · rintro ⟨hx, hxL⟩
      rcases hcover x hx with hxB | hxQ
      · exact ⟨hx, by simpa only [mem_preimage, hfix hxB] using hxL⟩
      · exact (hnewout hxQ hxL).elim
    · rintro ⟨hx, hxL⟩
      rcases hcover x hx with hxB | hxQ
      · exact ⟨hx, by simpa only [mem_preimage, hfix hxB] using hxL⟩
      · exact (hQout hxQ hxL).elim
  have heven := even_ncard_boundary_preimage_of_transverse_faces R L ψ
    (hK.of_isSubdivision hR) hL hdim (fun s hs => (hgood s hs).1)
    (fun s hs => (hgood s hs).2.2)
  rwa [boundaryComplex_space_of_isSubdivision K R hK hR, heq] at heven

end DifferentialGeometry.Topology.PiecewiseLinear

end PreimageBoundaryRelative

section BoundaryCrossingObstruction

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem boundary_preimage_ne_singleton_of_transverse_facet
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (φ : E → F) {m n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdim : Module.finrank ℝ F = m + n + 1)
    {s : Finset E} (hs : s ∈ (boundaryComplex (m + 1) K).faces) (hcard : s.card = m + 1)
    {z : E} (hz : z ∈ Analysis.Convex.openSimplex s) (hind : AffineIndependent ℝ (fun v : s => φ v))
    (htrans : ∀ t ∈ L.faces,
      (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) :
    (boundaryComplex (m + 1) K).space ∩ simplicialMap K φ ⁻¹' L.space ≠ {z} := by
  intro htrace
  have hsK := boundaryComplex_faces_subset (m + 1) K hs
  let B := simplexComplex s (K.indep hsK)
  have hBd : B.faces ⊆ (boundaryComplex (m + 1) K).faces := fun u hu =>
    (boundaryComplex (m + 1) K).down_closed hs hu.2 hu.1
  have hBK : B.faces ⊆ K.faces := hBd.trans (boundaryComplex_faces_subset (m + 1) K)
  have hgood : ∀ u ∈ B.faces, AffineIndependent ℝ (fun v : u => φ v) ∧
      ∀ t ∈ L.faces,
        (convexHull ℝ (u.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
          vectorSpan ℝ (u.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤ := by
    intro u hu
    have hdata := (affineIndependent_image_iff s φ).mp hind
    have huinj : InjOn φ (u : Set E) := hdata.1.mono (Finset.coe_subset.mpr hu.2)
    refine ⟨(affineIndependent_image_iff u φ).mpr ⟨huinj,
      affineIndependent_of_subset hdata.2 (Finset.image_mono φ hu.2)⟩, ?_⟩
    intro t ht hinter
    obtain ⟨y, hyu, hyt⟩ := hinter
    rw [← image_convexHull_simplicialMap K φ (hBK hu) huinj] at hyu
    obtain ⟨w, hwu, hw⟩ := hyu
    have hwz : w = z := htrace.subset
      ⟨(boundaryComplex (m + 1) K).convexHull_subset_space (hBd hu) hwu,
        by change simplicialMap K φ w ∈ L.space; rw [hw]; exact L.convexHull_subset_space ht hyt⟩
    have hsu : s ⊆ u := face_subset_of_mem_openSimplex_of_mem_convexHull K hsK (hBK hu)
      hz (hwz ▸ hwu)
    have hueq : u = s := Finset.Subset.antisymm hu.2 hsu
    subst u
    exact htrans t ht ⟨y, by rw [← hw]; exact simplicialMap_mem_convexHull_image K φ hsK hwu, hyt⟩
  have hout : ∀ u ∈ (boundaryComplex (m + 1) K).faces, u ∉ B.faces →
      MapsTo (simplicialMap K φ) (convexHull ℝ (u : Set E)) L.spaceᶜ := by
    intro u hu huB w hw hwL
    have hwz : w = z := htrace.subset
      ⟨(boundaryComplex (m + 1) K).convexHull_subset_space hu hw, hwL⟩
    have hsu : s ⊆ u := face_subset_of_mem_openSimplex_of_mem_convexHull K hsK
      (boundaryComplex_faces_subset (m + 1) K hu) hz (hwz ▸ hw)
    obtain ⟨w, _, huw, hwcard, _⟩ := hu.2
    have hucard := (Finset.card_le_card huw).trans hwcard
    have hueq : u = s := (Finset.eq_of_subset_of_card_le hsu (by omega)).symm
    exact huB (hueq.symm ▸ show s ∈ B.faces from ⟨K.nonempty_of_mem_faces hsK, Finset.Subset.refl
        s⟩)
  have heven := even_ncard_boundary_preimage_of_transverse_subcomplex K B L hBK φ
    hK hL hdim hgood hout
  rw [htrace, Set.ncard_singleton] at heven
  exact (by decide : ¬Even (1 : ℕ)) heven

open Classical in
theorem boundary_preimage_ne_singleton_of_transverse_openSimplex
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (φ : E → F) {m n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdim : Module.finrank ℝ F = m + n + 1)
    {s : Finset E} (hs : s ∈ (boundaryComplex (m + 1) K).faces) (hscard : s.card = m + 1)
    {t : Finset F} (ht : t ∈ L.faces) (htcard : t.card = n + 2)
    {z : E} (hz : z ∈ Analysis.Convex.openSimplex s) (hφz : simplicialMap K φ z ∈ Analysis.Convex.openSimplex t)
    (hind : AffineIndependent ℝ (fun v : s => φ v))
    (hspan : vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) :
    (boundaryComplex (m + 1) K).space ∩ simplicialMap K φ ⁻¹' L.space ≠ {z} := by
  intro htrace
  apply boundary_preimage_ne_singleton_of_transverse_facet K L φ hK hL hdim hs hscard hz hind
    (fun u hu hinter => ?_) htrace
  obtain ⟨y, hys, hyu⟩ := hinter
  rw [← image_convexHull_simplicialMap K φ (boundaryComplex_faces_subset (m + 1) K hs)
    ((affineIndependent_image_iff s φ).mp hind).1] at hys
  obtain ⟨w, hws, hw⟩ := hys
  have hwz : w = z := htrace.subset
    ⟨(boundaryComplex (m + 1) K).convexHull_subset_space hs hws,
      by change simplicialMap K φ w ∈ L.space; rw [hw]; exact L.convexHull_subset_space hu hyu⟩
  have hzu : simplicialMap K φ z ∈ convexHull ℝ (u : Set F) := by
    rw [← hwz, hw]
    exact hyu
  have htu := face_subset_of_mem_openSimplex_of_mem_convexHull L ht hu hφz hzu
  have hucard := hL.card_le L hu
  have hut : u = t := (Finset.eq_of_subset_of_card_le htu (by omega)).symm
  simpa only [hut] using hspan

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryCrossingObstruction

section CircleMap

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem exists_piecewiseAffineOn_circle_of_paths
    {S : Set E} (hS : IsPLSphere 1 S) {p q : E} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    {f g : ℝ → F} (hf : IsPiecewiseAffineOn f (Icc 0 1))
    (hg : IsPiecewiseAffineOn g (Icc 0 1)) (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    ∃ (A B : Set E) (γ δ : ℝ → E) (H : E → F),
      IsPLHomeomorphOn γ (Icc 0 1) A ∧ IsPLHomeomorphOn δ (Icc 0 1) B ∧
        γ 0 = p ∧ γ 1 = q ∧ δ 0 = p ∧ δ 1 = q ∧ A ∪ B = S ∧ A ∩ B = {p, q} ∧
          IsPiecewiseAffineOn H S ∧ (∀ t ∈ Icc 0 1, H (γ t) = f t) ∧
            ∀ t ∈ Icc 0 1, H (δ t) = g t := by
  obtain ⟨A, B, γ, δ, hγ, hδ, hγ0, hγ1, hδ0, hδ1, hunion, hinter⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hS hp hq hpq
  let a := Function.invFunOn γ (Icc 0 1)
  let b := Function.invFunOn δ (Icc 0 1)
  have ha : IsPiecewiseAffineOn (f ∘ a) A := by
    have h := hf.comp hγ.isPiecewiseAffineOn_invFunOn
    rwa [show A ∩ Function.invFunOn γ (Icc 0 1) ⁻¹' Icc 0 1 = A from
      inter_eq_left.mpr hγ.symm.bijOn.mapsTo] at h
  have hb : IsPiecewiseAffineOn (g ∘ b) B := by
    have h := hg.comp hδ.isPiecewiseAffineOn_invFunOn
    rwa [show B ∩ Function.invFunOn δ (Icc 0 1) ⁻¹' Icc 0 1 = B from
      inter_eq_left.mpr hδ.symm.bijOn.mapsTo] at h
  have ha0 : a p = 0 := hγ0 ▸ hγ.bijOn.invOn_invFunOn.1 (by norm_num)
  have ha1 : a q = 1 := hγ1 ▸ hγ.bijOn.invOn_invFunOn.1 (by norm_num)
  have hb0 : b p = 0 := hδ0 ▸ hδ.bijOn.invOn_invFunOn.1 (by norm_num)
  have hb1 : b q = 1 := hδ1 ▸ hδ.bijOn.invOn_invFunOn.1 (by norm_num)
  have hcommon : EqOn (f ∘ a) (g ∘ b) (A ∩ B) := by
    rw [hinter]
    rintro x (rfl | rfl)
    · simpa only [Function.comp_apply, ha0, hb0] using h0
    · simpa only [Function.comp_apply, ha1, hb1] using h1
  let H := A.piecewise (f ∘ a) (g ∘ b)
  have hI : IsPLBall 1 (Icc (0 : ℝ) 1) := isPLBall_Icc (by norm_num)
  have hH : IsPiecewiseAffineOn H S := by
    rw [← hunion]
    exact ha.piecewise_of_isClosed hb (hI.of_isPLHomeomorphOn hγ).isPolyhedron.isClosed
      (hI.of_isPLHomeomorphOn hδ).isPolyhedron.isClosed hcommon
  refine ⟨A, B, γ, δ, H, hγ, hδ, hγ0, hγ1, hδ0, hδ1, hunion, hinter, hH, ?_, ?_⟩
  · intro t ht
    rw [show H (γ t) = f (a (γ t)) from piecewise_eq_of_mem A _ _ (hγ.bijOn.mapsTo ht)]
    exact congrArg f (hγ.bijOn.invOn_invFunOn.1 ht)
  · intro t ht
    have hright : H (δ t) = g (b (δ t)) := by
      by_cases hx : δ t ∈ A
      · rw [show H (δ t) = f (a (δ t)) from piecewise_eq_of_mem A _ _ hx]
        exact hcommon ⟨hx, hδ.bijOn.mapsTo ht⟩
      · exact piecewise_eq_of_notMem A _ _ hx
    rw [hright]
    exact congrArg g (hδ.bijOn.invOn_invFunOn.1 ht)

end DifferentialGeometry.Topology.PiecewiseLinear

end CircleMap

section OpenPLPath

open Set Metric Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_isPLPath_of_isOpen {S : Set E} (hS : IsOpen S)
    (hconn : IsPreconnected S) (x y : S) : ∃ γ : Path x y, IsPLPath γ := by
  let R : Set S := {z | ∃ γ : Path x z, IsPLPath γ}
  have hRopen : IsOpen R := by
    apply Metric.isOpen_iff.mpr
    rintro z ⟨γ, hγ⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS z z.property
    refine ⟨δ, hδ, fun w hw => ?_⟩
    have hseg : segment ℝ (z : E) (w : E) ⊆ S :=
      ((convex_ball (z : E) δ).segment_subset (mem_ball_self hδ) hw).trans hball
    exact ⟨γ.trans (segmentPath z w hseg), hγ.trans (isPLPath_segmentPath z w hseg)⟩
  have hRcompl : IsOpen Rᶜ := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS z z.property
    refine ⟨δ, hδ, fun w hw => ?_⟩
    rintro ⟨γ, hγ⟩
    have hseg : segment ℝ (w : E) (z : E) ⊆ S :=
      ((convex_ball (z : E) δ).segment_subset hw (mem_ball_self hδ)).trans hball
    exact hz ⟨γ.trans (segmentPath w z hseg), hγ.trans (isPLPath_segmentPath w z hseg)⟩
  have hx : x ∈ R := by
    refine ⟨Path.refl x, isPLPath_of_forall_eq _ (z := (x : E)) ?_⟩
    intro t ht
    rw [Path.extend_apply _ ht]
    rfl
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hconn
  have heq : R = univ := (show IsClopen R from ⟨isOpen_compl_iff.mp hRcompl, hRopen⟩).eq_univ ⟨x,
      hx⟩
  exact (heq.symm ▸ mem_univ y : y ∈ R)

theorem exists_piecewiseAffine_path_of_isOpen {S : Set E} (hS : IsOpen S)
    (hconn : IsPreconnected S) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ f : ℝ → E, IsPiecewiseAffineOn f (Icc 0 1) ∧ f 0 = x ∧ f 1 = y ∧
      MapsTo f (Icc 0 1) S := by
  obtain ⟨γ, hγ⟩ := exists_isPLPath_of_isOpen hS hconn (⟨x, hx⟩ : S) ⟨y, hy⟩
  exact ⟨fun t => (γ.extend t : E), hγ, by simp, by simp, fun t _ => (γ.extend t).property⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end OpenPLPath

section SingleIntersectionCircle

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem exists_piecewiseAffineOn_circle_single_intersection
    {S : Set E} (hS : IsPLSphere 1 S) {p q : E} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    {T : Set F} (hT : IsClosed T) (hconn : IsPreconnected Tᶜ)
    {x v : F} {r : ℝ} (hr : 0 < r)
    (hline : ∀ t ∈ Icc (-r) r, x + t • v ∈ T ↔ t = 0) :
    ∃ (A B : Set E) (γ δ : ℝ → E) (H : E → F),
      IsPLHomeomorphOn γ (Icc 0 1) A ∧ IsPLHomeomorphOn δ (Icc 0 1) B ∧
        A ∪ B = S ∧ A ∩ B = {γ 0, γ 1} ∧ IsPiecewiseAffineOn H univ ∧
          (∀ t ∈ Icc 0 1, H (γ t) = x + (r * t - r / 2) • v) ∧
            MapsTo H B Tᶜ ∧ S ∩ H ⁻¹' T = {γ (1 / 2)} := by
  let a := x + (-r / 2) • v
  let b := x + (r / 2) • v
  have ha : a ∈ Tᶜ := by
    intro h
    have := (hline (-r / 2) ⟨by linarith, by linarith⟩).mp h
    linarith
  have hb : b ∈ Tᶜ := by
    intro h
    have := (hline (r / 2) ⟨by linarith, by linarith⟩).mp h
    linarith
  obtain ⟨g, hg, hg0, hg1, hgT⟩ := exists_piecewiseAffine_path_of_isOpen
    hT.isOpen_compl hconn ha hb
  let f := AffineMap.lineMap (k := ℝ) a b
  have hf : IsPiecewiseAffineOn f (Icc 0 1) :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope f isHPolytope_Icc
  have hfval : ∀ t, f t = x + (r * t - r / 2) • v := by
    intro t
    change AffineMap.lineMap (k := ℝ) (x + (-r / 2) • v) (x + (r / 2) • v) t = _
    rw [AffineMap.lineMap_apply_module, smul_add, smul_add, smul_smul, smul_smul,
      add_add_add_comm, ← add_smul, sub_add_cancel, one_smul, ← add_smul]
    congr 2
    ring
  obtain ⟨A, B, γ, δ, H, hγ, hδ, hγ0, hγ1, _, _, hunion, hinter, hH, hHγ, hHδ⟩ :=
    exists_piecewiseAffineOn_circle_of_paths hS hp hq hpq hf hg
      (by simpa only [f, AffineMap.lineMap_apply_zero] using hg0.symm)
      (by simpa only [f, AffineMap.lineMap_apply_one] using hg1.symm)
  obtain ⟨G, _, hG, _, hfix, _, _⟩ :=
    hH.exists_lipschitz_extension hS.isPolyhedron isOpen_univ (subset_univ S)
  have hGA : ∀ t ∈ Icc 0 1, G (γ t) = x + (r * t - r / 2) • v := by
    intro t ht
    rw [hfix (hunion.subset (Or.inl (hγ.bijOn.mapsTo ht))), hHγ t ht, hfval]
  have hGB : MapsTo G B Tᶜ := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := hδ.bijOn.surjOn hz
    rw [hfix (hunion.subset (Or.inr (hδ.bijOn.mapsTo ht))), hHδ t ht]
    exact hgT ht
  refine ⟨A, B, γ, δ, G, hγ, hδ, hunion, by simpa only [hγ0, hγ1] using hinter,
    hG, hGA, hGB, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hzT⟩
    rcases hunion.symm.subset hz with hzA | hzB
    · obtain ⟨t, ht, rfl⟩ := hγ.bijOn.surjOn hzA
      rw [mem_preimage, hGA t ht] at hzT
      have htr : r * t - r / 2 ∈ Icc (-r) r := by
        constructor <;> nlinarith [ht.1, ht.2]
      have ht0 := (hline _ htr).mp hzT
      have htval : t = 1 / 2 := by nlinarith
      simp only [htval, mem_singleton_iff]
    · exact (hGB hzB hzT).elim
  · rintro rfl
    refine ⟨hunion.subset (Or.inl (hγ.bijOn.mapsTo (by norm_num))), ?_⟩
    rw [mem_preimage, hGA _ (by norm_num)]
    have heq : r * (1 / 2) - r / 2 = 0 := by ring
    rw [heq]
    exact (hline 0 ⟨by linarith, hr.le⟩).mpr rfl

open Classical in
omit [FiniteDimensional ℝ E] in
theorem exists_translate_circle_single_intersection_avoiding_finite
    {A B S Z : Set E} {γ : ℝ → E} {H : E → F}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A) (hB : IsCompact B) (hunion : A ∪ B = S)
    (hH : Continuous H) {T : Set F} (hT : IsClosed T) (hHB : MapsTo H B Tᶜ)
    {x v : F} {r : ℝ} (hr : 0 < r)
    (hA : ∀ t ∈ Icc 0 1, H (γ t) = x + (r * t - r / 2) • v)
    (hline : ∀ t ∈ Icc (-r) r, x + t • v ∈ T ↔ t = 0) (hZ : Z.Finite) :
    ∃ a t : ℝ, t ∈ Ioo 0 1 ∧ γ t ∉ Z ∧ a = r / 2 - r * t ∧
      MapsTo (fun z => H z + a • v) B Tᶜ ∧
        S ∩ (fun z => H z + a • v) ⁻¹' T = {γ t} := by
  have hevent : ∀ᶠ t : ℝ in nhds (1 / 2), ∀ z ∈ B, H z + (r / 2 - r * t) • v ∈ Tᶜ := by
    apply hB.eventually_forall_of_forall_eventually
    intro z hz
    have hc : Continuous (fun w : ℝ × E => H w.2 + (r / 2 - r * w.1) • v) := by fun_prop
    have heq : r / 2 - r * (1 / 2) = 0 := by ring
    exact
      (hc.tendsto (1 / 2, z)).eventually (hT.isOpen_compl.mem_nhds (by
        simpa only [heq, zero_smul, add_zero] using hHB hz))
  have hnhds : {t : ℝ | (∀ z ∈ B, H z + (r / 2 - r * t) • v ∈ Tᶜ) ∧ t ∈ Ioo 0 1} ∈
      nhds (1 / 2) := Filter.inter_mem hevent (isOpen_Ioo.mem_nhds (by norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hbad : (Function.invFunOn γ (Icc 0 1) '' Z).Finite := hZ.image _
  obtain ⟨t, ht, havoid⟩ := ((Set.Ioo_infinite
    (show (1 / 2 : ℝ) - ε < 1 / 2 + ε by linarith)).sdiff hbad).nonempty
  have htball : t ∈ Metric.ball (1 / 2 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨hBt, ht01⟩ := hball htball
  have htcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht01
  have htZ : γ t ∉ Z := by
    intro h
    exact havoid ⟨γ t, h, hγ.bijOn.invOn_invFunOn.1 htcc⟩
  refine ⟨r / 2 - r * t, t, ht01, htZ, rfl, hBt, ?_⟩
  have hvalue : ∀ u ∈ Icc 0 1,
      H (γ u) + (r / 2 - r * t) • v = x + (r * (u - t)) • v := by
    intro u hu
    rw [hA u hu, add_assoc, ← add_smul]
    congr 2
    ring
  ext z
  constructor
  · rintro ⟨hz, hzT⟩
    rcases hunion.symm.subset hz with hzA | hzB
    · obtain ⟨u, hu, rfl⟩ := hγ.bijOn.surjOn hzA
      rw [mem_preimage, hvalue u hu] at hzT
      have hrut : r * (u - t) ∈ Icc (-r) r := by
        constructor <;> nlinarith [hu.1, hu.2, ht01.1, ht01.2]
      have heq := (hline _ hrut).mp hzT
      have hut : u = t := by nlinarith
      simp only [hut, mem_singleton_iff]
    · exact (hBt z hzB hzT).elim
  · rintro rfl
    refine ⟨hunion.subset (Or.inl (hγ.bijOn.mapsTo htcc)), ?_⟩
    rw [mem_preimage, hvalue t htcc, sub_self, mul_zero]
    exact (hline 0 ⟨by linarith, hr.le⟩).mpr rfl

end DifferentialGeometry.Topology.PiecewiseLinear

end SingleIntersectionCircle

section TransverseSegment

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_transverse_segment_at_openSimplex
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card) {x : E} (hx : x ∈ Analysis.Convex.openSimplex s)
    (hdim : Module.finrank ℝ E = s.card) :
    ∃ v : E, ∃ r : ℝ, 0 < r ∧ v ∉ vectorSpan ℝ (s : Set E) ∧
      Submodule.span ℝ {v} ⊔ vectorSpan ℝ (s : Set E) = ⊤ ∧
        ∀ t ∈ Icc (-r) r, x + t • v ∈ K.space ↔ t = 0 := by
  obtain ⟨z, hz⟩ := K.nonempty_of_mem_faces hs
  let _ : Nonempty s := ⟨⟨z, hz⟩⟩
  have hrange : range ((↑) : s → E) = (s : Set E) := by ext y; simp
  have hrank : Module.finrank ℝ (vectorSpan ℝ (s : Set E)) + 1 = s.card := by
    have h := (K.indep hs).finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (range ((↑) : s → E))) + 1 = Fintype.card s at h
    rw [hrange] at h
    simpa only [Fintype.card_coe] using h
  have hproper : vectorSpan ℝ (s : Set E) ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, hdim] at hrank
    omega
  obtain ⟨v, hv⟩ := SetLike.exists_not_mem_of_ne_top (vectorSpan ℝ (s : Set E)) hproper rfl
  have hsup : Submodule.span ℝ {v} ⊔ vectorSpan ℝ (s : Set E) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [sup_comm, Submodule.finrank_sup_span_singleton hv, hrank, hdim]
  have hlocal := eventually_mem_space_iff_sub_mem_vectorSpan K hs hmax hx
  have htend : Filter.Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
  have hline : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ K.space ↔ t = 0 := by
    filter_upwards [htend.eventually hlocal] with t ht
    rw [ht, add_sub_cancel_left]
    constructor
    · intro h
      by_contra ht0
      exact hv ((Submodule.smul_mem_iff _ ht0).mp h)
    · rintro rfl
      simpa only [zero_smul] using (vectorSpan ℝ (s : Set E)).zero_mem
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hline
  refine ⟨v, δ / 2, half_pos hδ, hv, hsup, fun t ht => hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  exact (abs_le.mpr ht).trans_lt (by linarith)

open Classical in
theorem IsCombinatorialManifold.exists_transverse_segment
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdim : Module.finrank ℝ E = 3)
    (hne : K.space.Nonempty) :
    ∃ s ∈ K.faces, ∃ x ∈ Analysis.Convex.openSimplex s, ∃ v : E, ∃ r : ℝ,
      s.card = 3 ∧ 0 < r ∧ v ∉ vectorSpan ℝ (s : Set E) ∧
        Submodule.span ℝ {v} ⊔ vectorSpan ℝ (s : Set E) = ⊤ ∧
          ∀ t ∈ Icc (-r) r, x + t • v ∈ K.space ↔ t = 0 := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨a, ha, _⟩ := K.mem_space_iff.mp hp
  obtain ⟨s, hs, _, hcard⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_face_superset_card_eq ha
  have hmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card := by
    intro u hu _
    rw [hcard]
    exact hK.card_le K hu
  have hx := centroid_mem_openSimplex (K.nonempty_of_mem_faces hs)
  obtain ⟨v, r, hr, hv, hspan, hline⟩ :=
    exists_transverse_segment_at_openSimplex K hs hmax hx (hdim.trans hcard.symm)
  exact ⟨s, hs, s.centroid ℝ id, hx, v, r, hcard, hr, hv, hspan, hline⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end TransverseSegment

section SurfaceSeparation

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem affineIndependent_of_card_eq_two_of_injOn
    {s : Finset E} (hs : s.card = 2) {f : E → F} (hf : InjOn f (s : Set E)) :
    AffineIndependent ℝ (fun x : s => f x) := by
  apply (affineIndependent_image_iff s f).mpr
  refine ⟨hf, ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  have hne : f a ≠ f b := fun h => hab (hf (by simp) (by simp) h)
  have hrange : range (![f a, f b] : Fin 2 → F) = (Finset.image f {a, b} : Set F) := by
    ext y
    simp [or_comm]
  have h := (affineIndependent_of_ne ℝ hne).range
  change AffineIndependent ℝ ((↑) : range (![f a, f b] : Fin 2 → F) → F) at h
  rw [hrange] at h
  exact h

open Classical in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem span_singleton_le_vectorSpan_image_of_affine_line
    {s : Finset E} (hs : s.card = 2) {f : E → F} (hf : InjOn f (s : Set E))
    {x v : F} (hline : ∀ y ∈ s, ∃ a : ℝ, f y = x + a • v) :
    Submodule.span ℝ {v} ≤ vectorSpan ℝ (s.image f : Set F) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  obtain ⟨α, hα⟩ := hline a (by simp)
  obtain ⟨β, hβ⟩ := hline b (by simp)
  have hne : α - β ≠ 0 := by
    intro h
    have heq : f a = f b := by rw [hα, hβ, sub_eq_zero.mp h]
    exact hab (hf (by simp) (by simp) heq)
  rw [Submodule.span_le, Set.singleton_subset_iff]
  change v ∈ vectorSpan ℝ (Finset.image f {a, b} : Set F)
  apply (Submodule.smul_mem_iff _ hne).mp
  have h := vsub_mem_vectorSpan ℝ
    (show f a ∈ (Finset.image f {a, b} : Set F) by simp)
    (show f b ∈ (Finset.image f {a, b} : Set F) by simp)
  simpa only [vsub_eq_sub, hα, hβ, add_sub_add_left_eq_sub, ← sub_smul] using h

private theorem injOn_of_affine_line_parameter {A : Set E} {γ : ℝ → E} {H : E → F}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A) {x v : F} {r : ℝ} (hr : r ≠ 0) (hv : v ≠ 0)
    (hH : ∀ t ∈ Icc 0 1, H (γ t) = x + (r * t - r / 2) • v) : InjOn H A := by
  intro a ha b hb hab
  obtain ⟨u, hu, rfl⟩ := hγ.bijOn.surjOn ha
  obtain ⟨w, hw, rfl⟩ := hγ.bijOn.surjOn hb
  rw [hH u hu, hH w hw] at hab
  have heq : (r * u - r / 2) • v = (r * w - r / 2) • v := add_left_cancel hab
  have hc : r * u - r / 2 = r * w - r / 2 := (smul_left_injective ℝ hv) heq
  have huw : u = w := mul_left_cancel₀ hr (by linarith : r * u = r * w)
  rw [huw]

open Classical in
private theorem not_isPreconnected_compl_of_disk [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces] (hDball : IsPLBall 2 D.space)
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hdim : Module.finrank ℝ F = 3)
    (hne : L.space.Nonempty) : ¬ IsPreconnected L.spaceᶜ := by
  intro hconn
  obtain ⟨t, ht, x, hx, v, r, htcard, hr, hv, hspan, hline⟩ :=
    hL.exists_transverse_segment L hdim hne
  have hv0 : v ≠ 0 := fun heq => hv (heq ▸ (vectorSpan ℝ (t : Set F)).zero_mem)
  have hDman := hDball.isCombinatorialManifoldWithBoundary
  let S := (boundaryComplex 2 D).space
  have hS : IsPLSphere 1 S := isPLSphere_boundaryComplex_space_of_isPLBall D hDball
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_ne_mem_of_isPLSphere_one hS
  obtain ⟨A, B, γ, δ, H, hγ, hδ, hunion, _, hH, hHA, hHB, _⟩ :=
    exists_piecewiseAffineOn_circle_single_intersection hS hp hq hpq
      (isPolyhedron_space L).isClosed hconn hr hline
  have hI : IsPLBall 1 (Icc (0 : ℝ) 1) := isPLBall_Icc (by norm_num)
  have hA := (hI.of_isPLHomeomorphOn hγ).isPolyhedron
  have hB := (hI.of_isPLHomeomorphOn hδ).isPolyhedron
  have hAD : A ⊆ D.space := (subset_union_left.trans hunion.subset).trans
    (boundaryComplex_space_subset 2 D)
  obtain ⟨D', hD', hD'fin, hAff⟩ :=
    (hH.mono_of_isPolyhedron (isPolyhedron_space D) (subset_univ
        _)).exists_isSubdivision_affineOn_faces D
  let _ : Finite D'.faces := hD'fin.to_subtype
  obtain ⟨R, hR, hRfin, hcover⟩ := exists_isSubdivision_subcomplexes D'
    (fun _ : Unit => A) (fun _ => hA) (fun _ => hAD.trans hD'.space_eq.symm.subset)
  let _ : Finite R.faces := hRfin.to_subtype
  have hRD := hR.trans hD'
  have hRman := hDman.of_isSubdivision hRD
  have hRS : (boundaryComplex 2 R).space = S := boundaryComplex_space_of_isSubdivision D R hDman hRD
  have hRAff : ∀ s ∈ R.faces, ∃ f : E →ᵃ[ℝ] F,
      EqOn H f (convexHull ℝ (s : Set E)) := by
    intro s hs
    obtain ⟨u, hu, hsu⟩ := hR.exists_face_subset hs
    obtain ⟨f, hf⟩ := hAff u hu
    exact ⟨f, hf.mono hsu⟩
  obtain ⟨a, u, hu, huZ, ha, hBavoid, htrace⟩ :=
    exists_translate_circle_single_intersection_avoiding_finite hγ hB.isCompact hunion
      (continuousOn_univ.mp hH.continuousOn) (isPolyhedron_space L).isClosed hHB hr hHA hline
      (SimplicialComplex.finite_vertices R)
  let φ : E → F := fun z => H z + a • v
  have hφAff : ∀ s ∈ R.faces, ∃ f : E →ᵃ[ℝ] F,
      EqOn φ f (convexHull ℝ (s : Set E)) := by
    intro s hs
    obtain ⟨f, hf⟩ := hRAff s hs
    refine ⟨f + AffineMap.const ℝ _ (a • v), fun z hz => ?_⟩
    change H z + a • v = f z + a • v
    rw [hf hz]
  have hsimp : EqOn (simplicialMap R φ) φ R.space := simplicialMap_eq_of_forall_affineOn R φ hφAff
  have hzA : γ u ∈ A := hγ.bijOn.mapsTo (Ioo_subset_Icc_self hu)
  have hzS : γ u ∈ S := hunion.subset (Or.inl hzA)
  have hzR : γ u ∈ (boundaryComplex 2 R).space := hRS.symm ▸ hzS
  obtain ⟨s, hs, hzs⟩ := exists_face_mem_openSimplex (boundaryComplex 2 R) hzR
  have hsR := boundaryComplex_faces_subset 2 R hs
  have hscard : s.card = 2 := by
    obtain ⟨w, _, hsw, hwcard, _⟩ := hs.2
    have hle := (Finset.card_le_card hsw).trans hwcard
    have hpos := Finset.card_pos.mpr (R.nonempty_of_mem_faces hsR)
    by_contra hnecard
    have hsone : s.card = 1 := by omega
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hsone
    have heq : γ u = z := by
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull _ hzs
    apply huZ
    change {γ u} ∈ R.faces
    simpa only [heq] using hsR
  have hsA : convexHull ℝ (s : Set E) ⊆ A := by
    have hzA' := hzA
    rw [hcover ()] at hzA'
    obtain ⟨w, ⟨hw, hwA⟩, hzw⟩ := mem_iUnion₂.mp hzA'
    exact (convexHull_mono (Finset.coe_subset.mpr
      (face_subset_of_mem_openSimplex_of_mem_convexHull R hsR hw hzs hzw))).trans hwA
  have hHin : InjOn H A := injOn_of_affine_line_parameter hγ hr.ne' hv0 hHA
  have hφin : InjOn φ (s : Set E) := by
    intro z hz w hw heq
    exact hHin (hsA (subset_convexHull ℝ _ hz)) (hsA (subset_convexHull ℝ _ hw))
      (add_right_cancel heq)
  have hind := affineIndependent_of_card_eq_two_of_injOn hscard hφin
  have hvspan : Submodule.span ℝ {v} ≤ vectorSpan ℝ (s.image φ : Set F) := by
    apply span_singleton_le_vectorSpan_image_of_affine_line (x := x) hscard hφin
    intro z hz
    obtain ⟨b, hb, rfl⟩ := hγ.bijOn.surjOn (hsA (subset_convexHull ℝ _ hz))
    refine ⟨r * b - r / 2 + a, ?_⟩
    change H (γ b) + a • v = _
    rw [hHA b hb, add_assoc, ← add_smul]
  have htrans : vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤ := by
    apply top_unique
    rw [← hspan]
    exact sup_le_sup hvspan le_rfl
  have hφz : simplicialMap R φ (γ u) = x := by
    rw [hsimp (boundaryComplex_space_subset 2 R hzR)]
    change H (γ u) + a • v = x
    rw [hHA u (Ioo_subset_Icc_self hu), add_assoc, ← add_smul, ha]
    have heq : r * u - r / 2 + (r / 2 - r * u) = 0 := by ring
    rw [heq, zero_smul, add_zero]
  have htrace' : (boundaryComplex 2 R).space ∩ simplicialMap R φ ⁻¹' L.space = {γ u} := by
    rw [← htrace]
    ext z
    constructor
    · rintro ⟨hz, hzL⟩
      refine ⟨hRS ▸ hz, ?_⟩
      change φ z ∈ L.space
      rwa [mem_preimage, hsimp (boundaryComplex_space_subset 2 R hz)] at hzL
    · rintro ⟨hz, hzL⟩
      have hz' : z ∈ (boundaryComplex 2 R).space := hRS.symm ▸ hz
      refine ⟨hz', ?_⟩
      change simplicialMap R φ z ∈ L.space
      rw [hsimp (boundaryComplex_space_subset 2 R hz')]
      exact hzL
  exact boundary_preimage_ne_singleton_of_transverse_openSimplex R L φ hRman hL hdim
    hs hscard ht htcard hzs (hφz.symm ▸ hx) hind htrans htrace'

open Classical in
theorem IsCombinatorialManifold.not_isPreconnected_compl [FiniteDimensional ℝ F]
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hdim : Module.finrank ℝ F = 3)
    (hne : L.space.Nonempty) : ¬ IsPreconnected L.spaceᶜ := by
  let D := simplexComplex (stdVertices 1) (stdVertices_affineIndependent 1)
  let _ : Finite D.faces := (simplexComplex_faces_finite _ _).to_subtype
  have hDspace : D.space = Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := by
    rw [simplexComplex_space _ _ (Finset.card_pos.mp (by rw [card_stdVertices]; norm_num)),
      convexHull_stdVertices]
  have hDball : IsPLBall 2 D.space := hDspace.symm ▸ isPLBall_stdSimplex 2
  exact not_isPreconnected_compl_of_disk D hDball L hL hdim hne

end DifferentialGeometry.Topology.PiecewiseLinear

end SurfaceSeparation

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifold.exists_connected_neighborhood_pair_sdiff
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hdim : Module.finrank ℝ E = 3)
    {p : E} (hp : p ∈ L.space) {U : Set E} (hU : U ∈ 𝓝 p) :
    ∃ C ∈ 𝓝 p, C ⊆ U ∧
      ∃ A B : Set E, IsConnected A ∧ IsConnected B ∧ A ∪ B = C \ L.space ∧
        C ∩ L.space ⊆ closure A ∧ C ∩ L.space ⊆ closure B := by
  obtain ⟨T, hT, hTcard, hLT⟩ := exists_affineIndependent_openSimplex_superset 3 hdim
    (isPolyhedron_space L).isCompact.isBounded
  let K := simplexComplex T hT
  let _ : Finite K.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hKspace : K.space = convexHull ℝ (T : Set E) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hKball : IsPLBall 3 K.space := hKspace.symm ▸
    isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hK := hKball.isCombinatorialManifoldWithBoundary
  have hint : interior K.space = Analysis.Convex.openSimplex T := by
    rw [hKspace, interior_convexHull_eq_openSimplex hT (by omega)]
  have hLint : L.space ⊆ interior K.space := hLT.trans hint.symm.subset
  have hpB : p ∉ (boundaryComplex 3 K).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK]
    exact fun h => h.2 (hLint hp)
  obtain ⟨C, _, hCU, hCnhds, _, a, ha, b, hb, _, hunion, _, _, _, hinter⟩ :=
    hK.exists_isPLBall_neighborhood_pair_sdiff hL (hLint.trans interior_subset) hp hpB
      (nhdsWithin_le_nhds hU)
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (hLint hp))] at hCnhds
  refine ⟨C, hCnhds, hCU.trans inter_subset_right,
    connectedComponentIn (C \ L.space) a, connectedComponentIn (C \ L.space) b,
    isConnected_connectedComponentIn_iff.mpr ha, isConnected_connectedComponentIn_iff.mpr hb,
    hunion, hinter.symm.subset.trans inter_subset_left, hinter.symm.subset.trans inter_subset_right⟩

open Classical in
theorem IsCombinatorialManifold.exists_connectedComponentIn_pair_compl
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hdim : Module.finrank ℝ E = 3)
    (hconn : IsConnected L.space) :
    ∃ a ∈ L.spaceᶜ, ∃ b ∈ L.spaceᶜ,
      let A := connectedComponentIn L.spaceᶜ a
      let B := connectedComponentIn L.spaceᶜ b
      Disjoint A B ∧ A ∪ B = L.spaceᶜ ∧ closure A ∪ closure B = univ ∧
        closure A ∩ closure B = L.space ∧ frontier A = L.space ∧ frontier B = L.space := by
  let _ : LocallyConnectedSpace (univ : Set E) := isOpen_univ.locallyConnectedSpace
  have hsep : ¬IsPreconnected ((univ : Set E) \ L.space) := by
    simpa only [← compl_eq_univ_sdiff] using hL.not_isPreconnected_compl L hdim hconn.nonempty
  obtain ⟨a, ha, b, hb, hdis, hunion, hclunion, hinter⟩ :=
    Topology.exists_connectedComponentIn_pair_sdiff_of_local_separation isPreconnected_univ
      isClosed_univ hconn (isPolyhedron_space L).isClosed (subset_univ L.space)
      (fun p hp => by
        simpa only [nhdsWithin_univ] using
          hL.exists_connected_neighborhood_pair_sdiff L hdim hp Filter.univ_mem) hsep
  simp only [← compl_eq_univ_sdiff] at ha hb hdis hunion hclunion hinter
  have hfront (c : E) (hsub : L.space ⊆ closure (connectedComponentIn L.spaceᶜ c)) :
      frontier (connectedComponentIn L.spaceᶜ c) = L.space := by
    have hopen := (isPolyhedron_space L).isClosed.isOpen_compl.connectedComponentIn (x := c)
    rw [frontier, hopen.interior_eq]
    ext z
    constructor
    · rintro ⟨hz, hnot⟩
      by_contra hzL
      exact hnot ((closure_connectedComponentIn_inter L.spaceᶜ c).subset ⟨hz, hzL⟩)
    · intro hz
      exact ⟨hsub hz, fun hzC => connectedComponentIn_subset L.spaceᶜ c hzC hz⟩
  exact ⟨a, ha, b, hb, hdis, hunion, hclunion, hinter,
    hfront a (hinter.symm.subset.trans inter_subset_left),
    hfront b (hinter.symm.subset.trans inter_subset_right)⟩

open Classical in
theorem IsCombinatorialManifold.isTwoSided
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hdim : Module.finrank ℝ E = 3)
    (hconn : IsConnected L.space) : Topology.IsTwoSided L.space := by
  obtain ⟨a, _, b, _, hdis, hunion, _, hinter, _, _⟩ :=
    hL.exists_connectedComponentIn_pair_compl L hdim hconn
  let A := connectedComponentIn L.spaceᶜ a
  let B := connectedComponentIn L.spaceᶜ b
  have hAopen : IsOpen A := (isPolyhedron_space L).isClosed.isOpen_compl.connectedComponentIn
  have hBopen : IsOpen B := (isPolyhedron_space L).isClosed.isOpen_compl.connectedComponentIn
  intro x hx
  rw [hconn.isPreconnected.connectedComponentIn hx]
  refine ⟨univ, Filter.univ_mem, ?_⟩
  intro W hW _ _ hpre
  have hxW := mem_nhdsSet_iff_forall.mp hW x hx
  have hxAB := hinter.symm.subset hx
  obtain ⟨p, hpW, hpA⟩ := (mem_closure_iff_nhds.mp hxAB.1) W hxW
  obtain ⟨q, hqW, hqB⟩ := (mem_closure_iff_nhds.mp hxAB.2) W hxW
  have hAsub : A ⊆ L.spaceᶜ := connectedComponentIn_subset _ _
  have hBsub : B ⊆ L.spaceᶜ := connectedComponentIn_subset _ _
  obtain ⟨z, _, hzA, hzB⟩ := hpre A B hAopen hBopen
    (fun z hz => hunion.symm.subset hz.2)
    ⟨p, ⟨hpW, hAsub hpA⟩, hpA⟩ ⟨q, ⟨hqW, hBsub hqB⟩, hqB⟩
  exact disjoint_left.mp hdis hzA hzB

end DifferentialGeometry.Topology.PiecewiseLinear
