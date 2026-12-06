/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Geometry.Manifold.HasGroupoid
public import DifferentialGeometry.Topology.PiecewiseLinear.StdSimplexCone
public import DifferentialGeometry.Topology.PiecewiseLinear.Mesh

@[expose] public section

section GeneratedSubcomplex

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def subcomplexGeneratedBy (K : Geometry.SimplicialComplex ℝ E) (A : Set (Finset E)) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | ∃ t ∈ K.faces ∩ A, s ⊆ t ∧ s.Nonempty}
  isRelLowerSet_faces := by
    rintro s ⟨t, ht, hst, hs⟩
    exact ⟨hs, fun u hus hu => ⟨t, ht, hus.trans hst, hu⟩⟩
  indep hs := K.indep (K.down_closed hs.choose_spec.1.1 hs.choose_spec.2.1 hs.choose_spec.2.2)
  inter_subset_convexHull hs ht := K.inter_subset_convexHull
    (K.down_closed hs.choose_spec.1.1 hs.choose_spec.2.1 hs.choose_spec.2.2)
    (K.down_closed ht.choose_spec.1.1 ht.choose_spec.2.1 ht.choose_spec.2.2)

theorem subcomplexGeneratedBy_faces_subset (K : Geometry.SimplicialComplex ℝ E) (A : Set (Finset E))
    :
    (subcomplexGeneratedBy K A).faces ⊆ K.faces := by
  rintro s ⟨t, ht, hst, hs⟩
  exact K.down_closed ht.1 hst hs

theorem subcomplexGeneratedBy_faces_finite (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (A : Set (Finset E)) : (subcomplexGeneratedBy K A).faces.Finite :=
  (Set.toFinite K.faces).subset (subcomplexGeneratedBy_faces_subset K A)

theorem subcomplexGeneratedBy_space (K : Geometry.SimplicialComplex ℝ E) (A : Set (Finset E)) :
    (subcomplexGeneratedBy K A).space = ⋃ t ∈ K.faces ∩ A, convexHull ℝ (t : Set E) := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, ⟨t, ht, hst, -⟩, hxs⟩ := (subcomplexGeneratedBy K A).mem_space_iff.mp hx
    exact mem_iUnion₂.mpr ⟨t, ht, convexHull_mono (Finset.coe_subset.mpr hst) hxs⟩
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    exact (subcomplexGeneratedBy K A).convexHull_subset_space
      ⟨t, ht, Finset.Subset.rfl, K.nonempty_of_mem_faces ht.1⟩ hxt

theorem exists_face_superset_card_eq_subcomplexGeneratedBy
    (K : Geometry.SimplicialComplex ℝ E) (A : Set (Finset E)) {n : ℕ}
    (hcard : ∀ t ∈ K.faces ∩ A, t.card = n) {s : Finset E}
    (hs : s ∈ (subcomplexGeneratedBy K A).faces) :
    ∃ t ∈ (subcomplexGeneratedBy K A).faces, s ⊆ t ∧ t.card = n := by
  obtain ⟨t, ht, hst, -⟩ := hs
  exact ⟨t, ⟨t, ht, Finset.Subset.rfl, K.nonempty_of_mem_faces ht.1⟩, hst, hcard t ht⟩

theorem mem_subcomplexGeneratedBy_faces_of_card
    (K : Geometry.SimplicialComplex ℝ E) (A : Set (Finset E)) {n : ℕ}
    (hcard : ∀ t ∈ K.faces ∩ A, t.card = n) {s : Finset E} (hscard : s.card = n) :
    s ∈ (subcomplexGeneratedBy K A).faces ↔ s ∈ K.faces ∩ A := by
  constructor
  · rintro ⟨t, ht, hst, -⟩
    have heq : s = t := Finset.eq_of_subset_of_card_le hst (by rw [hcard t ht, hscard])
    exact heq.symm ▸ ht
  · intro hs
    exact ⟨s, hs, Finset.Subset.rfl, K.nonempty_of_mem_faces hs.1⟩

theorem subcomplexGeneratedBy_compl_compl (K A : Geometry.SimplicialComplex ℝ E) {n : ℕ}
    (hAK : A.faces ⊆ K.faces) (hK : ∀ t ∈ K.faces, t.card ≤ n)
    (hA : ∀ s ∈ A.faces, ∃ t ∈ A.faces, s ⊆ t ∧ t.card = n) :
    subcomplexGeneratedBy K (subcomplexGeneratedBy K A.facesᶜ).facesᶜ = A := by
  classical
  ext s
  constructor
  · rintro ⟨t, ⟨htK, htR⟩, hst, hs⟩
    have htA : t ∈ A.faces := by
      by_contra ht
      exact htR ⟨t, ⟨htK, ht⟩, Finset.Subset.rfl, K.nonempty_of_mem_faces htK⟩
    exact A.down_closed htA hst hs
  · intro hs
    obtain ⟨t, ht, hst, htcard⟩ := hA s hs
    refine ⟨t, ⟨hAK ht, ?_⟩, hst, A.nonempty_of_mem_faces hs⟩
    rintro ⟨u, ⟨huK, huA⟩, htu, _⟩
    have heq : t = u := Finset.eq_of_subset_of_card_le htu (by rw [htcard]; exact hK u huK)
    exact huA (heq ▸ ht)

end DifferentialGeometry.Topology.PiecewiseLinear

end GeneratedSubcomplex

section SimplexComplex

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Simplex

variable (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))

def simplexComplex : Geometry.SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ s ⊆ T}
  isRelLowerSet_faces := by
    rintro s ⟨hne, hsT⟩
    exact ⟨hne, fun t hts ht => ⟨ht, hts.trans hsT⟩⟩
  indep hs := affineIndependent_of_subset hT hs.2
  inter_subset_convexHull hs ht := convexHull_inter_subset_of_affineIndependent hT hs.2 ht.2

theorem mem_simplexComplex_faces_iff {s : Finset E} :
    s ∈ (simplexComplex T hT).faces ↔ s.Nonempty ∧ s ⊆ T := Iff.rfl

theorem simplexComplex_faces_finite : (simplexComplex T hT).faces.Finite :=
  (Set.toFinite (T.powerset : Set (Finset E))).subset fun _ hs =>
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr hs.2)

theorem simplexComplex_space (hne : T.Nonempty) :
    (simplexComplex T hT).space = convexHull ℝ (T : Set E) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := (simplexComplex T hT).mem_space_iff.mp hx
    exact convexHull_mono (Finset.coe_subset.mpr hs.2) hxs
  · exact (simplexComplex T hT).convexHull_subset_space ⟨hne, subset_rfl⟩

theorem simplexComplex_space_subset : (simplexComplex T hT).space ⊆ convexHull ℝ (T : Set E) := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := (simplexComplex T hT).mem_space_iff.mp hx
  exact convexHull_mono (Finset.coe_subset.mpr hs.2) hxs

theorem simplexBoundary_faces_subset_simplexComplex :
    (simplexBoundary T hT).faces ⊆ (simplexComplex T hT).faces := fun _ hs => ⟨hs.2.1, hs.1⟩

theorem isConeBase_simplexComplex [DecidableEq E] {p : E} (hpT : p ∉ T)
    (hpind : AffineIndependent ℝ ((↑) : {x // x ∈ (insert p T : Finset E)} → E)) :
    IsConeBase p (simplexComplex T hT) where
  notMem_space := fun hp =>
    notMem_convexHull_of_affineIndependent_insert hpT hpind (simplexComplex_space_subset T hT hp)
  indep := by
    rintro σ ⟨-, hσT⟩
    refine hpind.mono (t := ((insert p T : Finset E) : Set E)) ?_
    rw [Finset.coe_insert]
    exact Set.insert_subset_insert (Finset.coe_subset.mpr hσT)
  radial := by
    intro x hx y hy t ht hyx
    have hxT : x ∈ convexHull ℝ (T : Set E) := simplexComplex_space_subset T hT hx
    have hyT : y ∈ convexHull ℝ (T : Set E) := simplexComplex_space_subset T hT hy
    by_contra hne
    have ht1 : t ≠ 1 := fun h => hne (by rw [hyx, h, one_smul, add_sub_cancel])
    have h1t : (1 : ℝ) - t ≠ 0 := sub_ne_zero.mpr ht1.symm
    obtain ⟨a, -, ha1, hax⟩ := mem_convexHull_iff_exists_weights.mp hxT
    obtain ⟨b, -, hb1, hby⟩ := mem_convexHull_iff_exists_weights.mp hyT
    refine (affineIndependent_insert_iff hpT hT).mp hpind ⟨fun v => (b v - t * a v) / (1 - t), ?_,
        ?_⟩
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ha1, hb1, mul_one,
        div_self h1t]
    · calc ∑ v ∈ T, ((b v - t * a v) / (1 - t)) • v
          = (1 - t)⁻¹ • (∑ v ∈ T, b v • v - t • ∑ v ∈ T, a v • v) := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [div_eq_inv_mul, mul_smul, sub_smul, mul_smul]
        _ = p := by
            rw [hby, hax, hyx]
            have hcombo : p + t • (x - p) - t • x = (1 - t) • p := by
              rw [smul_sub, sub_smul, one_smul]
              abel
            rw [hcombo, smul_smul, inv_mul_cancel₀ h1t, one_smul]

end Simplex

theorem IsConeBase.isPLBall_of_isPLBall [FiniteDimensional ℝ E] [DecidableEq E] {p : E}
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL : IsConeBase p L) {n : ℕ}
    (hB : IsPLBall n L.space) : IsPLBall (n + 1) (coneComplex hL).space := by
  classical
  let q : Fin (n + 2) → ℝ := Pi.single 0 1
  have hq : q ∈ stdVertices n := by
    rw [stdVertices]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  have hT₀ : AffineIndependent ℝ ((↑) : (stdVertices n).erase q → Fin (n + 2) → ℝ) :=
    affineIndependent_of_subset (stdVertices_affineIndependent n) (Finset.erase_subset q _)
  have hqT₀ : q ∉ (stdVertices n).erase q := Finset.notMem_erase q _
  have hins : insert q ((stdVertices n).erase q) = stdVertices n := Finset.insert_erase hq
  have hind : AffineIndependent ℝ
      ((↑) : {x // x ∈ (insert q ((stdVertices n).erase q) : Finset (Fin (n + 2) → ℝ))} →
        Fin (n + 2) → ℝ) := by
    rw [hins]
    exact stdVertices_affineIndependent n
  have hcard : ((stdVertices n).erase q).card = n + 1 := by
    have h1 := Finset.card_erase_of_mem hq
    have h2 := card_stdVertices n
    omega
  have hne : ((stdVertices n).erase q).Nonempty := Finset.card_pos.mp (by omega)
  have hcone := isConeBase_simplexComplex _ hT₀ hqT₀ hind
  have hfin := (simplexComplex_faces_finite _ hT₀).to_subtype
  have hball : IsPLBall n (simplexComplex _ hT₀).space := by
    rw [simplexComplex_space _ hT₀ hne]
    exact isPLBall_convexHull_of_affineIndependent _ hT₀ hcard
  obtain ⟨f, hf⟩ := hB
  obtain ⟨f₀, hf₀⟩ := hball
  obtain ⟨g, hg, -, -, -⟩ := exists_isPLHomeomorphOn_coneComplex hL hcone (hf.symm.trans hf₀)
  have hspace' : (coneComplex hcone).space =
      convexHull ℝ ((insert q ((stdVertices n).erase q) : Finset (Fin (n + 2) → ℝ)) :
        Set (Fin (n + 2) → ℝ)) := by
    ext x
    rw [mem_coneComplex_space_iff, simplexComplex_space _ hT₀ hne]
    constructor
    · rintro (rfl | ⟨z, hz, s, hs0, hs1, rfl⟩)
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self q _))
      · exact mem_convexHull_insert_of_combo hz hs0.le hs1
    · intro hx
      rcases exists_combo_of_mem_convexHull_insert hqT₀ hx with h | ⟨z, hz, s, hs0, hs1, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨z, hz, s, hs0, hs1, h⟩
  have hspace : (coneComplex hcone).space = Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) := by
    rw [hspace', hins, convexHull_stdVertices]
  rw [hspace] at hg
  exact ⟨_, hg.symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end SimplexComplex

section RegularNeighborhood

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def regularNeighborhoodFaces (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    Set (Finset E) :=
  {t ∈ K.faces | ∃ u ∈ K.faces, t ⊆ u ∧ (convexHull ℝ (u : Set E) ∩ A).Nonempty}

def regularNeighborhoodIn (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    Geometry.SimplicialComplex ℝ E where
  faces := regularNeighborhoodFaces K A
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
  isRelLowerSet_faces := by
    rintro t ⟨ht, u, hu, htu, hA⟩
    exact ⟨K.nonempty_of_mem_faces ht, fun t' ht't ht' =>
      ⟨K.down_closed ht ht't ht', u, hu, ht't.trans htu, hA⟩⟩

theorem mem_regularNeighborhoodIn_faces_iff (K : Geometry.SimplicialComplex ℝ E) (A : Set E)
    {t : Finset E} : t ∈ (regularNeighborhoodIn K A).faces ↔
      t ∈ K.faces ∧ ∃ u ∈ K.faces, t ⊆ u ∧ (convexHull ℝ (u : Set E) ∩ A).Nonempty :=
  Iff.rfl

theorem regularNeighborhoodIn_le (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    regularNeighborhoodIn K A ≤ K :=
  fun _ ht => ht.1

instance (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (A : Set E) :
    Finite (regularNeighborhoodIn K A).faces :=
  ((Set.toFinite K.faces).subset fun _ ht => by exact ht.1).to_subtype

theorem space_regularNeighborhoodIn_subset (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    (regularNeighborhoodIn K A).space ⊆ K.space := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := (regularNeighborhoodIn K A).mem_space_iff.mp hx
  exact K.convexHull_subset_space ht.1 hxt

theorem closedStar_subset_regularNeighborhoodIn (K : Geometry.SimplicialComplex ℝ E) (A : Set E)
    {x : E} (hx : x ∈ A) : closedStar K x ⊆ (regularNeighborhoodIn K A).space := by
  intro y hy
  unfold closedStar at hy
  rw [mem_iUnion₂] at hy
  obtain ⟨s, ⟨hs, hxs⟩, hys⟩ := hy
  exact (regularNeighborhoodIn K A).convexHull_subset_space
    ⟨hs, s, hs, Finset.Subset.refl s, ⟨x, hxs, hx⟩⟩ hys

theorem regularNeighborhoodIn_mem_nhdsWithin (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (A : Set E) {x : E} (hx : x ∈ A) :
    (regularNeighborhoodIn K A).space ∈ 𝓝[K.space] x :=
  Filter.mem_of_superset (closedStar_mem_nhdsWithin K x)
    (closedStar_subset_regularNeighborhoodIn K A hx)

variable [DecidableEq E]

noncomputable def secondDerived (K : Geometry.SimplicialComplex ℝ E) :
    Geometry.SimplicialComplex ℝ E :=
  barycentricSubdivision (barycentricSubdivision K)

theorem secondDerived_isSubdivision (K : Geometry.SimplicialComplex ℝ E) :
    IsSubdivision (secondDerived K) K :=
  (barycentricSubdivision_isSubdivision _).trans (barycentricSubdivision_isSubdivision K)

instance (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    Finite (secondDerived K).faces :=
  inferInstanceAs (Finite (barycentricSubdivision (barycentricSubdivision K)).faces)

noncomputable def regularNeighborhood (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    Geometry.SimplicialComplex ℝ E :=
  regularNeighborhoodIn (secondDerived K) A

theorem regularNeighborhood_le (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    regularNeighborhood K A ≤ secondDerived K :=
  regularNeighborhoodIn_le _ _

instance (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (A : Set E) :
    Finite (regularNeighborhood K A).faces :=
  inferInstanceAs (Finite (regularNeighborhoodIn (secondDerived K) A).faces)

theorem space_regularNeighborhood_subset (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    (regularNeighborhood K A).space ⊆ K.space :=
  (space_regularNeighborhoodIn_subset _ _).trans (secondDerived_isSubdivision K).space_eq.subset

theorem regularNeighborhood_mem_nhdsWithin (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (A : Set E) {x : E} (hx : x ∈ A) : (regularNeighborhood K A).space ∈ 𝓝[K.space] x := by
  rw [← (secondDerived_isSubdivision K).space_eq]
  exact regularNeighborhoodIn_mem_nhdsWithin (secondDerived K) A hx

end DifferentialGeometry.Topology.PiecewiseLinear

end RegularNeighborhood
