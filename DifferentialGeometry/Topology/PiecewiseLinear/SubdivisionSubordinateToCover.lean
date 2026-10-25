/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.IsCombinatorialManifoldOfLocallyFinitePLPieceIn
import DifferentialGeometry.Topology.PiecewiseLinear.Frame
import DifferentialGeometry.Topology.PiecewiseLinear.Subdivision.Mesh
import DifferentialGeometry.Topology.PiecewiseLinear.Subdivision.Subordinate

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Depth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [DecidableEq E]

variable (K : Geometry.SimplicialComplex ℝ E) (m : Finset E → ℕ)

theorem depthLimit_isSubdivision
    (hK : LocallyFinite fun s : K.faces =>
      (Subtype.val : K.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E)) :
    IsSubdivision (depthLimit K m) K := by
  exact isSubdivision_depthLimit K m hK

theorem locallyFinite_depthLimit
    (hK : LocallyFinite fun s : K.faces =>
      (Subtype.val : K.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E)) :
    LocallyFinite fun s : (depthLimit K m).faces =>
      (Subtype.val : (depthLimit K m).space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E) := by
  exact locallyFinite_depthLimit_of_locallyFinite K m hK

theorem diam_le_of_mem_depthLimit_faces {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {f : Finset E} (hf : f ∈ (depthLimit K m).faces) {σ : Finset E} (hσ : σ ∈ K.faces)
    (hfσ : convexHull ℝ (f : Set E) ⊆ convexHull ℝ (σ : Set E)) :
    Metric.diam (convexHull ℝ (f : Set E)) ≤
      ((N : ℝ) / (N + 1)) ^ m σ * Metric.diam (convexHull ℝ (σ : Set E)) := by
  exact diam_le_of_mem_depthLimit_faces_of_card_le K m hN hf hσ hfσ

end Depth

def LocallyFinitePLPieceIn.subdivide {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {Y : Set X} (T : LocallyFinitePLPieceIn E n X Y) (K : Geometry.SimplicialComplex ℝ E)
    (hK : IsSubdivision K T.complex)
    (hlf : LocallyFinite fun s : K.faces =>
      (Subtype.val : K.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E)) :
    LocallyFinitePLPieceIn E n X Y where
  complex := K
  locallyFinite := hlf
  map := T.map
  bijOn := by
    rw [hK.space_eq]
    exact T.bijOn
  continuousOn := by
    rw [hK.space_eq]
    exact T.continuousOn
  isEmbedding := by
    rw [hK.space_eq]
    exact T.isEmbedding
  isPiecewiseAffineOn_chart := by
    rw [hK.space_eq]
    exact T.isPiecewiseAffineOn_chart
  isPiecewiseAffineOn_chart_symm := by
    rw [hK.space_eq]
    exact T.isPiecewiseAffineOn_chart_symm

theorem LocallyFinitePLPieceIn.exists_isSubdivision_forall_image_subset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {Y : Set X}
    (T : LocallyFinitePLPieceIn E n X Y) {N : ℕ} (hN : ∀ s ∈ T.complex.faces, s.card ≤ N + 1)
    {ι : Type*} (O : ι → Set X) (hO : ∀ i, IsOpen (O i)) (hcover : Y ⊆ ⋃ i, O i) :
    ∃ K : Geometry.SimplicialComplex ℝ E, IsSubdivision K T.complex ∧
      (LocallyFinite fun s : K.faces =>
        (Subtype.val : K.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E)) ∧
      ∀ t ∈ K.faces, ∃ i, ∀ w ∈ t, ∀ s ∈ K.faces, w ∈ s →
        T.map '' convexHull ℝ (s : Set E) ⊆ O i := by
  classical
  have hW : ∀ i, ∃ W : Set E, IsOpen W ∧ T.map ⁻¹' O i ∩ T.complex.space = W ∩ T.complex.space :=
    fun i => continuousOn_iff'.mp T.continuousOn (O i) (hO i)
  choose W hWo hWeq using hW
  have hKW : T.complex.space ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (T.bijOn.mapsTo hx))
    have hxi : x ∈ T.map ⁻¹' O i ∩ T.complex.space := ⟨hi, hx⟩
    rw [hWeq i] at hxi
    exact mem_iUnion.mpr ⟨i, hxi.1⟩
  obtain ⟨K, hK, hlf, hstar⟩ :=
    exists_isSubdivision_closedStar_subset_of_openCover T.complex T.locallyFinite hN W hWo hKW
  refine ⟨K, hK, hlf, fun t ht => ?_⟩
  obtain ⟨i, hi⟩ := hstar t ht
  refine ⟨i, fun w hw s hs hws => ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hyStar : y ∈ ⋃ v ∈ t, closedStar K v :=
    mem_iUnion₂.mpr ⟨w, hw, mem_iUnion₂.mpr
      ⟨s, ⟨hs, subset_convexHull ℝ _ (Finset.mem_coe.mpr hws)⟩, hy⟩⟩
  have hyW : y ∈ W i := hi hyStar
  have hyK : y ∈ T.complex.space := by
    rw [← hK.space_eq]
    exact K.convexHull_subset_space hs hy
  have hyPre : y ∈ T.map ⁻¹' O i ∩ T.complex.space := by
    rw [hWeq i]
    exact ⟨hyW, hyK⟩
  exact hyPre.1

section Leaves

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] {U : Set M₁}

theorem exists_isSubdivision_section34CarrierSupport_subset [T2Space M₁]
    {ι : Type*} (hU : IsOpen U)
    (𝒦 : LocallyFinitePLPieceIn Ea 3 M₁ U) (h𝒦 : IsCombinatorialManifold 3 𝒦.complex)
    (O : ι → Set M₁) (hO : ∀ i, IsOpen (O i)) (hcover : U ⊆ ⋃ i, O i) :
    ∃ 𝒦₁ : LocallyFinitePLPieceIn Ea 3 M₁ U, IsSubdivision 𝒦₁.complex 𝒦.complex ∧
      𝒦₁.map = 𝒦.map ∧ IsCombinatorialManifold 3 𝒦₁.complex ∧
      ∀ t ∈ 𝒦₁.complex.faces, ∃ i, CarrierSupport 𝒦₁ t ⊆ O i := by
  classical
  have hN : ∀ s ∈ 𝒦.complex.faces, s.card ≤ 3 + 1 := by
    intro s hs
    obtain ⟨v, hv⟩ := 𝒦.complex.nonempty_of_mem_faces hs
    have hv' : ({v} : Finset Ea) ∈ 𝒦.complex.faces :=
      𝒦.complex.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have : Finite (SimplicialComplex.geometricLink 𝒦.complex {v}).faces :=
      (𝒦.geometricLink_faces_finite hv').to_subtype
    have hcard := Finset.card_erase_of_mem hv
    rcases (s.erase v).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.card_empty] at hcard
      omega
    · have hmem : s.erase v ∈ (SimplicialComplex.geometricLink 𝒦.complex {v}).faces :=
        (SimplicialComplex.mem_geometricLink_singleton 𝒦.complex v _).mpr
          ⟨hne, Finset.notMem_erase v s, by rwa [Finset.insert_erase hv]⟩
      have hle : (s.erase v).card ≤ 2 + 1 := card_le_of_isPLBall_or_isPLSphere
        (SimplicialComplex.geometricLink 𝒦.complex {v}) (Or.inr (h𝒦 v hv')) hmem
      omega
  obtain ⟨K, hK, hlf, hstar⟩ := 𝒦.exists_isSubdivision_forall_image_subset hN O hO hcover
  refine ⟨𝒦.subdivide K hK hlf, hK, rfl,
    isCombinatorialManifold_of_locallyFinitePLPieceIn hU _, fun t ht => ?_⟩
  obtain ⟨i, hi⟩ := hstar t ht
  exact ⟨i, iUnion₂_subset fun w hw => iUnion₂_subset fun s hs => hi w hw s hs.1 hs.2⟩

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
