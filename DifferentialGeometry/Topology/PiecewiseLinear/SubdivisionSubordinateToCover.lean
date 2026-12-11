/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFiniteSplittingDisks
public import DifferentialGeometry.Topology.PiecewiseLinear.PLManifoldTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.Frame
public import DifferentialGeometry.Topology.PiecewiseLinear.Subdivision.Mesh

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_isSubdivision_closedStar_subset_of_openCover {N : ℕ}
    (K : Geometry.SimplicialComplex ℝ E)
    (hK : LocallyFinite fun s : K.faces =>
      (Subtype.val : K.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E))
    (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) {ι : Type*} (U : ι → Set E)
    (hU : ∀ i, IsOpen (U i)) (hcover : K.space ⊆ ⋃ i, U i) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧
      (LocallyFinite fun s : K'.faces =>
        (Subtype.val : K'.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E)) ∧
      ∀ t ∈ K'.faces, ∃ i, (⋃ v ∈ t, closedStar K' v) ⊆ U i := by
  classical
  let r : ℝ := (N : ℝ) / (N + 1)
  have hr0 : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one (by positivity)]
    linarith
  have hleb : ∀ σ : Finset E, ∃ δ : ℝ, 0 < δ ∧ (σ ∈ K.faces →
      ∀ x ∈ convexHull ℝ (σ : Set E), ∃ i, Metric.ball x δ ⊆ U i) := by
    intro σ
    by_cases hσ : σ ∈ K.faces
    · obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric
        (σ.finite_toSet.isCompact_convexHull ℝ) hU
        ((K.convexHull_subset_space hσ).trans hcover)
      exact ⟨δ, hδ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hσ⟩
  choose δ hδpos hδ using hleb
  have hself : ∀ τ ∈ K.faces,
      (convexHull ℝ (τ : Set E) ∩ convexHull ℝ (τ : Set E)).Nonempty := by
    intro τ hτ
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hτ
    exact ⟨v, subset_convexHull ℝ _ (Finset.mem_coe.mpr hv),
      subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)⟩
  have hε : ∀ τ : Finset E, ∃ ε : ℝ, 0 < ε ∧ (τ ∈ K.faces → ∀ σ ∈ K.faces,
      (convexHull ℝ (σ : Set E) ∩ convexHull ℝ (τ : Set E)).Nonempty → ε ≤ δ σ) := by
    intro τ
    by_cases hτ : τ ∈ K.faces
    · have hfin := finite_setOf_faces_inter_nonempty hK hτ
      obtain ⟨σ₀, -, hmin⟩ := hfin.toFinset.exists_min_image δ
        ⟨τ, hfin.mem_toFinset.mpr ⟨hτ, hself τ hτ⟩⟩
      exact ⟨δ σ₀, hδpos σ₀, fun _ σ hσ hne => hmin σ (hfin.mem_toFinset.mpr ⟨hσ, hne⟩)⟩
    · exact ⟨1, one_pos, fun h => absurd h hτ⟩
  choose ε hεpos hε using hε
  have hdepth : ∀ σ : Finset E, ∃ k : ℕ,
      r ^ k * (Metric.diam (convexHull ℝ (σ : Set E)) + 1) < ε σ / 2 := by
    intro σ
    have hD : 0 ≤ Metric.diam (convexHull ℝ (σ : Set E)) := Metric.diam_nonneg
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
      (div_pos (half_pos (hεpos σ)) (by linarith : (0 : ℝ) <
        Metric.diam (convexHull ℝ (σ : Set E)) + 1)) hr1
    refine ⟨k, ?_⟩
    calc r ^ k * (Metric.diam (convexHull ℝ (σ : Set E)) + 1)
        < (ε σ / 2 / (Metric.diam (convexHull ℝ (σ : Set E)) + 1)) *
            (Metric.diam (convexHull ℝ (σ : Set E)) + 1) :=
          mul_lt_mul_of_pos_right hk (by linarith)
      _ = ε σ / 2 := div_mul_cancel₀ (ε σ / 2) (by linarith)
  choose m hm using hdepth
  let K' := depthLimit K m
  have hsub : IsSubdivision K' K := isSubdivision_depthLimit K m hK
  have hlf : LocallyFinite fun s : K'.faces =>
      (Subtype.val : K'.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E) :=
    locallyFinite_depthLimit_of_locallyFinite K m hK
  have hsmall : ∀ σ ∈ K.faces, ∀ f ∈ K'.faces,
      convexHull ℝ (f : Set E) ⊆ convexHull ℝ (σ : Set E) →
      Metric.diam (convexHull ℝ (f : Set E)) < ε σ / 2 := by
    intro σ hσ f hf hfσ
    have hle := diam_le_of_mem_depthLimit_faces_of_card_le K m hN hf hσ hfσ
    have hratio : 0 ≤ r ^ m σ := pow_nonneg hr0 _
    have hlt : r ^ m σ * Metric.diam (convexHull ℝ (σ : Set E)) < ε σ / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith :
        Metric.diam (convexHull ℝ (σ : Set E)) ≤
          Metric.diam (convexHull ℝ (σ : Set E)) + 1) hratio).trans_lt (hm σ)
    exact hle.trans_lt hlt
  refine ⟨K', hsub, hlf, fun t ht => ?_⟩
  obtain ⟨σt, hσt, htσ⟩ := hsub.exists_face_subset ht
  obtain ⟨v₀, hv₀⟩ := K'.nonempty_of_mem_faces ht
  have hv₀σt : v₀ ∈ convexHull ℝ (σt : Set E) :=
    htσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv₀))
  obtain ⟨i, hi⟩ := hδ σt hσt v₀ hv₀σt
  refine ⟨i, ?_⟩
  intro y hy
  obtain ⟨v, hvt, hyv⟩ := mem_iUnion₂.mp hy
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp hyv
  obtain ⟨hsR, hvs⟩ := hs
  obtain ⟨σs, hσs, hsσ⟩ := hsub.exists_face_subset hsR
  have hvσt : v ∈ convexHull ℝ (σt : Set E) :=
    htσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvt))
  have hvσs : v ∈ convexHull ℝ (σs : Set E) := hsσ hvs
  have hmeet : (convexHull ℝ (σt : Set E) ∩ convexHull ℝ (σs : Set E)).Nonempty :=
    ⟨v, hvσt, hvσs⟩
  have hεs : ε σs ≤ δ σt := hε σs hσs σt hσt hmeet
  have hεt : ε σt ≤ δ σt := hε σt hσt σt hσt (hself σt hσt)
  have hdt : Metric.diam (convexHull ℝ (t : Set E)) < δ σt / 2 :=
    (hsmall σt hσt t ht htσ).trans_le (div_le_div_of_nonneg_right hεt zero_le_two)
  have hds : Metric.diam (convexHull ℝ (s : Set E)) < δ σt / 2 :=
    (hsmall σs hσs s hsR hsσ).trans_le (div_le_div_of_nonneg_right hεs zero_le_two)
  have hyv_le : dist y v ≤ Metric.diam (convexHull ℝ (s : Set E)) :=
    Metric.dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded hys hvs
  have hvt' : v ∈ convexHull ℝ (t : Set E) := subset_convexHull ℝ _ (Finset.mem_coe.mpr hvt)
  have hv₀t : v₀ ∈ convexHull ℝ (t : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr hv₀)
  have hvx_le : dist v v₀ ≤ Metric.diam (convexHull ℝ (t : Set E)) :=
    Metric.dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded hvt' hv₀t
  have hdist : dist y v₀ < δ σt := by
    calc dist y v₀ ≤ dist y v + dist v v₀ := dist_triangle y v v₀
      _ < δ σt / 2 + δ σt / 2 :=
        add_lt_add (hyv_le.trans_lt hds) (hvx_le.trans_lt hdt)
      _ = δ σt := by ring
  exact hi (Metric.mem_ball.mpr hdist)

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Depth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [DecidableEq E]

variable (K : Geometry.SimplicialComplex ℝ E) (m : Finset E → ℕ)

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

theorem exists_isSubdivision_carrierSupport_subset [T2Space M₁]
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
