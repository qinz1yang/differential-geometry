module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Contract

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace TorusPresentation

variable {W : CompactCarrier.{u}} (T : TorusPresentation W)

def pairSide (j : Fin T.pairing.count) : Bool → T.Side
  | true => .inl j
  | false => .inr (.inl j)

theorem pairSide_ne_not (j : Fin T.pairing.count) (b : Bool) :
    T.pairSide j b ≠ T.pairSide j !b := by
  cases b <;> simp [pairSide]

theorem pairSide_ne_of_ne {j k : Fin T.pairing.count} (h : j ≠ k) (b c : Bool) :
    T.pairSide j b ≠ T.pairSide k c := by
  cases b <;> cases c <;> simp [pairSide, h]

theorem cutMap_mem_seamSurface_block {k : Fin T.pairing.count}
    {x : T.cutCarrier.Carrier} (hx : x ∈ T.pairing.gluing.block k) :
    T.cutMap x ∈ T.seamSurface k := by
  rcases hx with hx | hx
  · refine ⟨(T.pairing.leftParam k).symm ⟨x, hx⟩, ?_⟩
    rw [seamTorus_eq_cutMap, Homeomorph.apply_symm_apply]
  · refine ⟨(T.pairing.matching k).symm ((T.pairing.rightParam k).symm ⟨x, hx⟩), ?_⟩
    rw [seamTorus_eq_cutMap_right, Diffeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem eq_of_cutMap_eq_of_interior {y x : T.cutCarrier.Carrier}
    (hy : T.cutCarrier.model.IsInteriorPoint y) (h : T.cutMap y = T.cutMap x) : y = x := by
  refine T.pairing.gluing.eq_of_rel_of_notMem (fun i hi => ?_)
    (Quotient.exact (T.reconstruction.injective h))
  have hb : y ∈ T.cutCarrier.model.boundary T.cutCarrier.Carrier := by
    rw [T.cut_boundary_exhausted]
    exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)
  exact (T.cutCarrier.model.isInteriorPoint_iff_not_isBoundaryPoint y).mp hy hb

private theorem piece_eq_of_mem_aux {x : T.cutCarrier.Carrier} {i i' : Fin T.components.count}
    (hi : x ∈ T.components.piece i) (hi' : x ∈ T.components.piece i') : i = i' := by
  by_contra h
  exact (T.components.disjoint h).le_bot ⟨hi, hi'⟩

private theorem cutMap_eq_cases_aux {x y : T.cutCarrier.Carrier} (h : T.cutMap x = T.cutMap y) :
    x = y ∨ ∃ k, (x ∈ T.pairing.gluing.left k ∧ y ∈ T.pairing.gluing.right k) ∨
      (x ∈ T.pairing.gluing.right k ∧ y ∈ T.pairing.gluing.left k) := by
  have hrel : T.pairing.gluing.rel x y := Quotient.exact (T.reconstruction.injective h)
  rcases hrel with rfl | ⟨k, hx, rfl⟩
  · exact Or.inl rfl
  · right
    refine ⟨k, ?_⟩
    rcases hx with hx | hx
    · left
      rw [T.pairing.gluing.flip_of_mem_left hx]
      exact ⟨hx, (T.pairing.gluing.attaching k ⟨x, hx⟩).2⟩
    · right
      rw [T.pairing.gluing.flip_of_mem_right hx]
      exact ⟨hx, ((T.pairing.gluing.attaching k).symm ⟨x, hx⟩).2⟩

theorem exists_seam_of_mem_left {k : Fin T.pairing.count} {x : T.cutCarrier.Carrier}
    (hx : x ∈ T.pairing.gluing.left k) : ∃ τ, T.cutMap x = T.seam k (τ, 0) :=
  ⟨(T.pairing.leftParam k).symm ⟨x, hx⟩, by
    rw [T.seam_zero, Homeomorph.apply_symm_apply]
    rfl⟩

theorem exists_seam_of_mem_right {k : Fin T.pairing.count} {x : T.cutCarrier.Carrier}
    (hx : x ∈ T.pairing.gluing.right k) : ∃ τ, T.cutMap x = T.seam k (τ, 0) :=
  ⟨(T.pairing.matching k).symm ((T.pairing.rightParam k).symm ⟨x, hx⟩), by
    rw [T.seam_zero]
    change T.cutMap x = T.cutMap ↑(T.pairing.leftParam k _)
    rw [← seamTorus_eq_cutMap, seamTorus_eq_cutMap_right, Diffeomorph.apply_symm_apply,
      Homeomorph.apply_symm_apply]⟩

theorem exists_seam_of_cutMap_eq {x y : T.cutCarrier.Carrier} {k k' : Fin T.components.count}
    (hx : x ∈ T.components.piece k) (hy : y ∈ T.components.piece k') (hkk : k ≠ k')
    (h : T.cutMap x = T.cutMap y) :
    ∃ d τ, T.cutMap x = T.seam d (τ, 0) ∧
      ((T.leftPiece d = k ∧ T.rightPiece d = k') ∨ (T.leftPiece d = k' ∧ T.rightPiece d = k)) := by
  rcases T.cutMap_eq_cases_aux h with rfl | ⟨d, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact absurd (T.piece_eq_of_mem_aux hx hy) hkk
  · obtain ⟨τ, hτ⟩ := T.exists_seam_of_mem_left h1
    exact ⟨d, τ, hτ, Or.inl ⟨T.piece_eq_of_mem_aux (T.left_owned d h1) hx,
      T.piece_eq_of_mem_aux (T.right_owned d h2) hy⟩⟩
  · obtain ⟨τ, hτ⟩ := T.exists_seam_of_mem_right h1
    exact ⟨d, τ, hτ, Or.inr ⟨T.piece_eq_of_mem_aux (T.left_owned d h2) hy,
      T.piece_eq_of_mem_aux (T.right_owned d h1) hx⟩⟩

theorem exists_seam_of_cutMap_eq_of_ne {x y : T.cutCarrier.Carrier} (hxy : x ≠ y)
    (h : T.cutMap x = T.cutMap y) :
    ∃ d τ, T.cutMap x = T.seam d (τ, 0) ∧
      (x ∈ T.pairing.gluing.left d ∨ x ∈ T.pairing.gluing.right d) := by
  rcases T.cutMap_eq_cases_aux h with he | ⟨d, ⟨h1, -⟩ | ⟨h1, -⟩⟩
  · exact absurd he hxy
  · obtain ⟨τ, hτ⟩ := T.exists_seam_of_mem_left h1
    exact ⟨d, τ, hτ, Or.inl h1⟩
  · obtain ⟨τ, hτ⟩ := T.exists_seam_of_mem_right h1
    exact ⟨d, τ, hτ, Or.inr h1⟩

theorem cutMap_sideCollar_pairSide (j : Fin T.pairing.count) (b : Bool)
    {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) :
    ∃ t, T.cutMap (T.sideCollar (T.pairSide j b) p) =
      T.seam j (t, if b then -(p.2.val 0) else p.2.val 0) := by
  cases b
  · exact ⟨_, T.cutMap_rightCollar j hp⟩
  · exact ⟨_, T.cutMap_leftCollar j hp⟩

theorem isInteriorPoint_sideCollar_pairSide (j : Fin T.pairing.count) (b : Bool)
    {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) (hpos : 0 < p.2.val 0) :
    T.cutCarrier.model.IsInteriorPoint (T.sideCollar (T.pairSide j b) p) := by
  obtain ⟨t, ht⟩ := T.cutMap_sideCollar_pairSide j b hp
  have hp1 : p.2.val 0 < 1 := hp
  have hq : (t, if b then -(p.2.val 0) else p.2.val 0) ∈ signedCollarSource := by
    cases b <;> constructor <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hne : (if b then -(p.2.val 0) else p.2.val 0) ≠ 0 := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro h0 <;> linarith
  have hmem : T.seam j (t, if b then -(p.2.val 0) else p.2.val 0) ∈ (T.seam j).target :=
    (T.seam j).map_source' (T.mem_seam_source j hq)
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb' : T.sideCollar (T.pairSide j b) p ∈
      T.cutCarrier.model.boundary T.cutCarrier.Carrier := hb
  rw [T.cut_boundary_exhausted] at hb'
  rcases hb' with hb' | hb'
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb'
    have hs := T.cutMap_mem_seamSurface_block hk
    rw [ht] at hs
    by_cases hkj : k = j
    · subst hkj
      obtain ⟨t', ht'⟩ := hs
      have he := (T.seam k).toPartialEquiv.injOn
        (T.mem_seam_source k (show (t', (0 : ℝ)) ∈ signedCollarSource from
          ⟨by norm_num, by norm_num⟩)) (T.mem_seam_source k hq) ht'
      exact hne (congrArg Prod.snd he).symm
    · exact (T.seam_disjoint hkj).le_bot ⟨T.seamSurface_subset_seamCollar k hs, hmem⟩
  · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hb'
    obtain ⟨t', ht'⟩ := he
    have hx : T.cutMap (T.sideCollar (T.pairSide j b) p) ∈ (T.external.collar e).target := by
      rw [← ht']
      change T.reconstruction (T.pairing.quotientMap (T.cutExternal.collar e (t', halfZero))) ∈ _
      rw [T.marked_collar e _ (zero_mem_halfCollarSource t')]
      exact (T.external.collar e).map_source' ((T.external.source_eq e).symm ▸
        zero_mem_halfCollarSource t')
    rw [ht] at hx
    exact (T.external_seam_disjoint e j).le_bot ⟨hx, hmem⟩

def seamPair (j : Fin T.pairing.count) : Finset (Fin T.components.count) :=
  {T.leftPiece j, T.rightPiece j}

theorem left_mem_seamPair (j : Fin T.pairing.count) : T.leftPiece j ∈ T.seamPair j :=
  Finset.mem_insert_self _ _

theorem right_mem_seamPair (j : Fin T.pairing.count) : T.rightPiece j ∈ T.seamPair j :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem eq_or_eq_of_mem_seamPair {j : Fin T.pairing.count} {i : Fin T.components.count}
    (hi : i ∈ T.seamPair j) : i = T.leftPiece j ∨ i = T.rightPiece j := by
  simpa only [seamPair, Finset.mem_insert, Finset.mem_singleton] using hi

theorem not_isCrossing_seamPair (j : Fin T.pairing.count) : ¬ T.IsCrossing (T.seamPair j) j := by
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · exact h (T.right_mem_seamPair j)
  · exact h (T.left_mem_seamPair j)

theorem cutMap_pieceInterior_subset_region (S : Finset (Fin T.components.count))
    {i : Fin T.components.count} (hi : i ∈ S) :
    T.cutMap '' (T.cutCarrier.pieceInterior (T.components.piece i) : Set T.cutCarrier.Carrier) ⊆
      Set.range (T.restrictMap S) \ T.crossingSurface S := by
  intro y hy
  obtain ⟨x, ⟨hxi, hx⟩, rfl⟩ := hy
  refine ⟨?_, fun hc => ?_⟩
  · rw [range_restrictMap]
    exact ⟨x, T.piece_subset_subPiece S hi hxi, rfl⟩
  · obtain ⟨k, -, t, ht⟩ := Set.mem_iUnion₂.mp hc
    rw [seamTorus_eq_cutMap] at ht
    have he := T.eq_of_cutMap_eq_of_interior hx ht.symm
    apply (T.cutCarrier.model.isInteriorPoint_iff_not_isBoundaryPoint x).mp hx
    change x ∈ T.cutCarrier.model.boundary T.cutCarrier.Carrier
    rw [T.cut_boundary_exhausted, he]
    exact Or.inl (Set.mem_iUnion.mpr ⟨k, Or.inl (T.pairing.leftParam k t).property⟩)

theorem seamCollar_subset_region (j : Fin T.pairing.count) :
    T.seamCollar j ⊆
      Set.range (T.restrictMap (T.seamPair j)) \ T.crossingSurface (T.seamPair j) := by
  intro y hy
  have hq : (T.seam j).symm y ∈ signedCollarSource := T.seam_source j ▸ (T.seam j).map_target' hy
  have hyq : T.seam j ((T.seam j).symm y) = y := (T.seam j).right_inv' hy
  refine ⟨?_, fun hc => ?_⟩
  · rw [← hyq]
    rcases le_total ((T.seam j).symm y).2 0 with h | h
    · exact T.seam_mem_range_of_nonpos _ j (T.left_mem_seamPair j) hq h
    · exact T.seam_mem_range_of_nonneg _ j (T.right_mem_seamPair j) hq h
  · obtain ⟨k, hk, hs⟩ := Set.mem_iUnion₂.mp hc
    have hkj : k ≠ j := fun e => T.not_isCrossing_seamPair j (e ▸ hk)
    exact (T.seam_disjoint hkj).le_bot ⟨T.seamSurface_subset_seamCollar k hs, hy⟩

theorem region_subset_of_internal (j : Fin T.pairing.count)
    (hint : ∀ k, T.leftPiece k ∈ T.seamPair j → T.rightPiece k ∈ T.seamPair j → k = j)
    (hext : ∀ i, T.externalPiece i ∉ T.seamPair j) :
    Set.range (T.restrictMap (T.seamPair j)) \ T.crossingSurface (T.seamPair j) ⊆
      T.cutMap '' (T.cutCarrier.pieceInterior (T.components.piece (T.leftPiece j)) :
        Set T.cutCarrier.Carrier) ∪ T.seamCollar j ∪
      T.cutMap '' (T.cutCarrier.pieceInterior (T.components.piece (T.rightPiece j)) :
        Set T.cutCarrier.Carrier) := by
  rintro y ⟨hy, hyc⟩
  rw [range_restrictMap] at hy
  obtain ⟨x, hxS, rfl⟩ := hy
  obtain ⟨i, hi, hxi⟩ := (T.mem_subPiece _).mp hxS
  by_cases hx : T.cutCarrier.model.IsInteriorPoint x
  · rcases T.eq_or_eq_of_mem_seamPair hi with rfl | rfl
    · exact Or.inl (Or.inl ⟨x, ⟨hxi, hx⟩, rfl⟩)
    · exact Or.inr ⟨x, ⟨hxi, hx⟩, rfl⟩
  have hb : x ∈ T.cutCarrier.model.boundary T.cutCarrier.Carrier := by
    by_contra hb
    exact hx ((T.cutCarrier.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr hb)
  rw [T.cut_boundary_exhausted] at hb
  rcases hb with hb | hb
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb
    have hsk := T.cutMap_mem_seamSurface_block hk
    have hside : T.leftPiece k ∈ T.seamPair j ∨ T.rightPiece k ∈ T.seamPair j := by
      rcases hk with hk | hk
      · exact Or.inl (T.mem_of_mem_subPiece _ hxS (T.left_owned k hk))
      · exact Or.inr (T.mem_of_mem_subPiece _ hxS (T.right_owned k hk))
    by_cases hboth : T.leftPiece k ∈ T.seamPair j ∧ T.rightPiece k ∈ T.seamPair j
    · rw [hint k hboth.1 hboth.2] at hsk
      exact Or.inl (Or.inr (T.seamSurface_subset_seamCollar j hsk))
    · refine (hyc (Set.mem_iUnion₂.mpr ⟨k, ?_, hsk⟩)).elim
      rcases hside with hl | hr
      · exact Or.inl ⟨hl, fun hr => hboth ⟨hl, hr⟩⟩
      · exact Or.inr ⟨hr, fun hl => hboth ⟨hl, hr⟩⟩
  · obtain ⟨e, t, ht⟩ : ∃ e t, T.cutExternal.torusMap e t = x := by
      obtain ⟨e, he⟩ := Set.mem_iUnion.mp hb
      obtain ⟨t, ht⟩ := he
      exact ⟨e, t, ht⟩
    exact (hext e (T.mem_of_mem_subPiece _ hxS (T.external_owned e ⟨t, ht⟩))).elim

end TorusPresentation

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.ThreeManifold.Seifert

variable {W : CompactCarrier.{u}}

theorem TorusPresentation.isConnected_region_seamPair
    (T : DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation W) (j : Fin T.pairing.count)
    (hint : ∀ k, T.leftPiece k ∈ T.seamPair j → T.rightPiece k ∈ T.seamPair j → k = j)
    (hext : ∀ i, T.externalPiece i ∉ T.seamPair j) :
    IsConnected (Set.range (T.restrictMap (T.seamPair j)) \ T.crossingSurface (T.seamPair j)) := by
  have hcont : Continuous T.cutMap :=
    T.reconstruction.continuous.comp T.pairing.quotientMap.continuous
  have hU : ∀ i, IsConnected (T.cutMap ''
      (T.cutCarrier.pieceInterior (T.components.piece i) : Set T.cutCarrier.Carrier)) :=
    fun i => (isConnected_iff_connectedSpace.mpr (T.components.interior_connected i)).image _
      hcont.continuousOn
  have hK : IsConnected (T.seamCollar j) := (T.isPathConnected_seamCollar j).isConnected
  have hp : ((1 : Torus), halfSpacePoint (1 / 2) (by norm_num)) ∈ halfCollarSource := by
    change (1 / 2 : ℝ) < 1
    norm_num
  have hmeet : ∀ c : Bool, (T.cutMap '' (T.cutCarrier.pieceInterior
      (T.components.piece (T.sidePiece (T.pairSide j c))) : Set T.cutCarrier.Carrier) ∩
        T.seamCollar j).Nonempty := by
    intro c
    have hmem := (T.sideCollar (T.pairSide j c)).map_source'
      ((T.sideCollar_source _).symm ▸ hp)
    refine ⟨_, ⟨_, ⟨T.sideCollar_target_subset _ hmem,
      T.isInteriorPoint_sideCollar_pairSide j c hp (by change (0 : ℝ) < 1 / 2; norm_num)⟩,
      rfl⟩, ?_⟩
    have h := T.cutMap_mem_sideRegion (T.pairSide j c) hmem
    cases c <;> exact h
  have hsub := T.region_subset_of_internal j hint hext
  have hsup : T.cutMap '' (T.cutCarrier.pieceInterior (T.components.piece (T.leftPiece j)) :
        Set T.cutCarrier.Carrier) ∪ T.seamCollar j ∪
      T.cutMap '' (T.cutCarrier.pieceInterior (T.components.piece (T.rightPiece j)) :
        Set T.cutCarrier.Carrier) ⊆
      Set.range (T.restrictMap (T.seamPair j)) \ T.crossingSurface (T.seamPair j) :=
    Set.union_subset (Set.union_subset
      (T.cutMap_pieceInterior_subset_region _ (T.left_mem_seamPair j))
      (T.seamCollar_subset_region j))
      (T.cutMap_pieceInterior_subset_region _ (T.right_mem_seamPair j))
  rw [Set.Subset.antisymm hsub hsup]
  obtain ⟨y, hy1, hy2⟩ := hmeet false
  exact ((hU _).union (hmeet true) hK).union ⟨y, Or.inr hy2, hy1⟩ (hU _)

end DifferentialGeometry.Topology
