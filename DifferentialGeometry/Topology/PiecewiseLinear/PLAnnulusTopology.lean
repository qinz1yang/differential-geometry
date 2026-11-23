/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.AnnularBandUniqueness
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcs
public import DifferentialGeometry.Topology.PiecewiseLinear.EssentialCircleOrderTransport
public import DifferentialGeometry.Topology.PiecewiseLinear.IntervalHomeomorph
public import DifferentialGeometry.Topology.PiecewiseLinear.OrderedAnnularBands
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellPullback
public import DifferentialGeometry.Topology.PiecewiseLinear.Product
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Subpath

@[expose] public section

section MarkedAnnulusRecognitionBody

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsAnnulusOn.isConnected_sdiff_ends {M : Type*} [TopologicalSpace M]
    {A J K : Set M} (hA : IsAnnulusOn A J K) : IsConnected (A \ (J ∪ K)) := by
  obtain ⟨f, hf, hi, hfull, hzero, hone⟩ := hA.exists_continuous_lateral_parametrization
  rw [← hfull, ← hzero, ← hone, ← image_lateral_open_eq_sdiff_ends hi]
  exact ((isConnected_stdSimplexBoundary 0).prod
    (isConnected_Ioo (zero_lt_one : (0 : ℝ) < 1))).image f
      (hf.mono (prod_mono_right Ioo_subset_Icc_self))

theorem IsAnnulusOn.closure_sdiff_ends {M : Type*} [TopologicalSpace M] [T2Space M]
    {A J K : Set M} (hA : IsAnnulusOn A J K) : closure (A \ (J ∪ K)) = A := by
  obtain ⟨f, hf, hi, hfull, hzero, hone⟩ := hA.exists_continuous_lateral_parametrization
  rw [← hfull, ← hzero, ← hone, ← image_lateral_open_eq_sdiff_ends hi]
  exact closure_image_lateral_open hf

theorem IsAnnulusOn.eq_of_subset_of_same_ends {M : Type*}
    [TopologicalSpace M] [T2Space M] {S A B J K : Set M}
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (hA : IsAnnulusOn A J K) (hB : IsAnnulusOn B J K) (hBS : B ⊆ S)
    (hAB : A ⊆ B) : A = B := by
  obtain ⟨x, hxA, hxend⟩ := hA.isConnected_sdiff_ends.nonempty
  have hBA : B \ (J ∪ K) ⊆ A :=
    hA.subset_of_isPreconnected_of_disjoint_boundary_within (hAB.trans hBS)
      (sdiff_subset.trans hBS) hB.isConnected_sdiff_ends.isPreconnected
      ⟨x, ⟨hAB hxA, hxend⟩, hxA⟩ disjoint_sdiff_left
  exact hAB.antisymm (hB.closure_sdiff_ends ▸
    closure_minimal hBA hA.isCompact.isClosed)

theorem IsAnnulusOn.eq_or_eq_of_annular_cover {M : Type*}
    [TopologicalSpace M] [T2Space M] {S A B C J K : Set M}
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (hA : IsAnnulusOn A J K) (hB : IsAnnulusOn B J K) (hC : IsAnnulusOn C J K)
    (hAS : A ⊆ S) (hcover : B ∪ C = S) (hinter : B ∩ C = J ∪ K) :
    A = B ∨ A = C := by
  have hcore : A \ (J ∪ K) ⊆ B ∨ A \ (J ∪ K) ⊆ C := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp
      hA.isConnected_sdiff_ends.isPreconnected B C hB.isCompact.isClosed hC.isCompact.isClosed
      (sdiff_subset.trans (hAS.trans hcover.symm.subset))
    apply disjoint_iff_inter_eq_empty.mp
    exact disjoint_left.mpr fun _ hx hy => hx.2 (hinter.subset hy)
  have hBS : B ⊆ S := hcover ▸ subset_union_left
  have hCS : C ⊆ S := hcover ▸ subset_union_right
  rcases hcore with hBcore | hCcore
  · exact Or.inl (hA.eq_of_subset_of_same_ends hB hBS
      (hA.closure_sdiff_ends ▸ closure_minimal hBcore hB.isCompact.isClosed))
  · exact Or.inr (hA.eq_of_subset_of_same_ends hC hCS
      (hA.closure_sdiff_ends ▸ closure_minimal hCcore hC.isCompact.isClosed))

theorem IsPLTorus.nonempty_chartedSpace_two
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsPLTorus T) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) T) := by
  obtain ⟨K, hfin, hspace⟩ := hT.1.exists_simplicialComplex
  let _ : Finite K.faces := hfin.to_subtype
  obtain ⟨ψ⟩ := hT.2
  have hK := isCombinatorialManifold_two_of_homeomorph_sphere_prod K
    ((Homeomorph.setCongr hspace).trans ψ)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) K.space := combinatorialChartedSpace K hK
  exact ⟨(Homeomorph.setCongr hspace).chartedSpace⟩

private theorem annulus_product_arc {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : Set E} {A : Set F} (hJ : IsPLSphere 1 J)
    {δ : ℝ → F} (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) :
    IsAnnulusOn (J ×ˢ A) (J ×ˢ {δ 0}) (J ×ˢ {δ 1}) := by
  obtain ⟨g, hg⟩ := hJ
  have hm := hg.prodMap hδ
  have ha := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn
    hm.isPiecewiseAffineOn.continuousOn hm.bijOn.injOn
  simpa only [prodMap_image_prod, hg.image_eq, hδ.image_eq, image_singleton] using ha

theorem IsAnnulusOn.eq_or_eq_product_bands {E F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [T2Space M] {J : Set E} {Q B C : Set F} {S A : Set M}
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (hJ : IsPLSphere 1 J)
    {f : E × F → M} (hf : ContinuousOn f (J ×ˢ Q)) (hi : InjOn f (J ×ˢ Q))
    (himage : f '' (J ×ˢ Q) = S) {x y : F}
    (hA : IsAnnulusOn A (f '' (J ×ˢ {x})) (f '' (J ×ˢ {y}))) (hAS : A ⊆ S)
    {δ ε : ℝ → F} (hδ : IsPLHomeomorphOn δ (Icc 0 1) B)
    (hε : IsPLHomeomorphOn ε (Icc 0 1) C)
    (hδ₀ : δ 0 = x) (hδ₁ : δ 1 = y) (hε₀ : ε 0 = x) (hε₁ : ε 1 = y)
    (hcover : B ∪ C = Q) (hinter : B ∩ C = {x, y}) :
    A = f '' (J ×ˢ B) ∨ A = f '' (J ×ˢ C) := by
  have hBQ : B ⊆ Q := hcover ▸ subset_union_left
  have hCQ : C ⊆ Q := hcover ▸ subset_union_right
  have hB := (annulus_product_arc hJ hδ).image_of_continuousOn_injOn
    (hf.mono (prod_mono_right hBQ)) (hi.mono (prod_mono_right hBQ))
  have hC := (annulus_product_arc hJ hε).image_of_continuousOn_injOn
    (hf.mono (prod_mono_right hCQ)) (hi.mono (prod_mono_right hCQ))
  rw [hδ₀, hδ₁] at hB
  rw [hε₀, hε₁] at hC
  apply hA.eq_or_eq_of_annular_cover hB hC hAS
  · rw [← image_union, ← prod_union, hcover, himage]
  · rw [← hi.image_inter (prod_mono_right hBQ) (prod_mono_right hCQ)]
    rw [← prod_inter, hinter, prod_insert, image_union]
    simp only [prod_singleton]

theorem IsAnnulusOn.exists_product_arc_eq {E F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] {J : Set E} {Q : Set F} {S A : Set M}
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (hJ : IsPLSphere 1 J)
    (hQ : IsPLSphere 1 Q) {f : E × F → M} (hf : ContinuousOn f (J ×ˢ Q))
    (hi : InjOn f (J ×ˢ Q)) (himage : f '' (J ×ˢ Q) = S) {x y : F}
    (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x ≠ y)
    (hA : IsAnnulusOn A (f '' (J ×ˢ {x})) (f '' (J ×ˢ {y}))) (hAS : A ⊆ S) :
    ∃ (B C : Set F) (δ ε : ℝ → F),
      IsPLHomeomorphOn δ (Icc 0 1) B ∧ IsPLHomeomorphOn ε (Icc 0 1) C ∧
      δ 0 = x ∧ δ 1 = y ∧ ε 0 = x ∧ ε 1 = y ∧ B ∪ C = Q ∧ B ∩ C = {x, y} ∧
      A = f '' (J ×ˢ B) := by
  obtain ⟨B, C, δ, ε, hδ, hε, hδ₀, hδ₁, hε₀, hε₁, hcover, hinter⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hQ hx hy hxy
  rcases hA.eq_or_eq_product_bands hJ hf hi himage hAS hδ hε hδ₀ hδ₁ hε₀ hε₁
      hcover hinter with heq | heq
  · exact ⟨B, C, δ, ε, hδ, hε, hδ₀, hδ₁, hε₀, hε₁, hcover, hinter, heq⟩
  · exact ⟨C, B, ε, δ, hε, hδ, hε₀, hε₁, hδ₀, hδ₁,
      (union_comm _ _).trans hcover, (inter_comm _ _).trans hinter, heq⟩

theorem IsPLTorus.nonempty_chartedSpace_image {M : Type*}
    [TopologicalSpace M] [T2Space M] {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : IsPLTorus T) {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : ContinuousOn u T) (hi : InjOn u T) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (u '' T)) := by
  let g : T → M := fun x => u x.val
  have hg : Continuous g := hu.domRestrict
  have hgi : Function.Injective g := fun x y hxy =>
    Subtype.ext (hi x.property y.property hxy)
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.isCompact
  have hrange : range g = u '' T := by
    exact range_comp u Subtype.val |>.trans (by rw [Subtype.range_coe])
  obtain ⟨hchart⟩ := hT.nonempty_chartedSpace_two
  let _ := hchart
  exact ⟨((hg.isClosedEmbedding hgi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange)).chartedSpace⟩

theorem IsPLTorus.exists_product_arc_eq_of_annulus_image {E F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : IsPLTorus T) {J : Set E} {Q : Set F} (hJ : IsPLSphere 1 J)
    (hQ : IsPLSphere 1 Q) {f : E × F → EuclideanSpace ℝ (Fin 3)}
    (hf : IsPLHomeomorphOn f (J ×ˢ Q) T) {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : ContinuousOn u T) (hi : InjOn u T) {x y : F}
    (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x ≠ y) {A : Set M}
    (hA : IsAnnulusOn A ((u ∘ f) '' (J ×ˢ {x})) ((u ∘ f) '' (J ×ˢ {y})))
    (hAT : A ⊆ u '' T) :
    ∃ (B C : Set F) (δ ε : ℝ → F),
      IsPLHomeomorphOn δ (Icc 0 1) B ∧ IsPLHomeomorphOn ε (Icc 0 1) C ∧
      δ 0 = x ∧ δ 1 = y ∧ ε 0 = x ∧ ε 1 = y ∧ B ∪ C = Q ∧ B ∩ C = {x, y} ∧
      A = (u ∘ f) '' (J ×ˢ B) := by
  obtain ⟨hchart⟩ := hT.nonempty_chartedSpace_image hu hi
  let _ := hchart
  apply hA.exists_product_arc_eq hJ hQ
    (hu.comp hf.isPiecewiseAffineOn.continuousOn hf.bijOn.mapsTo)
    (hi.comp hf.bijOn.injOn hf.bijOn.mapsTo) ?_ hx hy hxy hAT
  rw [image_comp, hf.image_eq]

end DifferentialGeometry.Topology.PiecewiseLinear

end MarkedAnnulusRecognitionBody

section ExistsAnnulusParametrizationOfProductCircleCutBody

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section MarkedArc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_adjacent_marks_of_arc {Q A B : Set E} {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A) (hB : IsClosed B) (hAB : A ∪ B = Q)
    (hAiB : A ∩ B = {γ 0, γ 1}) {n : ℕ} (q : Fin n → E) {i₀ j₀ : Fin n}
    (hi₀ : γ 0 = q i₀) (hj₀ : γ 1 = q j₀) {s : E} (hsA : s ∈ A) (hsq : ∀ k, q k ≠ s) :
    ∃ (i j : Fin n) (β : ℝ → E), i ≠ j ∧ IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1) ∧
      β 0 = q i ∧ β 1 = q j ∧ β '' Icc 0 1 ⊆ Q ∧ s ∈ β '' Ioo 0 1 ∧
      (∀ k, q k ∉ β '' Ioo 0 1) ∧ IsClosed (Q \ β '' Ioo 0 1) := by
  obtain ⟨t₀, ht₀, rfl⟩ := hγ.bijOn.surjOn hsA
  have hinjγ : InjOn γ (Icc 0 1) := hγ.bijOn.injOn
  have hcont : ContinuousOn γ (Icc 0 1) := hγ.isPiecewiseAffineOn.continuousOn
  let T : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ k, q k = γ t}
  have hTfin : T.Finite := by
    refine Set.Finite.of_finite_image ((Set.finite_range q).subset ?_)
      (hinjγ.mono fun t ht => ht.1)
    rintro _ ⟨t, ⟨-, k, hk⟩, rfl⟩
    exact ⟨k, hk⟩
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, i₀, hi₀.symm⟩
  have h1T : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, j₀, hj₀.symm⟩
  have ht0 : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀.1 with h | h
    · exact (hsq i₀ (by rw [← hi₀, h])).elim
    · exact h
  have ht1 : t₀ < 1 := by
    rcases eq_or_lt_of_le ht₀.2 with h | h
    · exact (hsq j₀ (by rw [← hj₀, h])).elim
    · exact h
  obtain ⟨a, ⟨haT, hat⟩, hamax⟩ := Set.exists_max_image {t | t ∈ T ∧ t < t₀} id
    (hTfin.subset fun t ht => ht.1) ⟨0, h0T, ht0⟩
  obtain ⟨b, ⟨hbT, hbt⟩, hbmin⟩ := Set.exists_min_image {t | t ∈ T ∧ t₀ < t} id
    (hTfin.subset fun t ht => ht.1) ⟨1, h1T, ht1⟩
  obtain ⟨i, hi⟩ := haT.2
  obtain ⟨j, hj⟩ := hbT.2
  have hab : a < b := hat.trans hbt
  have hij : i ≠ j := by
    intro h
    subst h
    have hab' : a = b := hinjγ haT.1 hbT.1 (hi.symm.trans hj)
    linarith
  have hsubI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc haT.1.1 hbT.1.2
  obtain ⟨σ, hσ, hσ0, hσ1⟩ :=
    exists_isPLHomeomorphOn_Icc_map_endpoints (by norm_num : (0 : ℝ) < 1) hab
  have hγab := hγ.restrict (isHPolytope_Icc (a := a) (b := b)).isPolyhedron hsubI
  have hβ := hσ.trans hγab
  have hβIoo : (γ ∘ σ) '' Ioo 0 1 = γ '' Ioo a b := by
    rw [hβ.image_Ioo_eq_sdiff_endpoints (by norm_num : (0 : ℝ) < 1),
      hγab.image_Ioo_eq_sdiff_endpoints hab]
    simp only [Function.comp_apply, hσ0, hσ1]
  refine ⟨i, j, γ ∘ σ, hij, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hβ.image_eq]
    exact hβ
  · simp only [Function.comp_apply, hσ0]
    exact hi.symm
  · simp only [Function.comp_apply, hσ1]
    exact hj.symm
  · rw [hβ.image_eq, ← hAB]
    exact (image_mono hsubI).trans (hγ.image_eq.subset.trans subset_union_left)
  · rw [hβIoo]
    exact ⟨t₀, ⟨hat, hbt⟩, rfl⟩
  · intro k hk
    rw [hβIoo] at hk
    obtain ⟨t, ht, hkt⟩ := hk
    have htT : t ∈ T := ⟨hsubI (Ioo_subset_Icc_self ht), k, hkt.symm⟩
    rcases lt_trichotomy t t₀ with h | h | h
    · have hta : t ≤ a := hamax t ⟨htT, h⟩
      linarith [ht.1]
    · exact hsq k (by rw [← hkt, h])
    · have hbt' : b ≤ t := hbmin t ⟨htT, h⟩
      linarith [ht.2]
  · have heq : Q \ (γ ∘ σ) '' Ioo 0 1 = B ∪ γ '' Icc 0 a ∪ γ '' Icc b 1 := by
      rw [hβIoo]
      ext z
      constructor
      · rintro ⟨hzQ, hzn⟩
        rw [← hAB] at hzQ
        rcases hzQ with hzA | hzB
        · obtain ⟨t, ht, rfl⟩ := hγ.bijOn.surjOn hzA
          by_cases hta : t ≤ a
          · exact Or.inl (Or.inr ⟨t, ⟨ht.1, hta⟩, rfl⟩)
          · by_cases htb : b ≤ t
            · exact Or.inr ⟨t, ⟨htb, ht.2⟩, rfl⟩
            · exact (hzn ⟨t, ⟨lt_of_not_ge hta, lt_of_not_ge htb⟩, rfl⟩).elim
        · exact Or.inl (Or.inl hzB)
      · rintro ((hzB | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
        · refine ⟨by rw [← hAB]; exact Or.inr hzB, ?_⟩
          rintro ⟨t, ht, rfl⟩
          have htI : t ∈ Icc (0 : ℝ) 1 := hsubI (Ioo_subset_Icc_self ht)
          have hmem : γ t ∈ A ∩ B := ⟨hγ.bijOn.mapsTo htI, hzB⟩
          rw [hAiB] at hmem
          rcases hmem with h0 | h1
          · have ht0' : t = 0 := hinjγ htI ⟨le_rfl, zero_le_one⟩ h0
            linarith [ht.1, haT.1.1]
          · have ht1' : t = 1 := hinjγ htI ⟨zero_le_one, le_rfl⟩ h1
            linarith [ht.2, hbT.1.2]
        · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans haT.1.2⟩
          refine ⟨by rw [← hAB]; exact Or.inl (hγ.bijOn.mapsTo htI), ?_⟩
          rintro ⟨t', ht', hγt⟩
          have htt : t' = t := hinjγ (hsubI (Ioo_subset_Icc_self ht')) htI hγt
          linarith [ht'.1, ht.2]
        · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hbT.1.1.trans ht.1, ht.2⟩
          refine ⟨by rw [← hAB]; exact Or.inl (hγ.bijOn.mapsTo htI), ?_⟩
          rintro ⟨t', ht', hγt⟩
          have htt : t' = t := hinjγ (hsubI (Ioo_subset_Icc_self ht')) htI hγt
          linarith [ht'.2, ht.1]
    rw [heq]
    refine (hB.union ?_).union ?_
    · exact (isCompact_Icc.image_of_continuousOn
        (hcont.mono (Icc_subset_Icc le_rfl haT.1.2))).isClosed
    · exact (isCompact_Icc.image_of_continuousOn
        (hcont.mono (Icc_subset_Icc hbT.1.1 le_rfl))).isClosed

theorem IsPLSphere.exists_arc_between_adjacent_marks {Q : Set E} (hQ : IsPLSphere 1 Q) {n : ℕ}
    (hn : 1 < n) (q : Fin n → E) (hq : ∀ i, q i ∈ Q) (hinj : Function.Injective q) {s : E}
    (hs : s ∈ Q) (hsq : ∀ k, q k ≠ s) :
    ∃ (i j : Fin n) (β : ℝ → E), i ≠ j ∧ IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1) ∧
      β 0 = q i ∧ β 1 = q j ∧ β '' Icc 0 1 ⊆ Q ∧ s ∈ β '' Ioo 0 1 ∧
      (∀ k, q k ∉ β '' Ioo 0 1) ∧ IsClosed (Q \ β '' Ioo 0 1) := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := fun h => by simp [Fin.ext_iff] at h
  obtain ⟨A, B, γ, δ, hγ, hδ, hγ0, hγ1, hδ0, hδ1, hAB, hAiB⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hQ (hq ⟨0, by omega⟩) (hq ⟨1, hn⟩) (hinj.ne h01)
  have hAc : IsClosed A :=
    ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hγ).isPolyhedron.isClosed
  have hBc : IsClosed B :=
    ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hδ).isPolyhedron.isClosed
  rw [← hAB] at hs
  rcases hs with hsA | hsB
  · exact exists_adjacent_marks_of_arc hγ hBc hAB (by rw [hγ0, hγ1]; exact hAiB) q hγ0 hγ1
      hsA hsq
  · exact exists_adjacent_marks_of_arc hδ hAc (by rw [union_comm]; exact hAB)
      (by rw [inter_comm, hδ0, hδ1]; exact hAiB) q hδ0 hδ1 hsB hsq

end MarkedArc

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_annulus_parametrization_of_product_circle_cut
    {J Q X : Set E3} (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    {f : E3 × E3 → E3} (hf : IsPLHomeomorphOn f (J ×ˢ Q) X)
    {n : ℕ} (hn : 1 < n) (q : Fin n → E3) (hq : ∀ i, q i ∈ Q)
    (hinj : Function.Injective q) {x : E3}
    (hx : x ∈ X \ (⋃ i, f '' (J ×ˢ {q i}))) :
    ∃ i j : Fin n, i ≠ j ∧ ∃ ρ : E3 × ℝ → E3,
      IsPLHomeomorphOn ρ (J ×ˢ Icc (0 : ℝ) 1)
        (closure (connectedComponentIn (X \ ⋃ k, f '' (J ×ˢ {q k})) x)) ∧
      f '' (J ×ˢ {q i}) = ρ '' (J ×ˢ {(0 : ℝ)}) ∧
      f '' (J ×ˢ {q j}) = ρ '' (J ×ˢ {(1 : ℝ)}) := by
  obtain ⟨⟨y, s⟩, ⟨hyJ, hsQ⟩, rfl⟩ := hf.bijOn.surjOn hx.1
  have hsq : ∀ k, q k ≠ s := by
    intro k hk
    exact hx.2 (mem_iUnion.mpr ⟨k, ⟨(y, s), ⟨hyJ, hk.symm⟩, rfl⟩⟩)
  obtain ⟨i, j, β, hij, hβ, hβ0, hβ1, hβQ, hsβ, hmarks, hclosed⟩ :=
    hQ.exists_arc_between_adjacent_marks hn q hq hinj hsQ hsq
  have hJpoly : IsPolyhedron J := hJ.isPolyhedron
  have hβpoly : IsPolyhedron (β '' Icc 0 1) :=
    ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hβ).isPolyhedron
  have hm : IsPLHomeomorphOn (Prod.map id β) (J ×ˢ Icc 0 1) (J ×ˢ (β '' Icc 0 1)) :=
    hJpoly.isPLHomeomorphOn_id.prodMap hβ
  have hfr := hf.restrict (hJpoly.prod hβpoly) (prod_mono subset_rfl hβQ)
  have hρ : IsPLHomeomorphOn (f ∘ Prod.map id β) (J ×ˢ Icc 0 1)
      (f '' (J ×ˢ (β '' Icc 0 1))) := hm.trans hfr
  have hfiber : ∀ (z : E3) (t : ℝ) (k : Fin n), z ∈ J → β t = q k →
      (f ∘ Prod.map id β) (z, t) ∈ ⋃ k, f '' (J ×ˢ {q k}) := by
    intro z t k hz htk
    refine mem_iUnion.mpr ⟨k, ⟨(z, q k), ⟨hz, rfl⟩, ?_⟩⟩
    change f (z, q k) = f (z, β t)
    rw [htk]
  have hVW : (f ∘ Prod.map id β) '' (J ×ˢ Ioo 0 1) ⊆ X \ ⋃ k, f '' (J ×ˢ {q k}) := by
    rintro _ ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
    have hβu : β u ∈ Q := hβQ ⟨u, Ioo_subset_Icc_self hu, rfl⟩
    refine ⟨hf.bijOn.mapsTo ⟨hz, hβu⟩, ?_⟩
    intro hmem
    obtain ⟨k, ⟨⟨z', c⟩, ⟨hz', hc⟩, heq⟩⟩ := mem_iUnion.mp hmem
    have hc' : c = q k := hc
    have hcQ : c ∈ Q := by
      rw [hc']
      exact hq k
    have hpair := hf.bijOn.injOn (show (z', c) ∈ J ×ˢ Q from ⟨hz', hcQ⟩)
      (show (z, β u) ∈ J ×ˢ Q from ⟨hz, hβu⟩) heq
    have hcu : c = β u := congrArg Prod.snd hpair
    exact hmarks k ⟨u, hu, by rw [← hc', hcu]⟩
  have hxV : f (y, s) ∈ (f ∘ Prod.map id β) '' (J ×ˢ Ioo 0 1) := by
    obtain ⟨u, hu, hus⟩ := hsβ
    refine ⟨(y, u), ⟨hyJ, hu⟩, ?_⟩
    change f (y, β u) = f (y, s)
    rw [hus]
  have hVconn : IsConnected ((f ∘ Prod.map id β) '' (J ×ˢ Ioo 0 1)) :=
    (hJ.isConnected.prod (isConnected_Ioo (by norm_num : (0 : ℝ) < 1))).image _
      (hρ.isPiecewiseAffineOn.continuousOn.mono (prod_mono subset_rfl Ioo_subset_Icc_self))
  have hcomp : connectedComponentIn (X \ ⋃ k, f '' (J ×ˢ {q k})) (f (y, s)) =
      (f ∘ Prod.map id β) '' (J ×ˢ Ioo 0 1) := by
    apply Subset.antisymm
    · have hCW := connectedComponentIn_subset (X \ ⋃ k, f '' (J ×ˢ {q k})) (f (y, s))
      have hK₁ : IsClosed ((f ∘ Prod.map id β) '' (J ×ˢ Icc 0 1)) :=
        ((hJpoly.isCompact.prod isCompact_Icc).image_of_continuousOn
          hρ.isPiecewiseAffineOn.continuousOn).isClosed
      have hK₂ : IsClosed (f '' (J ×ˢ (Q \ β '' Ioo 0 1))) :=
        ((hJpoly.isCompact.prod (hQ.isPolyhedron.isCompact.of_isClosed_subset hclosed
          sdiff_subset)).image_of_continuousOn (hf.isPiecewiseAffineOn.continuousOn.mono
            (prod_mono subset_rfl sdiff_subset))).isClosed
      have hcover : connectedComponentIn (X \ ⋃ k, f '' (J ×ˢ {q k})) (f (y, s)) ⊆
          (f ∘ Prod.map id β) '' (J ×ˢ Icc 0 1) ∪ f '' (J ×ˢ (Q \ β '' Ioo 0 1)) := by
        intro w hw
        obtain ⟨⟨z, c⟩, ⟨hz, hc⟩, rfl⟩ := hf.bijOn.surjOn (hCW hw).1
        by_cases hcβ : c ∈ β '' Ioo 0 1
        · obtain ⟨u, hu, rfl⟩ := hcβ
          exact Or.inl ⟨(z, u), ⟨hz, Ioo_subset_Icc_self hu⟩, rfl⟩
        · exact Or.inr ⟨(z, c), ⟨hz, hc, hcβ⟩, rfl⟩
      have hends : ∀ z ∈ J, ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Ioo (0 : ℝ) 1 →
          (f ∘ Prod.map id β) (z, u) ∈ ⋃ k, f '' (J ×ˢ {q k}) := by
        intro z hz u hu hu'
        rcases eq_or_lt_of_le hu.1 with hu0 | hu0
        · exact hfiber z u i hz (by rw [← hu0, hβ0])
        · rcases eq_or_lt_of_le hu.2 with hu1 | hu1
          · exact hfiber z u j hz (by rw [hu1, hβ1])
          · exact (hu' ⟨hu0, hu1⟩).elim
      have hdisj : connectedComponentIn (X \ ⋃ k, f '' (J ×ˢ {q k})) (f (y, s)) ∩
          ((f ∘ Prod.map id β) '' (J ×ˢ Icc 0 1) ∩ f '' (J ×ˢ (Q \ β '' Ioo 0 1))) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro w ⟨hwC, ⟨⟨z, u⟩, ⟨hz, hu⟩, hw1⟩, ⟨⟨z', c⟩, ⟨hz', hcQ, hcβ⟩, hw2⟩⟩
        have hβu : β u ∈ Q := hβQ ⟨u, hu, rfl⟩
        have hpair := hf.bijOn.injOn (show (z', c) ∈ J ×ˢ Q from ⟨hz', hcQ⟩)
          (show (z, β u) ∈ J ×ˢ Q from ⟨hz, hβu⟩) (hw2.trans hw1.symm)
        have hcu : c = β u := congrArg Prod.snd hpair
        apply (hCW hwC).2
        rw [← hw1]
        exact hends z hz u hu fun h => hcβ ⟨u, h, hcu.symm⟩
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn)
        _ _ hK₁ hK₂ hcover hdisj with hC | hC
      · intro w hw
        obtain ⟨⟨z, u⟩, ⟨hz, hu⟩, hwz⟩ := hC hw
        by_cases hu' : u ∈ Ioo (0 : ℝ) 1
        · exact ⟨(z, u), ⟨hz, hu'⟩, hwz⟩
        · exact ((hCW hw).2 (hwz ▸ hends z hz u hu hu')).elim
      · exfalso
        obtain ⟨⟨z, c⟩, ⟨hz, hcQ, hcβ⟩, heq⟩ :=
          hC (mem_connectedComponentIn hx)
        have hpair := hf.bijOn.injOn (show (z, c) ∈ J ×ˢ Q from ⟨hz, hcQ⟩)
          (show (y, s) ∈ J ×ˢ Q from ⟨hyJ, hsQ⟩) heq
        have hcs : c = s := congrArg Prod.snd hpair
        exact hcβ (hcs ▸ hsβ)
    · exact hVconn.isPreconnected.subset_connectedComponentIn hxV hVW
  have hclosure : closure (connectedComponentIn (X \ ⋃ k, f '' (J ×ˢ {q k})) (f (y, s))) =
      f '' (J ×ˢ (β '' Icc 0 1)) := by
    rw [hcomp, ← hρ.image_closure (hJpoly.isCompact.prod isCompact_Icc)
      (prod_mono subset_rfl Ioo_subset_Icc_self), closure_prod_eq, hJpoly.isClosed.closure_eq,
      closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), hρ.image_eq]
  have hslice : ∀ (t : ℝ) (c : E3), β t = c →
      f '' (J ×ˢ {c}) = (f ∘ Prod.map id β) '' (J ×ˢ {t}) := by
    intro t c htc
    ext w
    constructor
    · rintro ⟨⟨z, c'⟩, ⟨hz, hc'⟩, rfl⟩
      have hc'' : c' = c := hc'
      refine ⟨(z, t), ⟨hz, rfl⟩, ?_⟩
      change f (z, β t) = f (z, c')
      rw [htc, hc'']
    · rintro ⟨⟨z, t'⟩, ⟨hz, ht'⟩, rfl⟩
      have ht'' : t' = t := ht'
      refine ⟨(z, c), ⟨hz, rfl⟩, ?_⟩
      change f (z, c) = f (z, β t')
      rw [ht'', htc]
  refine ⟨i, j, hij, f ∘ Prod.map id β, ?_, hslice 0 (q i) hβ0, hslice 1 (q j) hβ1⟩
  rw [hclosure]
  exact hρ

end DifferentialGeometry.Topology.PiecewiseLinear

end ExistsAnnulusParametrizationOfProductCircleCutBody

section OrderedAnnularBandsTransportBody

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_lateral_annulus_eq_inter_of_disk_caps {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B D₀ D₁ F₀ F₁ J L : Set M} (hS : IsPLCellOn 3 S B)
    (hD : IsPLCellOn 2 D₀ J) (hF : IsPLCellOn 2 F₁ L)
    (hDU : D₀ ∪ D₁ = B) (hDI : D₀ ∩ D₁ = J)
    (hFU : F₀ ∪ F₁ = B) (hFI : F₀ ∩ F₁ = L) (hdis : Disjoint D₀ F₁) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (f : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = S ∧
      IsPLHomeomorphOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = D₁ ∩ F₀ ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {0}) = J ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {1}) = L := by
  obtain ⟨P, r, u, hr, hu, hS, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary] at hB
  have hBP : B ⊆ u '' P := hB ▸ image_mono hfront
  have hD₀B : D₀ ⊆ B := hDU ▸ subset_union_left
  have hD₁B : D₁ ⊆ B := hDU ▸ subset_union_right
  have hF₀B : F₀ ⊆ B := hFU ▸ subset_union_left
  have hF₁B : F₁ ⊆ B := hFU ▸ subset_union_right
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτi : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  have hτB : τ '' B = frontier P := by
    rw [hB, image_image]
    exact (image_congr fun x hx => hleft (hfront hx)).trans (image_id' _)
  have hback (X : Set M) (hXB : X ⊆ B) : u '' (τ '' X) = X := by
    rw [image_image]
    exact (image_congr fun x hx => hright (hBP (hXB hx))).trans (image_id' X)
  obtain ⟨q, hq, hqb⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu (hD₀B.trans hBP)
  obtain ⟨v, hv, hvb⟩ := hF.exists_isPLHomeomorphOn_invFunOn hu (hF₁B.trans hBP)
  have hDU' : τ '' D₀ ∪ τ '' D₁ = frontier P := by
    rw [← image_union, hDU, hτB]
  have hFU' : τ '' F₀ ∪ τ '' F₁ = frontier P := by
    rw [← image_union, hFU, hτB]
  have hDI' : τ '' D₀ ∩ τ '' D₁ = τ '' J := by
    rw [← hτi.image_inter (hD₀B.trans hBP) (hD₁B.trans hBP), hDI]
  have hFI' : τ '' F₀ ∩ τ '' F₁ = τ '' L := by
    rw [← hτi.image_inter (hF₀B.trans hBP) (hF₁B.trans hBP), hFI]
  obtain ⟨f, hf, hf₀, hf₁⟩ :=
    hP.isPLSphere_frontier.exists_lateral_annulus_eq_inter_of_disk_caps
      hq hv hqb.symm hvb.symm hDU' hDI' hFU' hFI'
      (hdis.image hτi (hD₀B.trans hBP) (hF₁B.trans hBP))
  have hfP : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P := by
    rw [hf.image_eq]
    exact (inter_subset_left.trans (hDU' ▸ subset_union_right)).trans hfront
  refine ⟨P, u, f, hP, hu, hS.symm, hf.image_eq.symm ▸ hf, hfP, ?_, ?_, ?_⟩
  · rw [image_comp, hf.image_eq,
      ← hτi.image_inter (hD₁B.trans hBP) (hF₀B.trans hBP),
      hback _ (inter_subset_left.trans hD₁B)]
  · rw [image_comp, hf₀, hback J (hD.boundary_subset.trans hD₀B)]
  · rw [image_comp, hf₁, hback L (hF.boundary_subset.trans hF₁B)]

theorem IsPLCellOn.exists_ordered_lateral_bands_of_essential_family {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) (C : Set (Set M)) (hC : C.Finite)
    (hCsph : ∀ J ∈ C, IsPolyhedralSphere (n := 3) 1 J) (hCA : ∀ J ∈ C, J ⊆ A)
    (hCend : ∀ J ∈ C, Disjoint J (A₀ ∪ A₁)) (hCdisj : C.PairwiseDisjoint id)
    (hCess : ∀ J ∈ C, ¬ ∃ D : Set M, IsPLCellOn 2 D J ∧ D ⊆ A) :
    ∃ e : Fin C.ncard ≃ C, ∀ i j, i < j →
      ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
        (f : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = S ∧
      IsPLHomeomorphOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {0}) = (e i).val ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {1}) = (e j).val ∧
      (∀ k, (e k).val ⊆ (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ↔
        i ≤ k ∧ k ≤ j) ∧
      (j.val = i.val + 1 →
        Disjoint ((u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) (⋃₀ C)) := by
  obtain ⟨e, D₀, D₁, hcap, -, -, hdis, hleft, hright⟩ :=
    hS.exists_ordered_disk_caps_of_essential_family hA hAB C hC hCsph hCA hCend hCdisj hCess
  refine ⟨e, ?_⟩
  intro i j hij
  obtain ⟨P, u, f, hP, hu, himageS, hf, hfP, hfimage, hf₀, hf₁⟩ :=
    hS.exists_lateral_annulus_eq_inter_of_disk_caps
      (hcap i).1 (hcap j).2.1 (hcap i).2.2.1 (hcap i).2.2.2.1
      (hcap j).2.2.1 (hcap j).2.2.2.1 (hdis i j hij)
  have hmaps : MapsTo f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) P :=
    fun x hx => hfP ⟨x, hx, rfl⟩
  have hcont : ContinuousOn (u ∘ f) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :=
    hu.continuousOn.comp hf.isPiecewiseAffineOn.continuousOn hmaps
  have hinj : InjOn (u ∘ f) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :=
    hu.injOn.comp hf.bijOn.injOn hmaps
  have hsubB : D₁ i ∩ D₀ j ⊆ B :=
    inter_subset_left.trans ((hcap i).2.2.1 ▸ subset_union_right)
  have hsubA : D₁ i ∩ D₀ j ⊆ A := by
    have hconn := ((isConnected_stdSimplexBoundary 0).prod
      (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1))).image (u ∘ f) hcont
    rw [hfimage] at hconn
    apply hS.subset_annulus_of_isPreconnected_of_disjoint_boundary hA hAB hsubB
      hconn.isPreconnected
    · have hne : (e i).val.Nonempty := by
        obtain ⟨T, hT⟩ := hCsph (e i).val (e i).property
        exact T.piece.bijOn.image_eq ▸ hT.nonempty.image T.piece.map
      obtain ⟨x, hx⟩ := hne
      refine ⟨x, ⟨((hcap i).2.2.2.1.superset hx).2,
        (hleft i j).mpr hij.le hx⟩, hCA (e i).val (e i).property hx⟩
    · refine disjoint_left.mpr fun x hx hxrim => ?_
      rcases hxrim with hx₀ | hx₁
      · exact disjoint_left.mp (hCend (e i).val (e i).property)
          ((hcap i).2.2.2.1.subset ⟨(hcap i).2.2.2.2.1 hx₀, hx.1⟩) (Or.inl hx₀)
      · exact disjoint_left.mp (hCend (e j).val (e j).property)
          ((hcap j).2.2.2.1.subset ⟨hx.2, (hcap j).2.2.2.2.2 hx₁⟩) (Or.inr hx₁)
  refine ⟨P, u, f, hP, hu, himageS, hf, hfP, hfimage ▸ hsubA, hf₀, hf₁, ?_, ?_⟩
  · intro k
    rw [hfimage]
    exact subset_inter_of_ordered_caps_iff hleft hright i j k
  · intro hadj
    have htrace : (⋃ k, (e k).val) = ⋃₀ C := by
      apply Subset.antisymm
      · exact iUnion_subset fun k => subset_sUnion_of_mem (e k).property
      · rintro x ⟨J, hJ, hxJ⟩
        obtain ⟨k, hk⟩ := e.surjective ⟨J, hJ⟩
        exact mem_iUnion.mpr ⟨k, (congrArg Subtype.val hk).symm ▸ hxJ⟩
    rw [← htrace]
    exact disjoint_open_lateral_trace_of_adjacent_caps
      (fun k => (hcap k).2.2.2.1) hdis hadj hinj hfimage hf₀ hf₁

end DifferentialGeometry.Topology.PiecewiseLinear

end OrderedAnnularBandsTransportBody
