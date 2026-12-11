/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ArcCellGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.BallPairRelativeGluing

@[expose] public section

section ArcCellUnion

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
noncomputable def trimmedArcCellUnion (K : Geometry.SimplicialComplex ℝ E) (v : ℕ → E) (k : ℕ) : Set E :=
  ⋃ i : Fin k, (derivedNeighborhoodCell K (arcChainFace v (i.val + 1))).space

open Classical in
theorem trimmedArcCellUnion_zero (K : Geometry.SimplicialComplex ℝ E) (v : ℕ → E) :
    trimmedArcCellUnion K v 0 = ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, -⟩ := mem_iUnion.mp hx
    exact Fin.elim0 i
  · exact fun hx => hx.elim

open Classical in
theorem trimmedArcCellUnion_succ (K : Geometry.SimplicialComplex ℝ E) (v : ℕ → E) (k : ℕ) :
    trimmedArcCellUnion K v (k + 1) =
      trimmedArcCellUnion K v k ∪
        (derivedNeighborhoodCell K (arcChainFace v (k + 1))).space := by
  ext x
  simp only [trimmedArcCellUnion, mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hik : i.val = k
    · exact Or.inr ((show i.val + 1 = k + 1 by omega) ▸ hi)
    · let j : Fin k := ⟨i.val, by omega⟩
      exact Or.inl ⟨j, hi⟩
  · rintro (⟨i, hi⟩ | hi)
    · exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last k, by simpa using hi⟩

open Classical in
theorem trimmedArcCellUnion_inter_next
    {K : Geometry.SimplicialComplex ℝ E} {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    {k : ℕ} (hk0 : 1 ≤ k) (hkn : k + 1 ≤ 2 * n) :
    trimmedArcCellUnion K v k ∩
        (derivedNeighborhoodCell K (arcChainFace v (k + 1))).space =
      (derivedNeighborhoodCell K (arcChainFace v k)).space ∩
        (derivedNeighborhoodCell K (arcChainFace v (k + 1))).space := by
  apply Subset.antisymm
  · rintro x ⟨hxU, hxNext⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    by_cases hik : i.val + 1 = k
    · exact ⟨hik ▸ hi, hxNext⟩
    · have hfar : (i.val + 1) + 1 < k + 1 := by
        have hiLt := i.isLt
        omega
      have hdis := disjoint_derivedNeighborhoodCell_arcChainFace hvert hedge hinj
        (i := i.val + 1) (j := k + 1) (by omega) (by omega) hfar
      exact False.elim (Set.disjoint_left.mp hdis hi hxNext)
  · rintro x ⟨hx, hxNext⟩
    let i : Fin k := ⟨k - 1, by omega⟩
    have hi : i.val + 1 = k := by
      dsimp only [i]
      omega
    exact ⟨mem_iUnion.mpr ⟨i, hi.symm ▸ hx⟩, hxNext⟩

open Classical in
theorem trimmedArcCellUnion_inter_next_eq_coneSet
    {K : Geometry.SimplicialComplex ℝ E} {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    {k : ℕ} (hk0 : 1 ≤ k) (hkn : k + 1 ≤ 2 * n) :
    trimmedArcCellUnion K v k ∩
        (derivedNeighborhoodCell K (arcChainFace v (k + 1))).space =
      coneSet (arcCellCrossing v k) (arcCellInterfaceBase K v k).space := by
  rw [trimmedArcCellUnion_inter_next hvert hedge hinj hk0 hkn,
    adjacent_derivedNeighborhoodCell_arcChainFace_inter_eq_coneSet
      hvert hedge hinj hkn]

open Classical in
theorem disjoint_trimmedArcCellUnion_next_interface
    {K : Geometry.SimplicialComplex ℝ E} {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    {k : ℕ} (hkn : k + 2 ≤ 2 * n) :
    Disjoint (trimmedArcCellUnion K v k)
      (coneSet (arcCellCrossing v (k + 1))
        (arcCellInterfaceBase K v (k + 1)).space) := by
  rw [← adjacent_derivedNeighborhoodCell_arcChainFace_inter_eq_coneSet
    hvert hedge hinj (j := k + 1) hkn]
  apply Set.disjoint_left.mpr
  intro x hxU hxNext
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
  have hdis := disjoint_derivedNeighborhoodCell_arcChainFace hvert hedge hinj
    (i := i.val + 1) (j := k + 2) (by omega) (by omega) (by omega)
  exact Set.disjoint_left.mp hdis hi hxNext.2

open Classical in
theorem trimmedArcCellUnion_succ_inter_arcComplexIn_space
    (K : Geometry.SimplicialComplex ℝ E) (v : ℕ → E) (n k : ℕ) :
    trimmedArcCellUnion K v (k + 1) ∩ (arcComplexIn K v n).space =
      trimmedArcCellUnion K v k ∩ (arcComplexIn K v n).space ∪
        ((derivedNeighborhoodCell K (arcChainFace v (k + 1))).space ∩
          (arcComplexIn K v n).space) := by
  rw [trimmedArcCellUnion_succ, Set.union_inter_distrib_right]

open Classical in
theorem arcCellCrossing_zero_mem_trimmedArcCellUnion
    {K : Geometry.SimplicialComplex ℝ E} {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    {k : ℕ} (hk0 : 1 ≤ k) (hkn : k ≤ 2 * n) :
    arcCellCrossing v 0 ∈ trimmedArcCellUnion K v k := by
  have hcross := arcCellCrossing_mem_adjacent_derivedNeighborhoodCells
    hvert hedge hinj (j := 0) (by omega)
  exact mem_iUnion.mpr ⟨⟨0, hk0⟩, hcross.2⟩

open Classical in
theorem arcCellCrossing_mem_trimmedArcCellUnion
    {K : Geometry.SimplicialComplex ℝ E} {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    {k : ℕ} (hk0 : 1 ≤ k) (hkn : k + 1 ≤ 2 * n) :
    arcCellCrossing v k ∈ trimmedArcCellUnion K v k := by
  have hcross := arcCellCrossing_mem_adjacent_derivedNeighborhoodCells
    hvert hedge hinj (j := k) hkn
  let i : Fin k := ⟨k - 1, by omega⟩
  have hi : i.val + 1 = k := by
    dsimp only [i]
    omega
  exact mem_iUnion.mpr ⟨i, hi.symm ▸ hcross.1⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end ArcCellUnion

section ArcCellNormalization

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem exists_normalized_trimmedArcCellUnion_one_of_interior [FiniteDimensional ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    (h1B : arcChainFace v 1 ∉ (boundaryComplex 3 K).faces)
    (hnpos : 0 < n) (hn : Module.finrank ℝ E = 3) :
    ∃ (p z y : E) (L L₀ : Geometry.SimplicialComplex ℝ E) (G : E → E),
      L.faces.Finite ∧ L₀.faces.Finite ∧
      IsConeBase p L ∧ IsConeBase z L₀ ∧
      IsPLSphere 2 L.space ∧ IsPLSphere 1 L₀.space ∧
      coneSet z L₀.space ⊆ L.space ∧
      y ∈ closure (L.space \ coneSet z L₀.space) \ coneSet z L₀.space ∧
      IsPLHomeomorphOn G (trimmedArcCellUnion K v 1) (coneSet p L.space) ∧
      G '' (trimmedArcCellUnion K v 1 ∩ (arcComplexIn K v n).space) =
        coneSet p {z, y} ∧
      G '' coneSet (arcCellCrossing v 1) (arcCellInterfaceBase K v 1).space =
        coneSet z L₀.space ∧
      G (arcCellCrossing v 1) = z ∧ G (arcCellCrossing v 0) = y := by
  obtain ⟨p₁, p₂, z, y₁, y₂, L₁, L₂, L₀, L, hfin₁, hfin₂, hfin₀, hL₁, hL₂, hL₀,
    hS₁, hS₂, hS₀, hD₁, hD₂, hy₁, hy₁D, hy₂, hy₂D, hmeet, hI₁, hI₂, hI₀,
    hpair₁, hpair₂, hpair₀, hpair, hfin, hL, hS, hcone, harc, hy₁L, hy₂L, hL₂sub⟩ :=
    exists_cutModel_data (E := E) hn
  have _ : Finite (arcCellBase K v 1).faces := (arcCellBase_faces_finite v 1).to_subtype
  have _ : Finite (arcCellInterfaceBase K v 1).faces :=
    (arcCellInterfaceBase_faces_finite v 1).to_subtype
  have _ : Finite L₁.faces := hfin₁.to_subtype
  have _ : Finite L₀.faces := hfin₀.to_subtype
  have htwo : 2 ≤ 2 * n := by omega
  have hLc := isConeBase_arcCellBase (K := K) hvert hedge (j := 1) (by omega)
  have hSph := hK.isPLSphere_arcCellBase_of_interior hvert hedge (j := 1) (by omega) h1B
  have hLd := isConeBase_arcCellInterfaceBase (K := K) hvert hedge hinj (j := 1) htwo
  have hSd := hK.isPLSphere_arcCellInterfaceBase_of_interior_left
    hvert hedge hinj (j := 1) htwo h1B
  have hDS := arcCellInterface_subset_arcCellBase_left
    (K := K) hvert hedge hinj (j := 1) htwo
  have hzS : arcCellCrossing v 1 ∈ (arcCellBase K v 1).space :=
    hDS (apex_mem_coneSet _ _)
  have hyS : arcCellCrossing v 0 ∈ (arcCellBase K v 1).space :=
    arcCellInterface_subset_arcCellBase_right (K := K) hvert hedge hinj (j := 0)
      (by omega) (apex_mem_coneSet _ _)
  have hX : ({arcCellCrossing v 1, arcCellCrossing v 0} : Set E) ⊆
      (arcCellBase K v 1).space := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · simpa [hx] using hzS
    · simpa [Set.mem_singleton_iff.mp hx] using hyS
  have hDball : IsPLBall 2
      (coneSet (arcCellCrossing v 1) (arcCellInterfaceBase K v 1).space) := by
    rw [← coneComplex_space_eq_coneSet hLd]
    exact hLd.isPLBall_of_isPLSphere hSd
  obtain ⟨f₀, hf₀⟩ := hSd.exists_isPLHomeomorphOn (F := E) hS₀
  obtain ⟨g, hg, -, hgz, -⟩ :=
    exists_isPLHomeomorphOn_coneSet_pair hLd
      (subset_refl (arcCellInterfaceBase K v 1).space) hL₀ hf₀ hf₀.image_eq
  have hySrc := previous_arcCellCrossing_mem_closure_diff_interface
    (K := K) hvert hedge hinj (j := 1) (by omega) htwo
  have hyTgt : y₁ ∈ closure (L₁.space \ coneSet z L₀.space) \ coneSet z L₀.space :=
    ⟨subset_closure ⟨hy₁, hy₁D⟩, hy₁D⟩
  have hgX :
      g '' (({arcCellCrossing v 1, arcCellCrossing v 0} : Set E) ∩
        coneSet (arcCellCrossing v 1) (arcCellInterfaceBase K v 1).space) =
        ({z, y₁} : Set E) ∩ coneSet z L₀.space := by
    rw [pair_inter_coneSet (previous_arcCellCrossing_not_mem_interface
      (K := K) hvert hedge hinj (j := 1) (by omega) htwo),
      pair_inter_coneSet hy₁D, Set.image_singleton, hgz]
  obtain ⟨G, hG, hGeq, hGapex, hGX, hGbase, hGy⟩ :=
    exists_isPLHomeomorphOn_coneSet_pair_of_disk_marked hLc hX hSph hL₁ hS₁ hDball hDS hD₁
      hg hySrc hyTgt
      (pair_eq_inter_coneSet_union (previous_arcCellCrossing_not_mem_interface
        (K := K) hvert hedge hinj (j := 1) (by omega) htwo))
      (pair_eq_inter_coneSet_union hy₁D) hgX
  have hBcell : trimmedArcCellUnion K v 1 =
      (derivedNeighborhoodCell K (arcChainFace v 1)).space := by
    simpa [trimmedArcCellUnion_zero] using trimmedArcCellUnion_succ K v 0
  have hB : trimmedArcCellUnion K v 1 =
      coneSet (arcCellApex v 1) (arcCellBase K v 1).space := by
    rw [hBcell, derivedNeighborhoodCell_arcChainFace_space_eq_coneSet
      (K := K) hvert hedge (j := 1) (by omega)]
  have hA : trimmedArcCellUnion K v 1 ∩ (arcComplexIn K v n).space =
      coneSet (arcCellApex v 1) {arcCellCrossing v 1, arcCellCrossing v 0} := by
    rw [hBcell, derivedNeighborhoodCell_arcChainFace_inter_arcComplexIn_space_eq
      (K := K) hvert hedge hinj (j := 1) (by omega) htwo, Set.pair_comm]
  refine ⟨p₁, z, y₁, L₁, L₀, G, hfin₁, hfin₀, hL₁, hL₀, hS₁, hS₀, hD₁, hyTgt, ?_,
    ?_, ?_, ?_, hGy⟩
  · rwa [hB]
  · rwa [hA]
  · exact hGeq.image_eq.trans hg.image_eq
  · exact (hGeq (apex_mem_coneSet _ _)).trans hgz

open Classical in
theorem exists_normalized_trimmedArcCellUnion_one [FiniteDimensional ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold 3 K) {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    (hnpos : 0 < n) (hn : Module.finrank ℝ E = 3) :
    ∃ (p z y : E) (L L₀ : Geometry.SimplicialComplex ℝ E) (G : E → E),
      L.faces.Finite ∧ L₀.faces.Finite ∧
      IsConeBase p L ∧ IsConeBase z L₀ ∧
      IsPLSphere 2 L.space ∧ IsPLSphere 1 L₀.space ∧
      coneSet z L₀.space ⊆ L.space ∧
      y ∈ closure (L.space \ coneSet z L₀.space) \ coneSet z L₀.space ∧
      IsPLHomeomorphOn G (trimmedArcCellUnion K v 1) (coneSet p L.space) ∧
      G '' (trimmedArcCellUnion K v 1 ∩ (arcComplexIn K v n).space) =
        coneSet p {z, y} ∧
      G '' coneSet (arcCellCrossing v 1) (arcCellInterfaceBase K v 1).space =
        coneSet z L₀.space ∧
      G (arcCellCrossing v 1) = z ∧ G (arcCellCrossing v 0) = y := by
  apply exists_normalized_trimmedArcCellUnion_one_of_interior
    hK.isCombinatorialManifoldWithBoundary hvert hedge hinj
  · rw [hK.boundaryComplex_faces_eq_empty]
    intro h
    exact h
  · exact hnpos
  · exact hn

end DifferentialGeometry.Topology.PiecewiseLinear

end ArcCellNormalization

section ArcCellNormalizationInduction

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem exists_normalized_trimmedArcCellUnion_of_cutModel [FiniteDimensional ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    (hinterior : ∀ j, 1 ≤ j → j ≤ 2 * n - 1 →
      arcChainFace v j ∉ (boundaryComplex 3 K).faces)
    (hnpos : 0 < n) (hn : Module.finrank ℝ E = 3)
    {p₁ p₂ z y₁ y₂ : E} {L₁ L₂ L₀ L : Geometry.SimplicialComplex ℝ E}
    (hfin₁ : L₁.faces.Finite) (hfin₂ : L₂.faces.Finite)
    (hfin₀ : L₀.faces.Finite) (hfin : L.faces.Finite)
    (hL₁ : IsConeBase p₁ L₁) (hL₂ : IsConeBase p₂ L₂)
    (hL₀ : IsConeBase z L₀) (hL : IsConeBase p₁ L)
    (hS₁ : IsPLSphere 2 L₁.space) (hS₂ : IsPLSphere 2 L₂.space)
    (hS₀ : IsPLSphere 1 L₀.space) (hS : IsPLSphere 2 L.space)
    (hD₁ : coneSet z L₀.space ⊆ L₁.space) (hD₂ : coneSet z L₀.space ⊆ L₂.space)
    (hy₁ : y₁ ∈ L₁.space) (hy₁D : y₁ ∉ coneSet z L₀.space)
    (hy₂ : y₂ ∈ L₂.space) (hy₂D : y₂ ∉ coneSet z L₀.space)
    (hmeet : coneSet p₁ L₁.space ∩ coneSet p₂ L₂.space = coneSet z L₀.space)
    (hcone : coneSet p₁ L.space = coneSet p₁ L₁.space ∪ coneSet p₂ L₂.space)
    (harc : coneSet p₁ ({y₁, y₂} : Set E) =
      coneSet p₁ ({z, y₁} : Set E) ∪ coneSet p₂ ({z, y₂} : Set E))
    (hy₁L : y₁ ∈ L.space) (hy₂L : y₂ ∈ L.space)
    (hL₂sub : L₂.space ⊆ L.space ∪ coneSet z L₀.space)
    {k : ℕ} (hk0 : 1 ≤ k) (hkn : k + 1 ≤ 2 * n) :
    ∃ Φ : E → E,
      IsPLHomeomorphOn Φ (trimmedArcCellUnion K v k) (coneSet p₁ L₁.space) ∧
      Φ '' (trimmedArcCellUnion K v k ∩ (arcComplexIn K v n).space) =
        coneSet p₁ {z, y₁} ∧
      Φ '' coneSet (arcCellCrossing v k) (arcCellInterfaceBase K v k).space =
        coneSet z L₀.space ∧
      Φ (arcCellCrossing v k) = z ∧ Φ (arcCellCrossing v 0) = y₁ := by
  have _ : Finite L₁.faces := hfin₁.to_subtype
  have _ : Finite L₂.faces := hfin₂.to_subtype
  have _ : Finite L₀.faces := hfin₀.to_subtype
  have _ : Finite L.faces := hfin.to_subtype
  let State := fun j : ℕ => ∃ Φ : E → E,
    IsPLHomeomorphOn Φ (trimmedArcCellUnion K v j) (coneSet p₁ L₁.space) ∧
    Φ '' (trimmedArcCellUnion K v j ∩ (arcComplexIn K v n).space) =
      coneSet p₁ {z, y₁} ∧
    Φ '' coneSet (arcCellCrossing v j) (arcCellInterfaceBase K v j).space =
      coneSet z L₀.space ∧
    Φ (arcCellCrossing v j) = z ∧ Φ (arcCellCrossing v 0) = y₁
  have hstate : ∀ m : ℕ, m + 2 ≤ 2 * n → State (m + 1) := by
    intro m
    induction m with
    | zero =>
        intro hm
        obtain ⟨p, w, y, M, M₀, F, hfinM, hfinM₀, hM, hM₀, hSM, hSM₀, hDM,
          hyM, hF, hFarc, hFD, hFw, hFy⟩ :=
          exists_normalized_trimmedArcCellUnion_one_of_interior hK hvert hedge hinj
            (hinterior 1 (by omega) (by omega)) hnpos hn
        have _ : Finite M.faces := hfinM.to_subtype
        have _ : Finite M₀.faces := hfinM₀.to_subtype
        have hDball : IsPLBall 2 (coneSet w M₀.space) := by
          rw [← coneComplex_space_eq_coneSet hM₀]
          exact hM₀.isPLBall_of_isPLSphere hSM₀
        have hwM : w ∈ M.space := hDM (apex_mem_coneSet _ _)
        have hyMspace : y ∈ M.space :=
          closure_minimal sdiff_subset hSM.isPolyhedron.isClosed hyM.1
        have hX : ({w, y} : Set E) ⊆ M.space := by
          intro x hx
          rcases Set.mem_insert_iff.mp hx with hx | hx
          · simpa [hx] using hwM
          · simpa [Set.mem_singleton_iff.mp hx] using hyMspace
        obtain ⟨f₀, hf₀⟩ := hSM₀.exists_isPLHomeomorphOn (F := E) hS₀
        obtain ⟨g, hg, -, hgw, -⟩ :=
          exists_isPLHomeomorphOn_coneSet_pair hM₀ (subset_refl M₀.space) hL₀ hf₀ hf₀.image_eq
        have hgX : g '' (({w, y} : Set E) ∩ coneSet w M₀.space) =
            ({z, y₁} : Set E) ∩ coneSet z L₀.space := by
          rw [pair_inter_coneSet hyM.2, pair_inter_coneSet hy₁D, Set.image_singleton, hgw]
        obtain ⟨G, hG, hGeq, -, hGX, -, hGy⟩ :=
          exists_isPLHomeomorphOn_coneSet_pair_of_disk_marked hM hX hSM hL₁ hS₁ hDball hDM hD₁
            hg hyM ⟨subset_closure ⟨hy₁, hy₁D⟩, hy₁D⟩
            (pair_eq_inter_coneSet_union hyM.2) (pair_eq_inter_coneSet_union hy₁D) hgX
        refine ⟨G ∘ F, hF.trans hG, ?_, ?_, ?_, ?_⟩
        · change (fun x => G (F x)) ''
            (trimmedArcCellUnion K v 1 ∩ (arcComplexIn K v n).space) = _
          rw [← Set.image_image G F, hFarc, hGX]
        · change (fun x => G (F x)) '' coneSet (arcCellCrossing v 1)
            (arcCellInterfaceBase K v 1).space = _
          rw [← Set.image_image G F, hFD, hGeq.image_eq, hg.image_eq]
        · change G (F (arcCellCrossing v 1)) = z
          rw [hFw, hGeq (apex_mem_coneSet _ _), hgw]
        · change G (F (arcCellCrossing v 0)) = y₁
          rw [hFy, hGy]
    | succ m ih =>
        intro hm
        have hprev : m + 2 ≤ 2 * n := by omega
        obtain ⟨Φ, hΦ, hΦarc, hΦD, hΦz, hΦy⟩ := ih hprev
        let j := m + 1
        have hj0 : 1 ≤ j := by simp [j]
        have hjn : j + 2 ≤ 2 * n := by omega
        have _ : Finite (arcCellBase K v (j + 1)).faces :=
          (arcCellBase_faces_finite v (j + 1)).to_subtype
        have _ : Finite (arcCellInterfaceBase K v j).faces :=
          (arcCellInterfaceBase_faces_finite v j).to_subtype
        have _ : Finite (arcCellInterfaceBase K v (j + 1)).faces :=
          (arcCellInterfaceBase_faces_finite v (j + 1)).to_subtype
        have hLc := isConeBase_arcCellBase (K := K) hvert hedge (j := j + 1) (by omega)
        have hSc := hK.isPLSphere_arcCellBase_of_interior hvert hedge
          (j := j + 1) (by omega) (hinterior (j + 1) (by omega) (by omega))
        have hLd := isConeBase_arcCellInterfaceBase (K := K) hvert hedge hinj (j := j) (by omega)
        have hSd := hK.isPLSphere_arcCellInterfaceBase_of_interior_left
          hvert hedge hinj (j := j) (by omega) (hinterior j (by omega) (by omega))
        have hLd' := isConeBase_arcCellInterfaceBase (K := K) hvert hedge hinj
          (j := j + 1) hjn
        have hSd' := hK.isPLSphere_arcCellInterfaceBase_of_interior_left hvert hedge hinj
          (j := j + 1) hjn (hinterior (j + 1) (by omega) (by omega))
        have hDinBase := arcCellInterface_subset_arcCellBase_right
          (K := K) hvert hedge hinj (j := j) (by omega)
        have hDoutBase := arcCellInterface_subset_arcCellBase_left
          (K := K) hvert hedge hinj (j := j + 1) hjn
        have hDinBall : IsPLBall 2
            (coneSet (arcCellCrossing v j) (arcCellInterfaceBase K v j).space) := by
          rw [← coneComplex_space_eq_coneSet hLd]
          exact hLd.isPLBall_of_isPLSphere hSd
        have hDoutBall : IsPLBall 2
            (coneSet (arcCellCrossing v (j + 1))
              (arcCellInterfaceBase K v (j + 1)).space) := by
          rw [← coneComplex_space_eq_coneSet hLd']
          exact hLd'.isPLBall_of_isPLSphere hSd'
        have hDinBk : coneSet (arcCellCrossing v j) (arcCellInterfaceBase K v j).space ⊆
            trimmedArcCellUnion K v j := by
          rw [← trimmedArcCellUnion_inter_next_eq_coneSet
            (K := K) hvert hedge hinj hj0 (by omega)]
          exact inter_subset_left
        have hΦDin : IsPLHomeomorphOn Φ
            (coneSet (arcCellCrossing v j) (arcCellInterfaceBase K v j).space)
            (coneSet z L₀.space) := by
          have hres := hΦ.restrict hDinBall.isPolyhedron hDinBk
          rw [show Φ '' coneSet (arcCellCrossing v j)
            (arcCellInterfaceBase K v j).space = coneSet z L₀.space by
              simpa only [j] using hΦD] at hres
          exact hres
        have hzin : arcCellCrossing v j ∈ (arcCellBase K v (j + 1)).space :=
          hDinBase (apex_mem_coneSet _ _)
        have hyout : arcCellCrossing v (j + 1) ∈ (arcCellBase K v (j + 1)).space :=
          hDoutBase (apex_mem_coneSet _ _)
        have hXc : ({arcCellCrossing v j, arcCellCrossing v (j + 1)} : Set E) ⊆
            (arcCellBase K v (j + 1)).space := by
          intro x hx
          rcases Set.mem_insert_iff.mp hx with hx | hx
          · simpa [hx] using hzin
          · simpa [Set.mem_singleton_iff.mp hx] using hyout
        have hySrc := next_arcCellCrossing_mem_closure_diff_interface
          (K := K) hvert hedge hinj (j := j) hjn
        have hyTgt : y₂ ∈ closure (L₂.space \ coneSet z L₀.space) \ coneSet z L₀.space :=
          ⟨subset_closure ⟨hy₂, hy₂D⟩, hy₂D⟩
        have hΦX : Φ '' (({arcCellCrossing v j, arcCellCrossing v (j + 1)} : Set E) ∩
            coneSet (arcCellCrossing v j) (arcCellInterfaceBase K v j).space) =
            ({z, y₂} : Set E) ∩ coneSet z L₀.space := by
          rw [pair_inter_coneSet (next_arcCellCrossing_not_mem_interface
            (K := K) hvert hedge hinj (j := j) hjn),
            pair_inter_coneSet hy₂D, Set.image_singleton, hΦz]
        obtain ⟨G₂, hG₂, hG₂eq, -, hG₂arc, hG₂base, hG₂y⟩ :=
          exists_isPLHomeomorphOn_coneSet_pair_of_disk_marked hLc hXc hSc hL₂ hS₂ hDinBall
            hDinBase hD₂ hΦDin hySrc hyTgt
            (pair_eq_inter_coneSet_union (next_arcCellCrossing_not_mem_interface
              (K := K) hvert hedge hinj (j := j) hjn))
            (pair_eq_inter_coneSet_union hy₂D) hΦX
        have hcell : (derivedNeighborhoodCell K (arcChainFace v (j + 1))).space =
            coneSet (arcCellApex v (j + 1)) (arcCellBase K v (j + 1)).space :=
          derivedNeighborhoodCell_arcChainFace_space_eq_coneSet (K := K) hvert hedge (by omega)
        have hG₂cell : IsPLHomeomorphOn G₂
            (derivedNeighborhoodCell K (arcChainFace v (j + 1))).space
            (coneSet p₂ L₂.space) := by
          rwa [hcell]
        have hC₁ball : IsPLBall 3 (coneSet p₁ L₁.space) := by
          rw [← coneComplex_space_eq_coneSet hL₁]
          exact hL₁.isPLBall_of_isPLSphere hS₁
        have hBkball : IsPLBall 3 (trimmedArcCellUnion K v j) :=
          hC₁ball.of_isPLHomeomorphOn hΦ.symm
        have hcellball : IsPLBall 3
            (derivedNeighborhoodCell K (arcChainFace v (j + 1))).space := by
          rw [hcell, ← coneComplex_space_eq_coneSet hLc]
          exact hLc.isPLBall_of_isPLSphere hSc
        have hinter := trimmedArcCellUnion_inter_next_eq_coneSet
          (K := K) hvert hedge hinj hj0 (by omega)
        have hEq : EqOn Φ G₂
            (trimmedArcCellUnion K v j ∩
              (derivedNeighborhoodCell K (arcChainFace v (j + 1))).space) := by
          rw [hinter]
          exact hG₂eq.symm
        have himg : Φ '' (trimmedArcCellUnion K v j ∩
              (derivedNeighborhoodCell K (arcChainFace v (j + 1))).space) =
            coneSet p₁ L₁.space ∩ coneSet p₂ L₂.space := by
          rw [hinter, hΦD, hmeet]
        let Ψ := (trimmedArcCellUnion K v j).piecewise Φ G₂
        have hΨraw := hΦ.piecewise hG₂cell hBkball.isPolyhedron hcellball.isPolyhedron hEq himg
        have hsucc := trimmedArcCellUnion_succ K v j
        have hΨ : IsPLHomeomorphOn Ψ (trimmedArcCellUnion K v (j + 1))
            (coneSet p₁ L₁.space ∪ coneSet p₂ L₂.space) := by
          simpa only [Ψ, hsucc] using hΨraw
        have hΨold : EqOn Ψ Φ (trimmedArcCellUnion K v j) :=
          (trimmedArcCellUnion K v j).piecewise_eqOn Φ G₂
        have hΨnew : EqOn Ψ G₂
            (derivedNeighborhoodCell K (arcChainFace v (j + 1))).space := by
          intro x hx
          by_cases hxold : x ∈ trimmedArcCellUnion K v j
          · rw [show Ψ x = Φ x from Set.piecewise_eq_of_mem _ _ _ hxold]
            exact hEq ⟨hxold, hx⟩
          · exact Set.piecewise_eq_of_notMem _ _ _ hxold
        have hcellarc := derivedNeighborhoodCell_arcChainFace_inter_arcComplexIn_space_eq
          (K := K) hvert hedge hinj (j := j + 1) (by omega) hjn
        have hcellarc' :
            (derivedNeighborhoodCell K (arcChainFace v (j + 1))).space ∩
                (arcComplexIn K v n).space =
              coneSet (arcCellApex v (j + 1))
                {arcCellCrossing v j, arcCellCrossing v (j + 1)} := by
          simpa only [Nat.add_sub_cancel] using hcellarc
        have hΨarc : Ψ '' (trimmedArcCellUnion K v (j + 1) ∩
              (arcComplexIn K v n).space) =
            coneSet p₁ ({z, y₁} : Set E) ∪ coneSet p₂ ({z, y₂} : Set E) := by
          rw [trimmedArcCellUnion_succ_inter_arcComplexIn_space, Set.image_union,
            (hΨold.mono inter_subset_left).image_eq,
            (hΨnew.mono inter_subset_left).image_eq, hΦarc, hcellarc', hG₂arc]
        have hcrossNextCell : arcCellCrossing v (j + 1) ∈
            (derivedNeighborhoodCell K (arcChainFace v (j + 1))).space :=
          (arcCellCrossing_mem_adjacent_derivedNeighborhoodCells
            (K := K) hvert hedge hinj (j := j + 1) hjn).1
        have hΨnext : Ψ (arcCellCrossing v (j + 1)) = y₂ :=
          (hΨnew hcrossNextCell).trans hG₂y
        have hcrossZeroBk : arcCellCrossing v 0 ∈ trimmedArcCellUnion K v j :=
          arcCellCrossing_zero_mem_trimmedArcCellUnion
            (K := K) hvert hedge hinj hj0 (by omega)
        have hΨzero : Ψ (arcCellCrossing v 0) = y₁ :=
          (hΨold hcrossZeroBk).trans hΦy
        let D' := G₂ '' coneSet (arcCellCrossing v (j + 1))
          (arcCellInterfaceBase K v (j + 1)).space
        have hDoutCell : coneSet (arcCellCrossing v (j + 1))
            (arcCellInterfaceBase K v (j + 1)).space ⊆
            (derivedNeighborhoodCell K (arcChainFace v (j + 1))).space := by
          rw [hcell]
          exact hDoutBase.trans (subset_coneSet _ _)
        have hG₂Dout : IsPLHomeomorphOn G₂
            (coneSet (arcCellCrossing v (j + 1))
              (arcCellInterfaceBase K v (j + 1)).space) D' := by
          exact hG₂cell.restrict hDoutBall.isPolyhedron hDoutCell
        have hD'ball : IsPLBall 2 D' := hDoutBall.of_isPLHomeomorphOn hG₂Dout
        have hD'L₂ : D' ⊆ L₂.space := by
          intro x hx
          rw [← hG₂base]
          exact image_mono hDoutBase hx
        have hDoutDin : Disjoint
            (coneSet (arcCellCrossing v (j + 1))
              (arcCellInterfaceBase K v (j + 1)).space)
            (coneSet (arcCellCrossing v j) (arcCellInterfaceBase K v j).space) :=
          (disjoint_trimmedArcCellUnion_next_interface
            (K := K) hvert hedge hinj hjn).symm.mono (subset_refl _) hDinBk
        have hD'D₀ : Disjoint D' (coneSet z L₀.space) := by
          apply Set.disjoint_left.mpr
          rintro x ⟨a, ha, rfl⟩ hxD₀
          have hximg : G₂ a ∈ G₂ '' coneSet (arcCellCrossing v j)
              (arcCellInterfaceBase K v j).space := by
            rw [hG₂eq.image_eq, hΦD]
            exact hxD₀
          obtain ⟨b, hb, hba⟩ := hximg
          have hab := hG₂.bijOn.injOn (hcell ▸ hDoutCell ha)
            (subset_coneSet _ _ (hDinBase hb)) hba.symm
          exact Set.disjoint_left.mp hDoutDin ha (hab ▸ hb)
        have hD'L : D' ⊆ L.space := by
          intro x hx
          rcases hL₂sub (hD'L₂ hx) with hxL | hxD₀
          · exact hxL
          · exact False.elim (Set.disjoint_left.mp hD'D₀ hx hxD₀)
        have hy₂D' : y₂ ∈ D' :=
          ⟨arcCellCrossing v (j + 1), apex_mem_coneSet _ _, hG₂y⟩
        have hΨDout : Ψ '' coneSet (arcCellCrossing v (j + 1))
            (arcCellInterfaceBase K v (j + 1)).space = D' :=
          (hΨnew.mono hDoutCell).image_eq
        have hy₁D' : y₁ ∉ D' := by
          intro hyD'
          obtain ⟨a, ha, hGa⟩ := hyD'
          have haCell := hDoutCell ha
          have haUnion : a ∈ trimmedArcCellUnion K v (j + 1) := by
            rw [hsucc]
            exact Or.inr haCell
          have hzeroUnion : arcCellCrossing v 0 ∈ trimmedArcCellUnion K v (j + 1) := by
            rw [hsucc]
            exact Or.inl hcrossZeroBk
          have hΨa : Ψ a = Ψ (arcCellCrossing v 0) :=
            (hΨnew haCell).trans (hGa.trans hΨzero.symm)
          have ha0 := hΨ.bijOn.injOn haUnion hzeroUnion hΨa
          exact Set.disjoint_left.mp
            (disjoint_trimmedArcCellUnion_next_interface
              (K := K) hvert hedge hinj hjn) hcrossZeroBk (ha0 ▸ ha)
        have hyOuter : y₁ ∈ closure (L.space \ D') \ D' :=
          ⟨subset_closure ⟨hy₁L, hy₁D'⟩, hy₁D'⟩
        have hXouter : ({y₂, y₁} : Set E) ⊆ L.space := by
          intro x hx
          rcases Set.mem_insert_iff.mp hx with hx | hx
          · simpa [hx] using hy₂L
          · simpa [Set.mem_singleton_iff.mp hx] using hy₁L
        obtain ⟨f₀, hf₀⟩ := hSd'.exists_isPLHomeomorphOn (F := E) hS₀
        obtain ⟨g₀, hg₀, -, hg₀z, -⟩ :=
          exists_isPLHomeomorphOn_coneSet_pair hLd'
            (subset_refl (arcCellInterfaceBase K v (j + 1)).space) hL₀ hf₀ hf₀.image_eq
        let g := g₀ ∘ Function.invFunOn G₂
          (coneSet (arcCellCrossing v (j + 1))
            (arcCellInterfaceBase K v (j + 1)).space)
        have hg : IsPLHomeomorphOn g D' (coneSet z L₀.space) := hG₂Dout.symm.trans hg₀
        have hgy₂ : g y₂ = z := by
          change g₀ (Function.invFunOn G₂
            (coneSet (arcCellCrossing v (j + 1))
              (arcCellInterfaceBase K v (j + 1)).space) y₂) = z
          rw [← hG₂y, hG₂Dout.bijOn.invOn_invFunOn.1 (apex_mem_coneSet _ _), hg₀z]
        have hpairD' : ({y₂, y₁} : Set E) ∩ D' = {y₂} := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hx | hx, hxD⟩
            · exact hx
            · rw [hx] at hxD
              exact absurd hxD hy₁D'
          · intro hx
            exact ⟨Or.inl hx, hx ▸ hy₂D'⟩
        have hsplit : ({y₂, y₁} : Set E) = ({y₂, y₁} : Set E) ∩ D' ∪ {y₁} := by
          rw [hpairD', Set.singleton_union]
        have hgX : g '' (({y₂, y₁} : Set E) ∩ D') =
            ({z, y₁} : Set E) ∩ coneSet z L₀.space := by
          rw [hpairD', pair_inter_coneSet hy₁D, Set.image_singleton, hgy₂]
        obtain ⟨H, hH, hHeq, -, hHX, -, hHy₁⟩ :=
          exists_isPLHomeomorphOn_coneSet_pair_of_disk_marked hL hXouter hS hL₁ hS₁ hD'ball hD'L
            hD₁ hg hyOuter ⟨subset_closure ⟨hy₁, hy₁D⟩, hy₁D⟩ hsplit
            (pair_eq_inter_coneSet_union hy₁D) hgX
        have hΨouter : IsPLHomeomorphOn Ψ (trimmedArcCellUnion K v (j + 1))
            (coneSet p₁ L.space) := by
          rw [hcone]
          exact hΨ
        refine ⟨H ∘ Ψ, hΨouter.trans hH, ?_, ?_, ?_, ?_⟩
        · change (fun x => H (Ψ x)) '' (trimmedArcCellUnion K v (j + 1) ∩
            (arcComplexIn K v n).space) = _
          rw [← Set.image_image H Ψ, hΨarc, ← harc, Set.pair_comm, hHX]
        · change (fun x => H (Ψ x)) '' coneSet (arcCellCrossing v (j + 1))
            (arcCellInterfaceBase K v (j + 1)).space = _
          rw [← Set.image_image H Ψ, hΨDout, hHeq.image_eq, hg.image_eq]
        · change H (Ψ (arcCellCrossing v (j + 1))) = z
          rw [hΨnext, hHeq hy₂D', hgy₂]
        · change H (Ψ (arcCellCrossing v 0)) = y₁
          rw [hΨzero, hHy₁]
  have hk : k - 1 + 1 = k := by omega
  simpa only [hk] using hstate (k - 1) (by omega)

end DifferentialGeometry.Topology.PiecewiseLinear

end ArcCellNormalizationInduction

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLBallPair_trimmedArcCellUnion_of_interior
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    (hinterior : ∀ j, 1 ≤ j → j ≤ 2 * n - 1 →
      arcChainFace v j ∉ (boundaryComplex 3 K).faces)
    (hnpos : 0 < n) (hn : Module.finrank ℝ E = 3) :
    IsPLBallPair 2 1 (trimmedArcCellUnion K v (2 * n - 1))
      (trimmedArcCellUnion K v (2 * n - 1) ∩ (arcComplexIn K v n).space) := by
  obtain ⟨p₁, p₂, z, y₁, y₂, L₁, L₂, L₀, L, hfin₁, hfin₂, hfin₀, hL₁, hL₂, hL₀,
    hS₁, hS₂, hS₀, hD₁, hD₂, hy₁, hy₁D, hy₂, hy₂D, hmeet, _, _, _,
    hpair₁, _, _, _, hfin, hL, hS, hcone, harc, hy₁L, hy₂L, hL₂sub⟩ :=
    exists_cutModel_data (E := E) hn
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt hnpos
  have h2n : 1 < 2 * n := Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.mul_le_mul_left 2 hn1)
  obtain ⟨Φ, hΦ, hΦarc, hΦD, hΦz, hΦy⟩ :=
    exists_normalized_trimmedArcCellUnion_of_cutModel hK hvert hedge hinj hinterior hnpos hn
      hfin₁ hfin₂ hfin₀ hfin hL₁ hL₂ hL₀ hL hS₁ hS₂ hS₀ hS hD₁ hD₂ hy₁ hy₁D hy₂ hy₂D
      hmeet hcone harc hy₁L hy₂L hL₂sub (k := 2 * n - 1)
      (Nat.le_sub_one_of_lt h2n) (le_of_eq (Nat.sub_add_cancel (le_of_lt h2n)))
  have hsub : trimmedArcCellUnion K v (2 * n - 1) ∩ (arcComplexIn K v n).space ⊆
      trimmedArcCellUnion K v (2 * n - 1) := inter_subset_left
  have hinv := (hΦ.bijOn.invOn_invFunOn.1.mono hsub).image_image
  refine hpair₁.of_isPLHomeomorphOn hΦ.symm ?_
  rw [← hΦarc, hinv]

open Classical in
theorem IsCombinatorialManifold.isPLBallPair_trimmedArcCellUnion
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold 3 K) {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    (hnpos : 0 < n) (hn : Module.finrank ℝ E = 3) :
    IsPLBallPair 2 1 (trimmedArcCellUnion K v (2 * n - 1))
      (trimmedArcCellUnion K v (2 * n - 1) ∩ (arcComplexIn K v n).space) := by
  apply hK.isCombinatorialManifoldWithBoundary.isPLBallPair_trimmedArcCellUnion_of_interior
    hvert hedge hinj
  · intro j hj0 hjn
    rw [hK.boundaryComplex_faces_eq_empty]
    intro h
    exact h
  · exact hnpos
  · exact hn

end DifferentialGeometry.Topology.PiecewiseLinear
