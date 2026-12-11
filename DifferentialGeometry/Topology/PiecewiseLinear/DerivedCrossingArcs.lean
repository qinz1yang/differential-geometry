/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CircleFourPoints
public import DifferentialGeometry.Topology.PiecewiseLinear.CrossHalfPlaneRectangle
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellCone
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellLocal
public import DifferentialGeometry.Topology.PiecewiseLinear.UpperLinkBoundary

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem crossHalfPlane_inter {i j : Fin 4} (hij : i ≠ j) :
    crossHalfPlane i ∩ crossHalfPlane j = {p : (ℝ × ℝ) × ℝ | p.1 = 0} := by
  ext p
  constructor
  · rintro ⟨⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩⟩
    have h := hpa.symm.trans hpb
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have ha0 : a = 0 := by
      rcases fourSpokeIndexCases i with rfl | rfl | rfl | rfl <;>
        rcases fourSpokeIndexCases j with rfl | rfl | rfl | rfl <;>
        try exact (hij rfl).elim
      all_goals norm_num [fourSpokeModelLeaf] at h1 h2
      all_goals linarith
    change p.1 = 0
    rw [hpa, ha0, zero_smul]
  · intro hp
    exact ⟨⟨0, le_rfl, by rw [zero_smul]; exact hp⟩,
      ⟨0, le_rfl, by rw [zero_smul]; exact hp⟩⟩

private def transverseCoordinate (i : Fin 4) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  match i with
  | 0 => p.1.2
  | 1 => -p.1.1
  | 2 => -p.1.2
  | 3 => p.1.1

private theorem transverseCoordinate_zero_iff (i : Fin 4) (p : (ℝ × ℝ) × ℝ) :
    transverseCoordinate i p = 0 ↔ p ∈ crossHalfPlane i ∪ crossHalfPlane (i + 2) := by
  constructor
  · intro hzero
    let a : ℝ := (fourSpokeModelLeaf i).1 * p.1.1 + (fourSpokeModelLeaf i).2 * p.1.2
    have hpa : p.1 = a • fourSpokeModelLeaf i := by
      fin_cases i <;> apply Prod.ext <;>
        norm_num [a, transverseCoordinate, Fin.reduceAdd, fourSpokeModelLeaf] at hzero ⊢ <;>
        linarith
    by_cases ha : 0 ≤ a
    · exact Or.inl ⟨a, ha, hpa⟩
    · have hneg : (-a) • fourSpokeModelLeaf (i + 2) = a • fourSpokeModelLeaf i := by
        fin_cases i <;> ext <;> simp [fourSpokeModelLeaf]
      exact Or.inr ⟨-a, neg_nonneg.mpr (not_le.mp ha).le, hpa.trans hneg.symm⟩
  · rintro (⟨a, -, hpa⟩ | ⟨a, -, hpa⟩) <;>
      simp only [transverseCoordinate, hpa] <;> fin_cases i <;> simp [fourSpokeModelLeaf]

private theorem transverseCoordinate_nonneg (i : Fin 4) {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ crossHalfPlane (i + 1)) : 0 ≤ transverseCoordinate i p := by
  obtain ⟨a, ha, hpa⟩ := hp
  simp only [transverseCoordinate, hpa]
  fin_cases i <;> simpa [fourSpokeModelLeaf] using ha

private theorem transverseCoordinate_nonpos (i : Fin 4) {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ crossHalfPlane (i + 3)) : transverseCoordinate i p ≤ 0 := by
  obtain ⟨a, ha, hpa⟩ := hp
  simp only [transverseCoordinate, hpa]
  fin_cases i <;> simpa [fourSpokeModelLeaf] using neg_nonpos.mpr ha

theorem crossHalfPlane_separated (i : Fin 4) {U : Set ((ℝ × ℝ) × ℝ)}
    (hU : U ⊆ (crossHalfPlane i ∪ crossHalfPlane (i + 2))ᶜ)
    (hconn : IsPreconnected U)
    (hpos : (U ∩ crossHalfPlane (i + 1)).Nonempty)
    (hneg : (U ∩ crossHalfPlane (i + 3)).Nonempty) : False := by
  have hcont : Continuous (transverseCoordinate i) := by
    rcases fourSpokeIndexCases i with rfl | rfl | rfl | rfl <;>
      unfold transverseCoordinate <;> fun_prop
  have hzero : ∀ p ∈ U, transverseCoordinate i p ≠ 0 :=
    fun p hp h => hU hp ((transverseCoordinate_zero_iff i p).mp h)
  obtain ⟨p, hpU, hp⟩ := hpos
  obtain ⟨q, hqU, hq⟩ := hneg
  have hp0 : 0 < transverseCoordinate i p :=
    lt_of_le_of_ne (transverseCoordinate_nonneg i hp) (hzero p hpU).symm
  have hq0 : transverseCoordinate i q < 0 :=
    lt_of_le_of_ne (transverseCoordinate_nonpos i hq) (hzero q hqU)
  have h0 : (0 : ℝ) ∈ transverseCoordinate i '' U :=
    (hconn.image (transverseCoordinate i) hcont.continuousOn).Icc_subset
      (mem_image_of_mem _ hqU) (mem_image_of_mem _ hpU) ⟨hq0.le, hp0.le⟩
  obtain ⟨z, hz, heq⟩ := h0
  exact hzero z hz heq

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_parametrization_derivedNeighborhoodCellBase_inter
    (K L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ (boundaryComplex 2 L).faces) {p q : E}
    (hboundary : (derivedNeighborhoodCellBase K s).space ∩ (boundaryComplex 2 L).space =
      {p, q}) :
    ∃ γ : ℝ → E,
      IsPLHomeomorphOn γ (Icc 0 1) ((derivedNeighborhoodCellBase K s).space ∩ L.space) ∧
      γ 0 = p ∧ γ 1 = q := by
  let _ : Finite (boundaryComplex 2 L).faces := (boundaryComplex_faces_finite 2 L).to_subtype
  let A := derivedNeighborhoodCellBase L s
  let _ : Finite A.faces := (upperLink_faces_finite _ _).to_subtype
  have hA : IsPLBall 1 A.space := hL.isPLBall_derivedNeighborhoodCellBase hs
  have hAb : (boundaryComplex 1 A).space = {p, q} := by
    change (boundaryComplex 1 (derivedNeighborhoodCellBase L s)).space = _
    rw [boundaryComplex_derivedNeighborhoodCellBase L hL hs]
    rw [← derivedNeighborhoodCellBase_inter_subcomplex K (boundaryComplex 2 L)
      ((boundaryComplex_faces_subset 2 L).trans hLK) hs]
    exact hboundary
  obtain ⟨γ, hγ, hγb⟩ :=
    IsPLHomeomorphOn.exists_parametrization_Icc_boundaryComplex hA A
      (isPolyhedron_space A).isPLHomeomorphOn_id
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hγ0 : γ 0 = p ∨ γ 0 = q := by
    have h := (hγb 0 h0).mpr (Or.inl rfl)
    change γ 0 ∈ (boundaryComplex 1 A).space at h
    simpa only [hAb, mem_insert_iff, mem_singleton_iff] using h
  have hγ1 : γ 1 = p ∨ γ 1 = q := by
    have h := (hγb 1 h1).mpr (Or.inr rfl)
    change γ 1 ∈ (boundaryComplex 1 A).space at h
    simpa only [hAb, mem_insert_iff, mem_singleton_iff] using h
  have hne : γ 0 ≠ γ 1 := fun h => zero_ne_one (hγ.bijOn.injOn h0 h1 h)
  have hγ' : IsPLHomeomorphOn γ (Icc 0 1)
      ((derivedNeighborhoodCellBase K s).space ∩ L.space) := by
    rw [derivedNeighborhoodCellBase_inter_subcomplex K L hLK
      (boundaryComplex_faces_subset 2 L hs)]
    exact hγ
  rcases hγ0 with hp | hq
  · exact ⟨γ, hγ', hp, hγ1.resolve_left fun h => hne (hp.trans h.symm)⟩
  · refine ⟨fun t => γ (1 - t), isPLHomeomorphOn_comp_one_sub hγ', ?_, ?_⟩
    · simpa only [sub_zero] using hγ1.resolve_right fun h => hne (hq.trans h.symm)
    · simpa only [sub_self] using hq

end DifferentialGeometry.Topology.PiecewiseLinear

end



open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_fourArcTrace_of_crossHalfPlane_disks
    (R Γ : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hΓR : Γ.faces ⊆ R.faces) {s : Finset E} (hs : s ∈ Γ.faces)
    {ψ : (ℝ × ℝ) × ℝ → E} {V : Set ((ℝ × ℝ) × ℝ)} {Ω W : Set E}
    (hψ : IsPLHomeomorphOn ψ V (R.space ∩ Ω)) (hWΩ : W ⊆ Ω)
    (hΓ : ∀ p ∈ V, ψ p ∈ Γ.space ↔ p.1 = 0)
    {P : Fin 4 → Set E} {q : Fin 4 → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P i))
    (hPR : ∀ i, (PiecewiseLinear.restrict R (P i)).space = P i)
    (hread : ∀ x ∈ R.space ∩ W, ∀ i,
      x ∈ P i ↔ Function.invFunOn ψ V x ∈ crossHalfPlane i)
    (hbd : ∀ x ∈ R.space ∩ W, ∀ i, x ∈ q i '' stdSimplexBoundary 2 ↔ x ∈ Γ.space)
    (hcell : (derivedNeighborhoodCell R s).space ⊆ W) {y₀ y₁ : E}
    (hpoles : Γ.space ∩ (derivedNeighborhoodCellBase R s).space = {y₀, y₁}) :
    ∃ γ : Fin 4 → ℝ → E,
      (∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1)
        ((derivedNeighborhoodCellBase R s).space ∩ P i)) ∧
      (∀ i, γ i 0 = y₀) ∧ (∀ i, γ i 1 = y₁) ∧
      (∀ i j, i ≠ j →
        ((derivedNeighborhoodCellBase R s).space ∩ P i) ∩
          ((derivedNeighborhoodCellBase R s).space ∩ P j) = {y₀, y₁}) ∧
      ∀ i : Fin 4,
        ∀ U ⊆ (derivedNeighborhoodCellBase R s).space \
          (((derivedNeighborhoodCellBase R s).space ∩ P i) ∪
            ((derivedNeighborhoodCellBase R s).space ∩ P (i + 2))),
          IsPreconnected U →
          (U ∩ ((derivedNeighborhoodCellBase R s).space ∩ P (i + 1))).Nonempty →
          (U ∩ ((derivedNeighborhoodCellBase R s).space ∩ P (i + 3))).Nonempty → False := by
  let S := (derivedNeighborhoodCellBase R s).space
  let χ := Function.invFunOn ψ V
  have hSR : S ⊆ (derivedNeighborhoodCell R s).space := by
    rw [derivedNeighborhoodCell_space_eq_coneSet R (hΓR hs)]
    exact subset_coneSet _ _
  have hSW : S ⊆ R.space ∩ W := fun x hx =>
    ⟨derivedNeighborhoodCell_space_subset R s (hSR hx), hcell (hSR hx)⟩
  have hSΩ : S ⊆ R.space ∩ Ω := fun x hx => ⟨(hSW hx).1, hWΩ (hSW hx).2⟩
  have hχV : ∀ x ∈ S, χ x ∈ V := fun x hx =>
    hψ.bijOn.surjOn.mapsTo_invFunOn (hSΩ hx)
  have hψχ : ∀ x ∈ S, ψ (χ x) = x := fun x hx => hψ.bijOn.invOn_invFunOn.2 (hSΩ hx)
  have hχΓ : ∀ x ∈ S, (χ x).1 = 0 ↔ x ∈ Γ.space := by
    intro x hx
    rw [← hΓ _ (hχV x hx), hψχ x hx]
  have hχread : ∀ x ∈ S, ∀ i, x ∈ P i ↔ χ x ∈ crossHalfPlane i :=
    fun x hx i => hread x (hSW hx) i
  have hparam : ∀ i : Fin 4, ∃ γ : ℝ → E,
      IsPLHomeomorphOn γ (Icc 0 1) (S ∩ P i) ∧ γ 0 = y₀ ∧ γ 1 = y₁ := by
    intro i
    let A := PiecewiseLinear.restrict R (P i)
    let _ : Finite A.faces := (restrict_faces_finite R (P i)).to_subtype
    have hAsp : A.space = P i := hPR i
    have hAball : IsPLBall 2 A.space := hAsp.symm ▸ (show IsPLBall 2 (P i) from ⟨q i, hq i⟩)
    have hAbd := (hq i).image_stdSimplexBoundary_eq_boundaryComplex A hAsp
    have hcentroidCell : s.centroid ℝ id ∈ (derivedNeighborhoodCell R s).space := by
      rw [derivedNeighborhoodCell_space_eq_coneSet R (hΓR hs)]
      exact apex_mem_coneSet _ _
    have hcentroidΓ : s.centroid ℝ id ∈ Γ.space :=
      Γ.convexHull_subset_space hs (s.centroid_mem_convexHull (Γ.nonempty_of_mem_faces hs))
    have hsA : s ∈ (boundaryComplex 2 A).faces := by
      apply mem_faces_of_mem_openSimplex_of_mem_space
        ((boundaryComplex_faces_subset 2 A).trans (restrict_faces_subset R (P i))) (hΓR hs)
        (centroid_mem_openSimplex_of_mem_faces R s (hΓR hs))
      rw [← hAbd]
      exact (hbd _ ⟨derivedNeighborhoodCell_space_subset R s hcentroidCell,
        hcell hcentroidCell⟩ i).mpr hcentroidΓ
    have hboundary : S ∩ (boundaryComplex 2 A).space = {y₀, y₁} := by
      calc
        S ∩ (boundaryComplex 2 A).space = S ∩ Γ.space := by
          ext x
          constructor
          · rintro ⟨hxS, hxB⟩
            rw [← hAbd] at hxB
            exact ⟨hxS, (hbd x (hSW hxS) i).mp hxB⟩
          · rintro ⟨hxS, hxΓ⟩
            refine ⟨hxS, ?_⟩
            rw [← hAbd]
            exact (hbd x (hSW hxS) i).mpr hxΓ
        _ = {y₀, y₁} := (inter_comm _ _).trans hpoles
    obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_parametrization_derivedNeighborhoodCellBase_inter
      R A hAball.isCombinatorialManifoldWithBoundary (restrict_faces_subset R (P i)) hsA hboundary
    exact ⟨γ, hAsp ▸ hγ, hγ0, hγ1⟩
  choose γ hγ hγ0 hγ1 using hparam
  refine ⟨γ, hγ, hγ0, hγ1, ?_, ?_⟩
  · intro i j hij
    ext x
    constructor
    · rintro ⟨⟨hxS, hxi⟩, ⟨-, hxj⟩⟩
      have haxis : (χ x).1 = 0 := by
        have hmem : χ x ∈ crossHalfPlane i ∩ crossHalfPlane j :=
          ⟨(hχread x hxS i).mp hxi, (hχread x hxS j).mp hxj⟩
        exact (crossHalfPlane_inter hij).subset hmem
      exact hpoles.subset ⟨(hχΓ x hxS).mp haxis, hxS⟩
    · intro hx
      obtain ⟨hxΓ, hxS⟩ := hpoles.symm.subset hx
      have hPi : ∀ k, x ∈ S ∩ P k := fun k =>
        ⟨hxS, (hχread x hxS k).mpr ⟨0, le_rfl, by rw [zero_smul]; exact (hχΓ x hxS).mpr hxΓ⟩⟩
      exact ⟨hPi i, hPi j⟩
  · intro i U hU hconn hpos hneg
    have hUS : U ⊆ S := hU.trans sdiff_subset
    have hcont : ContinuousOn χ U :=
      hψ.isPiecewiseAffineOn_invFunOn.continuousOn.mono (hUS.trans hSΩ)
    apply crossHalfPlane_separated i (U := χ '' U) ?_ (hconn.image χ hcont) ?_ ?_
    · rintro p ⟨x, hx, rfl⟩ hhalf
      apply (hU hx).2
      rcases hhalf with hi | hi
      · exact Or.inl ⟨hUS hx, (hχread x (hUS hx) i).mpr hi⟩
      · exact Or.inr ⟨hUS hx, (hχread x (hUS hx) (i + 2)).mpr hi⟩
    · obtain ⟨x, hxU, hxS, hxP⟩ := hpos
      exact ⟨χ x, mem_image_of_mem χ hxU, (hχread x hxS (i + 1)).mp hxP⟩
    · obtain ⟨x, hxU, hxS, hxP⟩ := hneg
      exact ⟨χ x, mem_image_of_mem χ hxU, (hχread x hxS (i + 3)).mp hxP⟩

end DifferentialGeometry.Topology.PiecewiseLinear
