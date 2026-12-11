/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BigonBoundaryCrossing
public import DifferentialGeometry.Topology.PiecewiseLinear.CrossingNeighborhoodQuadrants
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedCrossingArcs

@[expose] public section

section CrossingBallSeam

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem eventually_mem_frontier_iUnion_iff_pair
    {X ι : Type*} [TopologicalSpace X] [Finite ι] {B : ι → Set X}
    (hB : ∀ k, IsClosed (B k)) {i j : ι} {x : X}
    (hx : ∀ k, k ≠ i → k ≠ j → x ∉ B k) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier (⋃ k, B k) ↔ y ∈ frontier (B i ∪ B j) := by
  let O := (⋃ k ∈ {k | k ≠ i ∧ k ≠ j}, B k)ᶜ
  have hO : IsOpen O :=
    ((Set.toFinite _).isClosed_biUnion fun k _ => hB k).isOpen_compl
  have hxO : x ∈ O := by
    intro hbad
    obtain ⟨k, ⟨hki, hkj⟩, hxk⟩ := mem_iUnion₂.mp hbad
    exact hx k hki hkj hxk
  have heq : (⋃ k, B k) ∩ O = (B i ∪ B j) ∩ O := by
    ext y
    constructor
    · rintro ⟨hy, hyO⟩
      obtain ⟨k, hyk⟩ := mem_iUnion.mp hy
      by_cases hki : k = i
      · exact ⟨Or.inl (hki ▸ hyk), hyO⟩
      by_cases hkj : k = j
      · exact ⟨Or.inr (hkj ▸ hyk), hyO⟩
      exact (hyO (mem_iUnion₂.mpr ⟨k, ⟨hki, hkj⟩, hyk⟩)).elim
    · rintro ⟨hy, hyO⟩
      exact ⟨hy.elim (fun h => mem_iUnion.mpr ⟨i, h⟩)
        (fun h => mem_iUnion.mpr ⟨j, h⟩), hyO⟩
  have hfr : frontier (⋃ k, B k) ∩ O = frontier (B i ∪ B j) ∩ O := by
    rw [← frontier_inter_open_inter hO, heq, frontier_inter_open_inter hO]
  filter_upwards [hO.mem_nhds hxO] with y hy
  exact ⟨fun h => (hfr.subset ⟨h, hy⟩).1, fun h => (hfr.symm.subset ⟨h, hy⟩).1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasPLCurveCrossingOnAt.not_subset_of_ball_seam {A B J : Set E}
    (hA : IsClosed A) (hB : IsClosed B) (hS : IsPLSphere 2 (frontier B))
    {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (A ∩ B))
    (hDS : A ∩ B ⊆ frontier B) {x : E}
    (hc : HasPLCurveCrossingOnAt (frontier (A ∪ B)) J (q '' stdSimplexBoundary 2) x) :
    ¬ J ⊆ A := by
  intro hJA
  let Q := closure (frontier B \ (A ∩ B))
  have hQ : IsPLBall 2 Q := hS.isPLBall_closure_sdiff ⟨q, hq⟩ hDS
  obtain ⟨r, hr⟩ := hQ
  have hrJ : r '' stdSimplexBoundary 2 = q '' stdSimplexBoundary 2 := by
    rw [hS.image_stdSimplexBoundary_complement ⟨q, hq⟩ hDS hr, inter_comm]
    exact hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hDS
  have hQS : Q ⊆ frontier (A ∪ B) := by
    apply closure_minimal _ isClosed_frontier
    rintro y ⟨hyB, hyD⟩
    have hyA : y ∈ Aᶜ := fun hy => hyD ⟨hy, hB.frontier_subset hyB⟩
    have heq : (A ∪ B) ∩ Aᶜ = B ∩ Aᶜ := by
      ext z
      simp only [mem_inter_iff, mem_union, mem_compl_iff]
      tauto
    have hfr : frontier (A ∪ B) ∩ Aᶜ = frontier B ∩ Aᶜ := by
      rw [← frontier_inter_open_inter hA.isOpen_compl, heq,
        frontier_inter_open_inter hA.isOpen_compl]
    exact (hfr.symm.subset ⟨hyB, hyA⟩).1
  have hQA : Disjoint (Q \ r '' stdSimplexBoundary 2) A := by
    apply Set.disjoint_left.mpr
    rintro y ⟨hyQ, hyJ⟩ hyA
    have hyB : y ∈ B := hB.frontier_subset
      (closure_minimal sdiff_subset isClosed_frontier hyQ)
    apply hyJ
    rw [hrJ, ← hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hDS]
    exact ⟨⟨hyA, hyB⟩, hyQ⟩
  have hcl := hc.mem_closure_inter_diskInterior hr hQS
    (Filter.Eventually.of_forall fun y => by rw [hrJ])
  have hempty : J ∩ (Q \ r '' stdSimplexBoundary 2) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hyJ, hyQ⟩
    exact Set.disjoint_left.mp hQA hyQ (hJA hyJ)
  simp only [hempty, closure_empty, mem_empty_iff_false] at hcl

end DifferentialGeometry.Topology.PiecewiseLinear

end CrossingBallSeam

section CrossingCircleLinks

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifold.exists_two_poles_on_derived_cell_base
    (R Γ : Geometry.SimplicialComplex ℝ E) [Finite Γ.faces]
    (hΓ : IsCombinatorialManifold 1 Γ) (hΓR : Γ.faces ⊆ R.faces)
    {s : Finset E} (hs : s ∈ Γ.faces) :
    ∃ y₀ y₁ : E, y₀ ≠ y₁ ∧
      Γ.space ∩ (derivedNeighborhoodCellBase R s).space = {y₀, y₁} := by
  have hS : IsPLSphere 0 (derivedNeighborhoodCellBase Γ s).space :=
    hΓ.barycentricSubdivision.isPLSphere_upperLink _
      (singleton_centroid_mem_barycentricSubdivision Γ hs) (k := 0)
      (Finset.card_singleton _) le_rfl
  obtain ⟨y₀, y₁, hne, hpair⟩ := isPLSphere_zero_iff.mp hS
  refine ⟨y₀, y₁, hne, ?_⟩
  rw [inter_comm, derivedNeighborhoodCellBase_inter_subcomplex R Γ hΓR hs, hpair]

open Classical in
theorem exists_four_arc_trace_of_circle_disks
    (R Γ : Geometry.SimplicialComplex ℝ E) [Finite R.faces] [Finite Γ.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hΓ : IsCombinatorialManifold 1 Γ) (hΓR : Γ.faces ⊆ R.faces)
    {s : Finset E} (hs : s ∈ Γ.faces) (hsB : s ∉ (boundaryComplex 3 R).faces)
    {ψ : (ℝ × ℝ) × ℝ → E} {V : Set ((ℝ × ℝ) × ℝ)} {Ω W : Set E}
    (hψ : IsPLHomeomorphOn ψ V (R.space ∩ Ω)) (hWΩ : W ⊆ Ω)
    (haxis : ∀ p ∈ V, ψ p ∈ Γ.space ↔ p.1 = 0)
    {P : Fin 4 → Set E} {q : Fin 4 → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P i))
    (hPR : ∀ i, (PiecewiseLinear.restrict R (P i)).space = P i)
    (hread : ∀ x ∈ R.space ∩ W, ∀ i,
      x ∈ P i ↔ Function.invFunOn ψ V x ∈ crossHalfPlane i)
    (hbd : ∀ x ∈ R.space ∩ W, ∀ i, x ∈ q i '' stdSimplexBoundary 2 ↔ x ∈ Γ.space)
    (hcell : (derivedNeighborhoodCell R s).space ⊆ W) :
    ∃ (y₀ y₁ : E) (γ : Fin 4 → ℝ → E), y₀ ≠ y₁ ∧
      IsPLSphere 2 (derivedNeighborhoodCellBase R s).space ∧
      Γ.space ∩ (derivedNeighborhoodCellBase R s).space = {y₀, y₁} ∧
      (∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1)
        ((derivedNeighborhoodCellBase R s).space ∩ P i)) ∧
      (∀ i, γ i 0 = y₀) ∧ (∀ i, γ i 1 = y₁) ∧
      (∀ i j, i ≠ j →
        ((derivedNeighborhoodCellBase R s).space ∩ P i) ∩
          ((derivedNeighborhoodCellBase R s).space ∩ P j) = {y₀, y₁}) ∧
      ∀ i : Fin 4, ∀ U ⊆ (derivedNeighborhoodCellBase R s).space \
        (((derivedNeighborhoodCellBase R s).space ∩ P i) ∪
          ((derivedNeighborhoodCellBase R s).space ∩ P (i + 2))),
        IsPreconnected U →
        (U ∩ ((derivedNeighborhoodCellBase R s).space ∩ P (i + 1))).Nonempty →
        (U ∩ ((derivedNeighborhoodCellBase R s).space ∩ P (i + 3))).Nonempty → False := by
  obtain ⟨y₀, y₁, hne, hpoles⟩ := hΓ.exists_two_poles_on_derived_cell_base R Γ hΓR hs
  obtain ⟨γ, hγ, hzero, hone, hpair, hsep⟩ :=
    exists_fourArcTrace_of_crossHalfPlane_disks R Γ hΓR hs hψ hWΩ haxis hq hPR
      hread hbd hcell hpoles
  exact ⟨y₀, y₁, γ, hne,
    hR.isPLSphere_upperLink_centroid_of_not_mem_boundaryComplex (hΓR hs) hsB,
    hpoles, hγ, hzero, hone, hpair, hsep⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end CrossingCircleLinks

section CrossingCornerCollarModel

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def cornerBase (a b : Bool) : Set (ℝ × ℝ) :=
  ((if a then Icc (0 : ℝ) (1 / 2) else Icc (-1 / 2 : ℝ) 0) ×ˢ {0}) ∪
    ({0} ×ˢ (if b then Icc (0 : ℝ) (1 / 2) else Icc (-1 / 2 : ℝ) 0))

noncomputable def cornerPush (a b : Bool) (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  (z.1.1 + (if a then z.2 / 2 else -z.2 / 2),
    z.1.2 + (if b then z.2 / 2 else -z.2 / 2))

theorem corner_base_isPolyhedron (a b : Bool) :
    IsPolyhedron (cornerBase a b) := by
  cases a <;> cases b <;>
    exact (isHPolytope_Icc.isPolyhedron.prod (isHPolytope_singleton _).isPolyhedron).union
      ((isHPolytope_singleton _).isPolyhedron.prod isHPolytope_Icc.isPolyhedron)

theorem corner_base_subset (a b : Bool) :
    cornerBase a b ⊆ crossingQuadrant a b := by
  cases a <;> cases b <;> rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    rcases (by assumption : _ ∧ _) with ⟨h₀, h₁⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem corner_push_zero (a b : Bool) (p : ℝ × ℝ) :
    cornerPush a b (p, 0) = p := by simp [cornerPush]

theorem corner_push_injOn (a b : Bool) :
    InjOn (cornerPush a b) (cornerBase a b ×ˢ Icc (0 : ℝ) 1) := by
  intro z hz w hw hzw
  have hx := congrArg Prod.fst hzw
  have hy := congrArg Prod.snd hzw
  cases a <;> cases b <;>
    rcases hz with ⟨⟨hzx, hzy⟩ | ⟨hzx, hzy⟩, hzt⟩ <;>
    rcases hw with ⟨⟨hwx, hwy⟩ | ⟨hwx, hwy⟩, hwt⟩ <;>
    simp only [cornerPush, Bool.false_eq_true, ↓reduceIte] at hx hy <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    apply Prod.ext <;> first
    | apply Prod.ext <;> linarith
    | linarith

theorem corner_push_mapsTo (a b : Bool) :
    MapsTo (cornerPush a b) (cornerBase a b ×ˢ Icc (0 : ℝ) 1)
      (crossingQuadrant a b) := by
  cases a <;> cases b <;>
    rintro ⟨⟨x, y⟩, t⟩ ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, ht⟩ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    exact ⟨⟨by dsimp [cornerPush]; linarith,
      by dsimp [cornerPush]; linarith⟩,
      by dsimp [cornerPush]; linarith,
      by dsimp [cornerPush]; linarith⟩

theorem corner_push_sheet_contacts (a b : Bool) {p : ℝ × ℝ} {t : ℝ}
    (hp : p ∈ cornerBase a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((cornerPush a b (p, t)).1 = 0 ↔ p.1 = 0 ∧ t = 0) ∧
      ((cornerPush a b (p, t)).2 = 0 ↔ p.2 = 0 ∧ t = 0) := by
  cases a <;> cases b <;> rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    constructor <;> constructor
  all_goals first
    | intro h; constructor <;> dsimp [cornerPush] at h <;> linarith
    | rintro ⟨h, rfl⟩; simpa only [corner_push_zero] using h

theorem corner_push_isPLHomeomorphOn (a b : Bool) :
    IsPLHomeomorphOn (cornerPush a b)
      (cornerBase a b ×ˢ Icc (0 : ℝ) 1)
      (cornerPush a b '' (cornerBase a b ×ˢ Icc (0 : ℝ) 1)) := by
  let L : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := cornerPush a b
      map_add' := by
        intro z w
        cases a <;> cases b <;> apply Prod.ext <;>
          dsimp [cornerPush] <;>
          simp only [neg_add, add_div] <;>
          exact add_add_add_comm _ _ _ _
      map_smul' := by
        intro c z
        cases a <;> cases b <;> apply Prod.ext <;>
          dsimp [cornerPush] <;>
          simp only [div_eq_mul_inv, mul_add, mul_assoc, mul_neg, neg_mul] }
  have hP : IsPolyhedron (cornerBase a b ×ˢ Icc (0 : ℝ) 1) :=
    (corner_base_isPolyhedron a b).prod isHPolytope_Icc.isPolyhedron
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    ((isPiecewiseAffineOn_of_affine L.toAffineMap isOpen_univ).mono_of_isPolyhedron hP
      (subset_univ _)) (corner_push_injOn a b).bijOn_image

end DifferentialGeometry.Topology.PiecewiseLinear

end CrossingCornerCollarModel

section CrossingCornerCollarExteriorModel

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def cornerExteriorPush (a b : Bool) (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  cornerPush a b (z.1, -z.2)

theorem corner_exterior_push_zero (a b : Bool) (p : ℝ × ℝ) :
    cornerExteriorPush a b (p, 0) = p := by
  simp [cornerExteriorPush, corner_push_zero]

theorem corner_exterior_push_injOn (a b : Bool) :
    InjOn (cornerExteriorPush a b) (cornerBase a b ×ˢ Icc (0 : ℝ) 1) := by
  intro z hz w hw hzw
  have hx := congrArg Prod.fst hzw
  have hy := congrArg Prod.snd hzw
  cases a <;> cases b <;>
    rcases hz with ⟨⟨hzx, hzy⟩ | ⟨hzx, hzy⟩, hzt⟩ <;>
    rcases hw with ⟨⟨hwx, hwy⟩ | ⟨hwx, hwy⟩, hwt⟩ <;>
    simp only [cornerExteriorPush, cornerPush,
      Bool.false_eq_true, ↓reduceIte] at hx hy <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    apply Prod.ext <;> first
    | apply Prod.ext <;> linarith
    | linarith

theorem corner_exterior_push_mapsTo (a b : Bool) :
    MapsTo (cornerExteriorPush a b) (cornerBase a b ×ˢ Icc (0 : ℝ) 1)
      spliceSquare := by
  cases a <;> cases b <;>
    rintro ⟨⟨x, y⟩, t⟩ ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, ht⟩ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    exact ⟨⟨by dsimp [cornerExteriorPush, cornerPush]; linarith,
      by dsimp [cornerExteriorPush, cornerPush]; linarith⟩,
      by dsimp [cornerExteriorPush, cornerPush]; linarith,
      by dsimp [cornerExteriorPush, cornerPush]; linarith⟩

theorem corner_exterior_push_mem_quadrant (a b : Bool) {p : ℝ × ℝ} {t : ℝ}
    (hp : p ∈ cornerBase a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    cornerExteriorPush a b (p, t) ∈ crossingQuadrant a b ↔ t = 0 := by
  constructor
  · intro h
    cases a <;> cases b <;> rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
      dsimp [cornerExteriorPush, cornerPush, crossingQuadrant] at h <;>
      rcases h with ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩ <;>
      linarith
  · rintro rfl
    rw [corner_exterior_push_zero]
    exact corner_base_subset a b hp

theorem corner_exterior_push_sheet_contacts (a b : Bool) (p : ℝ × ℝ) (t : ℝ) :
    ((cornerExteriorPush a b (p, t)).1 = 0 ↔
      p.1 = (if a then t / 2 else -t / 2)) ∧
      ((cornerExteriorPush a b (p, t)).2 = 0 ↔
        p.2 = (if b then t / 2 else -t / 2)) := by
  cases a <;> cases b <;>
    simp only [cornerExteriorPush, cornerPush,
      Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> constructor <;> intro h <;> linarith

theorem corner_exterior_push_isPLHomeomorphOn (a b : Bool) :
    IsPLHomeomorphOn (cornerExteriorPush a b)
      (cornerBase a b ×ˢ Icc (0 : ℝ) 1)
      (cornerExteriorPush a b '' (cornerBase a b ×ˢ Icc (0 : ℝ) 1)) := by
  have hadd (d : Bool) (x y t u : ℝ) :
      (x + y) + (if d then -(t + u) / 2 else -(-(t + u)) / 2) =
        (x + (if d then -t / 2 else -(-t) / 2)) +
          (y + (if d then -u / 2 else -(-u) / 2)) := by
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_add, add_div,
      add_assoc, add_left_comm]
  have hsmul (d : Bool) (c x t : ℝ) :
      c * x + (if d then -(c * t) / 2 else -(-(c * t)) / 2) =
        c * (x + (if d then -t / 2 else -(-t) / 2)) := by
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, mul_add,
      ← mul_div_assoc, mul_neg]
  let L : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := cornerExteriorPush a b
      map_add' := by
        intro z w
        exact Prod.ext (hadd a z.1.1 w.1.1 z.2 w.2) (hadd b z.1.2 w.1.2 z.2 w.2)
      map_smul' := by
        intro c z
        exact Prod.ext (hsmul a c z.1.1 z.2) (hsmul b c z.1.2 z.2) }
  have hP : IsPolyhedron (cornerBase a b ×ˢ Icc (0 : ℝ) 1) :=
    (corner_base_isPolyhedron a b).prod isHPolytope_Icc.isPolyhedron
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    ((isPiecewiseAffineOn_of_affine L.toAffineMap isOpen_univ).mono_of_isPolyhedron hP
      (subset_univ _)) (corner_exterior_push_injOn a b).bijOn_image

end DifferentialGeometry.Topology.PiecewiseLinear

end CrossingCornerCollarExteriorModel
