/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.Prism
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphStraightening

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def piercingHeightMove {E : Type*} (g : E → ℝ) (a : ℝ)
    (x : E × ℝ) : E × ℝ := (x.1, graphHeight (g x.1) a x.2)

private theorem piercingHeightMove_eq_graphStraightening {E : Type*} (g : E → ℝ) (a : ℝ) :
    piercingHeightMove g a = graphStraightening g a := rfl

theorem piercingHeightMove_strictMono {E : Type*} (g : E → ℝ) (a : ℝ) (x : E) :
    StrictMono (fun t => (piercingHeightMove g a (x, t)).2) :=
  graphHeight_strictMono (g x) a

theorem piercingHeightMove_injective {E : Type*} (g : E → ℝ) (a : ℝ) :
    Function.Injective (piercingHeightMove g a) := by
  rw [piercingHeightMove_eq_graphStraightening]
  exact graphStraightening_injective g a

theorem piercingHeightMove_eq_self {E : Type*} (g : E → ℝ) {a : ℝ} {x : E × ℝ}
    (hx : x.2 ≤ -a ∨ a ≤ x.2) : piercingHeightMove g a x = x := by
  rw [piercingHeightMove_eq_graphStraightening]
  exact graphStraightening_eq_self g hx

theorem piercingHeightMove_image_diff_slab {E : Type*} (g : E → ℝ) (a : ℝ)
    (S : Set (E × ℝ)) :
    piercingHeightMove g a '' S \ (univ ×ˢ Ioo (-a) a) = S \ (univ ×ˢ Ioo (-a) a) := by
  have hfixed (x : E × ℝ) (hx : x ∉ univ ×ˢ Ioo (-a) a) : piercingHeightMove g a x = x := by
    apply piercingHeightMove_eq_self
    by_cases hxl : x.2 ≤ -a
    · exact Or.inl hxl
    · exact Or.inr (le_of_not_gt fun hxu => hx ⟨mem_univ _, lt_of_not_ge hxl, hxu⟩)
  ext y
  constructor
  · rintro ⟨⟨x, hx, hxy⟩, hy⟩
    have heq : x = y := (piercingHeightMove_injective g a) (hxy.trans (hfixed y hy).symm)
    exact ⟨heq ▸ hx, hy⟩
  · rintro ⟨hy, hyslab⟩
    exact ⟨⟨y, hy, hfixed y hyslab⟩, hyslab⟩

theorem piercingHeightMove_apply_zero {E : Type*} {g : E → ℝ} {a : ℝ} (ha : 0 ≤ a)
    {x : E} (hx : |g x| ≤ a / 2) : piercingHeightMove g a (x, 0) = (x, g x) := by
  rw [piercingHeightMove_eq_graphStraightening]
  exact graphStraightening_apply_zero ha hx

theorem isPiecewiseAffineOn_piercingHeightMove {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : IsPiecewiseAffineOn g univ) (a : ℝ) :
    IsPiecewiseAffineOn (piercingHeightMove g a) univ := by
  rw [piercingHeightMove_eq_graphStraightening]
  exact isPiecewiseAffineOn_graphStraightening hg a

theorem piercingHeightMove_image_lower {E : Type*} {g : E → ℝ} {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) {P : Set E} (hg : ∀ x ∈ P, |g x| ≤ a / 2) :
    piercingHeightMove g a '' (P ×ˢ Icc (-1 : ℝ) 0) =
      {y : E × ℝ | y.1 ∈ P ∧ -1 ≤ y.2 ∧ y.2 ≤ g y.1} := by
  rw [piercingHeightMove_eq_graphStraightening]
  exact graphStraightening_image_lower ha ha1 hg

theorem piercingHeightMove_image_upper {E : Type*} {g : E → ℝ} {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) {P : Set E} (hg : ∀ x ∈ P, |g x| ≤ a / 2) :
    piercingHeightMove g a '' (P ×ˢ Icc (0 : ℝ) 1) =
      {y : E × ℝ | y.1 ∈ P ∧ g y.1 ≤ y.2 ∧ y.2 ≤ 1} := by
  rw [piercingHeightMove_eq_graphStraightening]
  exact graphStraightening_image_upper ha ha1 hg

theorem piercingHeightMove_image_prism {E : Type*} (g : E → ℝ) {a : ℝ}
    (ha1 : a ≤ 1) (P : Set E) :
    piercingHeightMove g a '' (P ×ˢ Icc (-1 : ℝ) 1) = P ×ˢ Icc (-1 : ℝ) 1 := by
  rw [piercingHeightMove_eq_graphStraightening]
  exact graphStraightening_image_prism g ha1 P

theorem isPLHomeomorphOn_piercingHeightMove {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : IsPiecewiseAffineOn g univ) (a : ℝ) {P : Set E} (hP : IsPolyhedron P)
    (l r : ℝ) : IsPLHomeomorphOn (piercingHeightMove g a) (P ×ˢ Icc l r)
      (piercingHeightMove g a '' (P ×ˢ Icc l r)) := by
  rw [piercingHeightMove_eq_graphStraightening]
  exact isPLHomeomorphOn_graphStraightening hg a hP l r

theorem isPLHomeomorphOn_piercingHeightMove_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : IsPiecewiseAffineOn g univ) {a : ℝ} (ha1 : a ≤ 1) {P : Set E}
    (hP : IsPolyhedron P) : IsPLHomeomorphOn (piercingHeightMove g a)
      (P ×ˢ Icc (-1 : ℝ) 1) (P ×ˢ Icc (-1 : ℝ) 1) := by
  have h := isPLHomeomorphOn_piercingHeightMove hg a hP (-1) 1
  rwa [piercingHeightMove_image_prism g ha1 P] at h

theorem exists_pierced_prism_ball_pair {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : IsPiecewiseAffineOn g univ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {P : Set E} (hP : IsPLBall 2 P) (hga : ∀ x ∈ P, |g x| ≤ a / 2) :
    ∃ A B : Set (E × ℝ), IsPLBall 3 A ∧ IsPLBall 3 B ∧
      A = {y | y.1 ∈ P ∧ -1 ≤ y.2 ∧ y.2 ≤ g y.1} ∧
      B = {y | y.1 ∈ P ∧ -g y.1 ≤ y.2 ∧ y.2 ≤ 1} ∧
      A ∩ B = {y | y.1 ∈ P ∧ |y.2| ≤ g y.1} ∧
      ((interior P ∩ {x | 0 < g x}) ×ˢ Ioo (-1 : ℝ) 1) ⊆ interior A ∪ interior B := by
  let A := piercingHeightMove g a '' (P ×ˢ Icc (-1 : ℝ) 0)
  let B := piercingHeightMove (fun x => -g x) a '' (P ×ˢ Icc (0 : ℝ) 1)
  have hneg : IsPiecewiseAffineOn (fun x => -g x) univ := by
    have hn : IsPiecewiseAffineOn (fun t : ℝ => -t) univ :=
      isPiecewiseAffineOn_of_affine (-(AffineMap.id ℝ ℝ)) isOpen_univ
    simpa only [preimage_univ, inter_univ, Function.comp_def] using hn.comp hg
  have hA : IsPLBall 3 A :=
    (isPLBall_three_prod hP (isPLBall_Icc (by norm_num : (-1 : ℝ) < 0))).of_isPLHomeomorphOn
      (isPLHomeomorphOn_piercingHeightMove hg a hP.isPolyhedron (-1) 0)
  have hB : IsPLBall 3 B :=
    (isPLBall_three_prod hP (isPLBall_Icc (by norm_num : (0 : ℝ) < 1))).of_isPLHomeomorphOn
      (isPLHomeomorphOn_piercingHeightMove hneg a hP.isPolyhedron 0 1)
  have hAe : A = {y | y.1 ∈ P ∧ -1 ≤ y.2 ∧ y.2 ≤ g y.1} :=
    piercingHeightMove_image_lower ha ha1 hga
  have hBe : B = {y | y.1 ∈ P ∧ -g y.1 ≤ y.2 ∧ y.2 ≤ 1} :=
    piercingHeightMove_image_upper ha ha1 (by simpa only [abs_neg] using hga)
  refine ⟨A, B, hA, hB, hAe, hBe, ?_, ?_⟩
  · rw [hAe, hBe]
    ext y
    constructor
    · rintro ⟨hyA, hyB⟩
      exact ⟨hyA.1, abs_le.mpr ⟨hyB.2.1, hyA.2.2⟩⟩
    · rintro ⟨hy, hz⟩
      obtain ⟨hlo, hhi⟩ := abs_le.mp hz
      have hbound := (abs_le.mp (hga y.1 hy)).2
      exact ⟨⟨hy, by linarith, hhi⟩, hy, hlo, by linarith⟩
  · have hcont : Continuous g := continuousOn_univ.mp hg.continuousOn
    have hAo : IsOpen {y : E × ℝ | y.1 ∈ interior P ∧ -1 < y.2 ∧ y.2 < g y.1} :=
      (isOpen_interior.preimage continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd (hcont.comp continuous_fst)))
    have hBo : IsOpen {y : E × ℝ | y.1 ∈ interior P ∧ -g y.1 < y.2 ∧ y.2 < 1} :=
      (isOpen_interior.preimage continuous_fst).inter
        ((isOpen_lt (hcont.neg.comp continuous_fst) continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))
    have hAsub : {y : E × ℝ | y.1 ∈ interior P ∧ -1 < y.2 ∧ y.2 < g y.1} ⊆ A := by
      rw [hAe]
      exact fun _ hy => ⟨interior_subset hy.1, hy.2.1.le, hy.2.2.le⟩
    have hBsub : {y : E × ℝ | y.1 ∈ interior P ∧ -g y.1 < y.2 ∧ y.2 < 1} ⊆ B := by
      rw [hBe]
      exact fun _ hy => ⟨interior_subset hy.1, hy.2.1.le, hy.2.2.le⟩
    rintro y ⟨⟨hyP, hyg⟩, hyl, hyr⟩
    change 0 < g y.1 at hyg
    by_cases hyt : y.2 < g y.1
    · exact Or.inl (interior_maximal hAsub hAo ⟨hyP, hyl, hyt⟩)
    · exact Or.inr (interior_maximal hBsub hBo ⟨hyP, by linarith, hyr⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
