module

public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.Product

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def graphHeight (s a t : ℝ) : ℝ :=
  max (min t (max ((t - a) / 2) (2 * t - a)))
    (min (t + s) (max t (min (2 * t + a) ((t + a) / 2))))

noncomputable def graphStraightening {E : Type*} (g : E → ℝ) (a : ℝ)
    (x : E × ℝ) : E × ℝ := (x.1, graphHeight (g x.1) a x.2)

private theorem graphHeight_strictMono (s a : ℝ) : StrictMono (graphHeight s a) := by
  intro t u htu
  exact max_lt_max
    (min_lt_min htu (max_lt_max (by linarith) (by linarith)))
    (min_lt_min (by linarith)
      (max_lt_max htu (min_lt_min (by linarith) (by linarith))))

private theorem graphHeight_eq_self (s : ℝ) {a t : ℝ} (ht : t ≤ -a ∨ a ≤ t) :
    graphHeight s a t = t := by
  have hL : min t (max ((t - a) / 2) (2 * t - a)) = t := by
    apply min_eq_left
    rcases ht with ht | ht
    · exact (by linarith : t ≤ (t - a) / 2).trans (le_max_left _ _)
    · exact (by linarith : t ≤ 2 * t - a).trans (le_max_right _ _)
  have hU : max t (min (2 * t + a) ((t + a) / 2)) = t := by
    apply max_eq_left
    rcases ht with ht | ht
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  simp only [graphHeight, hL, hU, max_eq_left (min_le_right (t + s) t)]

private theorem graphHeight_zero {s a : ℝ} (ha : 0 ≤ a) (hs : |s| ≤ a / 2) :
    graphHeight s a 0 = s := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hs
  have hL : min (0 : ℝ) (max ((0 - a) / 2) (2 * 0 - a)) = -a / 2 := by
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  have hU : max (0 : ℝ) (min (2 * 0 + a) ((0 + a) / 2)) = a / 2 := by
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  unfold graphHeight
  rw [hL, hU, zero_add, min_eq_left hhi, max_eq_right (by linarith)]

private theorem graphHeight_continuous (s a : ℝ) : Continuous (graphHeight s a) := by
  unfold graphHeight
  fun_prop

private theorem graphHeight_image_Icc (s a l r : ℝ) (hlr : l ≤ r) :
    graphHeight s a '' Icc l r = Icc (graphHeight s a l) (graphHeight s a r) :=
  (graphHeight_continuous s a).continuousOn.image_Icc_of_monotoneOn hlr
    ((graphHeight_strictMono s a).monotone.monotoneOn _)

theorem graphStraightening_injective {E : Type*} (g : E → ℝ) (a : ℝ) :
    Function.Injective (graphStraightening g a) := by
  intro x y hxy
  have hfst : x.1 = y.1 := by
    simpa only [graphStraightening] using congrArg Prod.fst hxy
  apply Prod.ext hfst
  apply (graphHeight_strictMono (g x.1) a).injective
  simpa only [graphStraightening, hfst] using congrArg Prod.snd hxy

theorem graphStraightening_eq_self {E : Type*} (g : E → ℝ) {a : ℝ} {x : E × ℝ}
    (hx : x.2 ≤ -a ∨ a ≤ x.2) : graphStraightening g a x = x :=
  Prod.ext rfl (graphHeight_eq_self _ hx)

theorem graphStraightening_apply_zero {E : Type*} {g : E → ℝ} {a : ℝ} (ha : 0 ≤ a)
    {x : E} (hx : |g x| ≤ a / 2) : graphStraightening g a (x, 0) = (x, g x) :=
  Prod.ext rfl (graphHeight_zero ha hx)

theorem isPiecewiseAffineOn_graphStraightening {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : IsPiecewiseAffineOn g univ) (a : ℝ) :
    IsPiecewiseAffineOn (graphStraightening g a) univ := by
  have hfst : IsPiecewiseAffineOn (Prod.fst : E × ℝ → E) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ E ℝ).toAffineMap isOpen_univ
  have hsnd : IsPiecewiseAffineOn (Prod.snd : E × ℝ → ℝ) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.snd ℝ E ℝ).toAffineMap isOpen_univ
  have hgfst : IsPiecewiseAffineOn (fun x : E × ℝ => g x.1) univ := by
    simpa only [preimage_univ, inter_univ, Function.comp_def] using hg.comp hfst
  have haff (c d : ℝ) : IsPiecewiseAffineOn (fun x : E × ℝ => c * x.2 + d) univ :=
    isPiecewiseAffineOn_of_affine
      (c • (LinearMap.snd ℝ E ℝ).toAffineMap + AffineMap.const ℝ (E × ℝ) d) isOpen_univ
  have hlow : IsPiecewiseAffineOn (fun x : E × ℝ => (x.2 - a) / 2) univ := by
    convert haff (1 / 2) (-a / 2) using 1
    ext x
    ring
  have hhigh : IsPiecewiseAffineOn (fun x : E × ℝ => (x.2 + a) / 2) univ := by
    convert haff (1 / 2) (a / 2) using 1
    ext x
    ring
  have htwolow : IsPiecewiseAffineOn (fun x : E × ℝ => 2 * x.2 - a) univ := by
    simpa only [sub_eq_add_neg] using haff 2 (-a)
  exact hfst.prod_mk
    ((hsnd.min (hlow.max htwolow)).max
      ((hsnd.add hgfst).min (hsnd.max ((haff 2 a).min hhigh))))

theorem isPLHomeomorphOn_graphStraightening {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : IsPiecewiseAffineOn g univ) (a : ℝ) {P : Set E} (hP : IsPolyhedron P)
    (l r : ℝ) : IsPLHomeomorphOn (graphStraightening g a) (P ×ˢ Icc l r)
      (graphStraightening g a '' (P ×ˢ Icc l r)) := by
  have hprod : IsPolyhedron (P ×ˢ Icc l r) := hP.prod isHPolytope_Icc.isPolyhedron
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hprod
    ((isPiecewiseAffineOn_graphStraightening hg a).mono_of_isPolyhedron hprod (subset_univ _))
    (graphStraightening_injective g a).injOn.bijOn_image

theorem graphStraightening_image_lower {E : Type*} {g : E → ℝ} {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) {P : Set E} (hg : ∀ x ∈ P, |g x| ≤ a / 2) :
    graphStraightening g a '' (P ×ˢ Icc (-1 : ℝ) 0) =
      {y : E × ℝ | y.1 ∈ P ∧ -1 ≤ y.2 ∧ y.2 ≤ g y.1} := by
  have himage (x : E) (hx : x ∈ P) :
      graphHeight (g x) a '' Icc (-1 : ℝ) 0 = Icc (-1) (g x) := by
    rw [graphHeight_image_Icc _ _ _ _ (by norm_num),
      graphHeight_eq_self _ (Or.inl (by linarith)), graphHeight_zero ha.le (hg x hx)]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx.1, (himage x.1 hx.1).subset ⟨x.2, hx.2, rfl⟩⟩
  · rintro ⟨hy, hz⟩
    obtain ⟨t, ht, hty⟩ := (himage y.1 hy).superset hz
    exact ⟨(y.1, t), ⟨hy, ht⟩, Prod.ext rfl hty⟩

theorem graphStraightening_image_upper {E : Type*} {g : E → ℝ} {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) {P : Set E} (hg : ∀ x ∈ P, |g x| ≤ a / 2) :
    graphStraightening g a '' (P ×ˢ Icc (0 : ℝ) 1) =
      {y : E × ℝ | y.1 ∈ P ∧ g y.1 ≤ y.2 ∧ y.2 ≤ 1} := by
  have himage (x : E) (hx : x ∈ P) :
      graphHeight (g x) a '' Icc (0 : ℝ) 1 = Icc (g x) 1 := by
    rw [graphHeight_image_Icc _ _ _ _ (by norm_num),
      graphHeight_zero ha.le (hg x hx),
      graphHeight_eq_self _ (Or.inr ha1)]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx.1, (himage x.1 hx.1).subset ⟨x.2, hx.2, rfl⟩⟩
  · rintro ⟨hy, hz⟩
    obtain ⟨t, ht, hty⟩ := (himage y.1 hy).superset hz
    exact ⟨(y.1, t), ⟨hy, ht⟩, Prod.ext rfl hty⟩

theorem graphStraightening_image_prism {E : Type*} (g : E → ℝ) {a : ℝ}
    (ha1 : a ≤ 1) (P : Set E) :
    graphStraightening g a '' (P ×ˢ Icc (-1 : ℝ) 1) = P ×ˢ Icc (-1 : ℝ) 1 := by
  have himage (x : E) :
      graphHeight (g x) a '' Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := by
    rw [graphHeight_image_Icc _ _ _ _ (by norm_num),
      graphHeight_eq_self _ (Or.inl (by linarith)),
      graphHeight_eq_self _ (Or.inr ha1)]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx.1, (himage x.1).subset ⟨x.2, hx.2, rfl⟩⟩
  · rintro ⟨hy, hz⟩
    obtain ⟨t, ht, hty⟩ := (himage y.1).superset hz
    exact ⟨(y.1, t), ⟨hy, ht⟩, Prod.ext rfl hty⟩

theorem exists_isPLHomeomorphOn_subgraph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} {g : E → ℝ} {a : ℝ}
    (hg : IsPiecewiseAffineOn g univ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hP : IsPolyhedron P) (hga : ∀ x ∈ P, |g x| ≤ a / 2) :
    ∃ ψ : E × ℝ → E × ℝ, ψ = graphStraightening g a ∧
      IsPLHomeomorphOn ψ (P ×ˢ Icc (-1) 1) (P ×ˢ Icc (-1) 1) ∧
      (∀ l r : ℝ, IsPLHomeomorphOn ψ (P ×ˢ Icc l r) (ψ '' (P ×ˢ Icc l r))) ∧
      EqOn ψ id ((univ ×ˢ Ioo (-a) a)ᶜ) ∧
      ψ '' (P ×ˢ Icc (-1) 0) =
        {y : E × ℝ | y.1 ∈ P ∧ -1 ≤ y.2 ∧ y.2 ≤ g y.1} ∧
      ψ '' (P ×ˢ Icc 0 1) =
        {y : E × ℝ | y.1 ∈ P ∧ g y.1 ≤ y.2 ∧ y.2 ≤ 1} := by
  refine ⟨graphStraightening g a, rfl, ?_, ?_, ?_,
    graphStraightening_image_lower ha ha1 hga,
    graphStraightening_image_upper ha ha1 hga⟩
  · simpa only [graphStraightening_image_prism g ha1] using
      isPLHomeomorphOn_graphStraightening hg a hP (-1) 1
  · exact fun l r => isPLHomeomorphOn_graphStraightening hg a hP l r
  · intro x hx
    apply graphStraightening_eq_self
    by_cases hxl : x.2 ≤ -a
    · exact Or.inl hxl
    · exact Or.inr (le_of_not_gt fun hxu => hx ⟨mem_univ _, lt_of_not_ge hxl, hxu⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
