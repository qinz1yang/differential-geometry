module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallPairModel
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexPush

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem affineIndependent_coe_pair_set {a b : E} (h : a ≠ b) :
    AffineIndependent ℝ ((↑) : ({a, b} : Set E) → E) := by
  have hr := (affineIndependent_of_ne (k := ℝ) h).range
  have hset : Set.range ![a, b] = ({a, b} : Set E) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rwa [hset] at hr

theorem affineIndependent_coe_pair [DecidableEq E] {a b : E} (h : a ≠ b) :
    AffineIndependent ℝ ((↑) : (({a, b} : Finset E)) → E) := by
  have hr := affineIndependent_coe_pair_set h
  have hset : ((({a, b} : Finset E) : Set E)) = ({a, b} : Set E) := by simp
  rw [← hset] at hr
  exact hr

theorem simplexBoundary_pair_space [DecidableEq E] {v z : E} (h : v ≠ z) :
    (simplexBoundary ({v, z} : Finset E) (affineIndependent_coe_pair h)).space =
      ({v, z} : Set E) := by
  have hne : v ∉ ({z} : Finset E) := by simpa using h
  have hcard : 2 ≤ ({v, z} : Finset E).card := by
    rw [Finset.card_insert_of_notMem hne, Finset.card_singleton]
  have he1 : ({v, z} : Finset E).erase v = {z} := Finset.erase_insert hne
  have he2 : ({v, z} : Finset E).erase z = {v} := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hyv | hyz⟩
      · exact hyv
      · exact absurd hyz hy
    · rintro rfl
      exact ⟨h, Or.inl rfl⟩
  rw [simplexBoundary_space _ _ hcard]
  ext x
  simp only [mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨u, (rfl | rfl), hx⟩
    · rw [he1, Finset.coe_singleton, convexHull_singleton] at hx
      exact Or.inr hx
    · rw [he2, Finset.coe_singleton, convexHull_singleton] at hx
      exact Or.inl hx
  · rintro (rfl | rfl)
    · exact ⟨z, Or.inr rfl, by rw [he2, Finset.coe_singleton, convexHull_singleton]; rfl⟩
    · exact ⟨v, Or.inl rfl, by rw [he1, Finset.coe_singleton, convexHull_singleton]; rfl⟩

theorem isConeBase_simplexBoundary_pair [DecidableEq E] {p v z : E} (hvz : v ≠ z) (hpv : p ≠ v)
    (hpz : p ≠ z) (hrad : IsRadiallyInjective p ({v, z} : Set E)) :
    IsConeBase p (simplexBoundary ({v, z} : Finset E) (affineIndependent_coe_pair hvz)) where
  notMem_space := by
    rw [simplexBoundary_pair_space hvz]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact fun h => h.elim hpv hpz
  indep := by
    intro σ hσ
    obtain ⟨hsub, hne, hproper⟩ := mem_simplexBoundary_faces_iff.mp hσ
    have hlt : σ.card < ({v, z} : Finset E).card :=
      Finset.card_lt_card (lt_of_le_of_ne hsub hproper)
    have hne' : v ∉ ({z} : Finset E) := by simpa using hvz
    rw [Finset.card_insert_of_notMem hne', Finset.card_singleton] at hlt
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (le_antisymm (by omega) (Finset.card_pos.mpr hne))
    have ha : a = v ∨ a = z := by simpa using hsub (Finset.mem_singleton_self a)
    rcases ha with rfl | rfl
    · rw [Finset.coe_singleton]
      exact affineIndependent_coe_pair_set hpv
    · rw [Finset.coe_singleton]
      exact affineIndependent_coe_pair_set hpz
  radial := by
    rw [simplexBoundary_pair_space hvz]
    exact hrad

theorem isPLBall_one_coneSet_pair [FiniteDimensional ℝ E] {p v z : E}
    (hvz : v ≠ z) (hpv : p ≠ v) (hpz : p ≠ z)
    (hrad : IsRadiallyInjective p ({v, z} : Set E)) :
    IsPLBall 1 (coneSet p ({v, z} : Set E)) := by
  classical
  have hJ := isConeBase_simplexBoundary_pair hvz hpv hpz hrad
  have hfin : Finite (simplexBoundary ({v, z} : Finset E) (affineIndependent_coe_pair hvz)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  have h0 : IsPLSphere 0
      (simplexBoundary ({v, z} : Finset E) (affineIndependent_coe_pair hvz)).space := by
    rw [simplexBoundary_pair_space hvz]
    exact isPLSphere_zero_iff.mpr ⟨v, z, hvz, rfl⟩
  have hball := hJ.isPLBall_of_isPLSphere h0
  rwa [coneComplex_space_eq_coneSet hJ, simplexBoundary_pair_space hvz] at hball

theorem isPLBallPair_coneSet_arc_of_radial [FiniteDimensional ℝ E] {m : ℕ}
    {p v z : E} {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL : IsConeBase p L)
    (hsph : IsPLSphere m L.space) (hvzL : ({v, z} : Set E) ⊆ L.space) (hvz : v ≠ z) (hpv : p ≠ v)
    (hpz : p ≠ z) (hrad : IsRadiallyInjective p ({v, z} : Set E)) :
    IsPLBallPair m 1 (coneSet p L.space) (segment ℝ p v ∪ segment ℝ p z) := by
  classical
  have h := isPLBallPair_coneSet hL hvzL hsph (isPLBall_one_coneSet_pair hvz hpv hpz hrad)
  rwa [coneSet_pair_eq_union_segment] at h

theorem isPLBallPair_convexHull_arc_of_radial [FiniteDimensional ℝ E] {n : ℕ} {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = n + 2) {p v z : E}
    (hp : p ∈ Analysis.Convex.openSimplex T) (hvzL : ({v, z} : Set E) ⊆ (simplexBoundary T hT).space)
    (hvz : v ≠ z) (hpv : p ≠ v) (hpz : p ≠ z)
    (hrad : IsRadiallyInjective p ({v, z} : Set E)) :
    IsPLBallPair n 1 (convexHull ℝ (T : Set E)) (segment ℝ p v ∪ segment ℝ p z) := by
  classical
  have h2 : 2 ≤ T.card := by omega
  have hfin : Finite (simplexBoundary T hT).faces := (simplexBoundary_faces_finite T hT).to_subtype
  have hL : IsConeBase p (simplexBoundary T hT) := isConeBase_simplexBoundary hT h2 hp
  have hsph : IsPLSphere n (simplexBoundary T hT).space := by
    rw [simplexBoundary_space T hT h2]
    exact isPLSphere_biUnion_erase T hT hcard
  have h := isPLBallPair_coneSet_arc_of_radial hL hsph hvzL hvz hpv hpz hrad
  rwa [← coneComplex_space_eq_coneSet hL, coneComplex_simplexBoundary_space hT h2 hp] at h

private theorem isRadiallyInjective_pair_of_not_sameRay {p x y : E}
    (hxy : ¬ SameRay ℝ (x - p) (y - p))
    (hyx : ¬ SameRay ℝ (y - p) (x - p)) :
    IsRadiallyInjective p ({x, y} : Set E) := by
  rintro a ha b hb t ht hab
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with ha | ha
  · rw [ha] at hab ⊢
    rcases hb with hb | hb
    · rw [hb]
    · rw [hb] at hab
      exfalso
      apply hxy
      have h : y - p = t • (x - p) := by rw [hab, add_sub_cancel_left]
      exact Or.inr (Or.inr ⟨t, 1, ht, one_pos, by rw [h, one_smul]⟩)
  · rw [ha] at hab ⊢
    rcases hb with hb | hb
    · rw [hb] at hab
      exfalso
      apply hyx
      have h : x - p = t • (y - p) := by rw [hab, add_sub_cancel_left]
      exact Or.inr (Or.inr ⟨t, 1, ht, one_pos, by rw [h, one_smul]⟩)
    · rw [hb]

private theorem not_sameRay_of_eq_neg_smul {u v : E} {c : ℝ} (hc : c < 0) (hu : u ≠ 0)
    (h : v = c • u) : ¬ SameRay ℝ u v := by
  rintro (hzero | hzero | ⟨r₁, r₂, hr₁, hr₂, heq⟩)
  · exact hu hzero
  · rw [h, smul_eq_zero] at hzero
    rcases hzero with hc0 | hu0
    · linarith
    · exact hu hu0
  · rw [h, ← mul_smul] at heq
    have hcoef : r₁ = r₂ * c := smul_left_injective ℝ hu heq
    nlinarith

private theorem not_sameRay_of_linearIndependent {p x y : E}
    (h : LinearIndependent ℝ ![x - p, y - p]) :
    ¬ SameRay ℝ (x - p) (y - p) := by
  intro hs
  have hx0 : x - p ≠ 0 := by simpa using h.ne_zero (0 : Fin 2)
  have hy0 : y - p ≠ 0 := by simpa using h.ne_zero (1 : Fin 2)
  obtain ⟨a, b, ha, hb, hab⟩ := hs.exists_pos hx0 hy0
  have hrel : a • (x - p) + (-b) • (y - p) = 0 := by
    rw [neg_smul, ← sub_eq_add_neg, hab, sub_self]
  have hcoef := (LinearIndependent.pair_iff.mp h) a (-b) hrel
  linarith [hcoef.1, ha]

private theorem linearIndependent_swap_pair {u v : E}
    (h : LinearIndependent ℝ ![u, v]) : LinearIndependent ℝ ![v, u] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b hab
  obtain ⟨ha, hb⟩ := h b a (by rw [← hab]; abel)
  exact ⟨hb, ha⟩

theorem isRadiallyInjective_pair_of_mem_openSegment {z d q : E} (hzd : z ≠ d)
    (hq : q ∈ openSegment ℝ z d) : IsRadiallyInjective q ({z, d} : Set E) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  have hsub : d - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzd)
  have hdq : d - (a • z + b • d) = a • (d - z) := by
    rw [smul_sub]
    match_scalars <;> linarith
  have hzq : z - (a • z + b • d) = (-b) • (d - z) := by
    rw [smul_sub]
    match_scalars <;> linarith
  have hdq_ne : d - (a • z + b • d) ≠ 0 := by
    rw [hdq]
    exact smul_ne_zero ha.ne' hsub
  have hzq_eq : z - (a • z + b • d) = (-(b / a)) • (d - (a • z + b • d)) := by
    rw [hdq, hzq, ← mul_smul]
    congr 1
    field_simp [ha.ne']
  have hneg : -(b / a) < 0 := neg_lt_zero.mpr (div_pos hb ha)
  have hyx : ¬ SameRay ℝ (d - (a • z + b • d)) (z - (a • z + b • d)) :=
    not_sameRay_of_eq_neg_smul hneg hdq_ne hzq_eq
  exact isRadiallyInjective_pair_of_not_sameRay (fun h => hyx h.symm) hyx

theorem isRadiallyInjective_pair_of_linearIndependent {p x y : E}
    (h : LinearIndependent ℝ ![x - p, y - p]) : IsRadiallyInjective p ({x, y} : Set E) := by
  exact isRadiallyInjective_pair_of_not_sameRay
    (not_sameRay_of_linearIndependent h)
    (not_sameRay_of_linearIndependent (linearIndependent_swap_pair h))

end DifferentialGeometry.Topology.PiecewiseLinear
