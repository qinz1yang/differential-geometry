import DifferentialGeometry.Topology.PiecewiseLinear.PrismBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.Polytope
import DifferentialGeometry.Topology.PiecewiseLinear.ConvexPolytope
import DifferentialGeometry.Topology.PiecewiseLinear.PLPath
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexNhdsWithin
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryFaces
import DifferentialGeometry.Topology.PiecewiseLinear.ClosedStarNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.CombinatorialZero
import DifferentialGeometry.Topology.PiecewiseLinear.DerivedIntervalLink
import DifferentialGeometry.Topology.PiecewiseLinear.LinkDimension

open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped BigOperators

namespace DifferentialGeometry.Topology.Manifold

private def prismFunction (n : ℕ) : (Fin (n + 1) → ℝ) × ℝ → (Fin (n + 1) → ℝ) :=
  fun p i => if i = Fin.last n then p.2 else p.1 i

private def prismLinear (n : ℕ) : ((Fin (n + 1) → ℝ) × ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun := prismFunction n
  map_add' p q := by
    ext i
    by_cases h : i = Fin.last n <;> simp [prismFunction, h]
  map_smul' c p := by
    ext i
    by_cases h : i = Fin.last n <;> simp [prismFunction, h]

private def prismModel (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {y | (∀ i : Fin n, 0 ≤ y (Fin.castSucc i)) ∧
    (∑ i : Fin n, y (Fin.castSucc i)) ≤ 1 ∧
    0 ≤ y (Fin.last n) ∧ y (Fin.last n) ≤ 1}

private theorem prismModel_subset_Icc (n : ℕ) :
    prismModel n ⊆ Set.Icc (0 : Fin (n + 1) → ℝ) (1 : Fin (n + 1) → ℝ) := by
  intro y hy
  rw [Set.mem_Icc]
  constructor
  · intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact hy.1 j
    · exact hy.2.2.1
  · intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have hsingle : y (Fin.castSucc j) ≤ ∑ i : Fin n, y (Fin.castSucc i) :=
        Finset.single_le_sum (f := fun i : Fin n => y (Fin.castSucc i)) (fun i _ => hy.1 i)
          (Finset.mem_univ j)
      have hle : y (Fin.castSucc j) ≤ 1 := le_trans hsingle hy.2.1
      simpa using hle
    · exact hy.2.2.2

private theorem isClosed_prismModel (n : ℕ) : IsClosed (prismModel n) := by
  have h1 : ∀ i : Fin n, IsClosed {y : Fin (n + 1) → ℝ | 0 ≤ y (Fin.castSucc i)} :=
    fun i => isClosed_le continuous_const (continuous_apply _)
  have h2 : IsClosed {y : Fin (n + 1) → ℝ | (∑ i : Fin n, y (Fin.castSucc i)) ≤ 1} :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply _) continuous_const
  have h3 : IsClosed {y : Fin (n + 1) → ℝ | 0 ≤ y (Fin.last n)} :=
    isClosed_le continuous_const (continuous_apply _)
  have h4 : IsClosed {y : Fin (n + 1) → ℝ | y (Fin.last n) ≤ 1} :=
    isClosed_le (continuous_apply _) continuous_const
  have heq : prismModel n = (⋂ i : Fin n, {y : Fin (n + 1) → ℝ | 0 ≤ y (Fin.castSucc i)})
      ∩ {y : Fin (n + 1) → ℝ | (∑ i : Fin n, y (Fin.castSucc i)) ≤ 1}
      ∩ {y : Fin (n + 1) → ℝ | 0 ≤ y (Fin.last n)}
      ∩ {y : Fin (n + 1) → ℝ | y (Fin.last n) ≤ 1} := by
    ext y
    simp only [prismModel, mem_ofPred_eq, mem_iInter, mem_inter_iff]
    tauto
  rw [heq]
  exact (((isClosed_iInter h1).inter h2).inter h3).inter h4


private theorem prismModel_interior_nonempty (n : ℕ) :
    (interior (prismModel n)).Nonempty := by
  let y0 : Fin (n + 1) → ℝ :=
    fun i => if i = Fin.last n then 1 / 2 else 1 / (2 * ((n : ℝ) + 1))
  let δ : ℝ := 1 / (4 * ((n : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨y0, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) ?_
  intro y hy
  have hcoord : ∀ i : Fin (n + 1), |y i - y0 i| < δ := by
    intro i
    have h := (dist_pi_lt_iff hδ).mp (Metric.mem_ball.mp hy) i
    simpa only [Real.dist_eq] using h
  have hy0_cast : ∀ i : Fin n, y0 (Fin.castSucc i) = 1 / (2 * ((n : ℝ) + 1)) := by
    intro i
    simp [y0, Fin.castSucc_ne_last]
  have hy0_last : y0 (Fin.last n) = 1 / 2 := by simp [y0]
  have hδeq : δ = 1 / (4 * ((n : ℝ) + 1)) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have h := hcoord (Fin.castSucc i)
    rw [hy0_cast i, abs_lt] at h
    have hlt : δ < 1 / (2 * ((n : ℝ) + 1)) := by
      rw [hδeq]
      field_simp
      nlinarith
    linarith
  · have hterm : ∀ i : Fin n, y (Fin.castSucc i) ≤ 1 / ((n : ℝ) + 1) := by
      intro i
      have h := hcoord (Fin.castSucc i)
      rw [hy0_cast i, abs_lt] at h
      have hlt : 1 / (2 * ((n : ℝ) + 1)) + δ < 1 / ((n : ℝ) + 1) := by
        rw [hδeq]
        field_simp
        nlinarith
      linarith
    calc
      (∑ i : Fin n, y (Fin.castSucc i)) ≤ ∑ _i : Fin n, 1 / ((n : ℝ) + 1) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = (n : ℝ) * (1 / ((n : ℝ) + 1)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 := le_of_lt (by
        rw [mul_one_div, div_lt_one hden]
        linarith)
  · have h := hcoord (Fin.last n)
    rw [hy0_last, abs_lt] at h
    have hlt : δ < 1 / 2 := by
      rw [hδeq]
      field_simp
      nlinarith
    linarith
  · have h := hcoord (Fin.last n)
    rw [hy0_last, abs_lt] at h
    have hlt : 1 / 2 + δ < 1 := by
      rw [hδeq]
      field_simp
      nlinarith
    linarith

private theorem isHPolytope_prismModel (n : ℕ) : IsHPolytope (prismModel n) := by
  have hcompact : IsCompact (prismModel n) :=
    isCompact_Icc.of_isClosed_subset (isClosed_prismModel n) (prismModel_subset_Icc n)
  let l : Sum (Fin n) (Fin 3) → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := fun k =>
    match k with
    | Sum.inl i => -LinearMap.proj (Fin.castSucc i)
    | Sum.inr j =>
      if j = 0 then ∑ i : Fin n, LinearMap.proj (Fin.castSucc i)
      else if j = 1 then -LinearMap.proj (Fin.last n)
      else LinearMap.proj (Fin.last n)
  let c : Sum (Fin n) (Fin 3) → ℝ := fun k =>
    match k with
    | Sum.inl _ => 0
    | Sum.inr j => if j = 0 then 1 else if j = 1 then 0 else 1
  refine ⟨hcompact, Sum (Fin n) (Fin 3), inferInstance, l, c, ?_⟩
  ext y
  simp only [prismModel, mem_ofPred_eq, Sum.forall,
    LinearMap.neg_apply, LinearMap.proj_apply, l, c]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    constructor
    · intro i
      simpa using h0 i
    · intro j
      fin_cases j
      · simpa using h1
      · simpa using h2
      · simpa using h3
  · intro h
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩
    · simpa using h.1 i
    · simpa using h.2 0
    · simpa using h.2 1
    · simpa using h.2 2



private def dropLastLinear (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := v (Fin.castSucc i)
  map_add' v w := by
    ext i
    rfl
  map_smul' c v := by
    ext i
    rfl

private def simplexWithOrigin (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1}

private theorem isPLHomeomorphOn_dropLast_stdSimplex (n : ℕ) :
    IsPLHomeomorphOn (dropLastLinear n)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) (simplexWithOrigin n) := by
  have hpl : IsPiecewiseAffineOn (dropLastLinear n)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) :=
    isPiecewiseAffineOn_of_affine (dropLastLinear n).toAffineMap isOpen_univ |>.mono_of_isPolyhedron
      (isHPolytope_stdSimplex (Fin (n + 1))).isPolyhedron (subset_univ _)
  refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_stdSimplex (Fin (n + 1))).isPolyhedron hpl ?_
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hv' : (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 := by
      simpa only [Convexity.StdSimplex.coordinateSet, mem_ofPred_eq] using hv
    constructor
    · intro i
      exact hv'.1 _
    · have hsplit : (∑ i : Fin (n + 1), v i) =
          (∑ i : Fin n, v (Fin.castSucc i)) + v (Fin.last n) := Fin.sum_univ_castSucc v
      have hlast : 0 ≤ v (Fin.last n) := hv'.1 _
      have hsum : (∑ i : Fin n, v (Fin.castSucc i)) ≤ 1 := by linarith
      change (∑ i : Fin n, v (Fin.castSucc i)) ≤ 1
      exact hsum
  · intro v hv w hw hvw
    have hv' : (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 := by
      simpa only [Convexity.StdSimplex.coordinateSet, mem_ofPred_eq] using hv
    have hw' : (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 := by
      simpa only [Convexity.StdSimplex.coordinateSet, mem_ofPred_eq] using hw
    have hfirst : ∀ i : Fin n, v (Fin.castSucc i) = w (Fin.castSucc i) := by
      intro i
      exact congrFun hvw i
    have hsumfirst : (∑ i : Fin n, v (Fin.castSucc i)) =
        ∑ i : Fin n, w (Fin.castSucc i) := Finset.sum_congr rfl fun i _ => hfirst i
    have hlast : v (Fin.last n) = w (Fin.last n) := by
      have hvsplit := Fin.sum_univ_castSucc v
      have hwsplit := Fin.sum_univ_castSucc w
      linarith [hv'.2, hw'.2]
    funext i
    exact Fin.lastCases hlast (fun j => hfirst j) i
  · intro x hx
    let v : Fin (n + 1) → ℝ :=
      Fin.snoc x (1 - ∑ i : Fin n, x i)
    have hv : v ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) := by
      have hv0 : ∀ i, 0 ≤ v i := by
        intro i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · simpa only [v, Fin.snoc_castSucc] using hx.1 j
        · simp only [v, Fin.snoc_last]
          linarith [hx.2]
      have hvsum : (∑ i, v i) = 1 := by
        rw [Fin.sum_univ_castSucc]
        simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
        ring
      simpa only [Convexity.StdSimplex.coordinateSet, mem_ofPred_eq] using ⟨hv0, hvsum⟩
    refine ⟨v, hv, ?_⟩
    funext i
    change v (Fin.castSucc i) = x i
    simp only [v, Fin.snoc_castSucc]

private theorem isPLBall_simplexWithOrigin (n : ℕ) : IsPLBall n (simplexWithOrigin n) :=
  (isPLBall_stdSimplex n).of_isPLHomeomorphOn (isPLHomeomorphOn_dropLast_stdSimplex n)


private theorem isPLBall_stdSimplex_prod_unitIcc (n : ℕ) :
    IsPLBall (n + 1)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) ×ˢ Icc (0 : ℝ) 1) := by
  let D : Set (Fin (n + 1) → ℝ) := Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))
  let Q : Set ℝ := Icc (0 : ℝ) 1
  let F := prismFunction n
  have hDmem : ∀ x ∈ D, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 := by
    intro x hx
    simpa only [D, Convexity.StdSimplex.coordinateSet, mem_ofPred_eq] using hx
  have hDpoly : IsPolyhedron (D ×ˢ Q) :=
    (isHPolytope_stdSimplex (Fin (n + 1))).isPolyhedron.prod (isHPolytope_Icc (a := (0 : ℝ)) (b := 1)).isPolyhedron
  have hFpl : IsPiecewiseAffineOn F (D ×ˢ Q) :=
    (isPiecewiseAffineOn_of_affine (prismLinear n).toAffineMap isOpen_univ).mono_of_isPolyhedron
      hDpoly (subset_univ _)
  have hsub : F '' (D ×ˢ Q) ⊆ prismModel n := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨x, t⟩ := p
    obtain ⟨hx, ht⟩ := hp
    obtain ⟨hx0, hxsum⟩ := hDmem x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      change 0 ≤ (if Fin.castSucc i = Fin.last n then t else x (Fin.castSucc i))
      simp only [Fin.castSucc_ne_last, ite_false]
      exact hx0 _
    · have hsplit : (∑ i : Fin (n + 1), x i) =
          (∑ i : Fin n, x (Fin.castSucc i)) + x (Fin.last n) := Fin.sum_univ_castSucc x
      have hlast : 0 ≤ x (Fin.last n) := hx0 _
      have hsum : (∑ i : Fin n, x (Fin.castSucc i)) ≤ 1 := by linarith
      simpa [F, prismFunction, Fin.castSucc_ne_last] using hsum
    · simp only [F, prismFunction]
      exact ht.1
    · simp only [F, prismFunction]
      exact ht.2
  have hsup : prismModel n ⊆ F '' (D ×ˢ Q) := by
    intro y hy
    let x : Fin (n + 1) → ℝ :=
      Fin.snoc (fun i : Fin n => y (Fin.castSucc i))
        (1 - ∑ i : Fin n, y (Fin.castSucc i))
    let t : ℝ := y (Fin.last n)
    have hx : x ∈ D := by
      have hx0 : ∀ i, 0 ≤ x i := by
        intro i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · simpa only [x, Fin.snoc_castSucc] using hy.1 j
        · simp only [x, Fin.snoc_last]
          linarith [hy.2.1]
      have hxsum : (∑ i, x i) = 1 := by
        rw [Fin.sum_univ_castSucc]
        simp only [x, Fin.snoc_castSucc, Fin.snoc_last]
        ring
      simpa only [D, Convexity.StdSimplex.coordinateSet, mem_ofPred_eq] using ⟨hx0, hxsum⟩
    have ht : t ∈ Q := ⟨hy.2.2.1, hy.2.2.2⟩
    refine ⟨(x, t), ⟨hx, ht⟩, ?_⟩
    funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp [F, prismFunction, Fin.castSucc_ne_last, x, Fin.snoc_castSucc]
    · simp [F, prismFunction, t, x]
  have hFbij : BijOn F (D ×ˢ Q) (prismModel n) := by
    refine ⟨fun p hp => hsub ⟨p, hp, rfl⟩, ?_, ?_⟩
    · intro p hp q hq hpq
      obtain ⟨x, t⟩ := p
      obtain ⟨x', t'⟩ := q
      have hxp := hDmem x hp.1
      have hx'p := hDmem x' hq.1
      have ht_eq : t = t' := by
        have := congrFun hpq (Fin.last n)
        simpa [F, prismFunction] using this
      have hfirst : ∀ i : Fin n, x (Fin.castSucc i) = x' (Fin.castSucc i) := by
        intro i
        have := congrFun hpq (Fin.castSucc i)
        simpa [F, prismFunction, Fin.castSucc_ne_last] using this
      have hsumfirst : (∑ i : Fin n, x (Fin.castSucc i)) =
          ∑ i : Fin n, x' (Fin.castSucc i) := Finset.sum_congr rfl fun i _ => hfirst i
      have hlast : x (Fin.last n) = x' (Fin.last n) := by
        have hxsplit := Fin.sum_univ_castSucc x
        have hx'split := Fin.sum_univ_castSucc x'
        linarith [hxp.2, hx'p.2]
      have hxeq : x = x' := by
        funext i
        exact Fin.lastCases hlast (fun j => hfirst j) i
      exact Prod.ext hxeq ht_eq
    · rintro y hy
      obtain ⟨p, hp, hpq⟩ := hsup hy
      exact ⟨p, hp, hpq⟩
  have hF : IsPLHomeomorphOn F (D ×ˢ Q) (prismModel n) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hDpoly hFpl hFbij
  have hP : IsPLBall (n + 1) (prismModel n) := by
    simpa [Module.finrank_fintype_fun_eq_card] using
      IsHPolytope.isPLBall (isHPolytope_prismModel n) (prismModel_interior_nonempty n)
  exact hP.of_isPLHomeomorphOn hF.symm

private theorem isPLHomeomorphOn_Icc_map {a b : ℝ} (hab : a < b) :
    IsPLHomeomorphOn (fun t : ℝ => (t - a) / (b - a)) (Icc a b) (Icc (0 : ℝ) 1) := by
  have hpos : 0 < b - a := by linarith
  let A : ℝ →ᵃ[ℝ] ℝ :=
    AffineMap.mk' (fun t : ℝ => (t - a) / (b - a)) ((b - a)⁻¹ • LinearMap.id) 0 (by
      intro t
      simp only [LinearMap.smul_apply, LinearMap.id_apply, vsub_eq_sub, vadd_eq_add,
        smul_eq_mul, sub_zero]
      field_simp [hpos.ne']
      ring)
  have hpl : IsPiecewiseAffineOn (fun t : ℝ => (t - a) / (b - a)) (Icc a b) :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope A isHPolytope_Icc
  refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron hpl ?_
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [mem_Icc] at ht ⊢
    constructor
    · exact div_nonneg (by linarith) hpos.le
    · rw [div_le_one hpos]
      linarith
  · intro s hs t ht hst
    have := congrArg (fun u => u * (b - a) + a) hst
    field_simp [hpos.ne'] at this
    linarith
  · intro u hu
    refine ⟨a + (b - a) * u, ?_, ?_⟩
    · rw [mem_Icc] at hu ⊢
      constructor <;> nlinarith
    · field_simp [hpos.ne']
      ring

private theorem isPLBall_prod_unitIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {P : Set E} (hP : IsPLBall n P) :
    IsPLBall (n + 1) (P ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨f, hf⟩ := hP
  exact (isPLBall_stdSimplex_prod_unitIcc n).of_isPLHomeomorphOn
    (hf.prodMap (isPLHomeomorphOn_id_of_isHPolytope (isHPolytope_Icc (a := (0 : ℝ)) (b := 1))))

private theorem isPLBall_prod_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {P : Set E} (hP : IsPLBall n P) {a b : ℝ}
    (hab : a < b) : IsPLBall (n + 1) (P ×ˢ Icc a b) := by
  have h01 := isPLBall_prod_unitIcc hP
  have hmap : IsPLHomeomorphOn (Prod.map id (fun t : ℝ => (t - a) / (b - a)))
      (P ×ˢ Icc a b) (P ×ˢ Icc (0 : ℝ) 1) :=
    (IsPLBall.isPolyhedron hP).isPLHomeomorphOn_id.prodMap (isPLHomeomorphOn_Icc_map hab)
  exact h01.of_isPLHomeomorphOn hmap.symm



private noncomputable def bc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (K : Geometry.SimplicialComplex ℝ E) : Set E :=
  (@boundaryComplex E _ _ (Classical.decEq E) n K).space

private theorem boundaryComplex_space_prism_succ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (m : ℕ)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLBall (m + 1) K.space) {a b : ℝ} (hab : a < b)
    (A : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite A.faces]
    (hA : A.space = K.space ×ˢ Icc a b) :
    bc (m + 2) A = K.space ×ˢ {a, b} ∪ bc (m + 1) K ×ˢ Icc a b := by
  obtain ⟨T, hTfin, hTspace⟩ :=
    (isPLBall_simplexWithOrigin (m + 1)).isPolyhedron.exists_simplicialComplex
  let _ : Finite T.faces := hTfin.to_subtype
  have hballT : IsPLBall (m + 1) T.space :=
    hTspace.symm ▸ isPLBall_simplexWithOrigin (m + 1)
  let t := hballT.choose
  have ht : IsPLHomeomorphOn t (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) T.space :=
    hballT.choose_spec
  obtain ⟨k, hk⟩ := hK
  let f : (Fin (m + 1) → ℝ) → E := fun v =>
    k (Function.invFunOn t (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) v)
  have hf : IsPLHomeomorphOn f T.space K.space := ht.symm.trans hk
  have hprod : IsPLBall (m + 2) (T.space ×ˢ Icc a b) := isPLBall_prod_Icc hballT hab
  obtain ⟨R, hRfin, hRspace⟩ := (IsPLBall.isPolyhedron hprod).exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  have hR : IsPLBall (m + 2) R.space := hRspace.symm ▸ hprod
  have hTman : IsCombinatorialManifoldWithBoundary (m + 1) T :=
    IsPLBall.isCombinatorialManifoldWithBoundary hballT
  have hRman : IsCombinatorialManifoldWithBoundary (m + 2) R :=
    IsPLBall.isCombinatorialManifoldWithBoundary hR
  have hTfront : frontier T.space = bc (m + 1) T := by
    simpa only [bc] using
      frontier_space_eq_boundaryComplex_space_of_finrank (d := Classical.decEq _) (n := m)
        (by simp) T hTman
  have hRfront : frontier R.space = bc (m + 2) R := by
    simpa only [bc] using
      frontier_space_eq_boundaryComplex_space_of_finrank (d := Classical.decEq _) (n := m + 1)
        (by simp [Module.finrank_prod]) R hRman
  have hboundary : bc (m + 2) R = T.space ×ˢ {a, b} ∪ bc (m + 1) T ×ˢ Icc a b := by
    rw [← hRfront, hRspace, frontier_prod_eq, (isPolyhedron_space T).isClosed.closure_eq,
      isClosed_Icc.closure_eq, frontier_Icc hab.le, hTfront]
  have hmap : IsPLHomeomorphOn (Prod.map f id) R.space A.space := by
    rw [hRspace, hA]
    exact hf.prodMap (isPLHomeomorphOn_id_of_isHPolytope (isHPolytope_Icc (a := a) (b := b)))
  have hKbd : f '' bc (m + 1) T = bc (m + 1) K := by
    simpa only [bc] using (boundaryComplex_space_of_isPLHomeomorphOn T K hTman hf).symm
  have hAeq : bc (m + 2) A = (Prod.map f id) '' bc (m + 2) R := by
    simpa only [bc] using boundaryComplex_space_of_isPLHomeomorphOn R A hRman hmap
  rw [hAeq, hboundary, image_union, prodMap_image_prod, prodMap_image_prod, image_id, image_id,
    hf.image_eq, hKbd]


theorem isCombinatorialManifoldWithBoundary_of_space_eq_prod_Icc_succ {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ)
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hL : IsCombinatorialManifold (n + 1) L) {a b : ℝ} (hab : a < b)
    (T : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite T.faces]
    (hT : T.space = L.space ×ˢ Icc a b) :
    IsCombinatorialManifoldWithBoundary (n + 2) T := by
  apply isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods T
  intro p hp
  rw [hT] at hp ⊢
  obtain ⟨D, hD, hDL, hDnhds⟩ :=
    IsCombinatorialManifold.exists_isPLBall_subset_of_mem_nhds hL hp.1 (U := univ)
      Filter.univ_mem
  refine ⟨D ×ˢ Icc a b, isPLBall_prod_Icc hD hab,
    prod_mono (hDL.trans inter_subset_left) subset_rfl, ?_⟩
  rw [show p = (p.1, p.2) from rfl, nhdsWithin_prod_eq]
  exact Filter.prod_mem_prod hDnhds self_mem_nhdsWithin


private theorem isPLBall_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : E) : IsPLBall 0 ({p} : Set E) := by
  simpa only [Finset.coe_singleton, convexHull_singleton] using
    isPLBall_convexHull_of_affineIndependent ({p} : Finset E)
      (affineIndependent_of_subsingleton ℝ _) (by simp : ({p} : Finset E).card = 0 + 1)

theorem isCombinatorialManifoldWithBoundary_of_space_eq_prod_Icc_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hL : IsCombinatorialManifold 0 L) {a b : ℝ} (hab : a < b)
    (T : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite T.faces]
    (hT : T.space = L.space ×ˢ Icc a b) :
    IsCombinatorialManifoldWithBoundary 1 T := by
  apply isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods T
  intro p hp
  rw [hT] at hp ⊢
  obtain ⟨p0, hp0faces, hp0eq⟩ :=
    exists_vertex_eq_of_isCombinatorialManifold_zero L hL ⟨p.1, hp.1⟩
  have hp0space : p0 ∈ L.space := apex_mem_space' L hp0faces
  have hnhds : ({p0} : Set E) ∈ 𝓝[L.space] p0 := by
    have hsrc : (zeroChart L hL hp0faces).source = {x : L.space | x.1 = p0} := rfl
    have hsub : {x : L.space | x.1 = p0} ∈ 𝓝 ⟨p0, hp0space⟩ :=
      (zeroChart L hL hp0faces).open_source.mem_nhds (by simp [hsrc])
    rw [nhdsWithin_eq_map_subtype_coe hp0space]
    exact Filter.mem_map.mpr (by
      change {x : L.space | x.1 = p0} ∈ 𝓝 ⟨p0, hp0space⟩
      exact hsub)
  refine ⟨{p0} ×ˢ Icc a b, isPLBall_prod_Icc (isPLBall_singleton p0) hab, ?_, ?_⟩
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hx' : x = p0 := by simpa only [mem_singleton_iff] using hx
    exact ⟨hx' ▸ hp0space, ht⟩
  · rw [nhdsWithin_prod_eq]
    have hp1eq : p.1 = p0 := hp0eq
    have hnhds' : ({p0} : Set E) ∈ 𝓝[L.space] p.1 := by
      rwa [hp1eq]
    exact Filter.prod_mem_prod hnhds' self_mem_nhdsWithin


open Classical in
private theorem boundaryComplex_space_prism_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (hK : IsPLBall 0 K.space) {a b : ℝ} (hab : a < b)
    (A : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite A.faces]
    (hA : A.space = K.space ×ˢ Icc a b) :
    bc 1 A = K.space ×ˢ {a, b} := by
  obtain ⟨y, hyK⟩ : ∃ y, K.space = {y} := by
    obtain ⟨y, hy⟩ := hK.nonempty
    exact ⟨y, Set.eq_singleton_iff_unique_mem.mpr
      ⟨hy, fun z hz => hK.subsingleton_of_zero hz hy⟩⟩
  let γ : ℝ → E × ℝ := fun t => (y, t)
  have hγpl : IsPiecewiseAffineOn γ (Icc a b) :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope
      ((AffineMap.const ℝ ℝ y).prod (AffineMap.id ℝ ℝ)) isHPolytope_Icc
  have hγbij : BijOn γ (Icc a b) A.space := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rw [hA, hyK]
      exact ⟨rfl, ht⟩
    · intro s hs t ht hst
      exact congrArg Prod.snd hst
    · intro z hz
      rw [hA, hyK] at hz
      obtain ⟨hz1, hz2⟩ := hz
      refine ⟨z.2, hz2, ?_⟩
      exact Prod.ext hz1.symm rfl
  have hγ : IsPLHomeomorphOn γ (Icc a b) A.space :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron hγpl hγbij
  have h := boundaryComplex_space_of_parametrized_Icc A hab hγ
  have hset : ({γ a, γ b} : Set (E × ℝ)) = K.space ×ˢ {a, b} := by
    rw [hyK]
    ext z
    simp only [γ, mem_insert_iff, mem_singleton_iff, mem_prod, Prod.ext_iff]
    tauto
  rw [hset] at h
  simpa only [bc] using h


private theorem boundaryComplex_zero_faces_eq_empty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) :
    (boundaryComplex 0 K).faces = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨-, t, ht, -, htn, -⟩ := hs
  have hpos : 0 < t.card := Finset.card_pos.mpr (K.nonempty_of_mem_faces ht)
  omega

open Classical in
theorem boundaryComplex_space_of_space_eq_prod_Icc_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [d : DecidableEq (E × ℝ)] {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hL : IsCombinatorialManifold 0 L) {a b : ℝ} (hab : a < b)
    (T : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite T.faces]
    (hT : T.space = L.space ×ˢ Icc a b) :
    (boundaryComplex 1 T).space = L.space ×ˢ {a, b} := by
  have hd : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst hd
  let _ : DecidableEq (E × ℝ) := fun x y => Classical.propDecidable (x = y)
  let _ : DecidableEq E := fun x y => Classical.propDecidable (x = y)
  have hTm := isCombinatorialManifoldWithBoundary_of_space_eq_prod_Icc_zero hL hab T hT
  have key : ∀ y ∈ L.space, ∀ t ∈ Icc a b,
      ((y, t) ∈ (boundaryComplex 1 T).space ↔ t = a ∨ t = b) := by
    intro y hy t ht
    obtain ⟨p0, hp0faces, hp0eq⟩ :=
      exists_vertex_eq_of_isCombinatorialManifold_zero L hL ⟨y, hy⟩
    have hp0eq' : y = p0 := hp0eq
    have hp0space : p0 ∈ L.space := apex_mem_space' L hp0faces
    have hnhds : ({p0} : Set E) ∈ 𝓝[L.space] p0 := by
      have hsrc : (zeroChart L hL hp0faces).source = {x : L.space | x.1 = p0} := rfl
      have hsub : {x : L.space | x.1 = p0} ∈ 𝓝 ⟨p0, hp0space⟩ :=
        (zeroChart L hL hp0faces).open_source.mem_nhds (by simp [hsrc])
      rw [nhdsWithin_eq_map_subtype_coe hp0space]
      exact Filter.mem_map.mpr (by
        change {x : L.space | x.1 = p0} ∈ 𝓝 ⟨p0, hp0space⟩
        exact hsub)
    have hD : IsPLBall 0 ({p0} : Set E) := isPLBall_singleton p0
    obtain ⟨Dc, hDcfin, hDcspace⟩ := hD.isPolyhedron.exists_simplicialComplex
    let _ : Finite Dc.faces := hDcfin.to_subtype
    have hDc : IsPLBall 0 Dc.space := hDcspace.symm ▸ hD
    have hprism : IsPLBall 1 ({p0} ×ˢ Icc a b) := isPLBall_prod_Icc hD hab
    obtain ⟨TD, hTDfin, hTDspace⟩ := hprism.isPolyhedron.exists_simplicialComplex
    let _ : Finite TD.faces := hTDfin.to_subtype
    have hTD : IsCombinatorialManifoldWithBoundary 1 TD :=
      IsPLBall.isCombinatorialManifoldWithBoundary (hTDspace.symm ▸ hprism)
    have hTDT : TD.space ⊆ T.space := by
      rw [hTDspace, hT]
      rintro ⟨x, t⟩ ⟨hx, ht'⟩
      have hx' : x = p0 := by simpa only [mem_singleton_iff] using hx
      exact ⟨hx' ▸ hp0space, ht'⟩
    have hzTD : (y, t) ∈ TD.space := by
      rw [hTDspace]
      exact ⟨by simp only [mem_singleton_iff, hp0eq'], ht⟩
    have hnhdsTD : TD.space ∈ 𝓝[T.space] (y, t) := by
      rw [hTDspace, hT, nhdsWithin_prod_eq]
      have hnhds' : ({p0} : Set E) ∈ 𝓝[L.space] y := by
        rwa [hp0eq']
      exact Filter.prod_mem_prod hnhds' self_mem_nhdsWithin
    have h1 : (y, t) ∈ (boundaryComplex 1 TD).space ↔
        (y, t) ∈ (boundaryComplex 1 T).space :=
      mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin T TD hTm hTD hTDT hzTD hnhdsTD
    have h2 : bc 1 TD = Dc.space ×ˢ {a, b} :=
      boundaryComplex_space_prism_zero Dc hDc hab TD (by rw [hTDspace, hDcspace])
    have hyB : y ∉ (boundaryComplex 0 Dc).space := by
      rw [Geometry.SimplicialComplex.space, boundaryComplex_zero_faces_eq_empty Dc]
      simp
    refine h1.symm.trans ?_
    rw [show (boundaryComplex 1 TD).space = Dc.space ×ˢ {a, b} by
      simpa only [bc] using h2]
    rw [mem_prod]
    constructor
    · rintro ⟨-, ht'⟩
      simpa only [mem_insert_iff, mem_singleton_iff] using ht'
    · intro ht'
      refine ⟨?_, by simpa only [mem_insert_iff, mem_singleton_iff] using ht'⟩
      rw [hDcspace]
      simp only [mem_singleton_iff, hp0eq']
  ext ⟨y, t⟩
  constructor
  · intro h
    have hz := boundaryComplex_space_subset 1 T h
    rw [hT] at hz
    exact ⟨hz.1, (key y hz.1 t hz.2).mp h⟩
  · rintro ⟨hy, ht⟩
    have htI : t ∈ Icc a b := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
    exact (key y hy t htI).mpr ht

open Classical in
theorem boundaryComplex_space_of_space_eq_prod_Icc_succ {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (m : ℕ)
    [d : DecidableEq (E × ℝ)] {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hL : IsCombinatorialManifold (m + 1) L) {a b : ℝ} (hab : a < b)
    (T : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite T.faces]
    (hT : T.space = L.space ×ˢ Icc a b) :
    (boundaryComplex (m + 2) T).space = L.space ×ˢ {a, b} := by
  have hd : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst hd
  let _ : DecidableEq (E × ℝ) := fun x y => Classical.propDecidable (x = y)
  have hTm := isCombinatorialManifoldWithBoundary_of_space_eq_prod_Icc_succ m hL hab T hT
  have key : ∀ y ∈ L.space, ∀ t ∈ Icc a b,
      ((y, t) ∈ (boundaryComplex (m + 2) T).space ↔ t = a ∨ t = b) := by
    intro y hy t ht
    obtain ⟨D, hD, hDL, hDnhds⟩ :=
      IsCombinatorialManifold.exists_isPLBall_subset_of_mem_nhds hL hy (U := univ)
        Filter.univ_mem
    have hDL' : D ⊆ L.space := hDL.trans inter_subset_left
    have hyD : y ∈ D := mem_of_mem_nhdsWithin hy hDnhds
    obtain ⟨Dc, hDcfin, hDcspace⟩ := hD.isPolyhedron.exists_simplicialComplex
    let _ : Finite Dc.faces := hDcfin.to_subtype
    have hDc : IsPLBall (m + 1) Dc.space := hDcspace.symm ▸ hD
    have hprism : IsPLBall (m + 2) (D ×ˢ Icc a b) := isPLBall_prod_Icc hD hab
    obtain ⟨TD, hTDfin, hTDspace⟩ := hprism.isPolyhedron.exists_simplicialComplex
    let _ : Finite TD.faces := hTDfin.to_subtype
    have hTD : IsCombinatorialManifoldWithBoundary (m + 2) TD :=
      IsPLBall.isCombinatorialManifoldWithBoundary (hTDspace.symm ▸ hprism)
    have hTDT : TD.space ⊆ T.space := by
      rw [hTDspace, hT]
      exact prod_mono hDL' subset_rfl
    have hzTD : (y, t) ∈ TD.space := by
      rw [hTDspace]
      exact ⟨hyD, ht⟩
    have hnhds : TD.space ∈ 𝓝[T.space] (y, t) := by
      rw [hTDspace, hT, nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod hDnhds self_mem_nhdsWithin
    have h1 : (y, t) ∈ (boundaryComplex (m + 2) TD).space ↔
        (y, t) ∈ (boundaryComplex (m + 2) T).space :=
      mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin T TD hTm hTD hTDT hzTD hnhds
    have h2 : (boundaryComplex (m + 2) TD).space =
        Dc.space ×ˢ {a, b} ∪ (boundaryComplex (m + 1) Dc).space ×ˢ Icc a b := by
      simpa only [bc] using
        boundaryComplex_space_prism_succ (E := E) m Dc hDc hab TD (by rw [hTDspace, hDcspace])
    have hDcL : Dc.space ⊆ L.space := hDcspace ▸ hDL'
    have hyDc : y ∈ Dc.space := hDcspace ▸ hyD
    have hDcnhds : Dc.space ∈ 𝓝[L.space] y := hDcspace ▸ hDnhds
    have hyB : y ∉ (boundaryComplex (m + 1) Dc).space := by
      intro hyB
      have h := (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin L Dc
        (IsCombinatorialManifold.isCombinatorialManifoldWithBoundary hL)
        (IsPLBall.isCombinatorialManifoldWithBoundary hDc) hDcL hyDc hDcnhds).mp hyB
      obtain ⟨s, hs, _⟩ := (boundaryComplex (m + 1) L).mem_space_iff.mp h
      rw [IsCombinatorialManifold.boundaryComplex_faces_eq_empty (K := L) hL] at hs
      exact hs
    refine h1.symm.trans ?_
    rw [h2]
    constructor
    · rintro (⟨-, hab'⟩ | ⟨hyB', -⟩)
      · exact hab'
      · exact absurd hyB' hyB
    · intro hab'
      exact Or.inl ⟨hyDc, hab'⟩
  ext ⟨y, t⟩
  constructor
  · intro h
    have hz := boundaryComplex_space_subset (m + 2) T h
    rw [hT] at hz
    exact ⟨hz.1, (key y hz.1 t hz.2).mp h⟩
  · rintro ⟨hy, ht⟩
    have htI : t ∈ Icc a b := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
    exact (key y hy t htI).mpr ht


theorem isCombinatorialManifoldWithBoundary_of_space_eq_prod_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hL : IsCombinatorialManifold n L) {a b : ℝ} (hab : a < b)
    (T : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite T.faces]
    (hT : T.space = L.space ×ˢ Icc a b) :
    IsCombinatorialManifoldWithBoundary (n + 1) T := by
  cases n with
  | zero => exact isCombinatorialManifoldWithBoundary_of_space_eq_prod_Icc_zero hL hab T hT
  | succ m => exact isCombinatorialManifoldWithBoundary_of_space_eq_prod_Icc_succ m hL hab T hT

open Classical in
theorem boundaryComplex_space_of_space_eq_prod_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    [d : DecidableEq (E × ℝ)] {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hL : IsCombinatorialManifold n L) {a b : ℝ} (hab : a < b)
    (T : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite T.faces]
    (hT : T.space = L.space ×ˢ Icc a b) :
    (boundaryComplex (n + 1) T).space = L.space ×ˢ {a, b} := by
  cases n with
  | zero => exact boundaryComplex_space_of_space_eq_prod_Icc_zero hL hab T hT
  | succ m => exact boundaryComplex_space_of_space_eq_prod_Icc_succ m hL hab T hT

end DifferentialGeometry.Topology.Manifold
