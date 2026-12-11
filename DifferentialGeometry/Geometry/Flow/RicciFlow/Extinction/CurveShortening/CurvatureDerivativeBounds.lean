module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureDerivativeBounds
public import Mathlib.Data.Set.Finite.Lattice
public import DifferentialGeometry.Analysis.Estimates.Bernstein
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Bernstein
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.CurvatureLength
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.HigherDerivativeReaction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalRegularityFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductBernstein
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductCurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSecondDerivativeBernstein
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductSolution

open DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

@[expose] public section

noncomputable section

section HigherDerivativeBernstein

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

private theorem bernstein_scaled_coefficient_step
    (m : ℕ) (A α ρ : ℝ) (hA : 0 ≤ A) (hα : 0 ≤ α) (hρ : 0 < ρ) :
    let q := 1 + α
    let τ := (q * ρ ^ 2)⁻¹
    let L := A * ρ ^ (2 * m + 2)
    let β := (α * A + 1) * ρ ^ (2 * m + 4)
    let γ := q * ρ ^ (2 * m + 6)
    0 < 3 + 2 * A * (1 + 2 * α) ∧
      2 * L / τ + γ * τ + 2 * β ≤
        (3 + 2 * A * (1 + 2 * α)) * ρ ^ (2 * m + 4) := by
  dsimp only
  have hq : 0 < 1 + α := by linarith
  have hρne : ρ ≠ 0 := ne_of_gt hρ
  have hqρne : (1 + α) * ρ ^ 2 ≠ 0 := mul_ne_zero (ne_of_gt hq) (pow_ne_zero 2 hρne)
  constructor
  · positivity
  · have hfirst :
        2 * (A * ρ ^ (2 * m + 2)) / ((1 + α) * ρ ^ 2)⁻¹ =
          2 * A * (1 + α) * ρ ^ (2 * m + 4) := by
      rw [div_eq_mul_inv, inv_inv]
      calc
        2 * (A * ρ ^ (2 * m + 2)) * ((1 + α) * ρ ^ 2) =
            2 * A * (1 + α) * (ρ ^ (2 * m + 2) * ρ ^ 2) := by ring
        _ = 2 * A * (1 + α) * ρ ^ (2 * m + 4) := by rw [← pow_add]
    have hsecond :
        (1 + α) * ρ ^ (2 * m + 6) * ((1 + α) * ρ ^ 2)⁻¹ =
          ρ ^ (2 * m + 4) := by
      field_simp [hqρne]
      rw [← pow_add]
      congr 1
      omega
    rw [hfirst, hsecond]
    have hp : 0 ≤ ρ ^ (2 * m + 4) := pow_nonneg hρ.le _
    nlinarith only [hA, hα, hp]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] {J : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}
namespace CurveMap

theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.iteratedDs_curvature_bernstein_bound
    (B : RicciBackground (I := I) (M := M) J a b) (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    {m : ℕ} (hm : 2 ≤ m) {C D ρ α : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hρ : 1 ≤ ρ)
    (hcoeff : ∀ j ∈ ({m, m + 1} : Set ℕ),
      2 * (DifferentialGeometry.Geometry.Flow.CurveShortening.curvatureForcingConstant j C D) ^ 2 + 2 * DifferentialGeometry.Geometry.Flow.CurveShortening.curvatureForcingConstant j C D + 2 * C ≤ α)
    (hlen : u - s = ((1 + α) * ρ ^ 2)⁻¹)
    (hambient : ∀ x t, t ∈ Icc s u → ∀ (kind : DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureTensorKind) (j : ℕ), j ≤ m + 2 →
      Real.sqrt (normSq0S (B.family.metric t) (c.lift x t) (kind.arity + j)
        (kind.field B.family j t (c.lift x t))) ≤ C)
    (hjets : ∀ x t, t ∈ Icc s u → ∀ j ≤ m,
      Real.sqrt (c.normSq B.family.metric
        (c.iteratedDs B.family.metric j (c.curvatureVector B.family.metric)) x t) ≤ D * ρ ^ (j + 1)) :
    ∀ x, c.normSq B.family.metric
      (c.iteratedDs B.family.metric (m + 1) (c.curvatureVector B.family.metric)) x u ≤
      (3 + 2 * D ^ 2 * (1 + 2 * α)) * ρ ^ (2 * m + 4) := by
  have hα : 0 ≤ α := by
    have hK : 0 ≤ DifferentialGeometry.Geometry.Flow.CurveShortening.curvatureForcingConstant m C D :=
      (zero_le_one.trans hC).trans (DifferentialGeometry.Geometry.Flow.CurveShortening.le_curvatureForcingConstant m (zero_le_one.trans hC) hD)
    have ha := hcoeff m (by simp)
    nlinarith only [ha, hK, hC, sq_nonneg (DifferentialGeometry.Geometry.Flow.CurveShortening.curvatureForcingConstant m C D)]
  let g := B.family.metric
  let V := fun j => c.iteratedDs g j (c.curvatureVector g)
  let f := fun j => c.normSq g (V j)
  have hJ : Icc s u ⊆ J.regular := fun τ hτ => B.regular (hwindow hτ)
  have hH := Field.smoothOn_curvatureVector g B.smooth hJ (uniqueDiffOn_Icc hsu) c hc.smooth hc.immersed
  have hV (j : ℕ) : (V j).SmoothOn (I := I) (Icc s u) :=
    Field.smoothOn_iteratedDs g B.smooth hJ (uniqueDiffOn_Icc hsu) c hc.smooth hc.immersed
      (c.curvatureVector g) hH j
  have hf (j : ℕ) : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f j p.1 p.2) (univ ×ˢ Icc s u) :=
    Field.smoothOn_inner g B.smooth hJ c hc.smooth (V j) (V j) (hV j) (hV j)
  have hper (j : ℕ) (t : ℝ) (ht : t ∈ Icc s u) :
      Function.Periodic (fun x => f j x t) 1 := by
    have hγ (x : ℝ) := (contMDiffOn_univ.mp
      (c.space_slice_contMDiffOn (Icc s u) hc.smooth t ht)).mdifferentiable (by simp) x
    have hDs (Z : c.Field (I := I))
        (hZ : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun y => (⟨c.lift y t, Z y t⟩ : TangentBundle I M)))
        (hZper : Function.Periodic (fun x => Z x t) 1) :
        Function.Periodic (fun x => c.Ds g Z x t) 1 := by
      intro x
      dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Ds]
      rw [c.speed_add_period g t x (hγ (x + 1)), c.Dx_add_period g t x Z hZper hZ (hγ (x + 1))]
      rfl
    have hVper (k : ℕ) : Function.Periodic (fun x => V k x t) 1 := by
      induction k with
      | zero =>
        exact hDs (c.unitTangent g)
          (c.unitTangent_contMDiff g (Icc s u) hc.smooth hc.immersed t ht)
          (fun x => c.unitTangent_add_period g t x (hγ (x + 1)))
      | succ k ih =>
        simpa only [V, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.iteratedDs, Function.iterate_succ_apply'] using
          hDs (V k)
            (c.iteratedDs_contMDiff g hc.smooth hc.immersed (c.curvatureVector g) t ht
              (c.curvatureVector_contMDiff g (Icc s u) hc.smooth hc.immersed t ht) k) ih
    intro x
    change (g t).inner (c.lift (x + 1) t) (V j (x + 1) t) (V j (x + 1) t) = _
    have heq : V j (x + 1) t = V j x t := hVper j x
    have hl : c.lift (x + 1) t = c.lift x t := c.lift_add_period t x
    rw [hl, heq]
    rfl
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hq : 0 < 1 + α := by linarith only [hα]
  have hn (j : ℕ) (x t : ℝ) : 0 ≤ f j x t := c.normSq_nonneg g (V j) x t
  have hjetsSq (x t : ℝ) (ht : t ∈ Icc s u) (j : ℕ) (hj : j ≤ m) :
      f j x t ≤ D ^ 2 * ρ ^ (2 * j + 2) := by
    have hs := hjets x t ht j hj
    change Real.sqrt (f j x t) ≤ D * ρ ^ (j + 1) at hs
    have hpow : (D * ρ ^ (j + 1)) ^ 2 = D ^ 2 * ρ ^ (2 * j + 2) := by
      rw [mul_pow, ← pow_mul]
      congr 2
      omega
    rw [← Real.sq_sqrt (hn j x t), ← hpow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  have hevol (j : ℕ) (hj : j ∈ ({m, m + 1} : Set ℕ)) (x t : ℝ) (ht : t ∈ Icc s u) :
      derivWithin (f j x) (Icc s u) t - c.ds g (c.ds g (f j)) x t ≤
        -f (j + 1) x t + α * ρ ^ 2 * f j x t + ρ ^ (2 * j + 4) := by
    have hjcases : j = m ∨ j = m + 1 := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hj
    have h0 := c.iteratedDs_curvature_evolution_le_of_lower_derivative_bounds B hsu hwindow hc
      (m := j) (by rcases hjcases with rfl | rfl <;> omega) hC hD hρ x t ht
      (fun kind k hk => hambient x t ht kind k (by rcases hjcases with rfl | rfl <;> omega))
      (fun k hk => hjets x t ht k (by rcases hjcases with rfl | rfl <;> omega))
    dsimp only at h0
    have hforce : (ρ ^ 2) ^ (j + 2) = ρ ^ (2 * j + 4) := by rw [← pow_mul]; congr 1
    rw [hforce] at h0
    refine h0.trans ?_
    have hmult := mul_le_mul_of_nonneg_right (hcoeff j hj) (mul_nonneg (sq_nonneg ρ) (hn j x t))
    change -f (j + 1) x t +
      (2 * (DifferentialGeometry.Geometry.Flow.CurveShortening.curvatureForcingConstant j C D) ^ 2 + 2 * DifferentialGeometry.Geometry.Flow.CurveShortening.curvatureForcingConstant j C D + 2 * C) *
      ρ ^ 2 * f j x t + ρ ^ (2 * j + 4) ≤ _
    nlinarith only [hmult]
  have hpde0 (x t : ℝ) (ht : t ∈ Icc s u) :
      derivWithin (f m x) (Icc s u) t - c.ds g (c.ds g (f m)) x t ≤
        -f (m + 1) x t + (α * D ^ 2 + 1) * ρ ^ (2 * m + 4) := by
    refine (hevol m (by simp) x t ht).trans ?_
    have hmult := mul_le_mul_of_nonneg_left (hjetsSq x t ht m le_rfl) (mul_nonneg hα (sq_nonneg ρ))
    have hpow : ρ ^ 2 * ρ ^ (2 * m + 2) = ρ ^ (2 * m + 4) := by rw [← pow_add]; congr 1; omega
    calc
      _ ≤ -f (m + 1) x t + α * ρ ^ 2 * (D ^ 2 * ρ ^ (2 * m + 2)) + ρ ^ (2 * m + 4) := by linarith only [hmult]
      _ = _ := by rw [mul_assoc α, mul_left_comm (ρ ^ 2), hpow]; ring
  have hpde1 (x t : ℝ) (ht : t ∈ Icc s u) :
      derivWithin (f (m + 1) x) (Icc s u) t - c.ds g (c.ds g (f (m + 1))) x t ≤
        (α * ρ ^ 2) * f (m + 1) x t + ((1 + α) * ρ ^ (2 * m + 6)) := by
    have hh := hevol (m + 1) (by simp) x t ht
    have hpow : 2 * (m + 1) + 4 = 2 * m + 6 := by omega
    rw [hpow] at hh
    have hsource : ρ ^ (2 * m + 6) ≤ (1 + α) * ρ ^ (2 * m + 6) := by
      have := mul_nonneg hα (pow_nonneg hρ0.le (2 * m + 6))
      linarith only [this]
    linarith only [hh, hn (m + 1 + 1) x t, hsource]
  have htime : α * ρ ^ 2 * (u - s) ≤ 1 := by
    rw [hlen]
    have heq : α * ρ ^ 2 * ((1 + α) * ρ ^ 2)⁻¹ = α / (1 + α) := by
      field_simp [ne_of_gt hq, ne_of_gt hρ0]
    rw [heq]
    apply (div_le_one hq).mpr
    linarith
  have hbound := c.bernstein_bound_of_coupled_scalar_inequalities g hsu hc.smooth hc.immersed
    (f m) (f (m + 1)) (hf m) (hf (m + 1)) (hper m) (hper (m + 1))
    (fun x => hn m x u) (fun x t _ => hn (m + 1) x t)
    (D ^ 2 * ρ ^ (2 * m + 2)) (α * ρ ^ 2) ((α * D ^ 2 + 1) * ρ ^ (2 * m + 4))
    ((1 + α) * ρ ^ (2 * m + 6)) (by positivity) htime hpde0 hpde1
    (fun x => hjetsSq x s ⟨le_rfl, hsu.le⟩ m le_rfl)
  intro x
  have hh := hbound x
  rw [hlen] at hh
  exact hh.trans (bernstein_scaled_coefficient_step m (D ^ 2) α ρ (sq_nonneg D) hα hρ0).2

theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.iteratedDs_curvature_bernstein_bound_of_normSq_le_div
    (B : RicciBackground (I := I) (M := M) J a b) (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    {m : ℕ} (hm : 2 ≤ m) {C D α : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hcoeff : ∀ j ∈ ({m, m + 1} : Set ℕ),
      2 * (DifferentialGeometry.Geometry.Flow.CurveShortening.curvatureForcingConstant j C D) ^ 2 + 2 * DifferentialGeometry.Geometry.Flow.CurveShortening.curvatureForcingConstant j C D + 2 * C ≤ α)
    (hlen : u - s ≤ 1)
    (hambient : ∀ x t, t ∈ Icc s u → ∀ (kind : DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions.CurvatureTensorKind) (j : ℕ), j ≤ m + 2 →
      Real.sqrt (normSq0S (B.family.metric t) (c.lift x t) (kind.arity + j)
        (kind.field B.family j t (c.lift x t))) ≤ C)
    (hjets : ∀ x t, t ∈ Ioc s u → ∀ j ≤ m,
      c.normSq B.family.metric
        (c.iteratedDs B.family.metric j (c.curvatureVector B.family.metric)) x t ≤
        D ^ 2 / (t - s) ^ (j + 1)) :
    ∀ x, c.normSq B.family.metric
      (c.iteratedDs B.family.metric (m + 1) (c.curvatureVector B.family.metric)) x u ≤
      ((3 + 2 * D ^ 2 * (1 + 2 * α)) * 2 ^ (m + 2)) / (u - s) ^ (m + 2) := by
  have hα : 0 ≤ α := by
    have hK : 0 ≤ DifferentialGeometry.Geometry.Flow.CurveShortening.curvatureForcingConstant m C D :=
      (zero_le_one.trans hC).trans (DifferentialGeometry.Geometry.Flow.CurveShortening.le_curvatureForcingConstant m (zero_le_one.trans hC) hD)
    have ha := hcoeff m (by simp)
    nlinarith only [ha, hK, hC, sq_nonneg (DifferentialGeometry.Geometry.Flow.CurveShortening.curvatureForcingConstant m C D)]
  obtain ⟨ρ, v, hρ, hsv, hvu, hvlen, hρsq, htau⟩ :=
    exists_bernstein_subinterval hsu hlen hα
  have hsub : Icc v u ⊆ Icc s u := Icc_subset_Icc hsv.le le_rfl
  have hsuboc : Icc v u ⊆ Ioc s u := fun _ ht => ⟨hsv.trans_le ht.1, ht.2⟩
  have hc' := hc.mono hsub (fun t ht => (uniqueDiffOn_Icc hvu t ht).uniqueMDiffWithinAt)
  have hpow (j : ℕ) : ρ ^ (2 * j + 2) = (2 / (u - s)) ^ (j + 1) := by
    calc
      ρ ^ (2 * j + 2) = (ρ ^ 2) ^ (j + 1) := by rw [← pow_mul]; congr 1
      _ = _ := by rw [hρsq]
  have hjets' (x t : ℝ) (ht : t ∈ Icc v u) (j : ℕ) (hj : j ≤ m) :
      Real.sqrt (c.normSq B.family.metric
        (c.iteratedDs B.family.metric j (c.curvatureVector B.family.metric)) x t) ≤
        D * ρ ^ (j + 1) := by
    have hts : 0 < t - s := sub_pos.mpr (hsuboc ht).1
    have hδ : 0 < u - s := sub_pos.mpr hsu
    have hinv : 1 / (t - s) ≤ 2 / (u - s) := by
      apply (div_le_div_iff₀ hts hδ).mpr
      have hh := htau t ht
      nlinarith only [hh]
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (zero_le_one.trans hD) (pow_nonneg (zero_le_one.trans hρ) _), ?_⟩
    calc
      _ ≤ D ^ 2 / (t - s) ^ (j + 1) := hjets x t (hsuboc ht) j hj
      _ = D ^ 2 * (1 / (t - s)) ^ (j + 1) := by rw [div_pow]; ring
      _ ≤ D ^ 2 * (2 / (u - s)) ^ (j + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv _) (sq_nonneg D)
      _ = (D * ρ ^ (j + 1)) ^ 2 := by
        rw [← hpow j, mul_pow, ← pow_mul]
        congr 2
        omega
  have hh := c.iteratedDs_curvature_bernstein_bound B hvu (hsub.trans hwindow) hc' hm hC hD hρ
    hcoeff hvlen (fun x t ht kind j hj => hambient x t (hsub ht) kind j hj) hjets'
  intro x
  refine (hh x).trans_eq ?_
  have hpower : ρ ^ (2 * m + 4) = (2 / (u - s)) ^ (m + 2) := by
    calc
      ρ ^ (2 * m + 4) = (ρ ^ 2) ^ (m + 2) := by rw [← pow_mul]; congr 1
      _ = _ := by rw [hρsq]
  rw [hpower, div_pow]
  ring

end CurveMap
end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
end HigherDerivativeBernstein

section ProductHigherDerivativeBernstein


open Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric (normSq0S)

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] {T : RealTimeInterval} {a b : ℝ}

theorem exists_uniform_iteratedDs_curvature_bound_of_lower_derivative_bounds
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) T a b) {m : ℕ} (hm : 2 ≤ m)
    {D : ℝ} (hD : 1 ≤ D) :
    ∃ A : ℝ, 0 < A ∧ ∀ lambda : ℝ, 0 < lambda → ∀ c : ProductCurve M,
      ∀ J : Set ℝ, UniqueDiffOn ℝ J → c.IsSolutionOn B.family.metric lambda J →
      ∀ s u : ℝ, s < u → Icc s u ⊆ Icc a b → Icc s u ⊆ J → u - s ≤ 1 →
      (∀ x t, t ∈ Ioc s u → ∀ j ≤ m,
        c.normSq B.family.metric lambda
          (c.iteratedDs B.family.metric lambda j (c.curvatureVector B.family.metric lambda)) x t ≤
          D ^ 2 / (t - s) ^ (j + 1)) →
      ∀ x, c.normSq B.family.metric lambda
        (c.iteratedDs B.family.metric lambda (m + 1)
          (c.curvatureVector B.family.metric lambda)) x u ≤ A / (u - s) ^ (m + 2) := by
  let Q : QuotientProductAtlas I M := quotientProductAtlas
  obtain ⟨C, hC, _, hprod⟩ := B.exists_uniform_product_curvature_bounds Q (m + 2)
  let F := fun j => 2 * (curvatureForcingConstant j C D) ^ 2 +
    2 * curvatureForcingConstant j C D + 2 * C
  let α := max (F m) (F (m + 1))
  have hcoeff : ∀ j ∈ ({m, m + 1} : Set ℕ),
      2 * (curvatureForcingConstant j C D) ^ 2 +
        2 * curvatureForcingConstant j C D + 2 * C ≤ α := by
    intro j hj
    rcases (show j = m ∨ j = m + 1 by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hj) with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hK : 0 ≤ curvatureForcingConstant m C D :=
    (zero_le_one.trans hC).trans (le_curvatureForcingConstant m (zero_le_one.trans hC) hD)
  have hα : 0 ≤ α := by
    have hh := hcoeff m (by simp)
    nlinarith only [hh, hK, hC, sq_nonneg (curvatureForcingConstant m C D)]
  refine ⟨(3 + 2 * D ^ 2 * (1 + 2 * α)) * 2 ^ (m + 2), by positivity, ?_⟩
  intro lambda hlambda c J hJ hc s u hsu hwindow hinterval hlen hjets
  let _ := Q.charts
  let _ := Q.smoothManifold
  obtain ⟨T', _, _, hBG⟩ := RicciFlow.Extinction.CurveShortening.exists_quotientProduct_ricciBackground_on_regular Q B
  obtain ⟨Bhat, hfamily, _, _, _, _⟩ := hBG lambda hlambda
  have hmtr : Bhat.family.metric =
      fun t => quotientProductMetric Q (B.family.metric t) lambda hlambda :=
    congrArg (fun G => G.metric) hfamily
  have hsol : c.map.IsSolutionOn Bhat.family.metric (Icc s u) := by
    rw [hmtr]
    exact (c.isSolutionOn_map Q B.family.metric lambda hlambda hJ hc).mono hinterval
      (fun t ht => (uniqueDiffOn_Icc hsu t ht).uniqueMDiffWithinAt)
  have hambient : ∀ x t, t ∈ Icc s u → ∀ (kind : CurvatureContractions.CurvatureTensorKind) (j : ℕ), j ≤ m + 2 →
      Real.sqrt (normSq0S (Bhat.family.metric t) (c.map.lift x t) (kind.arity + j)
        (kind.field Bhat.family j t (c.map.lift x t))) ≤ C := by
    intro x t ht kind j hj
    rw [hfamily]
    exact hprod lambda hlambda t (hwindow ht) (c.map.lift x t) kind j hj
  have hjets' : ∀ x t, t ∈ Ioc s u → ∀ j ≤ m,
      c.map.normSq Bhat.family.metric
        (c.map.iteratedDs Bhat.family.metric j (c.map.curvatureVector Bhat.family.metric)) x t ≤
        D ^ 2 / (t - s) ^ (j + 1) := by
    intro x t ht j hj
    rw [hmtr]
    rw [c.map_iteratedDs_curvature_normSq Q B.family.metric lambda hlambda hc.smooth hc.immersed
      x t (hinterval ⟨ht.1.le, ht.2⟩) j]
    exact hjets x t ht j hj
  have hh := c.map.iteratedDs_curvature_bernstein_bound_of_normSq_le_div Bhat hsu hwindow hsol
    hm hC hD hcoeff hlen hambient hjets'
  intro x
  have hhx := hh x
  rw [hmtr] at hhx
  rwa [c.map_iteratedDs_curvature_normSq Q B.family.metric lambda hlambda hc.smooth hc.immersed
    x u (hinterval ⟨hsu.le, le_rfl⟩) (m + 1)] at hhx

end DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve
end ProductHigherDerivativeBernstein

section ProductAllOrderDerivativeBernstein


open Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

private theorem exists_one_le_sq_bound {ι : Type*} [Finite ι] (A : ι → ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j, A j ≤ D ^ 2 := by
  obtain ⟨B, hB⟩ := (Set.finite_range A).bddAbove
  refine ⟨max 1 B, le_max_left _ _, fun j => ?_⟩
  exact (hB (Set.mem_range_self j)).trans ((le_max_right 1 B).trans
    (le_self_pow₀ (le_max_left 1 B) (by decide)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] {T : RealTimeInterval} {a b : ℝ}

theorem exists_uniform_iteratedDs_curvature_bounds
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) T a b) (L₀ Θ₀ : ℝ)
    (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀) :
    ∃ δ r₀ : ℝ, ∃ A : ℕ → ℝ,
      0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ (∀ m, 0 < A m) ∧
      ∀ lambda : ℝ, 0 < lambda → ∀ c : ProductCurve M,
      ∀ J : Set ℝ, UniqueDiffOn ℝ J → c.IsSolutionOn B.family.metric lambda J →
      c.length B.family.metric lambda a ≤ L₀ → c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
      ∀ s u r : ℝ, a ≤ s → s < u → u ≤ b → Icc a u ⊆ J →
      0 < r → r ≤ r₀ → r ≤ c.length B.family.metric lambda s → u ≤ s + δ * r ^ 2 →
      (∀ p q : ℝ, p ≤ q → q ≤ p + 1 → c.arcLength B.family.metric lambda p q s = r →
        c.arcTotalCurvature B.family.metric lambda p q s ≤ δ) →
      ∀ (m : ℕ) (x : ℝ), c.normSq B.family.metric lambda
        (c.iteratedDs B.family.metric lambda m (c.curvatureVector B.family.metric lambda)) x u ≤
        A m / (u - s) ^ (m + 1) := by
  obtain ⟨δ, r₀, A₁, hδ, hδ1, hr₀, hr₀1, hA₁, hbase⟩ :=
    exists_uniform_curvature_and_derivative_bounds B L₀ Θ₀ hL₀ hΘ₀
  let Good : ℕ → ℝ → Prop := fun m A =>
    ∀ lambda : ℝ, 0 < lambda → ∀ c : ProductCurve M,
      ∀ J : Set ℝ, UniqueDiffOn ℝ J → c.IsSolutionOn B.family.metric lambda J →
      c.length B.family.metric lambda a ≤ L₀ → c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
      ∀ s u r : ℝ, a ≤ s → s < u → u ≤ b → Icc a u ⊆ J →
      0 < r → r ≤ r₀ → r ≤ c.length B.family.metric lambda s → u ≤ s + δ * r ^ 2 →
      (∀ p q : ℝ, p ≤ q → q ≤ p + 1 → c.arcLength B.family.metric lambda p q s = r →
        c.arcTotalCurvature B.family.metric lambda p q s ≤ δ) →
      ∀ x : ℝ, c.normSq B.family.metric lambda
        (c.iteratedDs B.family.metric lambda m (c.curvatureVector B.family.metric lambda)) x u ≤
        A / (u - s) ^ (m + 1)
  have horders : ∀ m : ℕ, ∃ A : ℝ, 0 < A ∧ Good m A := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm0 : m = 0
      · subst m
        refine ⟨4, by norm_num, ?_⟩
        intro lambda hlambda c J hJ hc hlen htot s u r has hsu hub hI hr hrr hlenr htime hsmall x
        simpa [ProductCurve.iteratedDs, ProductCurve.curvatureSq] using (hbase lambda hlambda c J hJ hc hlen htot s u r has hsu hub hI hr hrr hlenr htime hsmall x).1
      by_cases hm1 : m = 1
      · subst m
        refine ⟨A₁, hA₁, ?_⟩
        intro lambda hlambda c J hJ hc hlen htot s u r has hsu hub hI hr hrr hlenr htime hsmall x
        exact (hbase lambda hlambda c J hJ hc hlen htot s u r has hsu hub hI hr hrr hlenr htime hsmall x).2
      have hm2 : 2 ≤ m := by omega
      have hprev : ∀ j : Fin m, ∃ Aj : ℝ, 0 < Aj ∧ Good j Aj := by
        intro j
        exact ih j j.isLt
      choose Aj hAj hGood using hprev
      obtain ⟨D, hD, hAjD⟩ := exists_one_le_sq_bound Aj
      have hstep : ∃ Aout : ℝ, 0 < Aout ∧
          ∀ lambda : ℝ, 0 < lambda → ∀ c : ProductCurve M,
          ∀ J : Set ℝ, UniqueDiffOn ℝ J → c.IsSolutionOn B.family.metric lambda J →
          ∀ s u : ℝ, s < u → Icc s u ⊆ Icc a b → Icc s u ⊆ J → u - s ≤ 1 →
          (∀ x t, t ∈ Ioc s u → ∀ j ≤ m - 1,
            c.normSq B.family.metric lambda
              (c.iteratedDs B.family.metric lambda j (c.curvatureVector B.family.metric lambda)) x t ≤
              D ^ 2 / (t - s) ^ (j + 1)) →
          ∀ x, c.normSq B.family.metric lambda
            (c.iteratedDs B.family.metric lambda m (c.curvatureVector B.family.metric lambda)) x u ≤
            Aout / (u - s) ^ (m + 1) := by
        by_cases hm : m = 2
        · subst m
          exact exists_uniform_iteratedDs_two_curvature_bound_of_lower_derivative_bounds B hD
        · have hpred : 2 ≤ m - 1 := by omega
          have hsum : m - 1 + 1 = m := by omega
          have hsum' : m - 1 + 2 = m + 1 := by omega
          simpa only [hsum, hsum'] using
            exists_uniform_iteratedDs_curvature_bound_of_lower_derivative_bounds B hpred hD
      obtain ⟨Aout, hAout, hbound⟩ := hstep
      refine ⟨Aout, hAout, ?_⟩
      intro lambda hlambda c J hJ hc hlen htot s u r has hsu hub hI hr hrr hlenr htime hsmall x
      have hjets : ∀ y t, t ∈ Ioc s u → ∀ j ≤ m - 1,
          c.normSq B.family.metric lambda
            (c.iteratedDs B.family.metric lambda j (c.curvatureVector B.family.metric lambda)) y t ≤
            D ^ 2 / (t - s) ^ (j + 1) := by
        intro y t ht j hj
        have hjm : j < m := by omega
        let jj : Fin m := ⟨j, hjm⟩
        have hgj := hGood jj lambda hlambda c J hJ hc hlen htot s t r has ht.1 (ht.2.trans hub)
          ((Icc_subset_Icc le_rfl ht.2).trans hI) hr hrr hlenr (ht.2.trans htime) hsmall y
        have hAjbound := hAjD jj
        exact hgj.trans (div_le_div_of_nonneg_right hAjbound (pow_nonneg (sub_nonneg.mpr ht.1.le) _))
      have htime1 : u - s ≤ 1 := by
        have hr1 := hrr.trans hr₀1
        have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
        have hh := (mul_le_mul_of_nonneg_left hr2 hδ.le).trans (by simpa only [mul_one] using hδ1.le)
        linarith only [htime, hh]
      exact hbound lambda hlambda c J hJ hc s u hsu (Icc_subset_Icc has hub)
        ((Icc_subset_Icc has le_rfl).trans hI) htime1 hjets x
  choose A hA hGood using horders
  refine ⟨δ, r₀, A, hδ, hδ1, hr₀, hr₀1, hA, ?_⟩
  intro lambda hlambda c J hJ hc hlen htot s u r has hsu hub hI hr hrr hlenr htime hsmall m x
  exact hGood m lambda hlambda c J hJ hc hlen htot s u r has hsu hub hI hr hrr hlenr htime hsmall x

end DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve
end ProductAllOrderDerivativeBernstein

section ProductCurveRegularityInput

open Manifold Set
open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open scoped Manifold ContDiff
private theorem inverse_time_power_eq (A t s : ℝ) (m : ℕ) :
    A / (t - s) ^ (m + 1) = A * (t - s) ^ (-((m : ℤ) + 1)) := by
  rw [zpow_neg, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, zpow_natCast, div_eq_mul_inv]

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M] [I.Boundaryless]
variable {D : RealTimeInterval} {a b : ℝ}

theorem nonempty_curveShorteningRegularityInput
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ)
    (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀) :
    Nonempty (CurveShorteningRegularityInput B L₀ Θ₀) := by
  obtain ⟨δ, r₀, A, hδ, hδ1, hr₀, hr₀1, hA, hprod⟩ :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.exists_uniform_iteratedDs_curvature_bounds B L₀ Θ₀ hL₀ hΘ₀
  refine ⟨⟨δ, r₀, A, hδ, hδ1, hr₀, hr₀1, hA, ?_, ?_⟩⟩
  · intro T hT hTb J hJ c hc hlen hcurv tstar htstar r hr hrr₀ hlenr harc m x t htJ hts htime
    have huniq : UniqueDiffOn ℝ J := by
      rcases hJ with rfl | rfl
      · exact uniqueDiffOn_Ico a T
      · exact uniqueDiffOn_Icc hT
    have hub : t ≤ b := by
      rcases hJ with rfl | rfl
      · exact htJ.2.le.trans hTb
      · exact htJ.2.trans hTb
    have hsub : Icc a t ⊆ J := by
      rcases hJ with rfl | rfl
      · intro v hv
        exact ⟨hv.1, hv.2.trans_lt htJ.2⟩
      · exact Icc_subset_Icc le_rfl htJ.2
    have hprod_est := hprod 1 zero_lt_one c.toProductCurve J huniq
      ((c.toProductCurve_isSolutionOn_iff B.family.metric 1 J).mpr hc)
      (by simpa using hlen) (by simpa using hcurv)
      tstar t r htstar.1 hts hub hsub hr hrr₀ (by simpa using hlenr)
      htime (by simpa only [c.toProductCurve_arcLength,
        c.toProductCurve_arcTotalCurvature] using harc) m x
    rw [c.toProductCurve_curvatureVector, c.toProductCurve_iteratedDs,
      c.toProductCurve_normSq] at hprod_est
    rw [← inverse_time_power_eq]
    exact hprod_est
  · intro lambda hlambda _ T hT hTb J hJ c hc hlen hcurv tstar htstar r hr hrr₀ hlenr harc m x t htJ hts htime
    have huniq : UniqueDiffOn ℝ J := by
      rcases hJ with rfl | rfl
      · exact uniqueDiffOn_Ico a T
      · exact uniqueDiffOn_Icc hT
    have hub : t ≤ b := by
      rcases hJ with rfl | rfl
      · exact htJ.2.le.trans hTb
      · exact htJ.2.trans hTb
    have hsub : Icc a t ⊆ J := by
      rcases hJ with rfl | rfl
      · intro v hv
        exact ⟨hv.1, hv.2.trans_lt htJ.2⟩
      · exact Icc_subset_Icc le_rfl htJ.2
    rw [← inverse_time_power_eq]
    exact hprod lambda hlambda c J huniq hc hlen hcurv tstar t r
      htstar.1 hts hub hsub hr hrr₀ hlenr htime harc m x

def curveShorteningRegularityInput
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ)
    (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀) :
    CurveShorteningRegularityInput B L₀ Θ₀ :=
  Classical.choice (nonempty_curveShorteningRegularityInput B L₀ Θ₀ hL₀ hΘ₀)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
end ProductCurveRegularityInput

section ProductRegularity

open Manifold
open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M] [I.Boundaryless]
variable {D : RealTimeInterval} {a b : ℝ}

theorem curve_shortening_local_regularity
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ) :
    CurveShorteningDerivativeEstimate B L₀ Θ₀ := by
  apply (curveShorteningDerivativeEstimate_iff_nonempty B L₀ Θ₀).mpr
  by_cases hL₀ : 0 ≤ L₀
  · by_cases hΘ₀ : 0 ≤ Θ₀
    · exact nonempty_curveShorteningRegularityInput B L₀ Θ₀ hL₀ hΘ₀
    · exact nonempty_curveShorteningRegularityInput_of_bound_neg B (Or.inr (lt_of_not_ge hΘ₀))
  · exact nonempty_curveShorteningRegularityInput_of_bound_neg B (Or.inl (lt_of_not_ge hL₀))

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
end ProductRegularity

section CurvatureDerivativeBounds


open Manifold Set MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M] [CompactSpace M] [I.Boundaryless]
variable {D : RealTimeInterval} {a b : ℝ}

theorem exists_iteratedDs_curvature_bounds_on_Ico_of_curvature_le
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) {T : ℝ}
    (haT : a < T) (hTb : T ≤ b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Ico a T)) {K : ℝ}
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (s : ℝ) (has : a < s) :
    ∃ A : ℕ → ℝ, (∀ m, 0 < A m) ∧ ∀ m x t, t ∈ Ico s T →
      c.normSq B.family.metric
        (c.iteratedDs B.family.metric m (c.curvatureVector B.family.metric)) x t ≤ A m := by
  let L := c.length B.family.metric a
  have hL : 0 < L := c.length_pos_of_immersed B.family.metric hc.smooth hc.immersed ⟨le_rfl, haT⟩
  let K₁ := max K 0
  have hK₁ : 0 ≤ K₁ := le_max_right _ _
  have hcurv' : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K₁ :=
    fun x t ht => (hcurv x t ht).trans (le_max_left _ _)
  have htotal : c.totalCurvature B.family.metric a ≤ K₁ * L :=
    c.totalCurvature_le_mul_length_of_curvature_le B.family.metric hc.smooth hc.immersed
      ⟨le_rfl, haT⟩ (fun x => hcurv' x a ⟨le_rfl, haT⟩)
  let R := RicciFlow.Extinction.CurveShortening.curveShorteningRegularityInput B L (K₁ * L) hL.le (mul_nonneg hK₁ hL.le)
  obtain ⟨ell, hell, hellbound⟩ := c.exists_length_lower_bound_of_curvature_le_Ico B haT hTb hc hcurv'
  let r := min R.radius (min ell (R.delta / (K₁ + 1)))
  have hr : 0 < r := lt_min R.radius_pos (lt_min hell (div_pos R.delta_pos (by linarith)))
  have hrr : r ≤ R.radius := min_le_left _ _
  have hrell : r ≤ ell := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ : r ≤ R.delta / (K₁ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hKr : K₁ * r ≤ R.delta := by
    have hh := (le_div_iff₀ (by linarith : 0 < K₁ + 1)).mp hrδ
    nlinarith
  let d := min (R.delta * r ^ 2) ((s - a) / 2)
  have hd : 0 < d := lt_min (mul_pos R.delta_pos (pow_pos hr 2)) (half_pos (sub_pos.mpr has))
  have hdreg : d ≤ R.delta * r ^ 2 := min_le_left _ _
  have hds : d ≤ (s - a) / 2 := min_le_right _ _
  refine ⟨fun m => R.coefficient m * d ^ (-((m : ℤ) + 1)),
    fun m => mul_pos (R.coefficient_pos m) (zpow_pos hd _), ?_⟩
  intro m x t ht
  have htJ : t ∈ Ico a T := ⟨has.le.trans ht.1, ht.2⟩
  have hstart : t - d ∈ Ico a T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have harc : ∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
      c.arcLength B.family.metric p q (t - d) = r →
      c.arcTotalCurvature B.family.metric p q (t - d) ≤ R.delta := by
    intro p q hpq _ hlen
    have hb := c.arcTotalCurvature_le_mul_arcLength_of_curvature_le B.family.metric hc.smooth hc.immersed
      hpq hstart (fun x _ => hcurv' x (t - d) hstart)
    rw [hlen] at hb
    exact hb.trans hKr
  have hh := R.curve T haT hTb (Ico a T) (Or.inl rfl) c hc le_rfl htotal
    (t - d) hstart r hr hrr (hrell.trans (hellbound (t - d) hstart)) harc m x t htJ
    (by linarith) (by linarith)
  simpa only [sub_sub_cancel] using hh

end DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap
end CurvatureDerivativeBounds
