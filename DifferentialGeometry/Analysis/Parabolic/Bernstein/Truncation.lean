module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import DifferentialGeometry.Analysis.Parabolic.Bernstein.Reaction
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.AffineBarrier
public import DifferentialGeometry.Geometry.Operator.LaplacianLinearity
public import DifferentialGeometry.Geometry.Metric.SolutionBasic

@[expose] public section

open DifferentialGeometry.Analysis.Parabolic (towerReactionSum TowerHeatBoundOn scalar_subsolution_affine_bound)

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic.BernsteinTower

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [T2Space M]

def towerBarGood (c : Real) (C : ℕ -> Real) (k : ℕ) : Real :=
  c * C k * ∑ j ∈ Finset.range (k + 1), C j * C (k - j)

def towerBarTop (c : Real) (C : ℕ -> Real) (m : ℕ) : Real :=
  2 * c + c * (∑ j ∈ Finset.Ico 1 m, C j * C (m - j)) / 2

def towerFactCoeff (m i : ℕ) : Real :=
  (Nat.factorial (m - 1) : Real) / (Nat.factorial i : Real)

def towerBeta (c α : Real) (C : ℕ -> Real) (m : ℕ) : Real :=
  towerBarTop c C m * α + (m : Real)

noncomputable def towerConstSq (c α : Real) (m : ℕ) : Real :=
  Nat.strongRec (fun n ih =>
    if n = 0 then 1
    else
      let C : ℕ -> Real := fun j =>
        if hj : j < n then Real.sqrt (ih j hj) else 0
      towerBeta c α C n * (Nat.factorial (n - 1) : Real) +
        (towerBarTop c C n +
          towerBeta c α C n *
            ∑ i ∈ Finset.range n, towerFactCoeff n i * towerBarGood c C i) * α) m

noncomputable def towerConst (c α : Real) (m : ℕ) : Real :=
  Real.sqrt (towerConstSq c α m)

@[simp] theorem towerConstSq_zero (c α : Real) : towerConstSq c α 0 = 1 := by
  rw [towerConstSq, Nat.strongRec_eq]
  simp

@[simp] theorem towerConst_zero (c α : Real) : towerConst c α 0 = 1 := by
  rw [towerConst, towerConstSq_zero, Real.sqrt_one]

theorem towerConst_nonneg (c α : Real) (m : ℕ) : 0 <= towerConst c α m :=
  Real.sqrt_nonneg _

theorem towerBarGood_congr (c : Real) {C C' : ℕ -> Real} {k : ℕ}
    (h : ∀ j ∈ Finset.range (k + 1), C j = C' j) :
    towerBarGood c C k = towerBarGood c C' k := by
  unfold towerBarGood
  have hk : C k = C' k := h k (by simp)
  rw [hk]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j hj, h (k - j) (by
    simp only [Finset.mem_range] at hj ⊢; omega)]

theorem towerBarTop_congr (c : Real) {C C' : ℕ -> Real} {m : ℕ}
    (h : ∀ j ∈ Finset.range m, C j = C' j) :
    towerBarTop c C m = towerBarTop c C' m := by
  unfold towerBarTop
  have hsum : (∑ j ∈ Finset.Ico 1 m, C j * C (m - j)) =
      ∑ j ∈ Finset.Ico 1 m, C' j * C' (m - j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_Ico] at hj
    rw [h j (by simp only [Finset.mem_range]; omega),
      h (m - j) (by simp only [Finset.mem_range]; omega)]
  rw [hsum]

theorem towerBeta_congr (c α : Real) {C C' : ℕ -> Real} {m : ℕ}
    (h : ∀ j ∈ Finset.range m, C j = C' j) :
    towerBeta c α C m = towerBeta c α C' m := by
  unfold towerBeta
  rw [towerBarTop_congr c h]

theorem towerConstSq_pos (c α : Real) {n : ℕ} (hn : 0 < n) :
    towerConstSq c α n =
      towerBeta c α (towerConst c α) n * (Nat.factorial (n - 1) : Real) +
        (towerBarTop c (towerConst c α) n +
          towerBeta c α (towerConst c α) n *
            ∑ i ∈ Finset.range n, towerFactCoeff n i * towerBarGood c (towerConst c α) i) * α := by
  set Cloc : ℕ -> Real := fun j =>
    if hj : j < n then Real.sqrt (towerConstSq c α j) else 0 with hCloc
  have hCeq : ∀ j ∈ Finset.range n, Cloc j = towerConst c α j := by
    intro j hj
    rw [hCloc]
    simp only [dite_eq_left (Finset.mem_range.mp hj)]
    rw [towerConst]
  have hLHS : towerConstSq c α n =
      towerBeta c α Cloc n * (Nat.factorial (n - 1) : Real) +
        (towerBarTop c Cloc n +
          towerBeta c α Cloc n *
            ∑ i ∈ Finset.range n, towerFactCoeff n i * towerBarGood c Cloc i) * α := by
    conv_lhs => rw [towerConstSq, Nat.strongRec_eq]
    rw [ite_eq_right (by omega : ¬ n = 0)]
    rfl
  have hgoodsum :
      (∑ i ∈ Finset.range n, towerFactCoeff n i * towerBarGood c Cloc i) =
        ∑ i ∈ Finset.range n, towerFactCoeff n i * towerBarGood c (towerConst c α) i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [towerBarGood_congr c (C := Cloc) (C' := towerConst c α) (k := i)
      (fun j hj => hCeq j (by
        simp only [Finset.mem_range] at hi hj ⊢; omega))]
  rw [hLHS, towerBeta_congr c α hCeq, towerBarTop_congr c hCeq, hgoodsum]

theorem towerFactCoeff_nonneg (m i : ℕ) : 0 <= towerFactCoeff m i := by
  rw [towerFactCoeff]; positivity

theorem nat_mul_towerFactCoeff (m : ℕ) {k : ℕ} (hk : 1 <= k) :
    (k : Real) * towerFactCoeff m k = towerFactCoeff m (k - 1) := by
  rw [towerFactCoeff, towerFactCoeff]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hjfac : (0 : Real) < (Nat.factorial j : Real) := by
    exact_mod_cast Nat.factorial_pos j
  have hjsucc : ((j : Real) + 1) ≠ 0 := by positivity
  field_simp

theorem towerBarGood_nonneg {c : Real} (hc : 0 <= c) (α : Real) (k : ℕ) :
    0 <= towerBarGood c (towerConst c α) k := by
  rw [towerBarGood]
  apply mul_nonneg (mul_nonneg hc (towerConst_nonneg _ _ _))
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (towerConst_nonneg _ _ _) (towerConst_nonneg _ _ _)

theorem towerBarTop_nonneg {c : Real} (hc : 0 <= c) (α : Real) (m : ℕ) :
    0 <= towerBarTop c (towerConst c α) m := by
  rw [towerBarTop]
  have h1 : (0 : Real) <= 2 * c := by linarith
  have h2 : 0 <= c * (∑ j ∈ Finset.Ico 1 m, towerConst c α j * towerConst c α (m - j)) / 2 := by
    apply div_nonneg _ (by norm_num)
    apply mul_nonneg hc
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (towerConst_nonneg _ _ _) (towerConst_nonneg _ _ _)
  linarith

theorem towerBeta_nonneg {c α : Real} (hc : 0 <= c) (hα : 0 <= α) (m : ℕ) :
    0 <= towerBeta c α (towerConst c α) m := by
  rw [towerBeta]
  have := towerBarTop_nonneg hc α m
  positivity

theorem towerConstSq_nonneg {c α : Real} (hc : 0 <= c) (hα : 0 <= α) (m : ℕ) :
    0 <= towerConstSq c α m := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; rw [towerConstSq_zero]; norm_num
  · rw [towerConstSq_pos c α hm]
    have hβ := towerBeta_nonneg hc hα m
    have hbt := towerBarTop_nonneg hc α m
    have hsum : 0 <= ∑ i ∈ Finset.range m, towerFactCoeff m i * towerBarGood c (towerConst c α)
      i := by
      apply Finset.sum_nonneg
      intro i _
      exact mul_nonneg (towerFactCoeff_nonneg _ _) (towerBarGood_nonneg hc α i)
    have h1 : 0 <= towerBeta c α (towerConst c α) m * (Nat.factorial (m - 1) : Real) :=
      by positivity
    have h2 : 0 <= (towerBarTop c (towerConst c α) m +
        towerBeta c α (towerConst c α) m *
          ∑ i ∈ Finset.range m, towerFactCoeff m i * towerBarGood c (towerConst c α) i) * α := by
      apply mul_nonneg _ hα; positivity
    linarith

theorem towerConst_sq {c α : Real} (hc : 0 <= c) (hα : 0 <= α) (m : ℕ) :
    (towerConst c α m) ^ 2 = towerConstSq c α m := by
  rw [towerConst, Real.sq_sqrt (towerConstSq_nonneg hc hα m)]

end DifferentialGeometry.Analysis.Parabolic.BernsteinTower

namespace DifferentialGeometry.Analysis.Parabolic.BernsteinTower

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [T2Space M]

structure Tower
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I)
      (M := M) Real) where
  D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval
  w : ℕ -> Real -> M -> Real
  wLap : ℕ -> Real -> M -> Real
  c : Real
  K : Real
  α : Real
  T : Real
  time_pos : 0 < T
  reactionConstant_nonneg : 0 <= c
  curvatureBound_pos : 0 < K
  scale_nonneg : 0 <= α
  time_window_subset : Set.Icc 0 T ⊆ D.carrier
  regular_on_positive_time : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> t ∈ D.regular
  quantity_nonneg : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M, 0 <= w k t x
  initial_order_bound : ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M, w 0 t x <= K ^ 2
  time_le_scale_div_curvatureBound : T <= α / K
  towerHeatBound : ∀ k : ℕ, TowerHeatBoundOn (D := D) w wLap c k
  heatOperator_eq : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
    DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
      (fun _y : M => (0 : TangentSpace I _y)) (w k t) x = wLap k t x

  continuous : ∀ k : ℕ, ContinuousOn (fun p : Real × M => w k p.1 p.2)
    (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T)
  spatial_differentiable : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ y : M,
    MDifferentiableAt I 𝓘(Real, Real) (w k t) y
  gradient_differentiable : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
    MDiffAt (T% fun y : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (w k t) y) x


namespace Tower

variable [I.Boundaryless]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]
variable {G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real}
omit [CompleteSpace E] [T2Space M] [I.Boundaryless] [VectorBundle Real E (TangentSpace I : M -> Type _)] in
theorem sqrt_pow_mul_w_le (B : Tower (I := I) G) (j : ℕ)
    {t : Real} {x : M}
    (hbound : t ^ j * B.w j t x <= (towerConst B.c B.α j) ^ 2 * B.K ^ 2) :
    Real.sqrt (t ^ j * B.w j t x) <= towerConst B.c B.α j * B.K := by
  have hrhs_nonneg : 0 <= towerConst B.c B.α j * B.K :=
    mul_nonneg (towerConst_nonneg _ _ _) (le_of_lt B.curvatureBound_pos)
  have hsq : (towerConst B.c B.α j * B.K) ^ 2 = (towerConst B.c B.α j) ^ 2 * B.K ^ 2 := by ring
  calc Real.sqrt (t ^ j * B.w j t x)
      <= Real.sqrt ((towerConst B.c B.α j * B.K) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [hsq]; exact hbound
    _ = towerConst B.c B.α j * B.K := Real.sqrt_sq hrhs_nonneg

theorem tpow_mul_sqrt_triple {t : Real} (ht : 0 <= t) (k j : ℕ) (hj : j <= k)
    (a b d : Real) :
    t ^ k * (Real.sqrt a * Real.sqrt b * Real.sqrt d) =
      Real.sqrt (t ^ j * a) * Real.sqrt (t ^ (k - j) * b) * Real.sqrt (t ^ k * d) := by
  rw [Real.sqrt_mul (pow_nonneg ht j), Real.sqrt_mul (pow_nonneg ht (k - j)),
    Real.sqrt_mul (pow_nonneg ht k)]
  have hsplit : Real.sqrt (t ^ j) * Real.sqrt (t ^ (k - j)) * Real.sqrt (t ^ k) = t ^ k := by
    rw [← Real.sqrt_mul (pow_nonneg ht j), ← Real.sqrt_mul
      (mul_nonneg (pow_nonneg ht j) (pow_nonneg ht (k - j)))]
    rw [← pow_add, ← pow_add]
    have hexp : j + (k - j) + k = k * 2 := by omega
    rw [hexp, pow_mul, Real.sqrt_sq (pow_nonneg ht k)]
  calc t ^ k * (Real.sqrt a * Real.sqrt b * Real.sqrt d)
      = (Real.sqrt (t ^ j) * Real.sqrt (t ^ (k - j)) * Real.sqrt (t ^ k)) *
          (Real.sqrt a * Real.sqrt b * Real.sqrt d) := by rw [hsplit]
    _ = Real.sqrt (t ^ j) * Real.sqrt a * (Real.sqrt (t ^ (k - j)) * Real.sqrt b) *
          (Real.sqrt (t ^ k) * Real.sqrt d) := by ring
omit [CompleteSpace E] [T2Space M] [I.Boundaryless] [VectorBundle Real E (TangentSpace I : M -> Type _)] in
theorem tpow_mul_reactionSum_le (B : Tower (I := I) G) (k : ℕ)
    {t : Real} (htpos : 0 < t) {x : M}
    (hIH : ∀ j, j <= k -> t ^ j * B.w j t x <= (towerConst B.c B.α j) ^ 2 * B.K ^ 2) :
    t ^ k * towerReactionSum (M := M) B.w B.c k t x <=
      towerBarGood B.c (towerConst B.c B.α) k * B.K ^ 3 := by
  set C : ℕ -> Real := towerConst B.c B.α with hC
  have hht : (0 : Real) <= t := le_of_lt htpos
  rw [towerReactionSum, Finset.mul_sum]
  have hRHS : towerBarGood B.c C k * B.K ^ 3 =
      ∑ j ∈ Finset.range (k + 1),
        B.c * (C j * C (k - j)) * C k * B.K ^ 3 := by
    rw [towerBarGood,
      show B.c * C k * (∑ j ∈ Finset.range (k + 1), C j * C (k - j)) * B.K ^ 3 =
        (B.c * C k * B.K ^ 3) * (∑ j ∈ Finset.range (k + 1), C j * C (k - j)) from by ring,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  rw [hRHS]
  apply Finset.sum_le_sum
  intro j hj
  have hjk : j <= k := by simp only [Finset.mem_range] at hj; omega
  have hterm :
      t ^ k * (B.c * Real.sqrt (B.w j t x) * Real.sqrt (B.w (k - j) t x) * Real.sqrt (B.w k t x)) =
        B.c * (Real.sqrt (t ^ j * B.w j t x) * Real.sqrt (t ^ (k - j) * B.w (k - j) t x) *
          Real.sqrt (t ^ k * B.w k t x)) := by
    rw [show B.c * Real.sqrt (B.w j t x) * Real.sqrt (B.w (k - j) t x) * Real.sqrt (B.w k t x) =
        B.c * (Real.sqrt (B.w j t x) * Real.sqrt (B.w (k - j) t x) * Real.sqrt (B.w k t x)) from
          by ring]
    rw [← mul_assoc, mul_comm (t ^ k) B.c, mul_assoc]
    rw [tpow_mul_sqrt_triple hht k j hjk _ _ _]
  rw [hterm]
  have hb1 : Real.sqrt (t ^ j * B.w j t x) <= C j * B.K :=
    B.sqrt_pow_mul_w_le j (hIH j hjk)
  have hb2 : Real.sqrt (t ^ (k - j) * B.w (k - j) t x) <= C (k - j) * B.K :=
    B.sqrt_pow_mul_w_le (k - j) (hIH (k - j) (by omega))
  have hb3 : Real.sqrt (t ^ k * B.w k t x) <= C k * B.K :=
    B.sqrt_pow_mul_w_le k (hIH k (le_refl k))
  have hs1 : 0 <= Real.sqrt (t ^ j * B.w j t x) := Real.sqrt_nonneg _
  have hs2 : 0 <= Real.sqrt (t ^ (k - j) * B.w (k - j) t x) := Real.sqrt_nonneg _
  have hs3 : 0 <= Real.sqrt (t ^ k * B.w k t x) := Real.sqrt_nonneg _
  have hCK1 : 0 <= C j * B.K := mul_nonneg (towerConst_nonneg _ _ _) (le_of_lt B.curvatureBound_pos)
  have hCK2 : 0 <= C (k - j) * B.K := mul_nonneg (towerConst_nonneg _ _ _) (le_of_lt B.curvatureBound_pos)
  have hprod_le :
      Real.sqrt (t ^ j * B.w j t x) * Real.sqrt (t ^ (k - j) * B.w (k - j) t x) *
        Real.sqrt (t ^ k * B.w k t x) <=
      (C j * B.K) * (C (k - j) * B.K) * (C k * B.K) := by
    apply mul_le_mul (mul_le_mul hb1 hb2 hs2 hCK1) hb3 hs3
    exact mul_nonneg hCK1 hCK2
  calc B.c * (Real.sqrt (t ^ j * B.w j t x) * Real.sqrt (t ^ (k - j) * B.w (k - j) t x) *
        Real.sqrt (t ^ k * B.w k t x))
      <= B.c * ((C j * B.K) * (C (k - j) * B.K) * (C k * B.K)) :=
        mul_le_mul_of_nonneg_left hprod_le B.reactionConstant_nonneg
    _ = B.c * (C j * C (k - j)) * C k * B.K ^ 3 := by ring

theorem sum_range_succ_split {α : Type*} [AddCommMonoid α] (f : ℕ -> α) {m : ℕ} (hm : 1 <= m) :
    ∑ j ∈ Finset.range (m + 1), f j =
      f 0 + (∑ j ∈ Finset.Ico 1 m, f j) + f m := by
  rw [Finset.sum_range_succ]
  congr 1
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m)]
omit [CompleteSpace E] [T2Space M] [I.Boundaryless] [VectorBundle Real E (TangentSpace I : M -> Type _)] in
theorem reactionSum_top_le (B : Tower (I := I) G) {m : ℕ} (hm : 1 <= m)
    {t : Real} (htpos : 0 < t) {x : M}
    (hmem : t ∈ Set.Icc 0 B.T)
    (hIH : ∀ j, j < m -> t ^ j * B.w j t x <= (towerConst B.c B.α j) ^ 2 * B.K ^ 2) :
    towerReactionSum (M := M) B.w B.c m t x <=
      towerBarTop B.c (towerConst B.c B.α) m * B.K *
        (B.w m t x + B.K ^ 2 / t ^ m) := by
  classical
  set C : ℕ -> Real := towerConst B.c B.α with hC
  have hht : (0 : Real) <= t := le_of_lt htpos
  have htm_pos : 0 < t ^ m := pow_pos htpos m
  have hwm_nonneg : 0 <= B.w m t x := B.quantity_nonneg m t hmem x
  have hw0_nonneg : 0 <= B.w 0 t x := B.quantity_nonneg 0 t hmem x
  have hsqrt_w0 : Real.sqrt (B.w 0 t x) <= B.K := by
    have : B.w 0 t x <= B.K ^ 2 := B.initial_order_bound t hmem x
    calc Real.sqrt (B.w 0 t x) <= Real.sqrt (B.K ^ 2) := Real.sqrt_le_sqrt this
      _ = B.K := Real.sqrt_sq (le_of_lt B.curvatureBound_pos)
  set r : Real := Real.sqrt (t ^ m) with hr
  have hr_pos : 0 < r := Real.sqrt_pos.mpr htm_pos
  have hr_sq : r ^ 2 = t ^ m := Real.sq_sqrt (le_of_lt htm_pos)
  have hmid : ∀ j ∈ Finset.Ico 1 m,
      B.c * Real.sqrt (B.w j t x) * Real.sqrt (B.w (m - j) t x) * Real.sqrt (B.w m t x) <=
        B.c * (C j * C (m - j)) * B.K * (1 / 2 * (B.K ^ 2 / t ^ m + B.w m t x)) := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hjm : j < m := hj.2
    have hmjm : m - j < m := by omega
    have hbj : Real.sqrt (t ^ j * B.w j t x) <= C j * B.K :=
      B.sqrt_pow_mul_w_le j (hIH j hjm)
    have hbmj : Real.sqrt (t ^ (m - j) * B.w (m - j) t x) <= C (m - j) * B.K :=
      B.sqrt_pow_mul_w_le (m - j) (hIH (m - j) hmjm)
    have hpair : r * (Real.sqrt (B.w j t x) * Real.sqrt (B.w (m - j) t x)) <=
        C j * C (m - j) * B.K ^ 2 := by
      have hid : r * (Real.sqrt (B.w j t x) * Real.sqrt (B.w (m - j) t x)) =
          Real.sqrt (t ^ j * B.w j t x) * Real.sqrt (t ^ (m - j) * B.w (m - j) t x) := by
        rw [hr, Real.sqrt_mul (pow_nonneg hht j), Real.sqrt_mul (pow_nonneg hht (m - j))]
        rw [show m = j + (m - j) from by omega, pow_add]
        rw [Real.sqrt_mul (pow_nonneg hht j)]
        rw [show j + (m - j) - j = m - j from by omega]
        ring
      rw [hid]
      have hs2 : 0 <= Real.sqrt (t ^ (m - j) * B.w (m - j) t x) := Real.sqrt_nonneg _
      have hCK1 : 0 <= C j * B.K := mul_nonneg (towerConst_nonneg _ _ _) (le_of_lt B.curvatureBound_pos)
      calc Real.sqrt (t ^ j * B.w j t x) * Real.sqrt (t ^ (m - j) * B.w (m - j) t x)
          <= (C j * B.K) * (C (m - j) * B.K) := mul_le_mul hbj hbmj hs2 hCK1
        _ = C j * C (m - j) * B.K ^ 2 := by ring
    have hAMGM : (B.K / r) * Real.sqrt (B.w m t x) <=
        1 / 2 * (B.K ^ 2 / t ^ m + B.w m t x) := by
      have hsqm : (Real.sqrt (B.w m t x)) ^ 2 = B.w m t x := Real.sq_sqrt hwm_nonneg
      have hKr : (B.K / r) ^ 2 = B.K ^ 2 / t ^ m := by
        rw [div_pow, hr_sq]
      nlinarith [sq_nonneg (B.K / r - Real.sqrt (B.w m t x)), hsqm, hKr]
    have hCmid_nonneg : 0 <= C j * C (m - j) :=
      mul_nonneg (towerConst_nonneg _ _ _) (towerConst_nonneg _ _ _)
    have hsqrtwm_nonneg : 0 <= Real.sqrt (B.w m t x) := Real.sqrt_nonneg _
    have hterm_eq : B.c * Real.sqrt (B.w j t x) * Real.sqrt (B.w (m - j) t x) * Real.sqrt
      (B.w m t x) =
        B.c * ((Real.sqrt (B.w j t x) * Real.sqrt (B.w (m - j) t x)) * Real.sqrt (B.w m t x)) := by
      ring
    rw [hterm_eq]
    have hpair' : Real.sqrt (B.w j t x) * Real.sqrt (B.w (m - j) t x) <=
        C j * C (m - j) * B.K ^ 2 / r := by
      rw [le_div_iff₀ hr_pos]
      calc Real.sqrt (B.w j t x) * Real.sqrt (B.w (m - j) t x) * r
          = r * (Real.sqrt (B.w j t x) * Real.sqrt (B.w (m - j) t x)) := by ring
        _ <= C j * C (m - j) * B.K ^ 2 := hpair
    calc B.c * ((Real.sqrt (B.w j t x) * Real.sqrt (B.w (m - j) t x)) * Real.sqrt (B.w m t x))
        <= B.c * ((C j * C (m - j) * B.K ^ 2 / r) * Real.sqrt (B.w m t x)) := by
          apply mul_le_mul_of_nonneg_left _ B.reactionConstant_nonneg
          exact mul_le_mul_of_nonneg_right hpair' hsqrtwm_nonneg
      _ = B.c * (C j * C (m - j)) * B.K * ((B.K / r) * Real.sqrt (B.w m t x)) := by
          ring
      _ <= B.c * (C j * C (m - j)) * B.K * (1 / 2 * (B.K ^ 2 / t ^ m + B.w m t x)) := by
          apply mul_le_mul_of_nonneg_left hAMGM
          exact mul_nonneg (mul_nonneg B.reactionConstant_nonneg hCmid_nonneg) (le_of_lt B.curvatureBound_pos)
  have hbdry0 :
      B.c * Real.sqrt (B.w 0 t x) * Real.sqrt (B.w (m - 0) t x) * Real.sqrt (B.w m t x) <=
        B.c * B.K * B.w m t x := by
    rw [Nat.sub_zero]
    have hsqm : Real.sqrt (B.w m t x) * Real.sqrt (B.w m t x) = B.w m t x := by
      rw [← Real.sqrt_mul hwm_nonneg, Real.sqrt_mul_self hwm_nonneg]
    calc B.c * Real.sqrt (B.w 0 t x) * Real.sqrt (B.w m t x) * Real.sqrt (B.w m t x)
        = B.c * Real.sqrt (B.w 0 t x) * (Real.sqrt (B.w m t x) * Real.sqrt (B.w m t x)) := by ring
      _ = B.c * Real.sqrt (B.w 0 t x) * B.w m t x := by rw [hsqm]
      _ <= B.c * B.K * B.w m t x := by
          apply mul_le_mul_of_nonneg_right _ hwm_nonneg
          exact mul_le_mul_of_nonneg_left hsqrt_w0 B.reactionConstant_nonneg
  have hbdrym :
      B.c * Real.sqrt (B.w m t x) * Real.sqrt (B.w (m - m) t x) * Real.sqrt (B.w m t x) <=
        B.c * B.K * B.w m t x := by
    rw [Nat.sub_self]
    have hsqm : Real.sqrt (B.w m t x) * Real.sqrt (B.w m t x) = B.w m t x := by
      rw [← Real.sqrt_mul hwm_nonneg, Real.sqrt_mul_self hwm_nonneg]
    calc B.c * Real.sqrt (B.w m t x) * Real.sqrt (B.w 0 t x) * Real.sqrt (B.w m t x)
        = B.c * Real.sqrt (B.w 0 t x) * (Real.sqrt (B.w m t x) * Real.sqrt (B.w m t x)) := by ring
      _ = B.c * Real.sqrt (B.w 0 t x) * B.w m t x := by rw [hsqm]
      _ <= B.c * B.K * B.w m t x := by
          apply mul_le_mul_of_nonneg_right _ hwm_nonneg
          exact mul_le_mul_of_nonneg_left hsqrt_w0 B.reactionConstant_nonneg
  rw [towerReactionSum, sum_range_succ_split _ hm]
  have hmidsum :
      (∑ j ∈ Finset.Ico 1 m,
        B.c * Real.sqrt (B.w j t x) * Real.sqrt (B.w (m - j) t x) * Real.sqrt (B.w m t x)) <=
      (B.c * B.K * (1 / 2 * (B.K ^ 2 / t ^ m + B.w m t x))) *
        ∑ j ∈ Finset.Ico 1 m, C j * C (m - j) := by
    calc (∑ j ∈ Finset.Ico 1 m,
          B.c * Real.sqrt (B.w j t x) * Real.sqrt (B.w (m - j) t x) * Real.sqrt (B.w m t x))
        <= ∑ j ∈ Finset.Ico 1 m,
            B.c * (C j * C (m - j)) * B.K * (1 / 2 * (B.K ^ 2 / t ^ m + B.w m t x)) :=
          Finset.sum_le_sum hmid
      _ = (B.c * B.K * (1 / 2 * (B.K ^ 2 / t ^ m + B.w m t x))) *
            ∑ j ∈ Finset.Ico 1 m, C j * C (m - j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _; ring
  have hStop : towerBarTop B.c C m = 2 * B.c + B.c * (∑ j ∈ Finset.Ico 1 m, C j * C (m - j)) /
    2 := by
    rw [towerBarTop]
  have hKtm_nonneg : 0 <= B.K ^ 2 / t ^ m := by positivity
  rw [hStop]
  set S : Real := ∑ j ∈ Finset.Ico 1 m, C j * C (m - j) with hS
  nlinarith [hbdry0, hbdrym, hmidsum, mul_nonneg (mul_nonneg B.reactionConstant_nonneg (le_of_lt B.curvatureBound_pos)) hKtm_nonneg,
    hwm_nonneg, hKtm_nonneg, B.reactionConstant_nonneg, le_of_lt B.curvatureBound_pos]

def Gcoef (B : Tower (I := I) G) (m i : ℕ) : Real :=
  if i = m then 1 else towerBeta B.c B.α (towerConst B.c B.α) m * towerFactCoeff m i
omit [CompleteSpace E] [T2Space M] [I.Boundaryless] [VectorBundle Real E (TangentSpace I : M -> Type _)] in
theorem Gcoef_nonneg (B : Tower (I := I) G) (m i : ℕ) :
    0 ≤ Gcoef (I := I) B m i := by
  rw [Gcoef]
  split_ifs
  · norm_num
  · exact mul_nonneg (towerBeta_nonneg B.reactionConstant_nonneg B.scale_nonneg m) (towerFactCoeff_nonneg m i)

def Gfun (B : Tower (I := I) G) (m : ℕ) (s : Real) (y : M) : Real :=
  ∑ i ∈ Finset.range (m + 1), Gcoef (I := I) B m i * s ^ i * B.w i s y
omit [CompleteSpace E]
  [T2Space M] [I.Boundaryless] in
theorem Gfun_heatOp (B : Tower (I := I) G) (m : ℕ)
    {t : Real} (hmem : t ∈ Set.Icc 0 B.T) (htpos : 0 < t) (x : M) :
    DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
        (fun _y : M => (0 : TangentSpace I _y)) (Gfun (I := I) B m t) x =
      ∑ i ∈ Finset.range (m + 1),
        (Gcoef (I := I) B m i * t ^ i) *
          DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
            (fun _y : M => (0 : TangentSpace I _y)) (B.w i t) x := by
  have hGfun_eq : (Gfun (I := I) B m t) =
      (fun y : M => ∑ i ∈ Finset.range (m + 1), (Gcoef (I := I) B m i * t ^ i) * B.w i t y) := by
    funext y
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [hGfun_eq]
  simp only [heatOperatorWithDrift_zero_drift, heatOperator_eq_laplacianAt,
    laplacianAt_eq]
  rw [laplacian_finset_sum_at (G.connection t) (G.metric t) (Finset.range (m + 1))
    (f := fun i y => (Gcoef (I := I) B m i * t ^ i) * B.w i t y)
    (fun i _ => Filter.Eventually.of_forall fun y =>
      (B.spatial_differentiable i t hmem htpos y).const_smul
        (Gcoef (I := I) B m i * t ^ i))
    (fun i _ => mdifferentiableAt_gradientFun_const_mul (G.metric t)
      (Gcoef (I := I) B m i * t ^ i)
      (Filter.Eventually.of_forall (fun y => B.spatial_differentiable i t hmem htpos y))
      (B.gradient_differentiable i t hmem htpos x))]
  apply Finset.sum_congr rfl
  intro i _
  exact laplacian_smul_at (G.connection t) (G.metric t)
    (Gcoef (I := I) B m i * t ^ i)
    (Filter.Eventually.of_forall (fun y => B.spatial_differentiable i t hmem htpos y))
    (B.gradient_differentiable i t hmem htpos x)
omit [CompleteSpace E] [T2Space M] [I.Boundaryless] [VectorBundle Real E (TangentSpace I : M -> Type _)] in
theorem Gfun_hasDerivWithin (B : Tower (I := I) G) (m : ℕ)
    {t : Real} (x : M)
    (dvec : ℕ -> Real)
    (hd : ∀ i ∈ Finset.range (m + 1),
      HasDerivWithinAt (fun s : Real => B.w i s x) (dvec i) (Set.Icc 0 B.T) t) :
    HasDerivWithinAt (fun s : Real => Gfun (I := I) B m s x)
      (∑ i ∈ Finset.range (m + 1),
        Gcoef (I := I) B m i * ((i : Real) * t ^ (i - 1) * B.w i t x + t ^ i * dvec i))
      (Set.Icc 0 B.T) t := by
  have hfun : (fun s : Real => Gfun (I := I) B m s x) =
      ∑ i ∈ Finset.range (m + 1), (fun s : Real => Gcoef (I := I) B m i * s ^ i * B.w i s x) := by
    funext s
    rw [Finset.sum_apply]
    rfl
  rw [hfun]
  apply HasDerivWithinAt.sum
  intro i hi
  have hpow : HasDerivWithinAt (fun s : Real => s ^ i) ((i : Real) * t ^ (i - 1)) (Set.Icc 0 B.T)
    t := by
    have h := (hasDerivWithinAt_id t (Set.Icc 0 B.T)).pow i
    have hfun : id ^ i = fun s : Real => s ^ i := by
      funext s
      rfl
    rw [hfun] at h
    simpa only [id_eq, mul_one] using h
  have hprod : HasDerivWithinAt (fun s : Real => s ^ i * B.w i s x)
      ((i : Real) * t ^ (i - 1) * B.w i t x + t ^ i * dvec i) (Set.Icc 0 B.T) t :=
    hpow.mul (hd i hi)
  have := hprod.const_mul (Gcoef (I := I) B m i)
  refine this.congr_of_eventuallyEq ?_ ?_
  · filter_upwards with s using by simp [mul_assoc]
  · simp [mul_assoc]
omit [CompleteSpace E]
  [T2Space M] [I.Boundaryless] in
theorem Gfun_parabolic_eq (B : Tower (I := I) G) (m : ℕ)
    {t : Real} (htmem : t ∈ Set.Icc 0 B.T) (htpos : 0 < t) (x : M)
    (dvec : ℕ -> Real)
    (hd : ∀ i ∈ Finset.range (m + 1),
      HasDerivWithinAt (fun s : Real => B.w i s x) (dvec i) (Set.Icc 0 B.T) t) :
    DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift (I := I) G B.T
        (fun _t x => (0 : TangentSpace I x)) (Gfun (I := I) B m) t x =
      (∑ i ∈ Finset.range (m + 1),
          Gcoef (I := I) B m i * ((i : Real) * t ^ (i - 1) * B.w i t x)) +
        ∑ i ∈ Finset.range (m + 1),
          Gcoef (I := I) B m i * t ^ i * (dvec i - B.wLap i t x) := by
  have htime :
      derivWithin (fun s : Real => Gfun (I := I) B m s x) (Set.Icc 0 B.T) t =
        ∑ i ∈ Finset.range (m + 1),
          Gcoef (I := I) B m i * ((i : Real) * t ^ (i - 1) * B.w i t x + t ^ i * dvec i) := by
    have huniq : UniqueDiffWithinAt Real (Set.Icc 0 B.T) t :=
      (uniqueDiffOn_Icc B.time_pos).uniqueDiffWithinAt htmem
    exact (Gfun_hasDerivWithin (I := I) B m x dvec hd).derivWithin huniq
  rw [DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift_eq, htime]
  rw [Gfun_heatOp (I := I) B m htmem htpos x]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [B.heatOperator_eq i t htmem htpos x]
  ring
omit [CompleteSpace E] [T2Space M] [I.Boundaryless] [VectorBundle Real E (TangentSpace I : M -> Type _)] in
theorem Wterms_nonpos (B : Tower (I := I) G) {m : ℕ} (hm : 1 <= m)
    {t : Real} (htmem : t ∈ Set.Icc 0 B.T) (htpos : 0 < t) (htK : t * B.K <= B.α) (x : M) :
    (∑ i ∈ Finset.range (m + 1),
        Gcoef (I := I) B m i * ((i : Real) * t ^ (i - 1) * B.w i t x)) +
      towerBarTop B.c (towerConst B.c B.α) m * B.K * (t ^ m * B.w m t x) -
        2 * towerBeta B.c B.α (towerConst B.c B.α) m *
          (∑ i ∈ Finset.range m,
            towerFactCoeff m i * t ^ i * B.w (i + 1) t x) <= 0 := by
  classical
  set C : ℕ -> Real := towerConst B.c B.α with hC
  set β : Real := towerBeta B.c B.α C m with hβ
  set bt : Real := towerBarTop B.c C m with hbt
  have hβ_nonneg : 0 <= β := towerBeta_nonneg B.reactionConstant_nonneg B.scale_nonneg m
  have hbt_nonneg : 0 <= bt := towerBarTop_nonneg B.reactionConstant_nonneg B.α m
  have hht : (0 : Real) <= t := le_of_lt htpos
  have hwnn : ∀ i, 0 <= B.w i t x := fun i => B.quantity_nonneg i t htmem x
  have hIcc_eq : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hS1 :
      (∑ i ∈ Finset.range (m + 1),
          Gcoef (I := I) B m i * ((i : Real) * t ^ (i - 1) * B.w i t x)) =
        ∑ k ∈ Finset.Icc 1 m, Gcoef (I := I) B m k * ((k : Real) * t ^ (k - 1) * B.w k t x) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1)]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    rw [hIcc_eq]
  have hS3 :
      (∑ i ∈ Finset.range m, towerFactCoeff m i * t ^ i * B.w (i + 1) t x) =
        ∑ k ∈ Finset.Icc 1 m, towerFactCoeff m (k - 1) * t ^ (k - 1) * B.w k t x := by
    rw [← hIcc_eq, Finset.sum_Ico_eq_sum_range]
    rw [show m + 1 - 1 = m from by omega]
    apply Finset.sum_congr rfl
    intro i _
    rw [show 1 + i - 1 = i from by omega, show 1 + i = i + 1 from by omega]
  rw [hS1, hS3]
  have hcombine :
      (∑ k ∈ Finset.Icc 1 m, Gcoef (I := I) B m k * ((k : Real) * t ^ (k - 1) * B.w k t x)) -
        2 * β * (∑ k ∈ Finset.Icc 1 m, towerFactCoeff m (k - 1) * t ^ (k - 1) * B.w k t x) =
      ∑ k ∈ Finset.Icc 1 m,
        (Gcoef (I := I) B m k * ((k : Real) * t ^ (k - 1) * B.w k t x) -
          2 * β * (towerFactCoeff m (k - 1) * t ^ (k - 1) * B.w k t x)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [show (∑ k ∈ Finset.Icc 1 m, Gcoef (I := I) B m k * ((k : Real) * t ^ (k - 1) * B.w k t x)) +
        bt * B.K * (t ^ m * B.w m t x) -
        2 * β * (∑ k ∈ Finset.Icc 1 m, towerFactCoeff m (k - 1) * t ^ (k - 1) * B.w k t x) =
      ((∑ k ∈ Finset.Icc 1 m, Gcoef (I := I) B m k * ((k : Real) * t ^ (k - 1) * B.w k t x)) -
        2 * β * (∑ k ∈ Finset.Icc 1 m, towerFactCoeff m (k - 1) * t ^ (k - 1) * B.w k t x)) +
        bt * B.K * (t ^ m * B.w m t x) from by ring]
  rw [hcombine]
  have hmIcc : m ∈ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
  rw [← Finset.sum_erase_add _ _ hmIcc]
  have ham : towerFactCoeff m (m - 1) = 1 := by
    rw [towerFactCoeff]
    rw [div_self (by exact_mod_cast (Nat.factorial_pos (m - 1)).ne')]
  have hGm : Gcoef (I := I) B m m = 1 := by rw [Gcoef]; simp
  have hmid : ∀ k ∈ (Finset.Icc 1 m).erase m,
      Gcoef (I := I) B m k * ((k : Real) * t ^ (k - 1) * B.w k t x) -
        2 * β * (towerFactCoeff m (k - 1) * t ^ (k - 1) * B.w k t x) <= 0 := by
    intro k hk
    have hkne : k ≠ m := Finset.ne_of_mem_erase hk
    have hkmem : k ∈ Finset.Icc 1 m := Finset.mem_of_mem_erase hk
    simp only [Finset.mem_Icc] at hkmem
    have hkm : k < m := by omega
    have hk1 : 1 <= k := hkmem.1
    have hGk : Gcoef (I := I) B m k = β * towerFactCoeff m k := by
      rw [Gcoef, ite_eq_right (by omega : ¬ k = m)]
    rw [hGk]
    have hfac : (k : Real) * towerFactCoeff m k = towerFactCoeff m (k - 1) :=
      nat_mul_towerFactCoeff m hk1
    have hcoef :
        β * towerFactCoeff m k * ((k : Real) * t ^ (k - 1) * B.w k t x) -
          2 * β * (towerFactCoeff m (k - 1) * t ^ (k - 1) * B.w k t x) =
        (- β * towerFactCoeff m (k - 1)) * (t ^ (k - 1) * B.w k t x) := by
      have : β * towerFactCoeff m k * ((k : Real) * t ^ (k - 1) * B.w k t x) =
          β * ((k : Real) * towerFactCoeff m k) * (t ^ (k - 1) * B.w k t x) := by ring
      rw [this, hfac]; ring
    rw [hcoef]
    apply mul_nonpos_of_nonpos_of_nonneg
    · have := towerFactCoeff_nonneg m (k - 1)
      nlinarith [hβ_nonneg, this]
    · exact mul_nonneg (pow_nonneg hht (k - 1)) (hwnn k)
  have hmidsum :
      (∑ k ∈ (Finset.Icc 1 m).erase m,
        (Gcoef (I := I) B m k * ((k : Real) * t ^ (k - 1) * B.w k t x) -
          2 * β * (towerFactCoeff m (k - 1) * t ^ (k - 1) * B.w k t x))) <= 0 :=
    Finset.sum_nonpos hmid
  have htop :
      (Gcoef (I := I) B m m * ((m : Real) * t ^ (m - 1) * B.w m t x) -
        2 * β * (towerFactCoeff m (m - 1) * t ^ (m - 1) * B.w m t x)) +
        bt * B.K * (t ^ m * B.w m t x) <= 0 := by
    rw [hGm, ham, one_mul, one_mul]
    have htfac : t ^ m = t * t ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hβeq : β = bt * B.α + (m : Real) := by
      rw [hβ, towerBeta, ← hbt]
    have hwtm_nonneg : 0 <= t ^ (m - 1) * B.w m t x :=
      mul_nonneg (pow_nonneg hht (m - 1)) (hwnn m)
    have hcoef_nonpos : (m : Real) - 2 * β + bt * B.K * t <= 0 := by
      rw [hβeq]
      have hbtKt : bt * (B.K * t) <= bt * B.α := by
        apply mul_le_mul_of_nonneg_left _ hbt_nonneg
        rw [mul_comm]; exact htK
      nlinarith [hbtKt]
    have hrewrite :
        (m : Real) * t ^ (m - 1) * B.w m t x -
          2 * β * (t ^ (m - 1) * B.w m t x) + bt * B.K * (t ^ m * B.w m t x) =
        ((m : Real) - 2 * β + bt * B.K * t) * (t ^ (m - 1) * B.w m t x) := by
      rw [htfac]; ring
    rw [hrewrite]
    exact mul_nonpos_of_nonpos_of_nonneg hcoef_nonpos hwtm_nonneg
  linarith [hmidsum, htop]

omit [CompleteSpace E]
  [T2Space M] [I.Boundaryless] in
theorem Gfun_dissipative (B : Tower (I := I) G)
    {m : ℕ} (hm : 1 ≤ m) {t : Real}
    (htmem : t ∈ Set.Icc 0 B.T) (htpos : 0 < t) (x : M)
    (hIH : ∀ j, j < m →
      t ^ j * B.w j t x ≤ (towerConst B.c B.α j) ^ 2 * B.K ^ 2) :
    DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift (I := I) G B.T
        (fun _t y => (0 : TangentSpace I y)) (Gfun (I := I) B m) t x +
      2 * (t ^ m * B.w (m + 1) t x) ≤
        (towerBarTop B.c (towerConst B.c B.α) m +
          towerBeta B.c B.α (towerConst B.c B.α) m *
            ∑ i ∈ Finset.range m,
              towerFactCoeff m i * towerBarGood B.c (towerConst B.c B.α) i) *
          B.K ^ 3 := by
  classical
  set C : ℕ → Real := towerConst B.c B.α with hC
  set β : Real := towerBeta B.c B.α C m with hβ
  have hβ_nonneg : 0 ≤ β := towerBeta_nonneg B.reactionConstant_nonneg B.scale_nonneg m
  set bt : Real := towerBarTop B.c C m with hbt
  have hht : (0 : Real) ≤ t := le_of_lt htpos
  have htm_pos : 0 < t ^ m := pow_pos htpos m
  have htK : t * B.K ≤ B.α := by
    have htle : t ≤ B.α / B.K := htmem.2.trans B.time_le_scale_div_curvatureBound
    calc
      t * B.K ≤ (B.α / B.K) * B.K :=
        mul_le_mul_of_nonneg_right htle (le_of_lt B.curvatureBound_pos)
      _ = B.α := div_mul_cancel₀ B.α (ne_of_gt B.curvatureBound_pos)
  let τ : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime B.D :=
    ⟨t, B.regular_on_positive_time t htmem htpos⟩
  set dvec : ℕ → Real := fun i => Classical.choose (B.towerHeatBound i τ x) with hdvec
  have hspec : ∀ i : ℕ,
      HasDerivWithinAt (fun r : Real => B.w i r x) (dvec i) B.D.carrier t ∧
      dvec i ≤ B.wLap i t x +
        (-2 * B.w (i + 1) t x + towerReactionSum (M := M) B.w B.c i t x) := by
    intro i
    have h := Classical.choose_spec (B.towerHeatBound i τ x)
    simpa [hdvec, τ] using h
  have hd : ∀ i ∈ Finset.range (m + 1),
      HasDerivWithinAt (fun r : Real => B.w i r x) (dvec i) (Set.Icc 0 B.T) t :=
    fun i _ => (hspec i).1.mono B.time_window_subset
  have hIHle : ∀ k, k < m → ∀ j, j ≤ k →
      t ^ j * B.w j t x ≤ (C j) ^ 2 * B.K ^ 2 :=
    fun k hk j hj => by simpa only [hC] using hIH j (lt_of_le_of_lt hj hk)
  rw [Gfun_parabolic_eq (I := I) B m htmem htpos x dvec hd]
  have hsplit2 :
      (∑ i ∈ Finset.range (m + 1),
          Gcoef (I := I) B m i * t ^ i * (dvec i - B.wLap i t x)) =
        (∑ i ∈ Finset.range m,
          Gcoef (I := I) B m i * t ^ i * (dvec i - B.wLap i t x)) +
          Gcoef (I := I) B m m * t ^ m * (dvec m - B.wLap m t x) :=
    Finset.sum_range_succ _ m
  have hR75 :
      B.wLap m t x +
            (-2 * B.w (m + 1) t x + towerReactionSum (M := M) B.w B.c m t x) -
          B.wLap m t x ≤
        -2 * B.w (m + 1) t x +
          bt * B.K * (B.w m t x + B.K ^ 2 / t ^ m) := by
    have hreact := reactionSum_top_le (I := I) B hm htpos htmem hIH
    rw [← hC, ← hbt] at hreact
    linarith
  have htop_le :
      Gcoef (I := I) B m m * t ^ m * (dvec m - B.wLap m t x) ≤
        -2 * (t ^ m * B.w (m + 1) t x) +
          bt * B.K * (t ^ m * B.w m t x) + bt * B.K ^ 3 := by
    have hPm : dvec m - B.wLap m t x ≤
        -2 * B.w (m + 1) t x +
          bt * B.K * (B.w m t x + B.K ^ 2 / t ^ m) := by
      calc
        dvec m - B.wLap m t x ≤
            (B.wLap m t x +
                (-2 * B.w (m + 1) t x +
                  towerReactionSum (M := M) B.w B.c m t x)) -
              B.wLap m t x := by linarith [(hspec m).2]
        _ ≤ -2 * B.w (m + 1) t x +
              bt * B.K * (B.w m t x + B.K ^ 2 / t ^ m) := hR75
    have hGm : Gcoef (I := I) B m m = 1 := by rw [Gcoef]; simp
    rw [hGm, one_mul]
    calc
      t ^ m * (dvec m - B.wLap m t x) ≤
          t ^ m *
            (-2 * B.w (m + 1) t x +
              bt * B.K * (B.w m t x + B.K ^ 2 / t ^ m)) :=
        mul_le_mul_of_nonneg_left hPm (le_of_lt htm_pos)
      _ = -2 * (t ^ m * B.w (m + 1) t x) +
          bt * B.K * (t ^ m * B.w m t x) + bt * B.K ^ 3 := by
        field_simp
        ring
  have hmid_term : ∀ i ∈ Finset.range m,
      Gcoef (I := I) B m i * t ^ i * (dvec i - B.wLap i t x) ≤
        β * towerFactCoeff m i * (-2 * (t ^ i * B.w (i + 1) t x)) +
          β * towerFactCoeff m i * towerBarGood B.c C i * B.K ^ 3 := by
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have hGi : Gcoef (I := I) B m i = β * towerFactCoeff m i := by
      rw [Gcoef, ite_eq_right (by omega : ¬ i = m)]
    have hR76 := tpow_mul_reactionSum_le (I := I) B i htpos (fun j hj =>
      hIHle i him j hj)
    rw [← hC] at hR76
    have hPi : dvec i - B.wLap i t x ≤
        -2 * B.w (i + 1) t x + towerReactionSum (M := M) B.w B.c i t x := by
      linarith [(hspec i).2]
    have hcoef_nonneg : 0 ≤ β * towerFactCoeff m i :=
      mul_nonneg hβ_nonneg (towerFactCoeff_nonneg _ _)
    have hti_nonneg : (0 : Real) ≤ t ^ i := pow_nonneg hht i
    rw [hGi]
    calc
      β * towerFactCoeff m i * t ^ i * (dvec i - B.wLap i t x) =
          (β * towerFactCoeff m i) * (t ^ i * (dvec i - B.wLap i t x)) := by ring
      _ ≤ (β * towerFactCoeff m i) *
            (t ^ i *
              (-2 * B.w (i + 1) t x + towerReactionSum (M := M) B.w B.c i t x)) := by
        apply mul_le_mul_of_nonneg_left _ hcoef_nonneg
        exact mul_le_mul_of_nonneg_left hPi hti_nonneg
      _ = (β * towerFactCoeff m i) * (-2 * (t ^ i * B.w (i + 1) t x)) +
          (β * towerFactCoeff m i) *
            (t ^ i * towerReactionSum (M := M) B.w B.c i t x) := by ring
      _ ≤ (β * towerFactCoeff m i) * (-2 * (t ^ i * B.w (i + 1) t x)) +
          (β * towerFactCoeff m i) * (towerBarGood B.c C i * B.K ^ 3) := by
        linarith [mul_le_mul_of_nonneg_left hR76 hcoef_nonneg]
      _ = β * towerFactCoeff m i * (-2 * (t ^ i * B.w (i + 1) t x)) +
          β * towerFactCoeff m i * towerBarGood B.c C i * B.K ^ 3 := by ring
  have hmid_le :
      (∑ i ∈ Finset.range m,
        Gcoef (I := I) B m i * t ^ i * (dvec i - B.wLap i t x)) ≤
        -2 * β *
            (∑ i ∈ Finset.range m, towerFactCoeff m i * t ^ i * B.w (i + 1) t x) +
          β * (∑ i ∈ Finset.range m,
            towerFactCoeff m i * towerBarGood B.c C i) * B.K ^ 3 := by
    calc
      (∑ i ∈ Finset.range m,
          Gcoef (I := I) B m i * t ^ i * (dvec i - B.wLap i t x)) ≤
          ∑ i ∈ Finset.range m,
            (β * towerFactCoeff m i * (-2 * (t ^ i * B.w (i + 1) t x)) +
              β * towerFactCoeff m i * towerBarGood B.c C i * B.K ^ 3) :=
        Finset.sum_le_sum hmid_term
      _ = -2 * β *
            (∑ i ∈ Finset.range m, towerFactCoeff m i * t ^ i * B.w (i + 1) t x) +
          β * (∑ i ∈ Finset.range m,
            towerFactCoeff m i * towerBarGood B.c C i) * B.K ^ 3 := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        · rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
  rw [hsplit2]
  have hWnonpos := Wterms_nonpos (I := I) B hm htmem htpos htK x
  rw [← hC, ← hbt, ← hβ] at hWnonpos
  have hforce :
      (bt + β *
          (∑ i ∈ Finset.range m, towerFactCoeff m i * towerBarGood B.c C i)) *
          B.K ^ 3 =
        bt * B.K ^ 3 +
          β * (∑ i ∈ Finset.range m,
            towerFactCoeff m i * towerBarGood B.c C i) * B.K ^ 3 := by
    ring
  rw [hforce]
  linarith [hmid_le, htop_le, hWnonpos]

omit [CompleteSpace E] [T2Space M] in
theorem estimate [CompactSpace M] (B : Tower (I := I) G) :
    ∀ m : ℕ, ∀ t : Real, t ∈ Set.Icc 0 B.T -> 0 < t -> ∀ x : M,
      t ^ m * B.w m t x <= (towerConst B.c B.α m) ^ 2 * B.K ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      intro t htmem htpos x
      simp only [pow_zero, one_mul, towerConst_zero, one_pow]
      exact B.initial_order_bound t htmem x
    · classical
      set C : ℕ -> Real := towerConst B.c B.α with hC
      set β : Real := towerBeta B.c B.α C m with hβ
      have hβ_nonneg : 0 <= β := towerBeta_nonneg B.reactionConstant_nonneg B.scale_nonneg m
      set bt : Real := towerBarTop B.c C m with hbt
      have hbt_nonneg : 0 <= bt := towerBarTop_nonneg B.reactionConstant_nonneg B.α m
      set aBar : Real := β * (Nat.factorial (m - 1) : Real) * B.K ^ 2 with haBar
      set bBar : Real :=
        (bt + β * ∑ i ∈ Finset.range m, towerFactCoeff m i * towerBarGood B.c C i) * B.K ^ 3
        with hbBar
      have htK_slab : ∀ s : Real, s ∈ Set.Icc 0 B.T -> s * B.K <= B.α := by
        intro s hs
        have hsle : s <= B.α / B.K := le_trans hs.2 B.time_le_scale_div_curvatureBound
        calc s * B.K <= (B.α / B.K) * B.K := mul_le_mul_of_nonneg_right hsle (le_of_lt B.curvatureBound_pos)
          _ = B.α := div_mul_cancel₀ B.α (ne_of_gt B.curvatureBound_pos)
      have hsub : ∀ s : Real, s ∈ Set.Icc 0 B.T -> 0 < s -> ∀ y : M,
          DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift (I := I) G B.T
            (fun _t x => (0 : TangentSpace I x)) (Gfun (I := I) B m) s y <= bBar := by
        intro s hsmem hspos y
        have hdiss := Gfun_dissipative (I := I) B hmpos hsmem hspos y
          (fun j hj => by simpa [hC] using IH j hj s hsmem hspos y)
        rw [← hC, ← hbt, ← hβ] at hdiss
        have hnext : 0 <= s ^ m * B.w (m + 1) s y :=
          mul_nonneg (pow_nonneg (le_of_lt hspos) m)
            (B.quantity_nonneg (m + 1) s hsmem y)
        rw [hbBar]
        linarith
      have hGspace : ∀ s : Real, s ∈ Set.Icc 0 B.T -> 0 < s -> ∀ y : M,
          MDifferentiableAt I 𝓘(Real, Real) (Gfun (I := I) B m s) y := by
        intro s hsmem hspos y
        have heq : (Gfun (I := I) B m s) =
            (fun z : M => ∑ i ∈ Finset.range (m + 1), (Gcoef (I := I) B m i * s ^ i) * B.w i s
              z) := by
          funext z; rw [Gfun]
        rw [heq]
        rw [show (fun z : M => ∑ i ∈ Finset.range (m + 1),
            (Gcoef (I := I) B m i * s ^ i) * B.w i s z) =
            ∑ i ∈ Finset.range (m + 1), (Gcoef (I := I) B m i * s ^ i) • B.w i s by
          funext z
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
        exact MDifferentiableAt.sum (fun i _ =>
          (B.spatial_differentiable i s hsmem hspos y).const_smul
            (Gcoef (I := I) B m i * s ^ i))
      have hGgrad : ∀ s : Real, s ∈ Set.Icc 0 B.T -> 0 < s -> ∀ y : M,
          MDiffAt (T% fun z : M =>
            DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric s)
              (Gfun (I := I) B m s) z) y := by
        intro s hsmem hspos y
        have heq : (Gfun (I := I) B m s) =
            (fun z : M => ∑ i ∈ Finset.range (m + 1), (Gcoef (I := I) B m i * s ^ i) * B.w i s
              z) := by
          funext z; rw [Gfun]
        rw [heq]
        refine mdifferentiableAt_gradientFun_finset_sum (G.metric s)
          (Finset.range (m + 1))
          (fun i z => (Gcoef (I := I) B m i * s ^ i) * B.w i s z) y ?_ ?_
        · intro i _
          exact Filter.Eventually.of_forall fun z =>
            (B.spatial_differentiable i s hsmem hspos z).const_smul
              (Gcoef (I := I) B m i * s ^ i)
        · intro i _
          exact mdifferentiableAt_gradientFun_const_mul (G.metric s)
            (Gcoef (I := I) B m i * s ^ i)
            (Filter.Eventually.of_forall (fun z => B.spatial_differentiable i s hsmem hspos z))
            (B.gradient_differentiable i s hsmem hspos y)
      have hGtime : ∀ s : Real, s ∈ Set.Icc 0 B.T -> 0 < s -> ∀ y : M,
          DifferentiableWithinAt Real (fun r : Real => Gfun (I := I) B m r y) (Set.Icc 0 B.T)
            s := by
        intro s hsmem hspos y
        let τ : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime B.D :=
          ⟨s, B.regular_on_positive_time s hsmem hspos⟩
        set dvec : ℕ -> Real := fun i => Classical.choose (B.towerHeatBound i τ y) with hdvec
        have hd : ∀ i ∈ Finset.range (m + 1),
            HasDerivWithinAt (fun r : Real => B.w i r y) (dvec i) (Set.Icc 0 B.T) s := by
          intro i _
          have := (Classical.choose_spec (B.towerHeatBound i τ y)).1
          exact (by simpa [hdvec, τ] using this : HasDerivWithinAt (fun r : Real => B.w i r y)
                      (dvec i) B.D.carrier s).mono B.time_window_subset
        exact (Gfun_hasDerivWithin (I := I) B m y dvec hd).differentiableWithinAt
      have hGcont : ContinuousOn
          (fun p : Real × M =>
            (aBar + bBar * p.1) - Gfun (I := I) B m p.1 p.2)
          (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) B.T) := by
        apply ContinuousOn.sub
        · exact (continuous_const.add (continuous_const.mul continuous_fst)).continuousOn
        · have heq : (fun p : Real × M => Gfun (I := I) B m p.1 p.2) =
              (fun p : Real × M =>
                ∑ i ∈ Finset.range (m + 1),
                  Gcoef (I := I) B m i * p.1 ^ i * B.w i p.1 p.2) := by
            funext p; rw [Gfun]
          rw [heq]
          apply continuousOn_finsetSum
          intro i _
          apply ContinuousOn.mul
          · exact ((continuous_const.mul (continuous_fst.pow i)).continuousOn)
          · exact B.continuous i
      have hPartA : ∀ s : Real, s ∈ Set.Icc 0 B.T -> ∀ y : M,
          Gfun (I := I) B m s y <= aBar + bBar * s := by
        apply scalar_subsolution_affine_bound (I := I) G B.T
          (fun _t x => (0 : TangentSpace I x)) (Gfun (I := I) B m) aBar bBar hGcont
          (fun s hs hsp y => hGtime s hs hsp y)
          (fun s hs hsp y => hGspace s hs hsp y)
          (fun s hs hsp y => hGgrad s hs hsp y)
        · intro y
          have h0 : Gfun (I := I) B m 0 y =
              Gcoef (I := I) B m 0 * B.w 0 0 y := by
            rw [Gfun]
            rw [Finset.sum_eq_single 0]
            · simp
            · intro i _ hi0
              rcases Nat.eq_zero_or_pos i with h | h
              · exact absurd h hi0
              · simp [zero_pow (by omega : i ≠ 0)]
            · intro h; simp at h
          rw [h0, haBar]
          have hGc0 : Gcoef (I := I) B m 0 = β * (Nat.factorial (m - 1) : Real) := by
            rw [Gcoef, ite_eq_right (by omega : ¬ (0 : ℕ) = m), towerFactCoeff]
            rw [Nat.factorial_zero, Nat.cast_one, div_one, ← hC, ← hβ]
          rw [hGc0]
          have h0mem : (0 : Real) ∈ Set.Icc 0 B.T := ⟨le_rfl, le_of_lt B.time_pos⟩
          have hw00 : B.w 0 0 y <= B.K ^ 2 := B.initial_order_bound 0 h0mem y
          have hcoef_nn : 0 <= β * (Nat.factorial (m - 1) : Real) := by positivity
          calc β * (Nat.factorial (m - 1) : Real) * B.w 0 0 y
              <= β * (Nat.factorial (m - 1) : Real) * B.K ^ 2 :=
                mul_le_mul_of_nonneg_left hw00 hcoef_nn
            _ = β * (Nat.factorial (m - 1) : Real) * B.K ^ 2 := rfl
        · exact hsub
      intro t htmem htpos x
      have hwm_le_G : t ^ m * B.w m t x <= Gfun (I := I) B m t x := by
        rw [Gfun]
        have hmem' : m ∈ Finset.range (m + 1) := by simp
        rw [← Finset.sum_erase_add _ _ hmem']
        have hGm : Gcoef (I := I) B m m * t ^ m * B.w m t x = t ^ m * B.w m t x := by
          rw [Gcoef]; simp
        rw [hGm]
        have hrest : 0 <= ∑ i ∈ (Finset.range (m + 1)).erase m,
            Gcoef (I := I) B m i * t ^ i * B.w i t x := by
          apply Finset.sum_nonneg
          intro i hi
          have him : i ∈ Finset.range (m + 1) := Finset.mem_of_mem_erase hi
          have hine : i ≠ m := Finset.ne_of_mem_erase hi
          have hGci : 0 <= Gcoef (I := I) B m i := by
            rw [Gcoef, ite_eq_right hine]
            exact mul_nonneg hβ_nonneg (towerFactCoeff_nonneg _ _)
          have : 0 <= t ^ i := pow_nonneg (le_of_lt htpos) i
          have : 0 <= B.w i t x := B.quantity_nonneg i t htmem x
          positivity
        linarith
      have hfinal : aBar + bBar * t <= towerConstSq B.c B.α m * B.K ^ 2 := by
        rw [towerConstSq_pos B.c B.α hmpos, haBar, hbBar, ← hβ, ← hC, ← hbt]
        have htK : t * B.K <= B.α := htK_slab t htmem
        have hbBarnn : 0 <= (bt + β * ∑ i ∈ Finset.range m, towerFactCoeff m i * towerBarGood B.c C
          i) := by
          have hsum : 0 <= ∑ i ∈ Finset.range m, towerFactCoeff m i * towerBarGood B.c C i := by
            apply Finset.sum_nonneg; intro i _
            exact mul_nonneg (towerFactCoeff_nonneg _ _) (towerBarGood_nonneg B.reactionConstant_nonneg B.α i)
          positivity
        have hKnn : (0 : Real) <= B.K ^ 2 := by positivity
        nlinarith [hbBarnn, hKnn, htK, mul_nonneg hbBarnn hKnn]
      have hGle : Gfun (I := I) B m t x <= aBar + bBar * t := hPartA t htmem x
      rw [towerConst_sq B.reactionConstant_nonneg B.scale_nonneg]
      linarith [hwm_le_G, hGle, hfinal]
omit [CompleteSpace E] [T2Space M] in
theorem estimate_div [CompactSpace M] (B : Tower (I := I) G)
    (m : ℕ) {t : Real} (htmem : t ∈ Set.Icc 0 B.T) (htpos : 0 < t) (x : M) :
    B.w m t x <= (towerConst B.c B.α m) ^ 2 * B.K ^ 2 / t ^ m := by
  rw [le_div_iff₀ (pow_pos htpos m)]
  calc B.w m t x * t ^ m = t ^ m * B.w m t x := by ring
    _ <= (towerConst B.c B.α m) ^ 2 * B.K ^ 2 := B.estimate m t htmem htpos x


end Tower

variable [I.Boundaryless]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]
variable [CompactSpace M]

omit [CompleteSpace E] [T2Space M] in
theorem le_towerConst_sq_mul_sq_div_pow
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    {w wLap : Nat -> Real -> M -> Real}
    (levelC : Nat -> Real)
    (K aScale T : Real)
    (hT : 0 < T) (hK : 0 < K) (haScale : 0 <= aScale)
    (hslab : Set.Icc 0 T ⊆ D.carrier)
    (hregular : forall t : Real, t ∈ Set.Icc 0 T -> 0 < t -> t ∈ D.regular)
    (hw_nonneg : forall k : Nat, forall t : Real, forall x : M, 0 <= w k t x)
    (hw0_bound : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M,
      w 0 t x <= K ^ 2)
    (hTK : T <= aScale / K)
    (hheat : forall k : Nat, TowerHeatBoundOn (D := D) w wLap (levelC k) k)
    (hLap : forall k : Nat, forall t : Real, t ∈ Set.Icc 0 T -> 0 < t -> forall x : M,
      DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
        (fun _y : M => (0 : TangentSpace I _y)) (w k t) x = wLap k t x)
    (hw_cont : forall k : Nat, ContinuousOn (fun p : Real × M => w k p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T))
    (hw_space : forall k : Nat, forall t : Real, t ∈ Set.Icc 0 T -> 0 < t -> forall y : M,
      MDifferentiableAt I (modelWithCornersSelf Real Real) (w k t) y)
    (hw_grad : forall k : Nat, forall t : Real, t ∈ Set.Icc 0 T -> 0 < t -> forall x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (w k t) y) x)
    (m : Nat) (c : Real) (hc : 0 <= c)
    (hlevelC : forall k : Nat, k <= m -> levelC k <= c)
    {t : Real} (htmem : t ∈ Set.Icc 0 T) (htpos : 0 < t) (x : M) :
    w m t x <= (towerConst c aScale m) ^ 2 * K ^ 2 / t ^ m := by
  classical
  let w' : Nat -> Real -> M -> Real := fun k =>
    if k <= m then w k else fun _ _ => 0
  let wLap' : Nat -> Real -> M -> Real := fun k =>
    if k <= m then wLap k else fun _ _ => 0
  have hw'_le : forall k : Nat, k <= m -> w' k = w k := by
    intro k hk
    simp only [w', ite_eq_left hk]
  have hw'_gt : forall k : Nat, ¬ k <= m -> w' k = fun _ _ => 0 := by
    intro k hk
    simp only [w', ite_eq_right hk]
  have hwLap'_le : forall k : Nat, k <= m -> wLap' k = wLap k := by
    intro k hk
    simp only [wLap', ite_eq_left hk]
  have hwLap'_gt : forall k : Nat, ¬ k <= m -> wLap' k = fun _ _ => 0 := by
    intro k hk
    simp only [wLap', ite_eq_right hk]
  have hw'_val_le : forall k : Nat, k <= m -> forall s : Real, forall y : M,
      w' k s y = w k s y := by
    intro k hk s y
    rw [hw'_le k hk]
  have hw'_val_gt : forall k : Nat, ¬ k <= m -> forall s : Real, forall y : M,
      w' k s y = 0 := by
    intro k hk s y
    rw [hw'_gt k hk]
  have hwLap'_val_le : forall k : Nat, k <= m -> forall s : Real, forall y : M,
      wLap' k s y = wLap k s y := by
    intro k hk s y
    rw [hwLap'_le k hk]
  have hwLap'_val_gt : forall k : Nat, ¬ k <= m -> forall s : Real, forall y : M,
      wLap' k s y = 0 := by
    intro k hk s y
    rw [hwLap'_gt k hk]
  have hw'_nonneg : forall k : Nat, forall s : Real, forall y : M, 0 <= w' k s y := by
    intro k s y
    by_cases hk : k <= m
    · rw [hw'_val_le k hk]
      exact hw_nonneg k s y
    · rw [hw'_val_gt k hk]
  have hreact_eq : forall k : Nat, k <= m -> forall s : Real, forall y : M,
      towerReactionSum (M := M) w' c k s y = towerReactionSum (M := M) w c k s y := by
    intro k hk s y
    unfold towerReactionSum
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have hjk : j <= k := by omega
    have hj_le : j <= m := le_trans hjk hk
    have hkj_le : k - j <= m := le_trans (Nat.sub_le k j) hk
    rw [hw'_val_le j hj_le, hw'_val_le (k - j) hkj_le, hw'_val_le k hk]
  let B : Tower (I := I) G :=
    { D := D
      w := w'
      wLap := wLap'
      c := c
      K := K
      α := aScale
      T := T
      time_pos := hT
      reactionConstant_nonneg := hc
      curvatureBound_pos := hK
      scale_nonneg := haScale
      time_window_subset := hslab
      regular_on_positive_time := hregular
      quantity_nonneg := by
        intro k s _hs y
        exact hw'_nonneg k s y
      initial_order_bound := by
        intro s hs y
        rw [hw'_val_le 0 (Nat.zero_le m)]
        exact hw0_bound s hs y
      time_le_scale_div_curvatureBound := hTK
      towerHeatBound := by
        intro k tau y
        rcases lt_trichotomy k m with hlt | heq | hgt
        · have hk_le : k <= m := le_of_lt hlt
          have hk1_le : k + 1 <= m := hlt
          obtain ⟨d, hderiv, hle⟩ := hheat k tau y
          refine ⟨d, ?_, ?_⟩
          · have hfun : (fun s : Real => w' k s y) = (fun s : Real => w k s y) := by
              funext s
              rw [hw'_val_le k hk_le]
            rw [hfun]
            exact hderiv
          · rw [hwLap'_val_le k hk_le, hw'_val_le (k + 1) hk1_le,
              hreact_eq k hk_le]
            have hmono : towerReactionSum (M := M) w (levelC k) k (tau : Real) y <=
                towerReactionSum (M := M) w c k (tau : Real) y :=
              towerReactionSum_mono_const w (hlevelC k hk_le) k (tau : Real) y
            linarith
        · subst heq
          have hk_le : k <= k := le_rfl
          have hk1_gt : ¬ k + 1 <= k := by omega
          obtain ⟨d, hderiv, hle⟩ := hheat k tau y
          refine ⟨d, ?_, ?_⟩
          · have hfun : (fun s : Real => w' k s y) = (fun s : Real => w k s y) := by
              funext s
              rw [hw'_val_le k hk_le]
            rw [hfun]
            exact hderiv
          · rw [hwLap'_val_le k hk_le, hw'_val_gt (k + 1) hk1_gt,
              hreact_eq k hk_le]
            have hmono : towerReactionSum (M := M) w (levelC k) k (tau : Real) y <=
                towerReactionSum (M := M) w c k (tau : Real) y :=
              towerReactionSum_mono_const w (hlevelC k hk_le) k (tau : Real) y
            have hnn : 0 <= w (k + 1) (tau : Real) y := hw_nonneg (k + 1) (tau : Real) y
            nlinarith
        · have hk_gt : ¬ k <= m := by omega
          have hk1_gt : ¬ k + 1 <= m := by omega
          refine ⟨0, ?_, ?_⟩
          · have hfun : (fun s : Real => w' k s y) = (fun _s : Real => (0 : Real)) := by
              funext s
              rw [hw'_val_gt k hk_gt]
            rw [hfun]
            exact hasDerivWithinAt_const _ _ _
          · rw [hwLap'_val_gt k hk_gt, hw'_val_gt (k + 1) hk1_gt]
            have hreact0 : towerReactionSum (M := M) w' c k (tau : Real) y = 0 := by
              unfold towerReactionSum
              apply Finset.sum_eq_zero
              intro j _
              rw [hw'_val_gt k hk_gt]
              simp
            rw [hreact0]
            norm_num
      heatOperator_eq := by
        intro k s hs hspos y
        by_cases hk : k <= m
        · have hfun : w' k s = w k s := by
            funext z
            rw [hw'_val_le k hk]
          rw [hwLap'_val_le k hk, hfun]
          exact hLap k s hs hspos y
        · have hfun : w' k s = fun _z : M => (0 : Real) := by
            funext z
            rw [hw'_val_gt k hk]
          rw [hwLap'_val_gt k hk, hfun]
          rw [DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift_zero_drift,
            DifferentialGeometry.Geometry.Curvature.heatOperator_eq_laplacianAt,
            DifferentialGeometry.Geometry.Curvature.laplacianAt_eq]
          exact DifferentialGeometry.Geometry.Operator.laplacian_const
            (I := I) (G.connection s) (G.metric s) 0 y
      continuous := by
        intro k
        by_cases hk : k <= m
        · have hfun : (fun p : Real × M => w' k p.1 p.2) =
              (fun p : Real × M => w k p.1 p.2) := by
            funext p
            rw [hw'_val_le k hk]
          rw [hfun]
          exact hw_cont k
        · have hfun : (fun p : Real × M => w' k p.1 p.2) =
              (fun _p : Real × M => (0 : Real)) := by
            funext p
            rw [hw'_val_gt k hk]
          rw [hfun]
          exact continuousOn_const
      spatial_differentiable := by
        intro k s hs hspos y
        by_cases hk : k <= m
        · have hfun : w' k s = w k s := by
            funext z
            rw [hw'_val_le k hk]
          rw [hfun]
          exact hw_space k s hs hspos y
        · have hfun : w' k s = fun _z : M => (0 : Real) := by
            funext z
            rw [hw'_val_gt k hk]
          rw [hfun]
          exact mdifferentiableAt_const
      gradient_differentiable := by
        intro k s hs hspos y
        by_cases hk : k <= m
        · have hfun : w' k s = w k s := by
            funext z
            rw [hw'_val_le k hk]
          simp only [hfun]
          exact hw_grad k s hs hspos y
        · have hfun : w' k s = fun _z : M => (0 : Real) := by
            funext z
            rw [hw'_val_gt k hk]
          simp only [hfun]
          refine (mdifferentiableAt_zeroSection (𝕜 := Real) (F := E)
            (E := (TangentSpace I : M -> Type _)) (x := y)).congr_of_eventuallyEq ?_
          filter_upwards with z
          exact congrArg (fun v => (⟨z, v⟩ : TotalSpace E (TangentSpace I)))
            (DifferentialGeometry.Geometry.Operator.gradientFun_const (I := I) (G.metric s) 0 z) }
  have hkey : B.w m t x <= (towerConst B.c B.α m) ^ 2 * B.K ^ 2 / t ^ m :=
    B.estimate_div m htmem htpos x
  simp only [B] at hkey
  rw [hw'_val_le m le_rfl t x] at hkey
  exact hkey

end DifferentialGeometry.Analysis.Parabolic.BernsteinTower
end
section

open DifferentialGeometry.Analysis.Parabolic (towerReactionSum TowerHeatBoundOn towerReactionSum_mono_const)

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [T2Space M]
variable [I.Boundaryless] [CompactSpace M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

namespace BernsteinTower

omit [CompleteSpace E] [T2Space M] in
theorem _root_.DifferentialGeometry.Analysis.Parabolic.BernsteinTower.Tower.estimate_of_heat
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    {w wLap : Nat -> Real -> M -> Real}
    (levelC : Nat -> Real)
    (K aScale T : Real)
    (hT : 0 < T) (hK : 0 < K) (haScale : 0 <= aScale)
    (hslab : Set.Icc 0 T ⊆ D.carrier)
    (hregular : forall t : Real, t ∈ Set.Icc 0 T -> 0 < t -> t ∈ D.regular)
    (hw_nonneg : forall k : Nat, forall t : Real, forall x : M, 0 <= w k t x)
    (hw0_bound : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M,
      w 0 t x <= K ^ 2)
    (hTK : T <= aScale / K)
    (hheat : forall k : Nat, TowerHeatBoundOn (D := D) w wLap (levelC k) k)
    (hLap : forall k : Nat, forall t : Real, t ∈ Set.Icc 0 T -> 0 < t -> forall x : M,
      DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
        (fun _y : M => (0 : TangentSpace I _y)) (w k t) x = wLap k t x)
    (hw_cont : forall k : Nat, ContinuousOn (fun p : Real × M => w k p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T))
    (hw_space : forall k : Nat, forall t : Real, t ∈ Set.Icc 0 T -> 0 < t -> forall y : M,
      MDifferentiableAt I (modelWithCornersSelf Real Real) (w k t) y)
    (hw_grad : forall k : Nat, forall t : Real, t ∈ Set.Icc 0 T -> 0 < t -> forall x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (w k t) y) x)
    (m : Nat) (c : Real) (hc : 0 <= c)
    (hlevelC : forall k : Nat, k <= m -> levelC k <= c)
    {t : Real} (htmem : t ∈ Set.Icc 0 T) (htpos : 0 < t) (x : M) :
    w m t x <= (Analysis.Parabolic.BernsteinTower.towerConst c aScale m) ^ 2 * K ^ 2 / t ^ m := by
  classical
  let w' : Nat -> Real -> M -> Real := fun k =>
    if k <= m then w k else fun _ _ => 0
  let wLap' : Nat -> Real -> M -> Real := fun k =>
    if k <= m then wLap k else fun _ _ => 0
  have hw'_le : forall k : Nat, k <= m -> w' k = w k := by
    intro k hk
    simp only [w', ite_eq_left hk]
  have hw'_gt : forall k : Nat, ¬ k <= m -> w' k = fun _ _ => 0 := by
    intro k hk
    simp only [w', ite_eq_right hk]
  have hwLap'_le : forall k : Nat, k <= m -> wLap' k = wLap k := by
    intro k hk
    simp only [wLap', ite_eq_left hk]
  have hwLap'_gt : forall k : Nat, ¬ k <= m -> wLap' k = fun _ _ => 0 := by
    intro k hk
    simp only [wLap', ite_eq_right hk]
  have hw'_val_le : forall k : Nat, k <= m -> forall s : Real, forall y : M,
      w' k s y = w k s y := by
    intro k hk s y
    rw [hw'_le k hk]
  have hw'_val_gt : forall k : Nat, ¬ k <= m -> forall s : Real, forall y : M,
      w' k s y = 0 := by
    intro k hk s y
    rw [hw'_gt k hk]
  have hwLap'_val_le : forall k : Nat, k <= m -> forall s : Real, forall y : M,
      wLap' k s y = wLap k s y := by
    intro k hk s y
    rw [hwLap'_le k hk]
  have hwLap'_val_gt : forall k : Nat, ¬ k <= m -> forall s : Real, forall y : M,
      wLap' k s y = 0 := by
    intro k hk s y
    rw [hwLap'_gt k hk]
  have hw'_nonneg : forall k : Nat, forall s : Real, forall y : M, 0 <= w' k s y := by
    intro k s y
    by_cases hk : k <= m
    · rw [hw'_val_le k hk]
      exact hw_nonneg k s y
    · rw [hw'_val_gt k hk]
  have hreact_eq : forall k : Nat, k <= m -> forall s : Real, forall y : M,
      towerReactionSum (M := M) w' c k s y = towerReactionSum (M := M) w c k s y := by
    intro k hk s y
    unfold towerReactionSum
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have hjk : j <= k := by omega
    have hj_le : j <= m := le_trans hjk hk
    have hkj_le : k - j <= m := le_trans (Nat.sub_le k j) hk
    rw [hw'_val_le j hj_le, hw'_val_le (k - j) hkj_le, hw'_val_le k hk]
  let B : Analysis.Parabolic.BernsteinTower.Tower (I := I) G :=
    { D := D
      w := w'
      wLap := wLap'
      c := c
      K := K
      α := aScale
      T := T
      time_pos := hT
      reactionConstant_nonneg := hc
      curvatureBound_pos := hK
      scale_nonneg := haScale
      time_window_subset := hslab
      regular_on_positive_time := hregular
      quantity_nonneg := by
        intro k s _hs y
        exact hw'_nonneg k s y
      initial_order_bound := by
        intro s hs y
        rw [hw'_val_le 0 (Nat.zero_le m)]
        exact hw0_bound s hs y
      time_le_scale_div_curvatureBound := hTK
      towerHeatBound := by
        intro k tau y
        rcases lt_trichotomy k m with hlt | heq | hgt
        · have hk_le : k <= m := le_of_lt hlt
          have hk1_le : k + 1 <= m := hlt
          obtain ⟨d, hderiv, hle⟩ := hheat k tau y
          refine ⟨d, ?_, ?_⟩
          · have hfun : (fun s : Real => w' k s y) = (fun s : Real => w k s y) := by
              funext s
              rw [hw'_val_le k hk_le]
            rw [hfun]
            exact hderiv
          · rw [hwLap'_val_le k hk_le, hw'_val_le (k + 1) hk1_le,
              hreact_eq k hk_le]
            have hmono : towerReactionSum (M := M) w (levelC k) k (tau : Real) y <=
                towerReactionSum (M := M) w c k (tau : Real) y :=
              towerReactionSum_mono_const w (hlevelC k hk_le) k (tau : Real) y
            linarith
        · subst heq
          have hk_le : k <= k := le_rfl
          have hk1_gt : ¬ k + 1 <= k := by omega
          obtain ⟨d, hderiv, hle⟩ := hheat k tau y
          refine ⟨d, ?_, ?_⟩
          · have hfun : (fun s : Real => w' k s y) = (fun s : Real => w k s y) := by
              funext s
              rw [hw'_val_le k hk_le]
            rw [hfun]
            exact hderiv
          · rw [hwLap'_val_le k hk_le, hw'_val_gt (k + 1) hk1_gt,
              hreact_eq k hk_le]
            have hmono : towerReactionSum (M := M) w (levelC k) k (tau : Real) y <=
                towerReactionSum (M := M) w c k (tau : Real) y :=
              towerReactionSum_mono_const w (hlevelC k hk_le) k (tau : Real) y
            have hnn : 0 <= w (k + 1) (tau : Real) y := hw_nonneg (k + 1) (tau : Real) y
            nlinarith
        · have hk_gt : ¬ k <= m := by omega
          have hk1_gt : ¬ k + 1 <= m := by omega
          refine ⟨0, ?_, ?_⟩
          · have hfun : (fun s : Real => w' k s y) = (fun _s : Real => (0 : Real)) := by
              funext s
              rw [hw'_val_gt k hk_gt]
            rw [hfun]
            exact hasDerivWithinAt_const _ _ _
          · rw [hwLap'_val_gt k hk_gt, hw'_val_gt (k + 1) hk1_gt]
            have hreact0 : towerReactionSum (M := M) w' c k (tau : Real) y = 0 := by
              unfold towerReactionSum
              apply Finset.sum_eq_zero
              intro j _
              rw [hw'_val_gt k hk_gt]
              simp
            rw [hreact0]
            norm_num
      heatOperator_eq := by
        intro k s hs hspos y
        by_cases hk : k <= m
        · have hfun : w' k s = w k s := by
            funext z
            rw [hw'_val_le k hk]
          rw [hwLap'_val_le k hk, hfun]
          exact hLap k s hs hspos y
        · have hfun : w' k s = fun _z : M => (0 : Real) := by
            funext z
            rw [hw'_val_gt k hk]
          rw [hwLap'_val_gt k hk, hfun]
          rw [DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift_zero_drift,
            DifferentialGeometry.Geometry.Curvature.heatOperator_eq_laplacianAt,
            DifferentialGeometry.Geometry.Curvature.laplacianAt_eq]
          exact DifferentialGeometry.Geometry.Operator.laplacian_const
            (I := I) (G.connection s) (G.metric s) 0 y
      continuous := by
        intro k
        by_cases hk : k <= m
        · have hfun : (fun p : Real × M => w' k p.1 p.2) =
              (fun p : Real × M => w k p.1 p.2) := by
            funext p
            rw [hw'_val_le k hk]
          rw [hfun]
          exact hw_cont k
        · have hfun : (fun p : Real × M => w' k p.1 p.2) =
              (fun _p : Real × M => (0 : Real)) := by
            funext p
            rw [hw'_val_gt k hk]
          rw [hfun]
          exact continuousOn_const
      spatial_differentiable := by
        intro k s hs hspos y
        by_cases hk : k <= m
        · have hfun : w' k s = w k s := by
            funext z
            rw [hw'_val_le k hk]
          rw [hfun]
          exact hw_space k s hs hspos y
        · have hfun : w' k s = fun _z : M => (0 : Real) := by
            funext z
            rw [hw'_val_gt k hk]
          rw [hfun]
          exact mdifferentiableAt_const
      gradient_differentiable := by
        intro k s hs hspos y
        by_cases hk : k <= m
        · have hfun : w' k s = w k s := by
            funext z
            rw [hw'_val_le k hk]
          simp only [hfun]
          exact hw_grad k s hs hspos y
        · have hfun : w' k s = fun _z : M => (0 : Real) := by
            funext z
            rw [hw'_val_gt k hk]
          simp only [hfun]
          refine (mdifferentiableAt_zeroSection (𝕜 := Real) (F := E)
            (E := (TangentSpace I : M -> Type _)) (x := y)).congr_of_eventuallyEq ?_
          filter_upwards with z
          exact congrArg (fun v => (⟨z, v⟩ : TotalSpace E (TangentSpace I)))
            (DifferentialGeometry.Geometry.Operator.gradientFun_const (I := I) (G.metric s) 0 z) }
  have hkey : B.w m t x <= (Analysis.Parabolic.BernsteinTower.towerConst B.c B.α m) ^ 2 * B.K ^ 2 / t ^ m :=
    B.estimate_div m htmem htpos x
  simp only [B] at hkey
  rw [hw'_val_le m le_rfl t x] at hkey
  exact hkey

end BernsteinTower

end DifferentialGeometry.Analysis.Parabolic
end
end
