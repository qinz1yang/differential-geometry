module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.Higher
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Components
public import DifferentialGeometry.Analysis.Parabolic.Bernstein.Truncation

@[expose] public section

open DifferentialGeometry.Analysis.Parabolic (towerReactionSum towerReactionSum_mono_const)

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle Set DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [T2Space M]
variable [I.Boundaryless] [CompactSpace M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [DecidableEq Idx] in
theorem towerLevelConst_mono {k m : ℕ} (hkm : k <= m) :
    2 * (Fintype.card Idx : Real) ^ (6 + k) <= 2 * (Fintype.card Idx : Real) ^ (6 + m) := by
  have hcard : (0 : Real) <= (Fintype.card Idx : Real) := by positivity
  have hpow : (Fintype.card Idx : Real) ^ (6 + k) <= (Fintype.card Idx : Real) ^ (6 + m) := by
    rcases Nat.eq_zero_or_pos (Fintype.card Idx) with hc0 | hcpos
    · rw [hc0]
      simp only [Nat.cast_zero]
      rw [zero_pow (by omega : 6 + k ≠ 0), zero_pow (by omega : 6 + m ≠ 0)]
    · have h1 : (1 : Real) <= (Fintype.card Idx : Real) := by
        have : (1 : ℕ) <= Fintype.card Idx := hcpos
        exact_mod_cast this
      exact pow_le_pow_right₀ h1 (by omega)
  linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : Real) <= 2)]

omit [DecidableEq Idx] in
omit [CompleteSpace E] [T2Space M] in
theorem bernsteinShi_solution_estimate
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    {level : (k : ℕ) → Real → M → (Fin (4 + k) → Idx) → Real}
    {star : (k : ℕ) → Real → M → ℕ → (Fin (4 + k) → Idx) → Real}
    {w wLap : ℕ → Real → M → Real}
    (tower : IteratedRmTowerOn (D := D) level star w wLap)
    (K α T : Real)
    (hT : 0 < T) (hK : 0 < K) (hα : 0 <= α)
    (hslab : Set.Icc 0 T ⊆ D.carrier)
    (hregular : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> t ∈ D.regular)
    (hw_nonneg : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M, 0 <= w k t x)
    (hw0_bound : ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M, w 0 t x <= K ^ 2)
    (hTK : T <= α / K)
    (hLap : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
        (fun _y : M => (0 : TangentSpace I _y)) (w k t) x = wLap k t x)
    (hw_cont : ∀ k : ℕ, ContinuousOn (fun p : Real × M => w k p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T))
    (hw_space : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real) (w k t) y)
    (hw_grad : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (w k t) y) x)
    (m : ℕ) {t : Real} (htmem : t ∈ Set.Icc 0 T) (htpos : 0 < t) (x : M) :
    w m t x <=
      (towerConst (2 * (Fintype.card Idx : Real) ^ (6 + m)) α m) ^ 2 * K ^ 2 / t ^ m := by
  classical
  have _mkCongr : _ :=
    (BernsteinTower.mk.congr_simp (E := E) (H := H) (I := I) (M := M) (G := G))
  let c : Real := 2 * (Fintype.card Idx : Real) ^ (6 + m)
  have hc_nonneg : 0 ≤ c := by
    dsimp only [c]
    positivity
  have hlevelC : ∀ k : Nat, k ≤ m → 2 * (Fintype.card Idx : Real) ^ (6 + k) ≤ c := by
    intro k hk
    dsimp only [c]
    exact towerLevelConst_mono (Idx := Idx) hk
  have hw_nonneg_global : ∀ k : Nat, ∀ t : Real, ∀ x : M, 0 ≤ w k t x := by
    intro k t x
    by_cases ht : t ∈ Set.Icc 0 T
    · exact hw_nonneg k t ht x
    · rw [tower.wDef k t x]
      exact compNormSqMulti_nonneg _
  exact DifferentialGeometry.Analysis.Parabolic.BernsteinTower.le_towerConst_sq_mul_sq_div_pow
    (I := I) (M := M) (D := D) G
    (w := w) (wLap := wLap) (levelC := fun k => 2 * (Fintype.card Idx : Real) ^ (6 + k))
    K α T hT hK hα hslab hregular hw_nonneg_global hw0_bound hTK
    (fun k => iteratedRmTower_heatBound tower k) hLap hw_cont hw_space hw_grad
    m c hc_nonneg hlevelC htmem htpos x

@[nolint unusedArguments]
theorem bernsteinShi_solution_estimate._proof_1_2
    (m k j : ℕ) (hj : j < k + 1) : ¬ (j ≤ k) → False := by
  have hm : m = m := rfl
  omega

theorem bernsteinShi_solution_estimate._proof_1_3
    (k : ℕ) : k + 1 ≤ k → False := by
  omega

@[nolint unusedArguments]
theorem bernsteinShi_solution_estimate._proof_1_4
    (m k : ℕ) (hgt : m < k) : k ≤ m → False := by
  omega

@[nolint unusedArguments]
theorem bernsteinShi_solution_estimate._proof_1_5
    (m k : ℕ) (hgt : m < k) : k + 1 ≤ m → False := by
  omega

theorem bernsteinShi_solution_estimate._simp_1_1
    {n m : ℕ} : (m ∈ Finset.range n) = (m < n) := by
  simp

end DifferentialGeometry.RicciFlow
