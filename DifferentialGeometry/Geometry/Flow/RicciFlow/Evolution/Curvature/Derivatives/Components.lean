module

public import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeComponents
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.Basic
public import DifferentialGeometry.Analysis.Parabolic.Bernstein.TowerHeatBound
public import DifferentialGeometry.Analysis.Parabolic.Reaction

@[expose] public section

open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Analysis.Parabolic (towerReactionSum TowerHeatBoundOn)

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Tensor0SBundle
open scoped BigOperators

section ComponentRecursion

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def iteratedRmComp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (frame : Idx → (x : M) → TangentSpace I x)
    (chr : Real → M → Idx → Idx → Idx → Real)
    (base : Real → M → (Fin 4 → Idx) → Real) :
    (k : ℕ) → Real → M → (Fin (4 + k) → Idx) → Real
  | 0 => base
  | (k + 1) => fun t x =>
      covDerivStepComp
        (frameDirectionalDerivatives (I := I) frame
          (fun y : M => iteratedRmComp frame chr base k t y) x)
        (chr t x)
        (iteratedRmComp frame chr base k t x)

omit [DecidableEq Idx] in
@[simp] theorem iteratedRmComp_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (frame : Idx → (x : M) → TangentSpace I x)
    (chr : Real → M → Idx → Idx → Idx → Real)
    (base : Real → M → (Fin 4 → Idx) → Real) :
    iteratedRmComp (I := I) frame chr base 0 = base := rfl

omit [DecidableEq Idx] in
theorem iteratedRmComp_succ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (frame : Idx → (x : M) → TangentSpace I x)
    (chr : Real → M → Idx → Idx → Idx → Real)
    (base : Real → M → (Fin 4 → Idx) → Real) (k : ℕ) (t : Real) (x : M) :
    iteratedRmComp (I := I) frame chr base (k + 1) t x =
      covDerivStepComp
        (frameDirectionalDerivatives (I := I) frame
          (fun y : M => iteratedRmComp (I := I) frame chr base k t y) x)
        (chr t x)
        (iteratedRmComp (I := I) frame chr base k t x) := rfl

end ComponentRecursion

section OrthonormalReduction

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def multiNormRaised {r : ℕ}
    (gInv : Idx → Idx → Real) (A : (Fin r → Idx) → Real) : Real :=
  ∑ m : Fin r → Idx, ∑ n : Fin r → Idx,
    (∏ s : Fin r, gInv (m s) (n s)) * A m * A n

omit [Fintype Idx] in
theorem prod_delta_eq {r : ℕ} (m n : Fin r → Idx) :
    (∏ s : Fin r, (if m s = n s then (1 : Real) else 0)) =
      (if m = n then 1 else 0) := by
  classical
  by_cases h : m = n
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    rw [ite_eq_right hs]

theorem multiNormInFrame_eq_compNormSqMulti {r : ℕ}
    (gInv : Idx → Idx → Real)
    (A : (Fin r → Idx) → Real)
    (horth : ∀ i j : Idx, gInv i j = if i = j then 1 else 0) :
    multiNormRaised (r := r) gInv A = compNormSqMulti A := by
  classical
  unfold multiNormRaised compNormSqMulti
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single m]
  · have hprod : (∏ s : Fin r, gInv (m s) (m s)) = 1 := by
      refine Finset.prod_eq_one fun s _ => ?_
      rw [horth (m s) (m s), ite_eq_left rfl]
    rw [hprod]; ring
  · intro n _ hn
    have hprod : (∏ s : Fin r, gInv (m s) (n s)) = 0 := by
      have : (∏ s : Fin r, gInv (m s) (n s)) =
          ∏ s : Fin r, (if m s = n s then (1 : Real) else 0) := by
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [horth (m s) (n s)]
      rw [this, prod_delta_eq, ite_eq_right (fun h => hn h.symm)]
    rw [hprod]; ring
  · intro h; exact absurd (Finset.mem_univ m) h

end OrthonormalReduction

section TowerHeatInequality

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def towerReactionMulti
    (level : (k : ℕ) → (Fin (4 + k) → Idx) → Real)
    (star : (k : ℕ) → ℕ → (Fin (4 + k) → Idx) → Real)
    (k : ℕ) : Real :=
  nablaRmReactionMulti (level k) (star k)

structure IteratedRmTowerOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (level : (k : ℕ) → Real → M → (Fin (4 + k) → Idx) → Real)
    (star : (k : ℕ) → Real → M → ℕ → (Fin (4 + k) → Idx) → Real)
    (w wLap : ℕ → Real → M → Real) : Prop where
  wDef : ∀ (k : ℕ) (t : Real) (x : M),
    w k t x = compNormSqMulti (level k t x)
  heatEq : ∀ (k : ℕ)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M),
    HasDerivWithinAt (fun s : Real => w k s x)
      (wLap k (t : Real) x +
        (-2 * w (k + 1) (t : Real) x +
          towerReactionMulti (level · (t : Real) x) (star · (t : Real) x) k))
      D.carrier (t : Real)
  starBound : ∀ (k : ℕ) (t : Real) (x : M),
    ∀ j ∈ Finset.range (k + 1), ∀ m : Fin (4 + k) → Idx,
      |star k t x j m| ≤
        (Fintype.card Idx : Real) ^ 2 *
          (Real.sqrt (w j t x) * Real.sqrt (w (k - j) t x))

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [DecidableEq Idx] in
theorem abs_towerReactionMulti_le
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {level : (k : ℕ) → Real → M → (Fin (4 + k) → Idx) → Real}
    {star : (k : ℕ) → Real → M → ℕ → (Fin (4 + k) → Idx) → Real}
    {w wLap : ℕ → Real → M → Real}
    (T : IteratedRmTowerOn (D := D) level star w wLap)
    (k : ℕ) (t : Real) (x : M) :
    |towerReactionMulti (level · t x) (star · t x) k| ≤
      ∑ j ∈ Finset.range (k + 1),
        (2 * (Fintype.card Idx : Real) ^ (6 + k)) *
          Real.sqrt (w j t x) * Real.sqrt (w (k - j) t x) * Real.sqrt (w k t x) := by
  simpa only [towerReactionMulti, nablaRmReactionMulti] using
    DifferentialGeometry.Analysis.Parabolic.abs_starReaction_le
      (level k t x) (star k t x) (fun j => w j t x)
      (T.wDef k t x).symm (fun j hj m => T.starBound k t x j hj m)

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [DecidableEq Idx] in
theorem iteratedRmTower_heatBoundSharp
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {level : (k : ℕ) → Real → M → (Fin (4 + k) → Idx) → Real}
    {star : (k : ℕ) → Real → M → ℕ → (Fin (4 + k) → Idx) → Real}
    {w wLap : ℕ → Real → M → Real}
    (T : IteratedRmTowerOn (D := D) level star w wLap)
    (k : ℕ)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) :
    ∃ d : Real,
      HasDerivWithinAt (fun s : Real => w k s x) d D.carrier (t : Real) ∧
      d ≤ wLap k (t : Real) x +
        (-2 * w (k + 1) (t : Real) x +
          towerReactionSum (M := M) w (2 * (Fintype.card Idx : Real) ^ (6 + k))
            k (t : Real) x) := by
  exact DifferentialGeometry.Analysis.Parabolic.iteratedTower_heatBound (D := D) (M := M) (w := w) (wLap := wLap)
    (reaction := fun s y => towerReactionMulti (level · s y) (star · s y) k)
    (c := 2 * (Fintype.card Idx : Real) ^ (6 + k)) (k := k)
    (fun t x => T.heatEq k t x)
    (fun t x => abs_towerReactionMulti_le T k (t : Real) x) t x

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [DecidableEq Idx] in
theorem iteratedRmTower_heatBound
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {level : (k : ℕ) → Real → M → (Fin (4 + k) → Idx) → Real}
    {star : (k : ℕ) → Real → M → ℕ → (Fin (4 + k) → Idx) → Real}
    {w wLap : ℕ → Real → M → Real}
    (T : IteratedRmTowerOn (D := D) level star w wLap)
    (k : ℕ) :
    TowerHeatBoundOn (D := D) w wLap
      (2 * (Fintype.card Idx : Real) ^ (6 + k)) k := by
  exact DifferentialGeometry.Analysis.Parabolic.iteratedTower_heatBound (D := D) (M := M) (w := w) (wLap := wLap)
    (reaction := fun s y => towerReactionMulti (level · s y) (star · s y) k)
    (c := 2 * (Fintype.card Idx : Real) ^ (6 + k)) (k := k)
    (fun t x => T.heatEq k t x)
    (fun t x => abs_towerReactionMulti_le T k (t : Real) x)

end TowerHeatInequality

end DifferentialGeometry.RicciFlow
