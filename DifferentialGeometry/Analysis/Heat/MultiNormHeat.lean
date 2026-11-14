module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.Heat.NormSquared

@[expose] public section

open DifferentialGeometry.Analysis.Heat

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Heat

open DifferentialGeometry.Tensor0SBundle
open scoped BigOperators

section PointwiseAlgebra

variable {Idx : Type*} [Fintype Idx]

def compPairMulti {r : ℕ} (A B : (Fin r → Idx) → Real) : Real :=
  ∑ m : Fin r → Idx, A m * B m

theorem compPairMulti_self {r : ℕ} (A : (Fin r → Idx) → Real) :
    compPairMulti A A = compNormSqMulti A := by
  unfold compPairMulti compNormSqMulti
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem compPairMulti_comm {r : ℕ} (A B : (Fin r → Idx) → Real) :
    compPairMulti A B = compPairMulti B A := by
  unfold compPairMulti
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

end PointwiseAlgebra

section Producer

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def MultiLevelTimeDerivOn {r : ℕ}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (level : Real -> M -> (Fin r → Idx) → Real)
    (levelDt : Real -> M -> (Fin r → Idx) → Real) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (m : Fin r → Idx),
    HasDerivWithinAt
      (fun s : Real => level s x m)
      (levelDt (t : Real) x m)
      D.carrier
      (t : Real)

def MultiNormSqDef {r : ℕ}
    (level : Real -> M -> (Fin r → Idx) → Real)
    (normSq : Real -> M -> Real) : Prop :=
  ∀ (t : Real) (x : M), normSq t x = compNormSqMulti (level t x)

def MultiNormLaplacianSplit {r : ℕ}
    (level : Real -> M -> (Fin r → Idx) → Real)
    (levelLap : Real -> M -> (Fin r → Idx) → Real)
    (nextLevel : Real -> M -> (Fin (r + 1) → Idx) → Real)
    (normLap nextNormSq : Real -> M -> Real) : Prop :=
  (∀ (t : Real) (x : M),
      normLap t x =
        2 * compPairMulti (levelLap t x) (level t x) +
          2 * nextNormSq t x) ∧
    (∀ (t : Real) (x : M),
      nextNormSq t x = compNormSqMulti (nextLevel t x))

def multiReactionDown {r : ℕ}
    (level levelDt levelLap : Real -> M -> (Fin r → Idx) → Real)
    (t : Real) (x : M) : Real :=
  2 * compPairMulti (fun m => levelDt t x m - levelLap t x m) (level t x)

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [DecidableEq Idx] in
theorem hasDerivWithinAt_compNormSqMulti {r : ℕ}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (level levelDt : Real -> M -> (Fin r → Idx) → Real)
    (h_dt : MultiLevelTimeDerivOn (D := D) level levelDt)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M) :
    HasDerivWithinAt
      (fun s : Real => compNormSqMulti (level s x))
      (2 * compPairMulti (levelDt (t : Real) x) (level (t : Real) x))
      D.carrier
      (t : Real) := by
  have hzero :
      (∑ m : Fin r → Idx,
        (levelDt (t : Real) x m - levelDt (t : Real) x m) *
          level (t : Real) x m) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    simp
  have hlap :
      (fun t x => 2 * compPairMulti (levelDt t x) (level t x)) (t : Real) x =
        2 * (∑ m : Fin r → Idx, levelDt (t : Real) x m * level (t : Real) x m) +
          2 * 0 := by
    change 2 * (∑ m : Fin r → Idx,
        levelDt (t : Real) x m * level (t : Real) x m) =
      2 * (∑ m : Fin r → Idx,
        levelDt (t : Real) x m * level (t : Real) x m) + 2 * 0
    ring
  simpa only [compPairMulti, hzero, mul_zero, neg_zero, add_zero, sub_zero,
    zero_add] using
    (DifferentialGeometry.Analysis.Heat.hasDerivWithinAt_compNormSqMulti_of_components
      (D := D) (u := level) (du := levelDt) (lu := levelDt)
      (normLap := fun t x => 2 * compPairMulti (levelDt t x) (level t x))
      (nextNormSq := fun _ _ => 0) (t := (t : Real)) x
      (fun m => h_dt t x m) hlap)

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [DecidableEq Idx] in
theorem multiNormHeatEquationOn_of_components {r : ℕ}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (level levelDt levelLap : Real -> M -> (Fin r → Idx) → Real)
    (nextLevel : Real -> M -> (Fin (r + 1) → Idx) → Real)
    (normSq normLap nextNormSq : Real -> M -> Real)
    (h_dt : MultiLevelTimeDerivOn (D := D) level levelDt)
    (h_normSq : MultiNormSqDef (M := M) level normSq)
    (h_lap : MultiNormLaplacianSplit (M := M) level levelLap nextLevel
      normLap nextNormSq) :
    ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      HasDerivWithinAt
        (fun s : Real => normSq s x)
        (normLap (t : Real) x +
          (-2 * nextNormSq (t : Real) x +
            multiReactionDown level levelDt levelLap (t : Real) x))
        D.carrier
        (t : Real) := by
  intro t x
  have hderiv :=
    DifferentialGeometry.Analysis.Heat.hasDerivWithinAt_compNormSqMulti_of_components
      (D := D) (u := level) (du := levelDt) (lu := levelLap)
      (normLap := normLap) (nextNormSq := nextNormSq) (t := (t : Real)) x
      (fun m => h_dt t x m)
      (by simpa only [compPairMulti] using h_lap.1 (t : Real) x)
  have hfun :
      HasDerivWithinAt
        (fun s : Real => normSq s x)
        (normLap (t : Real) x +
          (-2 * nextNormSq (t : Real) x +
            2 * (∑ m : Fin r → Idx,
              (levelDt (t : Real) x m - levelLap (t : Real) x m) *
                level (t : Real) x m)))
        D.carrier
        (t : Real) := by
    refine hderiv.congr ?_ ?_
    · intro s _hs
      exact h_normSq s x
    · exact h_normSq (t : Real) x
  simpa only [multiReactionDown, compPairMulti] using hfun

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [DecidableEq Idx] in
theorem multiReactionDown_eq_of_residual {r : ℕ}
    (level levelDt levelLap star : Real -> M -> (Fin r → Idx) → Real)
    (t : Real) (x : M)
    (hres : ∀ m : Fin r → Idx,
      levelDt t x m - levelLap t x m = star t x m) :
    multiReactionDown level levelDt levelLap t x =
      2 * compPairMulti (star t x) (level t x) := by
  unfold multiReactionDown compPairMulti
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only []
  rw [hres m]

end Producer

end DifferentialGeometry.Analysis.Heat
