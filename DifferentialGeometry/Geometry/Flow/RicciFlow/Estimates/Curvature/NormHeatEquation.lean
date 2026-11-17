module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Curvature.NormEvolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.Frame
public import DifferentialGeometry.Geometry.Curvature.Bounds.Reaction
public import DifferentialGeometry.Geometry.Curvature.Bounds.ComponentNorm

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open scoped BigOperators

section ComponentAlgebra

variable {Idx : Type*} [Fintype Idx]

def rmReactionDown (R : Idx → Idx → Idx → Idx → Real) : Real :=
  4 * ∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx,
    R a b c d *
      (bTensorDown R a b c d - bTensorDown R a b d c +
        bTensorDown R a c b d - bTensorDown R a d b c)

theorem rpow_three_halves_eq_mul_sqrt {x : Real} (hx : 0 ≤ x) :
    x ^ (3 / 2 : Real) = x * Real.sqrt x := by
  have hsplit : (3 / 2 : Real) = 1 + 1 / 2 := by norm_num
  rw [hsplit, Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem abs_rmReactionDown_le
    (R : Idx → Idx → Idx → Idx → Real) :
    |rmReactionDown R| ≤
      16 * (Fintype.card Idx : Real) ^ 6 *
        (compNormSq4 R * Real.sqrt (compNormSq4 R)) := by
  simpa only [rmReactionDown] using
    (DifferentialGeometry.Geometry.Curvature.abs_rmReaction_le R)

end ComponentAlgebra

section Solution

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def InverseMetricOrthonormalAt
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (t : Real) (x : M) : Prop :=
  ∀ i j : Idx, gInv t x i j = (if i = j then 1 else 0)

def rmReactionInFrame
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) :
    Real -> M -> Real :=
  fun t x =>
    4 * ∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx,
      solutionRm04CompInFrame (I := I) Rm04 frame t x a b c d *
        (uhlenbeckBTensorInFrame gInv (solutionRm04CompInFrame (I := I) Rm04 frame) t x a b c d -
          uhlenbeckBTensorInFrame gInv (solutionRm04CompInFrame (I := I) Rm04 frame) t x a b d c +
          uhlenbeckBTensorInFrame gInv (solutionRm04CompInFrame (I := I) Rm04 frame) t x a c b d -
          uhlenbeckBTensorInFrame gInv (solutionRm04CompInFrame (I := I) Rm04 frame) t x a d b c)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem raisedRm04CompInFrame_orthonormal
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M)
    (horth : InverseMetricOrthonormalAt (M := M) gInv t x)
    (a b c d : Idx) :
    raisedRm04CompInFrame (I := I) Rm04 gInv frame t x a b c d =
      DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x a b c d := by
  classical
  rw [raisedRm04CompInFrame_apply]
  unfold InverseMetricOrthonormalAt at horth
  simp only [horth]
  simp [Finset.mem_univ]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem rm04NormSqInFrame_eq_compNormSq4
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M)
    (horth : InverseMetricOrthonormalAt (M := M) gInv t x) :
    rm04NormSqInFrame (I := I) Rm04 gInv frame t x =
      compNormSq4 (fun a b c d : Idx =>
        DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x a b c d) := by
  classical
  rw [rm04NormSqInFrame_apply]
  unfold compNormSq4
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [raisedRm04CompInFrame_orthonormal (I := I) Rm04 gInv frame t x horth a b c d]
  ring

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem uhlenbeckBTensorInFrame_orthonormal
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M)
    (horth : InverseMetricOrthonormalAt (M := M) gInv t x)
    (a b c d : Idx) :
    uhlenbeckBTensorInFrame gInv (solutionRm04CompInFrame (I := I) Rm04 frame) t x a b c d =
      bTensorDown (fun a' b' c' d' : Idx =>
        DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x a' b' c' d')
        a b c d := by
  classical
  unfold uhlenbeckBTensorInFrame bTensorDown
  unfold InverseMetricOrthonormalAt at horth
  simp only [horth, solutionRm04CompInFrame]
  set R : Idx → Idx → Idx → Idx → Real :=
    fun a' b' c' d' =>
      DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x a' b' c' d'
    with hRdef
  refine Finset.sum_congr rfl fun e _ => ?_
  have hg : ∀ f r : Idx,
      (∑ g : Idx, (if e = g then (1 : Real) else 0) * (if f = r then 1 else 0) *
          R a e b f * R c g d r) =
        (if f = r then (1 : Real) else 0) * R a e b f * R c e d r := by
    intro f r
    rw [Finset.sum_eq_single e]
    · simp
    · intro g _ hge
      rw [ite_eq_right (fun h => hge h.symm)]
      ring
    · intro h; exact absurd (Finset.mem_univ e) h
  calc
    (∑ g : Idx, ∑ f : Idx, ∑ r : Idx,
        (if e = g then (1 : Real) else 0) * (if f = r then 1 else 0) *
          R a e b f * R c g d r)
        = ∑ f : Idx, ∑ r : Idx, ∑ g : Idx,
            (if e = g then (1 : Real) else 0) * (if f = r then 1 else 0) *
              R a e b f * R c g d r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ f : Idx, ∑ r : Idx,
          (if f = r then (1 : Real) else 0) * R a e b f * R c e d r := by
          refine Finset.sum_congr rfl fun f _ => ?_
          refine Finset.sum_congr rfl fun r _ => ?_
          exact hg f r
    _ = ∑ f : Idx, R a e b f * R c e d f := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_eq_single f]
          · simp
          · intro r _ hfr
            rw [ite_eq_right (fun h => hfr h.symm)]
            ring
          · intro h; exact absurd (Finset.mem_univ f) h

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem rmReactionInFrame_eq_rmReactionDown
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M)
    (horth : InverseMetricOrthonormalAt (M := M) gInv t x) :
    rmReactionInFrame (I := I) Rm04 gInv frame t x =
      rmReactionDown (fun a b c d : Idx =>
        DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x a b c d) := by
  classical
  unfold rmReactionInFrame rmReactionDown
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [uhlenbeckBTensorInFrame_orthonormal (I := I) Rm04 gInv frame t x horth a b c d,
    uhlenbeckBTensorInFrame_orthonormal (I := I) Rm04 gInv frame t x horth a b d c,
    uhlenbeckBTensorInFrame_orthonormal (I := I) Rm04 gInv frame t x horth a c b d,
    uhlenbeckBTensorInFrame_orthonormal (I := I) Rm04 gInv frame t x horth a d b c]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem abs_rmReactionInFrame_le
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M)
    (horth : InverseMetricOrthonormalAt (M := M) gInv t x) :
    |rmReactionInFrame (I := I) Rm04 gInv frame t x| ≤
      16 * (Fintype.card Idx : Real) ^ 6 *
        (rm04NormSqInFrame (I := I) Rm04 gInv frame t x) ^ (3 / 2 : Real) := by
  set R : Idx → Idx → Idx → Idx → Real :=
    fun a b c d => DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x a b c
                     d
    with hR
  rw [rmReactionInFrame_eq_rmReactionDown (I := I) Rm04 gInv frame t x horth]
  rw [rm04NormSqInFrame_eq_compNormSq4 (I := I) Rm04 gInv frame t x horth]
  rw [rpow_three_halves_eq_mul_sqrt (compNormSq4_nonneg R)]
  exact abs_rmReactionDown_le R

omit [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem rm04NormHeatEquationOn_of_solution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (rm04Dt : Real -> M -> Idx -> Idx -> Idx -> Idx -> Real)
    (rmNormLap roughLapInner nablaRmNormSq : Real -> M -> Real)
    (h_raw : Rm04NormRawDerivativeEquationOn
      (I := I) S Rm04 gInv frame rm04Dt)
    (h_simplify : Rm04NormDerivativeSimplifiesInFrame
      (I := I) S Rm04 gInv frame rm04Dt roughLapInner
      (rmReactionInFrame (I := I) Rm04 gInv frame))
    (h_lap : Rm04NormLaplacianComponentsOn
      rmNormLap roughLapInner nablaRmNormSq) :
    Rm04NormHeatEquationOn
      (D := D) (rm04NormSqInFrame (I := I) Rm04 gInv frame)
      rmNormLap nablaRmNormSq
      (rmReactionInFrame (I := I) Rm04 gInv frame) :=
  rm04NormHeatEquationOn_of_rawDerivative
    (I := I) S Rm04 gInv frame rm04Dt rmNormLap roughLapInner nablaRmNormSq
    (rmReactionInFrame (I := I) Rm04 gInv frame)
    h_raw h_simplify h_lap

end Solution

end DifferentialGeometry.RicciFlow
