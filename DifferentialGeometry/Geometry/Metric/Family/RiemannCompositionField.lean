module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci
public import DifferentialGeometry.Geometry.Metric.Family.DimensionThree
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.UhlenbeckReaction
public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor.Defs
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantCurvatureFields
public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantDerivativeFields
public import DifferentialGeometry.Geometry.Metric.SolutionBasic.Defs
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Defs
public import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

section ComponentIdentity

open DifferentialGeometry.Dim3Reaction

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem rmComp_eq_rm
    [Module.Finite ℝ E]
    (S : SolutionFamily (I := I) (M := M)) (t : Real) {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (basis : Fin 3 → TangentSpace I x)
    (horth : ∀ i j : Fin 3,
      (S.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (R : Fin 3 → Fin 3 → Real)
    (hR : ∀ i j : Fin 3, R i j = S.ricciAt t x (vec2 (I := I) (basis i) (basis j)))
    (htr : S.scalar t x = sc R)
    (n : Fin 4 → Fin 3) :
    nablaKRm04Field (I := I) S t 0 x (fun p => basis (n p))
      = rm R (n 0) (n 1) (n 2) (n 3) := by
  have : NeZero (Module.finrank Real E) :=
    ⟨by have h : Module.finrank Real E = 3 := hdim; omega⟩
  rw [nablaKRm04Field_zero,
    rm04_apply_eq_kulkarni_of_finrank_three (I := I) S t x hdim (fun p => basis (n p))]
  simp only [← hR, horth, htr, rm, sc, kd]

section TermIdentities
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable (S : SolutionFamily (I := I) (M := M)) (t : Real) {x : M}
variable (basis : Module.Basis Idx Real (TangentSpace I x))
variable (horth : ∀ i j : Idx,
  (S.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
variable (m : Fin (4 + 0) → Idx)

include horth

end TermIdentities

end ComponentIdentity

end DifferentialGeometry.RicciFlow
