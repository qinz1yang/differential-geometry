module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Cone.AlgebraicSectionalNonnegative
public import DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorCone

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection.ParallelTransport.Cone




open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

local instance parallelCurvatureOperatorTensor04NormedAddCommGroup (x : M) :
    NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
  TensorField.tensor0SSpaceNormedAddCommGroup 4 x

local instance parallelCurvatureOperatorTensor04NormedSpace (x : M) :
    NormedSpace Real (Tensor04At (I := I) (M := M) x) :=
  TensorField.tensor0SSpaceNormedSpace 4 x

omit [NeZero (Module.finrank ℝ E)] in
theorem parallelTransportAlgebraicCurvatureTensorCLEOnIcc_curvatureOperatorQuadraticEval
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {L : Real} (hL : 0 < L) {n : Nat}
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma 0))
    (c : Fin n → Real)
    (v w : Fin n → TangentSpace I (gamma 0)) :
    algebraicCurvatureOperatorQuadraticEval (I := I) (M := M)
        (parallelTransportAlgebraicCurvatureTensorCLEOnIcc
          (I := I) g gamma hgamma hL A) c
        (fun i => ParallelTransport.Construction.parallelTransportLinearEquivOnIcc
          (I := I) g gamma hgamma hL (v i))
        (fun i => ParallelTransport.Construction.parallelTransportLinearEquivOnIcc
          (I := I) g gamma hgamma hL (w i)) =
      algebraicCurvatureOperatorQuadraticEval
        (I := I) (M := M) A c v w := by
  let e := ParallelTransport.Construction.parallelTransportLinearEquivOnIcc (I := I) g gamma hgamma hL
  change algebraicCurvatureOperatorQuadraticEval (I := I) (M := M)
      (algebraicCurvatureTensorPullbackCLE
        (I := I) (M := M) e.symm A) c
          (fun i => e (v i)) (fun i => e (w i)) = _
  rw [algebraicCurvatureOperatorQuadraticEval_pullback]
  simp

omit [NeZero (Module.finrank ℝ E)] in
theorem parallelTransportAlgebraicCurvatureTensorCLEOnIcc_mem_curvatureOperatorNonnegativeCone_iff
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {L : Real} (hL : 0 < L)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma 0)) :
    parallelTransportAlgebraicCurvatureTensorCLEOnIcc
        (I := I) g gamma hgamma hL A ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) ↔
        A ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :=
  algebraicCurvatureTensorPullbackCLE_mem_curvatureOperatorNonnegativeCone_iff
    (I := I) (M := M)
      (ParallelTransport.Construction.parallelTransportLinearEquivOnIcc (I := I) g gamma hgamma hL).symm A

omit [NeZero (Module.finrank ℝ E)] in
theorem algebraicCurvatureOperatorNonnegativeCone_map_parallelTransportOnIcc
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {L : Real} (hL : 0 < L) :
    ((algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :
      ProperCone Real
        (algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma 0))).map
          (parallelTransportAlgebraicCurvatureTensorCLEOnIcc
            (I := I) g gamma hgamma hL).toContinuousLinearMap) =
      (algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :
        ProperCone Real
          (algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma L))) :=
  algebraicCurvatureOperatorNonnegativeCone_map_pullback (I := I) (M := M)
    (ParallelTransport.Construction.parallelTransportLinearEquivOnIcc (I := I) g gamma hgamma hL).symm

omit [NeZero (Module.finrank ℝ E)] in
theorem algebraicCurvatureOperatorNonnegative_dualZeroFace_map_parallelTransportOnIcc
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {L : Real} (hL : 0 < L) {n : Nat}
    (c : Fin n → Real)
    (v w : Fin n → TangentSpace I (gamma 0)) :
    (((algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :
      ProperCone Real
        (algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma 0))).dualZeroFace
          (algebraicCurvatureOperatorQuadraticEvalCLM
            (I := I) (M := M) c v w)).map
              (parallelTransportAlgebraicCurvatureTensorCLEOnIcc
                (I := I) g gamma hgamma hL).toContinuousLinearMap) =
      ((algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :
        ProperCone Real
          (algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma L))).dualZeroFace
            (algebraicCurvatureOperatorQuadraticEvalCLM (I := I) (M := M) c
              (fun i => ParallelTransport.Construction.parallelTransportLinearEquivOnIcc
                (I := I) g gamma hgamma hL (v i))
              (fun i => ParallelTransport.Construction.parallelTransportLinearEquivOnIcc
                (I := I) g gamma hgamma hL (w i)))) := by
  let e := ParallelTransport.Construction.parallelTransportLinearEquivOnIcc (I := I) g gamma hgamma hL
  change (((algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :
      ProperCone Real
        (algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma 0))).dualZeroFace
          (algebraicCurvatureOperatorQuadraticEvalCLM
            (I := I) (M := M) c v w)).map
              (algebraicCurvatureTensorPullbackCLE
                (I := I) (M := M) e.symm).toContinuousLinearMap) =
    ((algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :
      ProperCone Real
        (algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma L))).dualZeroFace
          (algebraicCurvatureOperatorQuadraticEvalCLM (I := I) (M := M) c
            (fun i => e (v i)) (fun i => e (w i))))
  simpa using algebraicCurvatureOperatorNonnegative_dualZeroFace_map_pullback
    (I := I) (M := M) e.symm c (fun i => e (v i)) (fun i => e (w i))

omit [NeZero (Module.finrank ℝ E)] in
theorem parallelTransportAlgebraicCurvatureTensorCLEOnIcc_mem_curvatureOperatorDualZeroFace_iff
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {L : Real} (hL : 0 < L) {n : Nat}
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma 0))
    (c : Fin n → Real)
    (v w : Fin n → TangentSpace I (gamma 0)) :
    parallelTransportAlgebraicCurvatureTensorCLEOnIcc
        (I := I) g gamma hgamma hL A ∈
      (algebraicCurvatureOperatorNonnegativeCone
        (I := I) (M := M)).dualZeroFace
          (algebraicCurvatureOperatorQuadraticEvalCLM (I := I) (M := M) c
            (fun i => ParallelTransport.Construction.parallelTransportLinearEquivOnIcc
              (I := I) g gamma hgamma hL (v i))
            (fun i => ParallelTransport.Construction.parallelTransportLinearEquivOnIcc
              (I := I) g gamma hgamma hL (w i))) ↔
      A ∈ (algebraicCurvatureOperatorNonnegativeCone
        (I := I) (M := M)).dualZeroFace
          (algebraicCurvatureOperatorQuadraticEvalCLM
            (I := I) (M := M) c v w) := by
  rw [mem_algebraicCurvatureOperatorNonnegative_dualZeroFace,
    mem_algebraicCurvatureOperatorNonnegative_dualZeroFace]
  rw [parallelTransportAlgebraicCurvatureTensorCLEOnIcc_mem_curvatureOperatorNonnegativeCone_iff]
  rw [parallelTransportAlgebraicCurvatureTensorCLEOnIcc_curvatureOperatorQuadraticEval]

omit [NeZero (Module.finrank ℝ E)] in
@[simp]
theorem parallelTransportAlgebraicCurvatureTensorCLEBetween_curvatureOperatorQuadraticEval
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {a b : Real} (hab : a < b) {n : Nat}
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma a))
    (c : Fin n → Real)
    (v w : Fin n → TangentSpace I (gamma a)) :
    algebraicCurvatureOperatorQuadraticEval (I := I) (M := M)
        (parallelTransportAlgebraicCurvatureTensorCLEBetween
          (I := I) g gamma hgamma hab A) c
        (fun i => ParallelTransport.Construction.parallelTransportLinearEquivBetween
          (I := I) g gamma hgamma hab (v i))
        (fun i => ParallelTransport.Construction.parallelTransportLinearEquivBetween
          (I := I) g gamma hgamma hab (w i)) =
      algebraicCurvatureOperatorQuadraticEval
        (I := I) (M := M) A c v w := by
  let e := ParallelTransport.Construction.parallelTransportLinearEquivBetween (I := I) g gamma hgamma hab
  change algebraicCurvatureOperatorQuadraticEval (I := I) (M := M)
      (algebraicCurvatureTensorPullbackCLE
        (I := I) (M := M) e.symm A) c
          (fun i => e (v i)) (fun i => e (w i)) = _
  rw [algebraicCurvatureOperatorQuadraticEval_pullback]
  simp

omit [NeZero (Module.finrank ℝ E)] in
theorem parallelTransportAlgebraicCurvatureTensorCLEBetween_mem_curvatureOperatorNonnegativeCone_iff
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {a b : Real} (hab : a < b)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma a)) :
    parallelTransportAlgebraicCurvatureTensorCLEBetween
        (I := I) g gamma hgamma hab A ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) ↔
        A ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :=
  algebraicCurvatureTensorPullbackCLE_mem_curvatureOperatorNonnegativeCone_iff
    (I := I) (M := M)
      (ParallelTransport.Construction.parallelTransportLinearEquivBetween (I := I) g gamma hgamma hab).symm A

omit [NeZero (Module.finrank ℝ E)] in
theorem algebraicCurvatureOperatorNonnegativeCone_map_parallelTransportBetween
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {a b : Real} (hab : a < b) :
    ((algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :
      ProperCone Real
        (algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma a))).map
          (parallelTransportAlgebraicCurvatureTensorCLEBetween
            (I := I) g gamma hgamma hab).toContinuousLinearMap) =
      (algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :
        ProperCone Real
          (algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma b))) :=
  algebraicCurvatureOperatorNonnegativeCone_map_pullback (I := I) (M := M)
    (ParallelTransport.Construction.parallelTransportLinearEquivBetween (I := I) g gamma hgamma hab).symm

omit [NeZero (Module.finrank ℝ E)] in
theorem algebraicCurvatureOperatorNonnegative_dualZeroFace_map_parallelTransportBetween
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {a b : Real} (hab : a < b) {n : Nat}
    (c : Fin n → Real)
    (v w : Fin n → TangentSpace I (gamma a)) :
    (((algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :
      ProperCone Real
        (algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma a))).dualZeroFace
          (algebraicCurvatureOperatorQuadraticEvalCLM
            (I := I) (M := M) c v w)).map
              (parallelTransportAlgebraicCurvatureTensorCLEBetween
                (I := I) g gamma hgamma hab).toContinuousLinearMap) =
      ((algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :
        ProperCone Real
          (algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma b))).dualZeroFace
            (algebraicCurvatureOperatorQuadraticEvalCLM (I := I) (M := M) c
              (fun i => ParallelTransport.Construction.parallelTransportLinearEquivBetween
                (I := I) g gamma hgamma hab (v i))
              (fun i => ParallelTransport.Construction.parallelTransportLinearEquivBetween
                (I := I) g gamma hgamma hab (w i)))) := by
  let e := ParallelTransport.Construction.parallelTransportLinearEquivBetween (I := I) g gamma hgamma hab
  change (((algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :
      ProperCone Real
        (algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma a))).dualZeroFace
          (algebraicCurvatureOperatorQuadraticEvalCLM
            (I := I) (M := M) c v w)).map
              (algebraicCurvatureTensorPullbackCLE
                (I := I) (M := M) e.symm).toContinuousLinearMap) =
    ((algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :
      ProperCone Real
        (algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma b))).dualZeroFace
          (algebraicCurvatureOperatorQuadraticEvalCLM (I := I) (M := M) c
            (fun i => e (v i)) (fun i => e (w i))))
  simpa using algebraicCurvatureOperatorNonnegative_dualZeroFace_map_pullback
    (I := I) (M := M) e.symm c (fun i => e (v i)) (fun i => e (w i))

omit [NeZero (Module.finrank ℝ E)] in
theorem parallelTransportAlgebraicCurvatureTensorCLEBetween_mem_curvatureOperatorDualZeroFace_iff
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {a b : Real} (hab : a < b) {n : Nat}
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) (gamma a))
    (c : Fin n → Real)
    (v w : Fin n → TangentSpace I (gamma a)) :
    parallelTransportAlgebraicCurvatureTensorCLEBetween
        (I := I) g gamma hgamma hab A ∈
      (algebraicCurvatureOperatorNonnegativeCone
        (I := I) (M := M)).dualZeroFace
          (algebraicCurvatureOperatorQuadraticEvalCLM (I := I) (M := M) c
            (fun i => ParallelTransport.Construction.parallelTransportLinearEquivBetween
              (I := I) g gamma hgamma hab (v i))
            (fun i => ParallelTransport.Construction.parallelTransportLinearEquivBetween
              (I := I) g gamma hgamma hab (w i))) ↔
      A ∈ (algebraicCurvatureOperatorNonnegativeCone
        (I := I) (M := M)).dualZeroFace
          (algebraicCurvatureOperatorQuadraticEvalCLM
            (I := I) (M := M) c v w) := by
  rw [mem_algebraicCurvatureOperatorNonnegative_dualZeroFace,
    mem_algebraicCurvatureOperatorNonnegative_dualZeroFace]
  rw [parallelTransportAlgebraicCurvatureTensorCLEBetween_mem_curvatureOperatorNonnegativeCone_iff]
  rw [parallelTransportAlgebraicCurvatureTensorCLEBetween_curvatureOperatorQuadraticEval]




end DifferentialGeometry.Geometry.Connection.ParallelTransport.Cone
