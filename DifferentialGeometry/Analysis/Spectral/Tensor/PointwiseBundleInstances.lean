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
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Smoothness

@[expose] public section

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable local instance pointwiseModelDualNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseModelDualNormedAddCommGroup_eq_general :
    pointwiseModelDualNormedAddCommGroup (E := E) =
      DifferentialGeometry.Geometry.Connection.pointwiseModelDualNormedAddCommGroup (E := E) := rfl

noncomputable local instance pointwiseModelDualNormedSpace :
    NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseModelDualNormedSpace_eq_general :
    pointwiseModelDualNormedSpace (E := E) =
      DifferentialGeometry.Geometry.Connection.pointwiseModelDualNormedSpace (E := E) := rfl

noncomputable local instance pointwiseModelBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseModelBilinearNormedAddCommGroup_eq_general :
    pointwiseModelBilinearNormedAddCommGroup (E := E) =
      DifferentialGeometry.Geometry.Connection.pointwiseModelBilinearNormedAddCommGroup (E := E) := rfl

noncomputable local instance pointwiseModelBilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseModelBilinearNormedSpace_eq_general :
    pointwiseModelBilinearNormedSpace (E := E) =
      DifferentialGeometry.Geometry.Connection.pointwiseModelBilinearNormedSpace (E := E) := rfl

noncomputable local instance pointwiseModelTrilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseModelTrilinearNormedAddCommGroup_eq_general :
    pointwiseModelTrilinearNormedAddCommGroup (E := E) =
      DifferentialGeometry.Geometry.Connection.pointwiseModelTrilinearNormedAddCommGroup (E := E) := rfl

noncomputable local instance pointwiseModelTrilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseModelTrilinearNormedSpace_eq_general :
    pointwiseModelTrilinearNormedSpace (E := E) =
      DifferentialGeometry.Geometry.Connection.pointwiseModelTrilinearNormedSpace (E := E) := rfl

noncomputable local instance pointwiseModelQuadrilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseModelQuadrilinearNormedAddCommGroup_eq_general :
    pointwiseModelQuadrilinearNormedAddCommGroup (E := E) =
      DifferentialGeometry.Geometry.Connection.pointwiseModelQuadrilinearNormedAddCommGroup (E := E) := rfl

noncomputable local instance pointwiseModelQuadrilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseModelQuadrilinearNormedSpace_eq_general :
    pointwiseModelQuadrilinearNormedSpace (E := E) =
      DifferentialGeometry.Geometry.Connection.pointwiseModelQuadrilinearNormedSpace (E := E) := rfl

noncomputable local instance pointwiseTangentDualNormedAddCommGroup (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentDualNormedAddCommGroup_eq_general (x : M) :
    pointwiseTangentDualNormedAddCommGroup (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentDualNormedAddCommGroup (E := E) (I := I) (M := M) x := rfl

noncomputable local instance pointwiseTangentDualNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentDualNormedSpace_eq_general (x : M) :
    pointwiseTangentDualNormedSpace (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentDualNormedSpace (E := E) (I := I) (M := M) x := rfl

noncomputable local instance pointwiseTangentBilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentBilinearNormedAddCommGroup_eq_general (x : M) :
    pointwiseTangentBilinearNormedAddCommGroup (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentBilinearNormedAddCommGroup (E := E) (I := I) (M := M) x := rfl

noncomputable local instance pointwiseTangentBilinearNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentBilinearNormedSpace_eq_general (x : M) :
    pointwiseTangentBilinearNormedSpace (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentBilinearNormedSpace (E := E) (I := I) (M := M) x := rfl

noncomputable local instance pointwiseTangentTrilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentTrilinearNormedAddCommGroup_eq_general (x : M) :
    pointwiseTangentTrilinearNormedAddCommGroup (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentTrilinearNormedAddCommGroup (E := E) (I := I) (M := M) x := rfl

noncomputable local instance pointwiseTangentTrilinearNormedSpace (x : M) :
    NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentTrilinearNormedSpace_eq_general (x : M) :
    pointwiseTangentTrilinearNormedSpace (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentTrilinearNormedSpace (E := E) (I := I) (M := M) x := rfl

local instance pointwiseTangentTrilinearAddCommGroup (x : M) :
    AddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  (pointwiseTangentTrilinearNormedAddCommGroup x).toAddCommGroup

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentTrilinearAddCommGroup_eq_general (x : M) :
    pointwiseTangentTrilinearAddCommGroup (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentTrilinearAddCommGroup (E := E) (I := I) (M := M) x := rfl

local instance pointwiseTangentTrilinearModule (x : M) :
    Module ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  letI : NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    pointwiseTangentTrilinearNormedAddCommGroup x
  letI : NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    pointwiseTangentTrilinearNormedSpace x
  exact NormedSpace.toModule

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentTrilinearModule_eq_general (x : M) :
    pointwiseTangentTrilinearModule (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentTrilinearModule (E := E) (I := I) (M := M) x := rfl

local instance pointwiseTangentTrilinearSMul (x : M) :
    SMul ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  (pointwiseTangentTrilinearModule x).toDistribMulAction.toMulAction.toSemigroupAction.toSMul

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentTrilinearSMul_eq_general (x : M) :
    pointwiseTangentTrilinearSMul (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentTrilinearSMul (E := E) (I := I) (M := M) x := rfl

local instance pointwiseTangentTrilinearTopology (x : M) :
    TopologicalSpace
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  letI : NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    pointwiseTangentTrilinearNormedAddCommGroup x
  infer_instance

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentTrilinearTopology_eq_general (x : M) :
    pointwiseTangentTrilinearTopology (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentTrilinearTopology (E := E) (I := I) (M := M) x := rfl

local instance pointwiseSectionAddCommGroup :
    AddCommGroup
      (Π x : M,
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Pi.addCommGroup

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseSectionAddCommGroup_eq_general :
    pointwiseSectionAddCommGroup (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseSectionAddCommGroup (E := E) (I := I) (M := M) := rfl

local instance pointwiseSectionModule :
    Module ℝ
      (Π x : M,
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Pi.module M _ ℝ

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseSectionModule_eq_general :
    pointwiseSectionModule (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseSectionModule (E := E) (I := I) (M := M) := rfl

noncomputable local instance pointwiseTangentQuadrilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentQuadrilinearNormedAddCommGroup_eq_general (x : M) :
    pointwiseTangentQuadrilinearNormedAddCommGroup (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentQuadrilinearNormedAddCommGroup (E := E) (I := I) (M := M) x := rfl

noncomputable local instance pointwiseTangentQuadrilinearNormedSpace (x : M) :
    NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentQuadrilinearNormedSpace_eq_general (x : M) :
    pointwiseTangentQuadrilinearNormedSpace (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentQuadrilinearNormedSpace (E := E) (I := I) (M := M) x := rfl

local instance pointwiseTangentQuadrilinearAddCommGroup (x : M) :
    AddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) :=
  (pointwiseTangentQuadrilinearNormedAddCommGroup x).toAddCommGroup

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentQuadrilinearAddCommGroup_eq_general (x : M) :
    pointwiseTangentQuadrilinearAddCommGroup (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentQuadrilinearAddCommGroup (E := E) (I := I) (M := M) x := rfl

local instance pointwiseTangentQuadrilinearModule (x : M) :
    Module ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) := by
  letI : NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) :=
    pointwiseTangentQuadrilinearNormedAddCommGroup x
  letI : NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) :=
    pointwiseTangentQuadrilinearNormedSpace x
  exact NormedSpace.toModule

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentQuadrilinearModule_eq_general (x : M) :
    pointwiseTangentQuadrilinearModule (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentQuadrilinearModule (E := E) (I := I) (M := M) x := rfl

local instance pointwiseTangentBilinearAddCommGroup (x : M) :
    AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  (pointwiseTangentBilinearNormedAddCommGroup x).toAddCommGroup

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentBilinearAddCommGroup_eq_general (x : M) :
    pointwiseTangentBilinearAddCommGroup (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentBilinearAddCommGroup (E := E) (I := I) (M := M) x := rfl

local instance pointwiseTangentBilinearModule (x : M) :
    Module ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  letI : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    pointwiseTangentBilinearNormedAddCommGroup x
  letI : NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    pointwiseTangentBilinearNormedSpace x
  exact NormedSpace.toModule

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseTangentBilinearModule_eq_general (x : M) :
    pointwiseTangentBilinearModule (E := E) (I := I) (M := M) x =
      DifferentialGeometry.Geometry.Connection.pointwiseTangentBilinearModule (E := E) (I := I) (M := M) x := rfl

local instance pointwiseBilinearSectionAddCommGroup :
    AddCommGroup (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Pi.addCommGroup

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseBilinearSectionAddCommGroup_eq_general :
    pointwiseBilinearSectionAddCommGroup (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseBilinearSectionAddCommGroup (E := E) (I := I) (M := M) := rfl

local instance pointwiseBilinearSectionModule :
    Module ℝ (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Pi.module M _ ℝ

local instance pointwiseTensor0SModelNormedAddCommGroup {s : ℕ} :
    NormedAddCommGroup (Tensor0SModel s ℝ E) :=
  Tensor0SBundle.instNormedAddCommGroupTensor0SModel s

local instance pointwiseTensor0SModelNormedSpace {s : ℕ} :
    NormedSpace ℝ (Tensor0SModel s ℝ E) :=
  Tensor0SBundle.tensor0SModelNormedSpace s

local instance pointwiseTensorRSModelNormedAddCommGroup {r s : ℕ} :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem pointwiseBilinearSectionModule_eq_general :
    pointwiseBilinearSectionModule (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseBilinearSectionModule (E := E) (I := I) (M := M) := rfl

local instance pointwiseTensorRSModelNormedSpace {r s : ℕ} :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensorRSModelNormedSpace_eq_general (r s : ℕ) :
    pointwiseTensorRSModelNormedSpace (E := E) (r := r) (s := s) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensorRSModelNormedSpace (E := E) (r := r) (s := s) := rfl

local instance pointwiseTensor01TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensor01TotalSpaceTopology_eq_general :
    pointwiseTensor01TotalSpaceTopology (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensor01TotalSpaceTopology (E := E) (I := I) (M := M) := rfl

local instance pointwiseTensor01FiberBundle :
    FiberBundle (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensor01FiberBundle_eq_general :
    pointwiseTensor01FiberBundle (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensor01FiberBundle (E := E) (I := I) (M := M) := rfl

local instance pointwiseTensor01VectorBundle :
    VectorBundle ℝ (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensor01VectorBundle_eq_general :
    pointwiseTensor01VectorBundle (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensor01VectorBundle (E := E) (I := I) (M := M) := rfl

local instance pointwiseTensor01ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensor01ContMDiffVectorBundle_eq_general :
    pointwiseTensor01ContMDiffVectorBundle (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensor01ContMDiffVectorBundle (E := E) (I := I) (M := M) := rfl

local instance pointwiseTensor02TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensor02TotalSpaceTopology_eq_general :
    pointwiseTensor02TotalSpaceTopology (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensor02TotalSpaceTopology (E := E) (I := I) (M := M) := rfl

local instance pointwiseIteratedTensor02FiberBundle :
    FiberBundle (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseIteratedTensor02FiberBundle_eq_general :
    pointwiseIteratedTensor02FiberBundle (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseIteratedTensor02FiberBundle (E := E) (I := I) (M := M) := rfl

local instance pointwiseIteratedTensor02VectorBundle :
    VectorBundle ℝ (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseIteratedTensor02VectorBundle_eq_general :
    pointwiseIteratedTensor02VectorBundle (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseIteratedTensor02VectorBundle (E := E) (I := I) (M := M) := rfl

local instance pointwiseIteratedTensor02ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseIteratedTensor02ContMDiffVectorBundle_eq_general :
    pointwiseIteratedTensor02ContMDiffVectorBundle (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseIteratedTensor02ContMDiffVectorBundle (E := E) (I := I) (M := M) := rfl

local instance pointwiseTensor03TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensor03TotalSpaceTopology_eq_general :
    pointwiseTensor03TotalSpaceTopology (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensor03TotalSpaceTopology (E := E) (I := I) (M := M) := rfl

local instance pointwiseTensor03FiberBundle :
    FiberBundle (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensor03FiberBundle_eq_general :
    pointwiseTensor03FiberBundle (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensor03FiberBundle (E := E) (I := I) (M := M) := rfl

local instance pointwiseTensor03VectorBundle :
    VectorBundle ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensor03VectorBundle_eq_general :
    pointwiseTensor03VectorBundle (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensor03VectorBundle (E := E) (I := I) (M := M) := rfl

local instance pointwiseTensor03ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensor03ContMDiffVectorBundle_eq_general :
    pointwiseTensor03ContMDiffVectorBundle (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensor03ContMDiffVectorBundle (E := E) (I := I) (M := M) := rfl

local instance pointwiseTensor04TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensor04TotalSpaceTopology_eq_general :
    pointwiseTensor04TotalSpaceTopology (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensor04TotalSpaceTopology (E := E) (I := I) (M := M) := rfl

local instance pointwiseTensor04FiberBundle :
    FiberBundle (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensor04FiberBundle_eq_general :
    pointwiseTensor04FiberBundle (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensor04FiberBundle (E := E) (I := I) (M := M) := rfl

local instance pointwiseTensor04VectorBundle :
    VectorBundle ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  @Bundle.ContinuousLinearMap.vectorBundle
    ℝ (@DenselyNormedField.toNontriviallyNormedField ℝ Real.denselyNormedField)
    ℝ (@DenselyNormedField.toNontriviallyNormedField ℝ Real.denselyNormedField)
    (RingHom.id ℝ) M E inferInstance inferInstance
    (TangentSpace I) inferInstance inferInstance inferInstance
    (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (pointwiseModelTrilinearNormedAddCommGroup (E := E))
    (pointwiseModelTrilinearNormedSpace (E := E))
    (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
      TangentSpace I x →L[ℝ] ℝ)
    (pointwiseTangentTrilinearAddCommGroup (E := E) (H := H) (I := I) (M := M))
    (pointwiseTangentTrilinearModule (E := E) (H := H) (I := I) (M := M))
    (pointwiseTensor03TotalSpaceTopology (E := E) (H := H) (I := I) (M := M))
    inferInstance inferInstance inferInstance inferInstance
    (pointwiseTangentTrilinearTopology (E := E) (H := H) (I := I) (M := M))
    (pointwiseTensor03FiberBundle (E := E) (H := H) (I := I) (M := M))
    (pointwiseTensor03VectorBundle (E := E) (H := H) (I := I) (M := M))
    inferInstance inferInstance inferInstance

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensor04VectorBundle_eq_general :
    pointwiseTensor04VectorBundle (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensor04VectorBundle (E := E) (I := I) (M := M) := rfl

local instance pointwiseTensor04ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensor04ContMDiffVectorBundle_eq_general :
    pointwiseTensor04ContMDiffVectorBundle (E := E) (I := I) (M := M) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensor04ContMDiffVectorBundle (E := E) (I := I) (M := M) := rfl

local instance pointwiseTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensorRSTotalSpaceTopology_eq_general (r s : ℕ) :
    pointwiseTensorRSTotalSpaceTopology (E := E) (I := I) (M := M) (r := r) (s := s) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensorRSTotalSpaceTopology (E := E) (I := I) (M := M) (r := r) (s := s) := rfl

local instance pointwiseTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem pointwiseTensorRSFiberBundle_eq_general (r s : ℕ) :
    pointwiseTensorRSFiberBundle (E := E) (I := I) (M := M) (r := r) (s := s) =
      DifferentialGeometry.Geometry.Connection.pointwiseTensorRSFiberBundle (E := E) (I := I) (M := M) (r := r) (s := s) := rfl

end Spectral
end Analysis
end DifferentialGeometry

end
