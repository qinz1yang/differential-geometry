module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJet

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Manifold
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates
namespace Metric.LocalJetBounds

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace



universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

private local instance ljbFormNormedAdd :
    NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance ljbFormNormedSpace :
    NormedSpace Real (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

def HasLocalCurvDerivBound
    (X : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (p : X.M) (A : Real)
    (k : Nat) (C : Real) : Prop :=
  letI : TopologicalSpace X.M := X.topology
  letI : ChartedSpace H X.M := X.charted
  letI : IsManifold I ∞ X.M := X.smooth
  letI : SigmaCompactSpace X.M := X.sigmaCompact
  letI : T2Space X.M := X.t2
  ∀ x : X.M, riemannianEDistOf (I := I) X.metric p x ≤ ENNReal.ofReal A →
    Curvature.CurvatureOperator.Derivatives.curvDerivNorm (I := I) k X.metric x ≤ C

structure LocalBoundedGeometryOn
    (X : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (p : X.M) (A : Real) where
  C : Nat → Real
  nonneg : ∀ k : Nat, 0 ≤ C k
  bound : ∀ k : Nat, HasLocalCurvDerivBound (I := I) X p A k (C k)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
def LocalBoundedGeometryOn.ofBoundedGeometry
    (X : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hX : CheegerGromov.Pointed.Bounds.BoundedGeometry (I := I) X) (p : X.M) (A : Real) :
    LocalBoundedGeometryOn (I := I) X p A where
  C := hX.C
  nonneg := hX.nonneg
  bound k := by
    intro x _
    exact hX.bound k x

section

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle fun x : M => TangentSpace I x]

def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curvOrderAtMost (N : Nat) : NormalCoordinates.Jacobi.CurvatureJetTerm → Prop
  | .zero => True
  | .atom _ => True
  | .add x y => x.curvOrderAtMost N ∧ y.curvOrderAtMost N
  | .scale _ x => x.curvOrderAtMost N
  | .curv k slots => k ≤ N ∧ ∀ i, (slots i).curvOrderAtMost N

end

end Metric.LocalJetBounds
end DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates
