module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Coordinates
open scoped BigOperators Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [completeSpaceE : CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

include completeSpaceE in
def scalHessFrame
    (g : SmoothRiemannianMetric I M)
    {x₀ : M} {C : LocalChartAt (I := I) x₀} (F : C.Frame)
    {x : M} (hx : x ∈ F.domain)
    (gInv :
      CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (i j : CoordinateIdx (𝕜 := Real) E) : Real :=
  let cov := leviCivitaConnection (I := I) g
  let hcov :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let nablaRic :=
    TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        2 cov hcov Ric)
  let nabla2Ric :=
    TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 cov nablaRic x
  ∑ k : CoordinateIdx (𝕜 := Real) E,
    ∑ l : CoordinateIdx (𝕜 := Real) E,
      gInv k l *
        nabla2Ric (vec4 (I := I) (F.basisAt hx i) (F.basisAt hx j)
          (F.basisAt hx k) (F.basisAt hx l))

omit [I.Boundaryless] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
theorem scalHessFrameSymm
    [FiniteDimensional Real E]
    (g : SmoothRiemannianMetric I M)
    {x₀ : M} {C : LocalChartAt (I := I) x₀} (F : C.Frame)
    {x : M} (hx : x ∈ F.domain)
    (gInv :
      CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (hinv :
      MetricInverseInBasis (I := I) (M := M) g x (F.basisAt hx) gInv)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    scalHessFrame (I := I) (M := M) g F hx gInv i j =
      scalHessFrame (I := I) (M := M) g F hx gInv j i := by
  dsimp only [scalHessFrame]
  exact
    DifferentialGeometry.Geometry.Curvature.Metric.scalar_curvature_hessian_trace_symmetric (I := I) (M := M) (g := g)
      (basis := F.basisAt hx) gInv hinv i j

def frameInvMetric
    (g : SmoothRiemannianMetric I M)
    {x₀ : M} {C : LocalChartAt (I := I) x₀} (F : C.Frame)
    {x : M} (hx : x ∈ F.domain)
    (i j : CoordinateIdx (𝕜 := Real) E) : Real :=
  InverseMetric.basisInvMetric (I := I) (M := M) g x (F.basisAt hx) i j

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] in
theorem frameInvMetric_real
    [FiniteDimensional Real E]
    (g : SmoothRiemannianMetric I M)
    {x₀ : M} {C : LocalChartAt (I := I) x₀} (F : C.Frame)
    {x : M} (hx : x ∈ F.domain) :
    MetricInverseInBasis (I := I) (M := M) g x (F.basisAt hx)
      (frameInvMetric (I := I) (M := M) g F hx) := by
  change MetricInverseInBasis (I := I) (M := M) g x (F.basisAt hx)
    (InverseMetric.basisInvMetric (I := I) (M := M) g x (F.basisAt hx))
  exact basisInvMetric_isInverse (I := I) (M := M) (g := g) (x := x)
    (basis := F.basisAt hx)

def frameScalHess
    (g : SmoothRiemannianMetric I M)
    {x₀ : M} {C : LocalChartAt (I := I) x₀} (F : C.Frame)
    {x : M} (hx : x ∈ F.domain)
    (i j : CoordinateIdx (𝕜 := Real) E) : Real :=
  scalHessFrame (I := I) (M := M) g F hx
    (frameInvMetric (I := I) (M := M) g F hx) i j

omit [I.Boundaryless] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
theorem frameScalHess_symm
    [FiniteDimensional Real E]
    (g : SmoothRiemannianMetric I M)
    {x₀ : M} {C : LocalChartAt (I := I) x₀} (F : C.Frame)
    {x : M} (hx : x ∈ F.domain)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    frameScalHess (I := I) (M := M) g F hx i j =
      frameScalHess (I := I) (M := M) g F hx j i := by
  dsimp only [frameScalHess]
  exact
    scalHessFrameSymm (I := I) (M := M) g F hx
      (frameInvMetric (I := I) (M := M) g F hx)
      (frameInvMetric_real (I := I) (M := M) g F hx) i j

end DifferentialGeometry.Geometry.Connection
