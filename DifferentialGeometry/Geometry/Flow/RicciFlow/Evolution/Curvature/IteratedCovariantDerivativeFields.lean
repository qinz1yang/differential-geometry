module

public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantCurvatureFields
public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantDerivativeFields
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.CovariantDerivativeFields
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open _root_.Bundle
open DifferentialGeometry.Geometry.Coordinates
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Field

variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

end Field

section Bridge

variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem iteratedRmComp_eq_nablaKRm04Field
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real) :
    ∀ (k : ℕ) {x : M}, x ∈ coordinateFrameSet (I := I) x₀ →
      ∀ n : Fin (4 + k) → CoordinateIdx (𝕜 := Real) E,
        iteratedRmComp (I := I) (coordinateFrameAt (I := I) x₀)
            (solutionChristoffelComponents (I := I) S x₀) (solutionCurvatureComponents (I := I) S x₀) k t x n =
          DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x
            (frameTuple (I := I) (coordinateFrameAt (I := I) x₀) x n) := by
  classical
  set frame := coordinateFrameAt (I := I) x₀ with hframe_def
  intro k
  induction k with
  | zero =>
      intro x hx n
      simp only [iteratedRmComp_zero, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero, solutionCurvatureComponents,
        frameComp0S, hframe_def]
  | succ k ih =>
      intro x hx n
      have hlevelk :
          (fun y : M =>
              iteratedRmComp (I := I) frame
                (solutionChristoffelComponents (I := I) S x₀) (solutionCurvatureComponents (I := I) S x₀) k t y) =ᶠ[nhds x]
            fun y : M =>
              frameComp0S (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k) frame y := by
        refine Filter.eventually_of_mem
          ((coordinateFrameSet_open (I := I) x₀).mem_nhds hx) ?_
        intro y hy
        funext m
        simpa [frameComp0S, hframe_def] using ih hy m
      rw [iteratedRmComp_succ]
      have hext :
          frameDirectionalDerivatives (I := I) frame
              (fun y : M =>
                iteratedRmComp (I := I) frame
                  (solutionChristoffelComponents (I := I) S x₀) (solutionCurvatureComponents (I := I) S x₀) k t y) x =
            frameDirectionalDerivatives (I := I) frame
              (frameComp0S (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k) frame) x := by
        funext m d
        simp only [frameDirectionalDerivatives]
        refine MetricCompatibility.deriv_congr_nhds (I := I) _ ?_
        exact hlevelk.mono fun y hy => congrFun hy m
      have hbase :
          iteratedRmComp (I := I) frame
              (solutionChristoffelComponents (I := I) S x₀) (solutionCurvatureComponents (I := I) S x₀) k t x =
            frameComp0S (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k) frame x :=
        hlevelk.self_of_nhds
      rw [hext, hbase]
      have hstep :=
        covDerivStepComp_frameComp_eq
          (I := I) (S.connection t) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k)
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t (k + 1))
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_realizes (I := I) S t k)
          frame
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
          (coordinateFrameSet_open (I := I) x₀) hx n
      simpa [solutionChristoffelComponents, hframe_def] using hstep

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem iteratedRmComp_one_eq_nablaKRm04Field
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real)
    {x : M} (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (n : Fin (4 + 1) → CoordinateIdx (𝕜 := Real) E) :
    iteratedRmComp (I := I) (coordinateFrameAt (I := I) x₀)
        (solutionChristoffelComponents (I := I) S x₀) (solutionCurvatureComponents (I := I) S x₀) 1 t x n =
      DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 1 x
        (frameTuple (I := I) (coordinateFrameAt (I := I) x₀) x n) :=
  iteratedRmComp_eq_nablaKRm04Field (I := I) S x₀ t 1 hx n

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem iteratedRmComp_eq_nablaKRm04Field_of_isLocalFrameOn
    {Idx : Type*} [Fintype Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (frame : Idx → (y : M) → TangentSpace I y) {u : Set M}
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u) (hu : IsOpen u) :
    ∀ (k : ℕ) {x : M}, x ∈ u →
      ∀ n : Fin (4 + k) → Idx,
        iteratedRmComp (I := I) frame
            (fun s y => Connection.christoffelSymbolInFrame (S.connection s) frame hframe y)
            (fun s => frameComp0S (I := I) (S.rm04 s) frame) k t x n =
          DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x (frameTuple (I := I) frame x n) := by
  classical
  intro k
  induction k with
  | zero =>
      intro x _hx n
      simp only [iteratedRmComp_zero, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero, frameComp0S]
  | succ k ih =>
      intro x hx n
      have hlevelk :
          (fun y : M =>
              iteratedRmComp (I := I) frame
                (fun s y => Connection.christoffelSymbolInFrame (S.connection s) frame hframe y)
                (fun s => frameComp0S (I := I) (S.rm04 s) frame) k t y) =ᶠ[nhds x]
            fun y : M =>
              frameComp0S (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k) frame y := by
        refine Filter.eventually_of_mem (hu.mem_nhds hx) ?_
        intro y hy
        funext m
        simpa [frameComp0S] using ih hy m
      rw [iteratedRmComp_succ]
      have hext :
          frameDirectionalDerivatives (I := I) frame
              (fun y : M =>
                iteratedRmComp (I := I) frame
                  (fun s y => Connection.christoffelSymbolInFrame (S.connection s) frame hframe y)
                  (fun s => frameComp0S (I := I) (S.rm04 s) frame) k t y) x =
            frameDirectionalDerivatives (I := I) frame
              (frameComp0S (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k) frame) x := by
        funext m d
        simp only [frameDirectionalDerivatives]
        refine MetricCompatibility.deriv_congr_nhds (I := I) _ ?_
        exact hlevelk.mono fun y hy => congrFun hy m
      have hbase :
          iteratedRmComp (I := I) frame
              (fun s y => Connection.christoffelSymbolInFrame (S.connection s) frame hframe y)
              (fun s => frameComp0S (I := I) (S.rm04 s) frame) k t x =
            frameComp0S (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k) frame x :=
        hlevelk.self_of_nhds
      rw [hext, hbase]
      have hstep :=
        covDerivStepComp_frameComp_eq
          (I := I) (S.connection t) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k)
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t (k + 1))
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_realizes (I := I) S t k)
          frame hframe hu hx n
      simpa using hstep

end Bridge

section RicciIdentity

variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

end RicciIdentity

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

end DifferentialGeometry.RicciFlow
