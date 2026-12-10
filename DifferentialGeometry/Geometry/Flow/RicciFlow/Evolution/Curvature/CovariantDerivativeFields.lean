module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature

public import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeRealization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Components
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.Trace
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open DifferentialGeometry.Geometry.Coordinates
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
section Solution

def nablaRm04Field
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5 :=
  totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    4 (S.connection t) (S.rm04 t)
    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      4 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) (S.rm04 t))

def nabla2Rm04Field
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 6 :=
  totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    5 (S.connection t) (nablaRm04Field (I := I) S t)
    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      5 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t)
      (nablaRm04Field (I := I) S t))

def nabla3Rm04Field
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 7 :=
  totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    6 (S.connection t) (nabla2Rm04Field (I := I) S t)
    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      6 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t)
      (nabla2Rm04Field (I := I) S t))

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaRm04Field_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 (S.connection t) (S.rm04 t) (nablaRm04Field (I := I) S t) :=
  totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    4 (S.connection t) (S.rm04 t)
    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      4 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) (S.rm04 t))

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nabla2Rm04Field_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 (S.connection t) (nablaRm04Field (I := I) S t)
      (nabla2Rm04Field (I := I) S t) :=
  totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    5 (S.connection t) (nablaRm04Field (I := I) S t)
    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      5 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t)
      (nablaRm04Field (I := I) S t))

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nabla3Rm04Field_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      6 (S.connection t) (nabla2Rm04Field (I := I) S t)
      (nabla3Rm04Field (I := I) S t) :=
  totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    6 (S.connection t) (nabla2Rm04Field (I := I) S t)
    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      6 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t)
      (nabla2Rm04Field (I := I) S t))

def solutionChristoffelComponents
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (x₀ : M) :
    Real → M → CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E →
      CoordinateIdx (𝕜 := Real) E → Real :=
  fun t x =>
    Connection.christoffelSymbolInFrame (S.connection t)
      (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x

def solutionCurvatureComponents
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (x₀ : M) :
    Real → M → (Fin 4 → CoordinateIdx (𝕜 := Real) E) → Real :=
  fun t => frameComp0S (I := I) (S.rm04 t) (coordinateFrameAt (I := I) x₀)

omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
@[simp] theorem solutionCurvatureComponents_apply
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (x₀ : M)
    (t : Real) (x : M) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    solutionCurvatureComponents (I := I) S x₀ t x m =
      S.rm04 t x (fun q => coordinateFrameAt (I := I) x₀ (m q) x) := rfl

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem iteratedRmComp_one_eq_nablaRm04Field
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real)
    {x : M} (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (n : Fin 5 → CoordinateIdx (𝕜 := Real) E) :
    iteratedRmComp (I := I) (coordinateFrameAt (I := I) x₀)
        (solutionChristoffelComponents (I := I) S x₀) (solutionCurvatureComponents (I := I) S x₀) 1 t x n =
      nablaRm04Field (I := I) S t x
        (frameTuple (I := I) (coordinateFrameAt (I := I) x₀) x n) := by
  rw [iteratedRmComp_succ]
  simp only [iteratedRmComp_zero]
  exact covDerivStepComp_frameComp_eq
    (I := I) (S.connection t) (S.rm04 t) (nablaRm04Field (I := I) S t)
    (nablaRm04Field_realizes (I := I) S t)
    (coordinateFrameAt (I := I) x₀)
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
    (coordinateFrameSet_open (I := I) x₀) hx n

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem iteratedRmComp_two_eq_nabla2Rm04Field
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real)
    (n : Fin 6 → CoordinateIdx (𝕜 := Real) E) :
    iteratedRmComp (I := I) (coordinateFrameAt (I := I) x₀)
        (solutionChristoffelComponents (I := I) S x₀) (solutionCurvatureComponents (I := I) S x₀) 2 t x₀ n =
      nabla2Rm04Field (I := I) S t x₀
        (frameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ n) := by
  classical
  set frame := coordinateFrameAt (I := I) x₀ with hframe_def
  have hlevel1 :
      (fun y : M =>
          iteratedRmComp (I := I) frame
            (solutionChristoffelComponents (I := I) S x₀) (solutionCurvatureComponents (I := I) S x₀) 1 t y) =ᶠ[nhds x₀]
        fun y : M =>
          frameComp0S (I := I) (nablaRm04Field (I := I) S t) frame y := by
    refine Filter.eventually_of_mem
      ((coordinateFrameSet_open (I := I) x₀).mem_nhds (coordinateFrameAt_mem (I := I) x₀))
      ?_
    intro y hy
    funext m
    simpa [frameComp0S, hframe_def] using
      iteratedRmComp_one_eq_nablaRm04Field (I := I) S x₀ t hy m
  rw [iteratedRmComp_succ]
  have hext :
      frameDirectionalDerivatives (I := I) frame
          (fun y : M =>
            iteratedRmComp (I := I) frame
              (solutionChristoffelComponents (I := I) S x₀) (solutionCurvatureComponents (I := I) S x₀) 1 t y) x₀ =
        frameDirectionalDerivatives (I := I) frame
          (frameComp0S (I := I) (nablaRm04Field (I := I) S t) frame) x₀ := by
    funext m d
    simp only [frameDirectionalDerivatives]
    refine MetricCompatibility.deriv_congr_nhds (I := I) _ ?_
    exact hlevel1.mono fun y hy => congrFun hy m
  have hbase :
      iteratedRmComp (I := I) frame
          (solutionChristoffelComponents (I := I) S x₀) (solutionCurvatureComponents (I := I) S x₀) 1 t x₀ =
        frameComp0S (I := I) (nablaRm04Field (I := I) S t) frame x₀ :=
    hlevel1.self_of_nhds
  rw [hext, hbase]
  exact covDerivStepComp_frameComp_eq
    (I := I) (S.connection t) (nablaRm04Field (I := I) S t)
    (nabla2Rm04Field (I := I) S t)
    (nabla2Rm04Field_realizes (I := I) S t)
    frame
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
    (coordinateFrameSet_open (I := I) x₀) (coordinateFrameAt_mem (I := I) x₀) n

end Solution

section RicciIdentity

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nabla0SSectionRealizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Nabla0SSectionRealizes (I := I) 4
      (S.connection t) (S.rm04 t) (nablaRm04Field (I := I) S t) := by
  intro y X slots
  exact nablaRm04Field_realizes (I := I) S t X y slots

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaRm04_nabla0SSectionRealizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Nabla0SSectionRealizes (I := I) 5
      (S.connection t) (nablaRm04Field (I := I) S t)
      (nabla2Rm04Field (I := I) S t) := by
  intro y X slots
  exact nabla2Rm04Field_realizes (I := I) S t X y slots

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nabla20SRealizesAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M) :
    DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.SecondNablaRealizesAt (I := I) 4
      (S.connection t) (S.rm04 t) (nablaRm04Field (I := I) S t) x
      (nabla2Rm04Field (I := I) S t x) := by
  refine ⟨nabla0SSectionRealizes (I := I) S t, ?_⟩
  intro X slots
  exact nabla2Rm04Field_realizes (I := I) S t X x slots

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaRm04_nabla20SRealizesAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M) :
    DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.SecondNablaRealizesAt (I := I) 5
      (S.connection t) (nablaRm04Field (I := I) S t)
      (nabla2Rm04Field (I := I) S t) x
      (nabla3Rm04Field (I := I) S t x) := by
  refine ⟨nablaRm04_nabla0SSectionRealizes (I := I) S t, ?_⟩
  intro X slots
  exact nabla3Rm04Field_realizes (I := I) S t X x slots

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem ricciIdentityAt
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M) :
    DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Tensor0SRicciIdentityAt (I := I)
      (S.rm13 (t : Real)) (S.rm04 (t : Real) x)
      (nabla2Rm04Field (I := I) S (t : Real) x) := by
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (S.connection (t : Real)) (1 : WithTop ℕ∞) :=
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.contMDiffCovariantDerivativeLocally_one (I := I) S (t : Real)
  have htor : (S.connection (t : Real)).torsion x = 0 := by
    have htf :=
      DifferentialGeometry.Geometry.Connection.torsionFree_of_isLeviCivita
        (I := I) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.isLeviCivita_regular (I := I) S t)
    simpa [DifferentialGeometry.Geometry.Connection.IsTorsionFreeAt] using htf x
  exact DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.tensor0S_ricciIdentity_of_torsionFree
    (I := I) (S.connection (t : Real)) hcov (S.rm13 (t : Real))
    (S.rm04 (t : Real)) (nablaRm04Field (I := I) S (t : Real))
    (S.rm04 (t : Real) x) (nablaRm04Field (I := I) S (t : Real) x)
    (nabla2Rm04Field (I := I) S (t : Real) x)
    (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm13RealizesConnection (I := I) S (t : Real)) rfl rfl
    (nabla20SRealizesAt (I := I) S (t : Real) x) htor

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaRm04_ricciIdentityAt
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M) :
    DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Tensor0SRicciIdentityAt (I := I)
      (S.rm13 (t : Real)) (nablaRm04Field (I := I) S (t : Real) x)
      (nabla3Rm04Field (I := I) S (t : Real) x) := by
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (S.connection (t : Real)) (1 : WithTop ℕ∞) :=
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.contMDiffCovariantDerivativeLocally_one (I := I) S (t : Real)
  have htor : (S.connection (t : Real)).torsion x = 0 := by
    have htf :=
      DifferentialGeometry.Geometry.Connection.torsionFree_of_isLeviCivita
        (I := I) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.isLeviCivita_regular (I := I) S t)
    simpa [DifferentialGeometry.Geometry.Connection.IsTorsionFreeAt] using htf x
  exact DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.tensor0S_ricciIdentity_of_torsionFree
    (I := I) (S.connection (t : Real)) hcov (S.rm13 (t : Real))
    (nablaRm04Field (I := I) S (t : Real)) (nabla2Rm04Field (I := I) S (t : Real))
    (nablaRm04Field (I := I) S (t : Real) x)
    (nabla2Rm04Field (I := I) S (t : Real) x)
    (nabla3Rm04Field (I := I) S (t : Real) x)
    (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm13RealizesConnection (I := I) S (t : Real)) rfl rfl
    (nablaRm04_nabla20SRealizesAt (I := I) S (t : Real) x) htor

end RicciIdentity

end DifferentialGeometry.RicciFlow
