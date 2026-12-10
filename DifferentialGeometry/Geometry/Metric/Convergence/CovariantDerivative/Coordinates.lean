module

public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.CoordFrameStep
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative


open scoped Manifold ContDiff _root_.Topology BigOperators

open DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem metricCovDeriv_succ_apply_section
    (h gRef : SmoothRiemannianMetric I M) (a : Nat)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x : M) (slots : Fin (a + 2) → TangentSpace I x) :
    metricCovDeriv (I := I) h gRef (a + 1) x (Fin.cons (X x) slots) =
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (a + 2) (leviCivitaConnection (I := I) gRef) X
        (metricCovDeriv (I := I) h gRef a) x slots := by
  rw [metricCovDeriv_succ, metricCovDerivStep_apply, TensorNabla.Iterated.totalNabla0SFun_apply_section]

omit [IsManifold I 1 M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem metricCovDeriv_succ_component_coordFrame
    (h gRef : SmoothRiemannianMetric I M) (a : Nat) (x : M)
    (I0 : Fin (a + 3) → CoordinateIdx (𝕜 := Real) E) :
    component0S (I := I) (coordinateFrameAtToBasis (I := I) x)
        (metricCovDeriv (I := I) h gRef (a + 1) x) I0 =
      NablaComponents.coordDeriv0SAt (I := I) (coordinateFrameAt (I := I) x (I0 0)) x
          (metricCovDeriv (I := I) h gRef a) (Fin.tail I0)
        - ∑ p : Fin (a + 2), ∑ k : CoordinateIdx (𝕜 := Real) E,
            Connection.christoffelAlongInFrame (leviCivitaConnection (I := I) gRef)
              (coordinateFrameAt (I := I) x)
              (coordinateFrameAt_isLocalFrame_one (I := I) x) x
              (coordinateFrameAt (I := I) x (I0 0) x) (Fin.tail I0 p) k *
            coordComponent0SAt (I := I) (metricCovDeriv (I := I) h gRef a x)
              (Function.update (Fin.tail I0) p k) := by
  classical
  rw [component0S_apply]
  simp only [coordinateFrameAt_toBasis_apply]
  obtain ⟨sec, hsec⟩ :=
    (coordinateFrameAt_isLocalFrame (I := I) x).exists_contMDiffSection_eqOn_nhd
      (coordinateFrameSet_open (I := I) x) (coordinateFrameAt_mem (I := I) x)
  have hsecx : ∀ i : CoordinateIdx (𝕜 := Real) E,
      sec i x = coordinateFrameAt (I := I) x i x :=
    fun i => (hsec.mono fun y hy => hy i).self_of_nhds
  have hslots :
      (fun q : Fin (a + 3) => coordinateFrameAt (I := I) x (I0 q) x) =
        Fin.cons (sec (I0 0) x)
          (fun p : Fin (a + 2) => coordinateFrameAt (I := I) x (Fin.tail I0 p) x) := by
    funext q
    refine Fin.cases ?_ (fun p => ?_) q
    · rw [Fin.cons_zero, hsecx (I0 0)]
    · rw [Fin.cons_succ]; rfl
  have hcd :
      NablaComponents.coordDeriv0SAt (I := I) (fun y : M => sec (I0 0) y) x
          (fun y : M => metricCovDeriv (I := I) h gRef a y) (Fin.tail I0) =
        NablaComponents.coordDeriv0SAt (I := I) (coordinateFrameAt (I := I) x (I0 0)) x
          (metricCovDeriv (I := I) h gRef a) (Fin.tail I0) := by
    simp only [NablaComponents.coordDeriv0SAt]
    rw [hsecx (I0 0)]
  rw [hslots,
    metricCovDeriv_succ_apply_section (I := I) h gRef a (sec (I0 0)) x
      (fun p : Fin (a + 2) => coordinateFrameAt (I := I) x (Fin.tail I0 p) x),
    NablaComponents.nabla0SFun_eval_coordFrame (I := I) (leviCivitaConnection (I := I) gRef)
      (sec (I0 0)) (metricCovDeriv (I := I) h gRef a) x (Fin.tail I0)]
  simp only [hsecx]
  rw [hcd]


end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
