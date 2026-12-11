module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve
public import DifferentialGeometry.Geometry.Connection.TensorNabla.AlongCurve

public section

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative




open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem tensor_eval_deriv {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (γ : Real → M) (V : Fin s → (r : Real) → TangentSpace I (γ r))
    (t : Real)
    (hγ : MDifferentiableAt 𝓘(Real, Real) I γ t)
    (hV : ∀ a, DifferentiableAt Real (CovariantDerivativeAlong.chartRepAt (I := I) γ (V a) t) t) :
    HasDerivAt (fun r => A (γ r) (fun a => V a r))
      (TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          s (leviCivitaConnection (I := I) g) A (γ t)
          (Fin.cons ((mfderiv 𝓘(Real, Real) I γ t) (1 : Real)) (fun a => V a t)) +
        ∑ a, A (γ t)
          (Function.update (fun b => V b t) a
            (CovariantDerivativeAlong.covDerivAlong (I := I) g γ (V a) t))) t := by
  have h := tensor0SField_hasDerivAt_evalAlong (I := I)
    (cov := leviCivitaConnection (I := I) g) A γ V t hγ
    (BoundarylessManifold.isInteriorPoint (I := I)) hV
  have hdw : ∀ a, (leviCivitaConnection (I := I) g).derivAlongWithin γ (V a) Set.univ t =
      CovariantDerivativeAlong.covDerivAlong (I := I) g γ (V a) t := by
    intro a
    exact derivAlongWithin_leviCivita_eq_covDerivAlong (I := I) g γ (V a)
      (J := Set.univ) (t := t) (by simp) hγ
      (BoundarylessManifold.isInteriorPoint (I := I))
  simpa only [hdw] using h




end DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
