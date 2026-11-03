module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tsupport_covariantDerivative_self_subset
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ∀ x : M, TangentSpace I x) :
    tsupport (fun x => D X x (X x)) ⊆ tsupport X := by
  apply closure_mono
  intro x hx hxX
  exact hx ((congrArg (fun v => D X x v) hxX).trans (map_zero _))

theorem hasCompactSupport_covariantDerivative_self
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ∀ x : M, TangentSpace I x) (hX : HasCompactSupport X) :
    HasCompactSupport (fun x => D X x (X x)) :=
  hX.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_covariantDerivative_self_subset D X)

theorem contMDiff_covariantDerivative_self
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    (X : ∀ x : M, TangentSpace I x)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, X x⟩ : TangentBundle I M))) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, D X x (X x)⟩ : TangentBundle I M)) := by
  have hX' : ContMDiff I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1)
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) := by
    rw [ENat.coe_top_add_one]
    exact hX
  exact contMDiffOn_univ.mp
    (DifferentialGeometry.Geometry.Curvature.covApply_contMDiffOn (cov := D) hX hX')

end DifferentialGeometry.Geometry.Connection
