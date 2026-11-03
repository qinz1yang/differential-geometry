module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.LocallyConstant.Basic
public import DifferentialGeometry.Topology.Manifold.BoundaryOrientationContraction

@[expose] public section

set_option autoImplicit false
noncomputable section
open Function Module Filter
open scoped Topology
namespace DifferentialGeometry.Topology.Manifold
variable {X E F : Type*} [TopologicalSpace X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem normalFirstOrientation_eventually_eq (e : X → (ℝ × F) ≃L[ℝ] E)
    (b : Basis (Fin 2) ℝ F) (x : X)
    (he : ContinuousAt (fun y => (e y : (ℝ × F) →L[ℝ] E)) x)
    (o : Orientation ℝ E (Fin 3)) :
    ∀ᶠ y in 𝓝 x, normalFirstOrientation (e y).toLinearEquiv b o =
      normalFirstOrientation (e x).toLinearEquiv b o := by
  simp only [normalFirstOrientation_eq_splitInducedOrientation]
  exact splitInducedOrientation_eventually_eq (Basis.singleton (Fin 1) ℝ) b finSumFinEquiv e x he o

theorem normalFirstOrientation_isLocallyConstant (e : X → (ℝ × F) ≃L[ℝ] E)
    (b : Basis (Fin 2) ℝ F) (he : Continuous (fun y => (e y : (ℝ × F) →L[ℝ] E)))
    (o : Orientation ℝ E (Fin 3)) :
    IsLocallyConstant (fun y => normalFirstOrientation (e y).toLinearEquiv b o) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x =>
    normalFirstOrientation_eventually_eq e b x he.continuousAt o

theorem normalFirstOrientation_locallyConstant_field (e : X → (ℝ × F) ≃L[ℝ] E)
    (b : Basis (Fin 2) ℝ F) (he : Continuous (fun y => (e y : (ℝ × F) →L[ℝ] E)))
    (o : X → Orientation ℝ E (Fin 3)) (ho : IsLocallyConstant o) :
    IsLocallyConstant (fun y => normalFirstOrientation (e y).toLinearEquiv b (o y)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [ho.eventually_eq x, normalFirstOrientation_eventually_eq e b x he.continuousAt (o x)] with y hy heq
  rw [hy]
  exact heq
end DifferentialGeometry.Topology.Manifold
