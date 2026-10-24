import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.ODE.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import DifferentialGeometry.Analysis.ODE.SprayNaturality

set_option autoImplicit false

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_tangent_lift_geodesic_spray
    {A : E → E →L[ℝ] E →L[ℝ] E} {C : F → F →L[ℝ] F →L[ℝ] F}
    {f : E → F} {z : E × E} (hf : ContDiffAt ℝ 2 f z.1)
    (hcompat : ∀ v,
      fderiv ℝ (fderiv ℝ f) z.1 v v +
          C (f z.1) (fderiv ℝ f z.1 v) (fderiv ℝ f z.1 v) =
        fderiv ℝ f z.1 (A z.1 v v)) :
    fderiv ℝ (fun p : E × E => (f p.1, fderiv ℝ f p.1 p.2)) z
        (z.2, -A z.1 z.2 z.2) =
      (fderiv ℝ f z.1 z.2,
        -C (f z.1) (fderiv ℝ f z.1 z.2) (fderiv ℝ f z.1 z.2)) :=
  DifferentialGeometry.Analysis.ODE.fderiv_tangent_lift_of_second_order hf hcompat

theorem isIntegralCurveOn_tangent_lift_geodesic
    {A : E → E →L[ℝ] E →L[ℝ] E} {C : F → F →L[ℝ] F →L[ℝ] F}
    {f : E → F} {γ : ℝ → E × E} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ z => (z.2, -A z.1 z.2 z.2)) s)
    (hf : ∀ t ∈ s, ContDiffAt ℝ 2 f (γ t).1)
    (hcompat : ∀ t ∈ s, ∀ v,
      fderiv ℝ (fderiv ℝ f) (γ t).1 v v +
          C (f (γ t).1) (fderiv ℝ f (γ t).1 v) (fderiv ℝ f (γ t).1 v) =
        fderiv ℝ f (γ t).1 (A (γ t).1 v v)) :
    IsIntegralCurveOn (fun t => (f (γ t).1, fderiv ℝ f (γ t).1 (γ t).2))
      (fun _ z => (z.2, -C z.1 z.2 z.2)) s :=
  DifferentialGeometry.Analysis.ODE.isIntegralCurveOn_tangentLift_of_second_order
    hγ hf hcompat

end DifferentialGeometry.Geometry.Connection
