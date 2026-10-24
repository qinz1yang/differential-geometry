import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.TransitionBounds
import DifferentialGeometry.Analysis.Calculus.MapConvergence.AlmostIsometry

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section FiniteDimensional

variable [FiniteDimensional ℝ E] [CompleteSpace E]

theorem norm_fderiv_sub_id_le_of_metric_isometry
    (B C : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → E)
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hB : ContDiffOn ℝ 1 B U) (hC : ContDiffOn ℝ 1 C V)
    (hf : ContDiffOn ℝ 2 f U) (hmap : MapsTo f U V)
    {mu J DB DC : ℝ} (hmu : 0 < mu) (hJ : 0 ≤ J)
    (hDB : 0 ≤ DB) (hDC : 0 ≤ DC)
    (hmetric : ∀ y ∈ U, ∀ u v,
      B y u v = C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v))
    (hCsym : ∀ y ∈ V, ∀ u v, C y u v = C y v u)
    (hBlower : ∀ y ∈ U, ∀ v, mu * ‖v‖ ^ 2 ≤ B y v v)
    (hBupper : ∀ y ∈ U, ∀ v, B y v v ≤ J * ‖v‖ ^ 2)
    (hClower : ∀ y ∈ V, ∀ v, mu * ‖v‖ ^ 2 ≤ C y v v)
    (hdB : ∀ y ∈ U, ‖fderiv ℝ B y‖ ≤ DB)
    (hdC : ∀ y ∈ V, ‖fderiv ℝ C y‖ ≤ DC)
    {x : E} {rho delta t : ℝ} (ht : 0 < t) (htrho : t ≤ rho)
    (hdelta : 0 ≤ delta) (hfit : closedBall x rho ⊆ U)
    (hzero : ∀ y ∈ closedBall x rho, ‖f y - y‖ ≤ delta) :
    let L := Real.sqrt (J / mu)
    let M := L * (mu⁻¹ * ((3 / 2 : ℝ) * DB)) +
      (mu⁻¹ * ((3 / 2 : ℝ) * DC)) * L ^ 2
    ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ 2 * delta / t + M * t :=
  DifferentialGeometry.Analysis.norm_fderiv_sub_id_le_of_quadratic_form_isometry
    B C f hU hV hB hC hf hmap hmu hJ hDB hDC hmetric hCsym hBlower hBupper
    hClower hdB hdC ht htrho hdelta hfit hzero

theorem mapCPConvergenceOn_one_of_metric_isometries
    (B C : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ) (f : ℕ → E → E)
    {U V K : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {rho mu J DB DC : ℝ} (hrho : 0 < rho) (hmu : 0 < mu) (hJ : 0 ≤ J)
    (hDB : 0 ≤ DB) (hDC : 0 ≤ DC)
    (hfit : ∀ x ∈ K, closedBall x rho ⊆ U)
    (hdata : ∀ᶠ n in atTop,
      ContDiffOn ℝ 1 (B n) U ∧ ContDiffOn ℝ 1 (C n) V ∧
      ContDiffOn ℝ 2 (f n) U ∧ MapsTo (f n) U V ∧
      (∀ x ∈ U, ∀ u v,
        B n x u v = C n (f n x) (fderiv ℝ (f n) x u) (fderiv ℝ (f n) x v)) ∧
      (∀ y ∈ V, ∀ u v, C n y u v = C n y v u) ∧
      (∀ x ∈ U, ∀ v, mu * ‖v‖ ^ 2 ≤ B n x v v) ∧
      (∀ x ∈ U, ∀ v, B n x v v ≤ J * ‖v‖ ^ 2) ∧
      (∀ y ∈ V, ∀ v, mu * ‖v‖ ^ 2 ≤ C n y v v) ∧
      (∀ x ∈ U, ‖fderiv ℝ (B n) x‖ ≤ DB) ∧
      (∀ y ∈ V, ‖fderiv ℝ (C n) y‖ ≤ DC))
    (hzero : TendstoUniformlyOn f (fun x => x) atTop U) :
    MapCPConvergenceOn K 1 f (fun x => x) :=
  DifferentialGeometry.Analysis.mapC1ConvergenceOn_of_quadratic_form_isometries
    B C f hU hV hrho hmu hJ hDB hDC hfit hdata hzero

end FiniteDimensional

end DifferentialGeometry.CheegerGromovCompactness
