module

public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CrossSpaceTransition

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Topology

namespace DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet

theorem fderiv_fderiv_eq_raisedKoszulOp_of_pullback {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ContinuousDualEquiv E] [FiniteDimensional ℝ E]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {b c : E → E →L[ℝ] E →L[ℝ] ℝ} {Φ : E → E}
    (hc : ContDiffOn ℝ 1 c V) (hcsymm : ∀ z ∈ V, ∀ u v : E, c z u v = c z v u)
    (hcco : ∀ z ∈ V, IsCoercive (c z)) (hΦ : ContDiffOn ℝ 2 Φ U) (hΦUV : MapsTo Φ U V)
    (hΦinv : ∀ y ∈ U, (fderiv ℝ Φ y).IsInvertible)
    (hpull : ∀ y ∈ U, ∀ u v : E, b y u v = c (Φ y) (fderiv ℝ Φ y u) (fderiv ℝ Φ y v))
    {y : E} (hy : y ∈ U) (X u : E) :
    fderiv ℝ (fderiv ℝ Φ) y X u =
      fderiv ℝ Φ y (Geodesic.Equation.MetricSpray.raisedKoszulOp (b y) (fderiv ℝ b y) X u) -
        Geodesic.Equation.MetricSpray.raisedKoszulOp (c (Φ y)) (fderiv ℝ c (Φ y)) (fderiv ℝ Φ y X)
          (fderiv ℝ Φ y u) := by
  have hBco : IsCoercive (b y) := isCoercive_of_pullback hcco hΦUV hΦinv hpull y hy
  have hCco : IsCoercive (c (Φ y)) := hcco (Φ y) (hΦUV hy)
  have h' : fderiv ℝ (fderiv ℝ Φ) y X u =
      fderiv ℝ Φ y (Geodesic.Equation.koszulVec hBco (fderiv ℝ b y) X u) -
        Geodesic.Equation.koszulVec hCco (fderiv ℝ c (Φ y)) (fderiv ℝ Φ y X) (fderiv ℝ Φ y u) := by
    let _ : ContinuousDualEquiv E := IsCoercive.continuousDualEquivOfFiniteDimensional
    simpa only [Geodesic.Equation.raisedKoszulOp_eq hBco, Geodesic.Equation.raisedKoszulOp_eq hCco] using
      fderiv_fderiv_eq_raisedKoszulOp_of_pullback_cross hU hV hc hcsymm hcco hΦ hΦUV hΦinv hpull hy X u
  rw [Geodesic.Equation.raisedKoszulOp_eq hBco, Geodesic.Equation.raisedKoszulOp_eq hCco]
  exact h'

private theorem bundleMapCovDeriv_pullback_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A C : E → E →L[ℝ] E →L[ℝ] E) (Φ : E → E) (y X u : E) :
    Geometry.Connection.bundleMapCovDeriv A (Geometry.Connection.pullbackConnectionForm C Φ)
        (fderiv ℝ Φ) y X u =
      fderiv ℝ (fderiv ℝ Φ) y X u + C (Φ y) (fderiv ℝ Φ y X) (fderiv ℝ Φ y u) -
        fderiv ℝ Φ y (A y X u) :=
  rfl

theorem bundleMapCovDeriv_raisedKoszulOp_of_pullback {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ContinuousDualEquiv E] [FiniteDimensional ℝ E]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {b c : E → E →L[ℝ] E →L[ℝ] ℝ} {Φ : E → E}
    (hc : ContDiffOn ℝ 1 c V) (hcsymm : ∀ z ∈ V, ∀ u v : E, c z u v = c z v u)
    (hcco : ∀ z ∈ V, IsCoercive (c z)) (hΦ : ContDiffOn ℝ 2 Φ U) (hΦUV : MapsTo Φ U V)
    (hΦinv : ∀ y ∈ U, (fderiv ℝ Φ y).IsInvertible)
    (hpull : ∀ y ∈ U, ∀ u v : E, b y u v = c (Φ y) (fderiv ℝ Φ y u) (fderiv ℝ Φ y v)) :
    ∀ y ∈ U, ∀ X u : E,
      Geometry.Connection.bundleMapCovDeriv
        (fun z => (Geodesic.Equation.MetricSpray.raisedKoszulOp (b z) (fderiv ℝ b z) : E →L[ℝ] E →L[ℝ] E))
        (Geometry.Connection.pullbackConnectionForm
          (fun z => (Geodesic.Equation.MetricSpray.raisedKoszulOp (c z) (fderiv ℝ c z) : E →L[ℝ] E →L[ℝ] E)) Φ)
        (fderiv ℝ Φ) y X u = 0 := by
  intro y hy X u
  rw [bundleMapCovDeriv_pullback_apply,
    fderiv_fderiv_eq_raisedKoszulOp_of_pullback hU hV hc hcsymm hcco hΦ hΦUV hΦinv hpull hy X u]
  exact sub_eq_zero.mpr (sub_add_cancel _ _)

theorem coefficientRm04_transition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {b c : E → E →L[ℝ] E →L[ℝ] ℝ} {Φ : E → E}
    (hc : ContDiffOn ℝ 2 c V) (hcsymm : ∀ z ∈ V, ∀ u v : E, c z u v = c z v u)
    (hcco : ∀ z ∈ V, IsCoercive (c z)) (hΦ : ContDiffOn ℝ 3 Φ U) (hΦUV : MapsTo Φ U V)
    (hΦinv : ∀ y ∈ U, (fderiv ℝ Φ y).IsInvertible)
    (hpull : ∀ y ∈ U, ∀ u v : E, b y u v = c (Φ y) (fderiv ℝ Φ y u) (fderiv ℝ Φ y v))
    {x : E} (hx : x ∈ U) (X Y Z W : E) :
    DifferentialGeometry.Geometry.Metric.Convergence.Curvature.coefficientRm04 b x X Y Z W =
      DifferentialGeometry.Geometry.Metric.Convergence.Curvature.coefficientRm04 c (Φ x) (fderiv ℝ Φ x X) (fderiv ℝ Φ x Y) (fderiv ℝ Φ x Z)
        (fderiv ℝ Φ x W) := by
  exact coefficientRm04_transition_cross hU hV hc hcsymm hcco hΦ hΦUV hΦinv hpull hx X Y Z W

end DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet
