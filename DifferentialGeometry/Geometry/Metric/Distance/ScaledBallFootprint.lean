module

public import DifferentialGeometry.Analysis.Calculus.SeedArithmetic
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Calculus.Matrix.Continuity

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Metric

universe u

theorem scaled_seed_closedBall_eq
    {P : OrientedThreeStage.{u}} (g : P.Metric) (y : P.Carrier)
    {Q : ℝ} (hQ : 0 < Q) (R : ℝ) :
    riemannianClosedBallOf (scaleMetric Q hQ g) y R =
      riemannianClosedBallOf g y (R / Real.sqrt Q) := by
  conv_lhs => rw [show R = Real.sqrt Q * (R / Real.sqrt Q) by field_simp]
  exact riemannianClosedBallOf_scaleMetric Q hQ g y _

theorem seed_closedBall_distance
    {P : OrientedThreeStage.{u}} (g : P.Metric) {p y : P.Carrier}
    {H0 r R dCenter d0 : ℝ} (hH : 0 < H0) (hr : 0 < r)
    (hR : 0 ≤ R) (hdCenter : 0 ≤ dCenter)
    (hfit : dCenter + R / Real.sqrt H0 ≤ d0)
    (hcenter : riemannianEDistOf g p y ≤ ENNReal.ofReal (dCenter * r)) :
    ∀ z ∈ riemannianClosedBallOf g y (R / Real.sqrt (H0 * (r ^ 2)⁻¹)),
      riemannianEDistOf g p z ≤ ENNReal.ofReal (d0 * r) := by
  intro z hz
  have hroot : 0 < Real.sqrt H0 := Real.sqrt_pos.mpr hH
  have hrad : R / Real.sqrt (H0 * (r ^ 2)⁻¹) = (R / Real.sqrt H0) * r := by
    rw [sqrt_seed_scale hH hr]
    field_simp
  have hz' : riemannianEDistOf g y z ≤ ENNReal.ofReal ((R / Real.sqrt H0) * r) := by
    change riemannianEDistOf g y z ≤ _ at hz
    rwa [hrad] at hz
  calc
    riemannianEDistOf g p z ≤ riemannianEDistOf g p y + riemannianEDistOf g y z :=
      riemannianEDistOf_triangle _ _ _ _
    _ ≤ ENNReal.ofReal (dCenter * r) + ENNReal.ofReal ((R / Real.sqrt H0) * r) :=
      add_le_add hcenter hz'
    _ = ENNReal.ofReal ((dCenter + R / Real.sqrt H0) * r) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hdCenter hr.le)
        (mul_nonneg (div_nonneg hR hroot.le) hr.le)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (d0 * r) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hfit hr.le)

end DifferentialGeometry.Geometry.Metric
