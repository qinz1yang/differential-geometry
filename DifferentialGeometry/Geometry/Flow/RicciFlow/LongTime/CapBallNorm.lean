module

public import DifferentialGeometry.Geometry.Metric.Distance
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Topology.LocalHomeomorphism

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

theorem norm_le_add_of_quad_edist
    (g : SmoothRiemannianMetric ThreeSpaceModel (EuclideanSpace ℝ (Fin 3))) {c : ℝ} (hc : 0 < c)
    (hu : ∀ (x : EuclideanSpace ℝ (Fin 3)) (v : TangentSpace ThreeSpaceModel x),
      StandardCap.metric.inner x v v ≤ c * g.inner x v v)
    {z y : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 ≤ a)
    (hzy : riemannianEDistOf (I := ThreeSpaceModel) g z y ≤ ENNReal.ofReal a) :
    ‖y‖ ≤ ‖z‖ + Real.sqrt c * a := by
  have hcap := edistOf_le_of_quad (I := ThreeSpaceModel) g StandardCap.metric hc hu z y
  have hrad := StandardCap.radial_difference_le_edist z y
  have hmul : riemannianEDistOf (I := ThreeSpaceModel) StandardCap.metric z y ≤
      ENNReal.ofReal (Real.sqrt c * a) := by
    refine hcap.trans ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul' le_rfl hzy
  have h := hrad.trans hmul
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have := (le_abs_self (‖y‖ - ‖z‖)).trans h
  linarith only [this]

end DifferentialGeometry.RicciFlow.LongTime
