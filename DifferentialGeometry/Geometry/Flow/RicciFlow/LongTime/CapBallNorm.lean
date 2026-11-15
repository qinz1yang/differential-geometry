module

public import DifferentialGeometry.Geometry.Metric.Distance
public import DifferentialGeometry.Geometry.Metric.Comparison.RadialLipschitz
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Topology.LocalHomeomorphism

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

theorem norm_le_add_of_quad_edist
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (EuclideanSpace ℝ (Fin 3))) {c : ℝ} (hc : 0 < c)
    (hu : ∀ (x : EuclideanSpace ℝ (Fin 3)) (v : TangentSpace Topology.Manifold.ThreeSpaceModel x),
      Geometry.Neck.StandardCap.metric.inner x v v ≤ c * g.inner x v v)
    {z y : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 ≤ a)
    (hzy : riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel) g z y ≤ ENNReal.ofReal a) :
    ‖y‖ ≤ ‖z‖ + Real.sqrt c * a := by
  have hf : ∀ y z : EuclideanSpace ℝ (Fin 3),
      ‖y‖ ≤ ‖z‖ +
        (riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel) Geometry.Neck.StandardCap.metric y z).toReal := by
    intro y z
    have hfin : riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel) Geometry.Neck.StandardCap.metric z y ≠ ⊤ :=
      riemannianEDistOf_ne_top (I := Topology.Manifold.ThreeSpaceModel) Geometry.Neck.StandardCap.metric z y
    have hrad := ENNReal.toReal_mono hfin
      (Geometry.Neck.StandardCap.radial_difference_le_edist z y)
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hrad
    have h1 : ‖y‖ - ‖z‖ ≤ |‖y‖ - ‖z‖| := le_abs_self _
    rw [riemannianEDistOf_comm]
    linarith
  exact DifferentialGeometry.Geometry.Metric.le_add_of_quad_le_of_edist_le
    (I := Topology.Manifold.ThreeSpaceModel) (M := EuclideanSpace ℝ (Fin 3))
    Geometry.Neck.StandardCap.metric g hc hu hf ha hzy

end DifferentialGeometry.RicciFlow.LongTime
