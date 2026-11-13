module

public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import DifferentialGeometry.Geometry.Hyperbolic.ModelAtlasBridge
public import DifferentialGeometry.Geometry.Comparison.CurvatureRadius

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.Geometry.Hyperbolic

variable (H : FiniteVolumeHyperbolicModel.{u})

theorem metricRm_eq_neg_quarter (x : H.Carrier) (X Y : TangentSpace (𝓡 3) x) :
    metricRm04StandardAt H.metric x X Y Y X =
      -(1 / 4 : ℝ) * (H.metric.inner x X X * H.metric.inner x Y Y -
        H.metric.inner x X Y * H.metric.inner x X Y) :=
  (DifferentialGeometry.Geometry.hasConstantSectionalCurvature_iff H.metric (-(1 / 4 : ℝ))).mp
    H.curvature.to_canonical x X Y

theorem sectionalBoundedBelowAt_neg_quarter (x : H.Carrier) :
    SectionalBoundedBelowAt H.metric x (-(1 / 4 : ℝ)) := by
  intro v w
  rw [metricRm_eq_neg_quarter H x v w]
  apply le_of_eq
  ring

theorem curvatureRadius_eq_two (y : H.Carrier) :
    curvatureRadius H.metric y = ENNReal.ofReal 2 :=
  DifferentialGeometry.Geometry.curvatureRadius_eq_two_of_sectional_eq_neg_quarter
    (I := 𝓡 3) (M := H.Carrier) (by simp) H.metric
    (fun x X Y => by rw [metricRm_eq_neg_quarter H x X Y]; ring) y

end DifferentialGeometry.Geometry.Hyperbolic
