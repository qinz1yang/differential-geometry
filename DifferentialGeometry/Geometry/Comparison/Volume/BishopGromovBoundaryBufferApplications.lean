import DifferentialGeometry.Geometry.Collapse.CurvatureScaleBalls
import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovBoundaryBuffer
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology
open scoped ENNReal Manifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem localBishopGromov_at_curvatureScale_of_distanceToBoundary (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) (p : W.Carrier)
    (hfin : curvatureRadius g p ≠ ⊤)
    (hdepth : curvatureRadius g p < distanceToBoundary W g p) {s : ℝ} (hs : 0 < s)
    (hsR : s ≤ (curvatureRadius g p).toReal) :
    0 < (ballVolume g p s).toReal ∧ 0 < (ballVolume g p (curvatureRadius g p).toReal).toReal ∧
      ballVolume g p s < ⊤ ∧ ballVolume g p (curvatureRadius g p).toReal < ⊤ ∧
      (ballVolume g p (curvatureRadius g p).toReal).toReal / (ballVolume g p s).toReal ≤
        modelVolume (-(((curvatureRadius g p).toReal) ^ 2)⁻¹) 3 (curvatureRadius g p).toReal /
          modelVolume (-(((curvatureRadius g p).toReal) ^ 2)⁻¹) 3 s ∧
      modelVolume (-(((curvatureRadius g p).toReal) ^ 2)⁻¹) 3 s /
          modelVolume (-(((curvatureRadius g p).toReal) ^ 2)⁻¹) 3 (curvatureRadius g p).toReal ≤
        (ballVolume g p s).toReal / (ballVolume g p (curvatureRadius g p).toReal).toReal := by
  have hdepth' : ENNReal.ofReal (curvatureRadius g p).toReal < distanceToBoundary W g p := by
    rwa [ENNReal.ofReal_toReal hfin]
  exact localBishopGromov_relative_ratios_of_distanceToBoundary W g p
    (inv_nonneg.mpr (sq_nonneg _)) hs hsR hdepth'
    (sectionalBoundedBelowAt_of_curvatureRadius_ne_top g hfin)

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.RicciFlow.LongTime.LateCutFamily

universe u

end DifferentialGeometry.RicciFlow.LongTime.LateCutFamily
