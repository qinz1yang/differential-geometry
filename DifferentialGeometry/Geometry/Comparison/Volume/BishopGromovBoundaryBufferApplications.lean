import DifferentialGeometry.Geometry.Collapse.CurvatureScaleBalls
import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovBoundaryBuffer
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry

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

variable {P : OrientedThreeStage.{u}} {g : P.Metric}
  {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem latePiece_volume_bounds_at_modified_scale (L : LateCutFamily F K slices) (j : ℕ)
    (C : ConnectedComponents (slices j).stage.Carrier)
    (i : Fin (L.decomposition j C).components.count)
    (p : ((L.decomposition j C).component i).Carrier) {w r ρ w' u ρ' : ℝ}
    (hw : 0 < w) (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ 2 * ρ)
    (hdepth : ENNReal.ofReal (2 * ρ) <
      distanceToBoundary ((L.decomposition j C).component i) (L.metric j C i) p)
    (hvol : ballVolume (L.metric j C i) p r = ENNReal.ofReal (w * r ^ 3))
    (hsec : ∀ q ∈ riemannianBallOf (L.metric j C i) p (2 * ρ),
      SectionalBoundedBelowAt (L.metric j C i) q (-((2 * ρ) ^ 2)⁻¹))
    (hw' : 0 < w') (hu : 0 < u) (hρ' : 0 < ρ') (hρ'u : ρ' ≤ 2 * u)
    (hdepth' : ENNReal.ofReal u <
      distanceToBoundary ((L.decomposition j C).component i) (L.metric j C i) p)
    (hvol' : ballVolume (L.metric j C i) p u = ENNReal.ofReal (w' * u ^ 3))
    (hsec' : ∀ q ∈ riemannianBallOf (L.metric j C i) p u,
      SectionalBoundedBelowAt (L.metric j C i) q (-(u ^ 2)⁻¹)) :
    (ballVolume (L.metric j C i) p (2 * ρ)).toReal / (2 * ρ) ^ 3 ≤
        (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w ∧
      (ballVolume (scaleMetric (ρ ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hρ)) (L.metric j C i))
          p 2).toReal ≤ 8 * (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w ∧
      0 < w' / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
      w' / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
        (ballVolume (L.metric j C i) p ρ').toReal / ρ' ^ 3 := by
  obtain ⟨hpos, hlow⟩ := volume_lower_at_modified_scale_of_distanceToBoundary _ _ p hw' hu hρ'
    hρ'u hdepth' hvol' hsec'
  exact ⟨volume_upper_at_modified_scale_of_distanceToBoundary _ _ p hw hr hρ hrρ hdepth hvol
      hsec,
    scaled_volume_upper_at_modified_scale_of_distanceToBoundary _ _ p hw hr hρ hrρ hdepth hvol
      hsec, hpos, hlow⟩

end DifferentialGeometry.RicciFlow.LongTime.LateCutFamily
