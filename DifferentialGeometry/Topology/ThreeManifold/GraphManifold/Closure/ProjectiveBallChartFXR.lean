import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.ProjectiveHeightFXR
import DifferentialGeometry.Topology.Manifold.BallChartOrientation
import DifferentialGeometry.Topology.Manifold.BallChartOpenImage
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OppositeSum

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)

def rp3Hemisphere_FXR : TopologicalSpace.Opens sphereW.Carrier :=
  ⟨{x | 0 < sphereHeight x}, isOpen_lt continuous_const contMDiff_sphereHeight.continuous⟩

theorem rp3Cover_injOn_FXR (x x' : sphereW.Carrier) (hx : 0 < sphereHeight x)
    (hx' : 0 < sphereHeight x') (h : rp3Cover_FXR x = rp3Cover_FXR x') : x = x' := by
  have h1 : SphericalSpaceFormGroup.antipodal.projection x.down =
      SphericalSpaceFormGroup.antipodal.projection x'.down := congrArg ULift.down h
  rcases antipodal_orbit_cases_FXR x.down x'.down h1 with h2 | h2
  · exact ULift.ext (Subtype.ext h2.symm)
  · exfalso
    have h3 : sphereHeight x' = -sphereHeight x := by
      unfold sphereHeight spherePoint
      rw [h2, inner_neg_left]
    linarith

theorem antipodal_projection_neg_FXR (p : sphere (0 : E4) 1) :
    SphericalSpaceFormGroup.antipodal.projection (-p) =
      SphericalSpaceFormGroup.antipodal.projection p := by
  have hmem : LinearIsometryEquiv.neg ℝ ∈ SphericalSpaceFormGroup.antipodal.group :=
    Or.inr rfl
  symm
  refine (SphericalSpaceFormGroup.antipodal.projection_eq_iff _ _).2
    ⟨⟨LinearIsometryEquiv.neg ℝ, hmem⟩, ?_⟩
  refine Subtype.ext ?_
  rw [Geometry.sphereDiffeo_coe]
  exact rfl

theorem rp3Cover_neg_FXR (x : sphereW.Carrier) :
    rp3Cover_FXR (ULift.up (-spherePoint x)) = rp3Cover_FXR x :=
  congrArg ULift.up (antipodal_projection_neg_FXR (spherePoint x))

theorem sphereHeight_neg_FXR (x : sphereW.Carrier) :
    sphereHeight (ULift.up (-spherePoint x) : sphereW.Carrier) = -sphereHeight x := by
  unfold sphereHeight
  change ⟪((-spherePoint x : sphere (0 : E4) 1) : E4), spherePole⟫_ℝ = _
  rw [coe_neg_sphere, inner_neg_left]

theorem neg_stereo_gt_iff_FXR {r : ℝ} (hr : 0 ≤ r) :
    4 / 5 < -((r ^ 2 - 4) / (r ^ 2 + 4)) ↔ r < 2 / 3 := by
  have hpos : 0 < r ^ 2 + 4 := by positivity
  rw [show -((r ^ 2 - 4) / (r ^ 2 + 4)) = (4 - r ^ 2) / (r ^ 2 + 4) by ring, lt_div_iff₀ hpos]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

def rp3SphereChart_FXR : BallChart 3 (𝓡 3) sphereW.Carrier :=
  (⟨cycleBallAmbient true, by rw [cycleBallAmbient_source]; exact subset_univ _⟩ :
    BallChart 3 (𝓡 3) sphereW.Carrier).affine 0 (2 / 3) (by norm_num) (by norm_num)

theorem rp3SphereChart_apply_FXR (x : E3) :
    rp3SphereChart_FXR.chart x = cycleBallAmbient true ((2 / 3 : ℝ) • x) := by
  change cycleBallAmbient true ((0 : E3) + (2 / 3 : ℝ) • x) = _
  rw [zero_add]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
