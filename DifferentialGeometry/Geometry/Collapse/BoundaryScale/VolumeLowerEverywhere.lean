module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.FirstScaleEverywhere
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

section Carrier

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem volume_lower_at_modified_scale_of_standing_everywhere (p : W.Carrier) {n w' ρ : ℝ}
    (hn : 1 ≤ n) (hwn : n⁻¹ ≤ w') (hρ : 0 < ρ) (hρu : ρ ≤ 2 * firstVolumeScale g p w') :
    0 < w' / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
      w' / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤ (ballVolume g p ρ).toReal / ρ ^ 3 :=
  volume_lower_at_modified_scale_of_pos g p ((inv_pos.mpr (zero_lt_one.trans_le hn)).trans_le hwn)
    hρ hρu

theorem exists_modified_scale_volume_lower (p : W.Carrier) {w' : ℝ} (hw' : 0 < w')
    (hwc : w' < Riemannian.euclideanThreeUnitBallVolume / 4) :
    0 < firstVolumeScale g p w' ∧
      ∀ ρ ∈ Ioc 0 (2 * firstVolumeScale g p w'),
        w' / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤ (ballVolume g p ρ).toReal / ρ ^ 3 := by
  refine ⟨firstVolumeScale_pos_everywhere W g p hw' hwc, fun ρ hρ => ?_⟩
  exact (volume_lower_at_modified_scale_of_pos g p hw' hρ.1 hρ.2).2

end Carrier

end DifferentialGeometry.Geometry.Collapse
