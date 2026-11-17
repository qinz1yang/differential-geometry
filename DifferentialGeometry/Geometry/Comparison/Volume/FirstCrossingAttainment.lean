module

public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Measure.RiemannianBallVolume

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

theorem ballVolume_firstVolumeScale_eq_of_pos (g : SmoothRiemannianMetric I M) (p : M)
    {w : ℝ} (hw : 0 < w) (hpos : 0 < firstVolumeScale g p w) :
    ballVolume g p (firstVolumeScale g p w) =
      ENNReal.ofReal (w * firstVolumeScale g p w ^ 3) := by
  set S : Set ℝ := {r | 0 < r ∧ (ballVolume g p r).toReal ≤ w * r ^ 3} with hSdef
  have hS : S.Nonempty := exists_ballVolume_toReal_le_cube g p hw
  have hB : BddBelow S := ⟨0, fun _ hr => hr.1.le⟩
  have hu : firstVolumeScale g p w = sInf S := rfl
  have hle : (ballVolume g p (firstVolumeScale g p w)).toReal ≤
      w * firstVolumeScale g p w ^ 3 := by
    have : NeBot (𝓝[S] (firstVolumeScale g p w)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (hu ▸ csInf_mem_closure hS hB)
    have hF : ContinuousWithinAt (fun r : ℝ => w * r ^ 3) S (firstVolumeScale g p w) :=
      (by fun_prop : Continuous fun r : ℝ => w * r ^ 3).continuousAt.continuousWithinAt
    apply ge_of_tendsto hF
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (ballVolume_toReal_monotone g p (hu ▸ csInf_le hB hr)).trans hr.2
  have hge := le_ballVolume_toReal_firstVolumeScale_of_pos g p hpos
  rw [← ENNReal.ofReal_toReal (ballVolume_ne_top g p (firstVolumeScale g p w)),
    le_antisymm hle hge]

end DifferentialGeometry.Geometry.Riemannian
