module

public import DifferentialGeometry.Geometry.Comparison.HingeModel
public import DifferentialGeometry.Topology.MetricSpace.SegmentRestriction

public section

set_option autoImplicit false

open Set

namespace Metric.MinimizingHinge


variable {X : Type*} [MetricSpace X] {p q : X}

theorem exists_hinge_with_forward_right (H : MinimizingHinge p q) (κ : ℝ)
    {h : ℝ} (hh : 0 < h) (hhb : h < dist H.center q)
    (τ : Icc (0 : ℝ) (dist (H.right ⟨h, ⟨hh.le, hhb.le⟩⟩) p) → X)
    (hτ : Isometry τ)
    (hτ0 : τ ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = H.right ⟨h, ⟨hh.le, hhb.le⟩⟩)
    (hτp : τ ⟨dist (H.right ⟨h, ⟨hh.le, hhb.le⟩⟩) p, ⟨dist_nonneg, le_rfl⟩⟩ = p) :
    ∃ K : MinimizingHinge p q,
      K.center = H.right ⟨h, ⟨hh.le, hhb.le⟩⟩ ∧
      K.germAngle κ = DifferentialGeometry.Geometry.Comparison.germComparisonAngle κ (IccExtend dist_nonneg τ)
        (fun t => IccExtend dist_nonneg H.right (h + t)) ∧
      K.modelSide κ = DifferentialGeometry.Geometry.Comparison.modelSideNegCurvature κ
        (dist (H.right ⟨h, ⟨hh.le, hhb.le⟩⟩) p) (dist H.center q - h)
        (DifferentialGeometry.Geometry.Comparison.germComparisonAngle κ (IccExtend dist_nonneg τ)
          (fun t => IccExtend dist_nonneg H.right (h + t))) := by
  let z := H.right ⟨h, ⟨hh.le, hhb.le⟩⟩
  have hzq : dist z q = dist H.center q - h := by
    have he := H.right_isometry.IccExtend_forward_radial (h := h) ⟨hh.le, hhb.le⟩
      (s := dist H.center q - h) ⟨sub_nonneg.mpr hhb.le, le_rfl⟩
    rwa [show h + (dist H.center q - h) = dist H.center q by ring,
      IccExtend_right, H.right_end] at he
  let ρ : Icc (0 : ℝ) (dist z q) → X := fun t => IccExtend dist_nonneg H.right (h + t)
  have hρ : Isometry ρ := by
    change Isometry (fun t : Icc (0 : ℝ) (dist z q) =>
      IccExtend dist_nonneg H.right (h + t))
    rw [hzq]
    exact H.right_isometry.IccExtend_forward_isometry ⟨hh.le, hhb.le⟩
  have hρ0 : ρ ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = z := by
    simpa [ρ, z] using IccExtend_of_mem dist_nonneg H.right ⟨hh.le, hhb.le⟩
  have hρq : ρ ⟨dist z q, ⟨dist_nonneg, le_rfl⟩⟩ = q := by
    change IccExtend dist_nonneg H.right (h + dist z q) = q
    rw [hzq, show h + (dist H.center q - h) = dist H.center q by ring,
      IccExtend_right, H.right_end]
  let K : MinimizingHinge p q := ⟨z, τ, ρ, hτ, hρ, hτ0, hρ0, hτp, hρq⟩
  have hangle : K.germAngle κ = DifferentialGeometry.Geometry.Comparison.germComparisonAngle κ (IccExtend dist_nonneg τ)
      (fun t => IccExtend dist_nonneg H.right (h + t)) := by
    apply DifferentialGeometry.Geometry.Comparison.germComparisonAngle_congr_on (r := 1) (s := dist z q) zero_lt_one
      (by rw [hzq]; exact sub_pos.mpr hhb) (fun _ _ => rfl)
    intro t ht
    exact IccExtend_of_mem _ ρ ⟨ht.1.le, ht.2⟩
  refine ⟨K, rfl, hangle, ?_⟩
  rw [modelSide, hangle]
  change DifferentialGeometry.Geometry.Comparison.modelSideNegCurvature κ (dist z p) (dist z q) _ = _
  rw [hzq]

end Metric.MinimizingHinge
