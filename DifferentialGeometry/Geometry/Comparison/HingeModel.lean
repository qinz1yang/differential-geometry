module

public import DifferentialGeometry.Geometry.Comparison.EndpointHingeComparison
public import DifferentialGeometry.Topology.MetricSpace.MinimizingHinge

@[expose] public section

section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Geometry.Comparison

theorem modelSideNegCurvature_le_iff_angle_le {κ a b θ φ : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 < a) (hb : 0 < b)
    (hθ : θ ∈ Icc (0 : ℝ) Real.pi) (hφ : φ ∈ Icc (0 : ℝ) Real.pi) :
    modelSideNegCurvature κ a b θ ≤ modelSideNegCurvature κ a b φ ↔ θ ≤ φ := by
  constructor
  · intro h
    by_contra hn
    have hrev := modelSideNegCurvature_mono_angle hκ ha.le hb.le hφ.1 hθ.2 (le_of_not_ge hn)
    have heq := congrArg (comparisonAngleNegCurvature κ a b) (le_antisymm h hrev)
    rw [comparisonAngleNegCurvature_modelSide hκ ha hb hθ,
      comparisonAngleNegCurvature_modelSide hκ ha hb hφ] at heq
    exact hn heq.le
  · intro h
    exact modelSideNegCurvature_mono_angle hκ ha.le hb.le hθ.1 hφ.2 h

theorem comparisonAngleNegCurvature_le_iff_le_modelSide {κ a b c θ : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 < a) (hb : 0 < b)
    (hlower : |a - b| ≤ c) (hupper : c ≤ a + b)
    (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    comparisonAngleNegCurvature κ a b c ≤ θ ↔ c ≤ modelSideNegCurvature κ a b θ := by
  rw [← modelSideNegCurvature_le_iff_angle_le hκ ha hb
    (comparisonAngleNegCurvature_mem_Icc _ _ _ _) hθ,
    modelSideNegCurvature_comparisonAngle hκ ha hb hlower hupper]

end DifferentialGeometry.Geometry.Comparison

end

set_option autoImplicit false

open Set

namespace Metric.MinimizingHinge


variable {X : Type*} [MetricSpace X] {p q : X}

noncomputable def germAngle (H : MinimizingHinge p q) (κ : ℝ) : ℝ :=
  DifferentialGeometry.Geometry.Comparison.germComparisonAngle κ (IccExtend dist_nonneg H.left) (IccExtend dist_nonneg H.right)

noncomputable def modelSide (H : MinimizingHinge p q) (κ : ℝ) : ℝ :=
  DifferentialGeometry.Geometry.Comparison.modelSideNegCurvature κ (dist H.center p) (dist H.center q) (H.germAngle κ)

theorem germAngle_mem_Icc (H : MinimizingHinge p q) (κ : ℝ) :
    H.germAngle κ ∈ Icc (0 : ℝ) Real.pi := DifferentialGeometry.Geometry.Comparison.germComparisonAngle_mem_Icc _ _ _

theorem germAngle_reverse (H : MinimizingHinge p q) (κ : ℝ) :
    H.reverse.germAngle κ = H.germAngle κ := DifferentialGeometry.Geometry.Comparison.germComparisonAngle_comm _ _ _

theorem modelSide_reverse (H : MinimizingHinge p q) (κ : ℝ) :
    H.reverse.modelSide κ = H.modelSide κ := by
  rw [modelSide, H.germAngle_reverse]
  exact DifferentialGeometry.Geometry.Comparison.modelSideNegCurvature_comm _ _ _ _

theorem modelSide_nonneg (H : MinimizingHinge p q) (κ : ℝ) : 0 ≤ H.modelSide κ :=
  DifferentialGeometry.Geometry.Comparison.modelSideNegCurvature_nonneg dist_nonneg dist_nonneg

theorem modelSide_of_center_eq_left (H : MinimizingHinge p q) {κ : ℝ} (hκ : 0 ≤ κ)
    (hp : H.center = p) : H.modelSide κ = dist p q := by
  rw [modelSide, hp, dist_self, DifferentialGeometry.Geometry.Comparison.modelSideNegCurvature_zero_left hκ dist_nonneg]

theorem modelSide_of_center_eq_right (H : MinimizingHinge p q) {κ : ℝ} (hκ : 0 ≤ κ)
    (hq : H.center = q) : H.modelSide κ = dist p q := by
  rw [← H.modelSide_reverse κ, H.reverse.modelSide_of_center_eq_left hκ hq, dist_comm]

theorem modelSide_ge_dist_of_endpoint_comparison (H : MinimizingHinge p q)
    {κ r : ℝ} (hκ : 0 ≤ κ) (hsmall : DifferentialGeometry.Geometry.Comparison.endpointHingeComparison κ p r)
    (hsum : dist H.center p + dist H.center q < r) : dist p q ≤ H.modelSide κ := by
  by_cases hp : H.center = p
  · rw [H.modelSide_of_center_eq_left hκ hp]
  by_cases hq : H.center = q
  · rw [H.modelSide_of_center_eq_right hκ hq]
  have h := hsmall.modelSide_ge_dist hκ (dist_pos.mpr hp) (dist_pos.mpr hq) hsum
    (γ := IccExtend dist_nonneg H.left) (β := IccExtend dist_nonneg H.right)
    (by rw [IccExtend_right, H.left_end])
    (fun s hs => H.left_radial ⟨hs.1.le, hs.2⟩)
    (fun s hs => H.right_radial ⟨hs.1.le, hs.2⟩)
    (fun s hs t ht => H.left_dist ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩)
    (fun s hs t ht => H.right_dist ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩)
  rwa [IccExtend_right, H.right_end] at h

end Metric.MinimizingHinge
namespace Metric.MinimizingHinge


variable {X : Type*} [MetricSpace X] {p q : X}

theorem modelSide_sorted (H : MinimizingHinge p q) (κ : ℝ) :
    DifferentialGeometry.Geometry.Comparison.modelSideNegCurvature κ (min (dist H.center p) (dist H.center q))
      (max (dist H.center p) (dist H.center q)) (H.germAngle κ) = H.modelSide κ := by
  by_cases h : dist H.center p ≤ dist H.center q
  · rw [min_eq_left h, max_eq_right h]
    rfl
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
    exact DifferentialGeometry.Geometry.Comparison.modelSideNegCurvature_comm _ _ _ _

end Metric.MinimizingHinge

namespace Metric.MinimizingHinge


variable {X : Type*} [MetricSpace X] {p q : X}

theorem short_right_comparison (H : MinimizingHinge p q) {κ r h : ℝ}
    (hsmall : DifferentialGeometry.Geometry.Comparison.endpointHingeComparison κ p r) (ha : 0 < dist H.center p)
    (hh : 0 < h) (hhb : h ≤ dist H.center q)
    (hshort : dist H.center p + h < r) :
    DifferentialGeometry.Geometry.Comparison.comparisonAngleNegCurvature κ (dist H.center p) h
      (dist (H.right ⟨h, ⟨hh.le, hhb⟩⟩) p) ≤ H.germAngle κ := by
  have ht := hsmall H.center (dist H.center p) h
    (IccExtend dist_nonneg H.left) (IccExtend dist_nonneg H.right) ha hh hshort
    (by rw [IccExtend_right, H.left_end])
    (fun s hs => H.left_radial ⟨hs.1.le, hs.2⟩)
    (fun s hs => H.right_radial ⟨hs.1.le, hs.2.trans hhb⟩)
    (fun s hs t ht => H.left_dist ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩)
    (fun s hs t ht => H.right_dist ⟨hs.1.le, hs.2.trans hhb⟩ ⟨ht.1.le, ht.2.trans hhb⟩)
  rwa [IccExtend_of_mem dist_nonneg H.right ⟨hh.le, hhb⟩, dist_comm p] at ht

end Metric.MinimizingHinge

namespace Metric.MinimizingHinge


variable {X : Type*} [MetricSpace X] {p q : X}

theorem comparisonAngle_le_iff_dist_le_modelSide (H : MinimizingHinge p q)
    {κ : ℝ} (hκ : 0 ≤ κ) (ha : 0 < dist H.center p) (hb : 0 < dist H.center q) :
    DifferentialGeometry.Geometry.Comparison.comparisonAngleNegCurvature κ (dist H.center p) (dist H.center q) (dist p q) ≤
      H.germAngle κ ↔ dist p q ≤ H.modelSide κ := by
  have hlo := abs_dist_sub_le p q H.center
  rw [dist_comm p H.center, dist_comm q H.center] at hlo
  have hhi := dist_triangle p H.center q
  rw [dist_comm p H.center] at hhi
  exact DifferentialGeometry.Geometry.Comparison.comparisonAngleNegCurvature_le_iff_le_modelSide hκ ha hb hlo hhi (H.germAngle_mem_Icc κ)

end Metric.MinimizingHinge
