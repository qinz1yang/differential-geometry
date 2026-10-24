import DifferentialGeometry.Geometry.Comparison.HyperbolicInterpolation
import DifferentialGeometry.Geometry.Comparison.IntrinsicEightInterpolation
import DifferentialGeometry.Geometry.Comparison.EightNestedRadial

set_option autoImplicit false

open Set Metric Real Topology
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X] [CompleteSpace X]
variable (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
  ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
    eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
variable (o : X) {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
variable [LocallyCompactSpace (ball o (8 * R))]
variable (hlocal : ∀ z : ball o (8 * R), ∃ Ω : Set (ball o (8 * R)),
  @IsOpen (ball o (8 * R))
    (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
  @fourPointComparison (ball o (8 * R))
    (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 8 * R)) κ Ω ∧ z ∈ Ω)

include hcurves hκ hR hlocal

theorem comparisonAngleNegCurvature_le_of_intrinsic_8_buffer_segment
    {A : ℝ} (hA : 0 < A) (σ : Icc (0 : ℝ) A → X) (hσ : Isometry σ)
    (hσmem : ∀ s, σ s ∈ closedBall o (3 * R / 2)) {z : X} (hz : z ∈ closedBall o R)
    (hzero : dist z (σ ⟨0, ⟨le_rfl, hA.le⟩⟩) ≤ 2 * R)
    (hend : dist z (σ ⟨A, ⟨hA.le, le_rfl⟩⟩) ≤ 2 * R)
    (hne : σ ⟨0, ⟨le_rfl, hA.le⟩⟩ ≠ z) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) A) :
    comparisonAngleNegCurvature κ A (dist (σ ⟨0, ⟨le_rfl, hA.le⟩⟩) z)
        (dist (σ ⟨A, ⟨hA.le, le_rfl⟩⟩) z) ≤
      comparisonAngleNegCurvature κ t (dist (σ ⟨0, ⟨le_rfl, hA.le⟩⟩) z)
        (dist (σ ⟨t, ⟨ht.1.le, ht.2⟩⟩) z) := by
  apply comparisonAngleNegCurvature_le_of_expanded_intrinsic_8_buffer_segment
    hcurves o hκ hR hlocal hA σ hσ hσmem
  · exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hz])
  · linarith
  · linarith
  · exact hne
  · exact ht

theorem comparisonAngleNegCurvature_le_of_radial_isometries_intrinsic_8_buffer
    (γ β : Icc (0 : ℝ) R → X) (hγ : Isometry γ) (hβ : Isometry β)
    (hγ0 : γ ⟨0, ⟨le_rfl, hR.le⟩⟩ = o) (hβ0 : β ⟨0, ⟨le_rfl, hR.le⟩⟩ = o)
    {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) R) (ht : t ∈ Ioc (0 : ℝ) R) :
    comparisonAngleNegCurvature κ R R
        (dist (γ ⟨R, ⟨hR.le, le_rfl⟩⟩) (β ⟨R, ⟨hR.le, le_rfl⟩⟩)) ≤
      comparisonAngleNegCurvature κ s t
        (dist (γ ⟨s, ⟨hs.1.le, hs.2⟩⟩) (β ⟨t, ⟨ht.1.le, ht.2⟩⟩)) := by
  let x := γ ⟨R, ⟨hR.le, le_rfl⟩⟩
  let y := β ⟨R, ⟨hR.le, le_rfl⟩⟩
  have hxrad : dist o x = R := by
    dsimp only [x]
    rw [← hγ0, hγ.dist_eq, Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg hR.le]
  have hyrad : dist o y = R := by
    dsimp only [y]
    rw [← hβ0, hβ.dist_eq, Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg hR.le]
  have hq : o ∈ ball o (R / 2) := by
    rw [mem_ball, dist_self]
    linarith
  have hx : x ∈ closedBall o R := by
    rw [mem_closedBall, dist_comm]
    exact le_of_eq hxrad
  have hy : y ∈ closedBall o R := by
    rw [mem_closedBall, dist_comm]
    exact le_of_eq hyrad
  let γ' : Icc (0 : ℝ) (dist o x) → X := fun u =>
    γ ⟨u.val, ⟨u.property.1, by simpa only [hxrad] using u.property.2⟩⟩
  let β' : Icc (0 : ℝ) (dist o y) → X := fun u =>
    β ⟨u.val, ⟨u.property.1, by simpa only [hyrad] using u.property.2⟩⟩
  have hγ' : Isometry γ' := hγ.comp (Isometry.of_dist_eq fun _ _ => rfl)
  have hβ' : Isometry β' := hβ.comp (Isometry.of_dist_eq fun _ _ => rfl)
  have hγ'0 : γ' ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = o := by
    simpa only [γ'] using hγ0
  have hβ'0 : β' ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = o := by
    simpa only [β'] using hβ0
  have hγ'end : γ' ⟨dist o x, ⟨dist_nonneg, le_rfl⟩⟩ = x := by
    apply congrArg γ
    exact Subtype.ext hxrad
  have hβ'end : β' ⟨dist o y, ⟨dist_nonneg, le_rfl⟩⟩ = y := by
    apply congrArg β
    exact Subtype.ext hyrad
  have h := comparisonAngleNegCurvature_le_of_nested_radial_prefixes_intrinsic_8_buffer
    hcurves o hκ hR hlocal hq hx hy γ' β' hγ' hβ' hγ'0 hβ'0 hγ'end hβ'end
    (s := s) (t := t) (u := R) (v := R) hs.1 hs.2
    (by rw [hxrad]) ht.1 ht.2 (by rw [hyrad])
  simpa only [γ', β'] using h

end DifferentialGeometry.Geometry.Comparison.Toponogov
