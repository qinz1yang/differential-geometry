module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Evolution
public import DifferentialGeometry.Geometry.Flow.CurveShortening.WindowGluing

public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CurveMap

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem length_pos_of_immersed
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J) {t : ℝ} (ht : t ∈ J) :
    0 < c.length g t := by
  have hspd : Continuous fun x => c.speed g x t := (c.speed_contDiff g J hc hi t ht).continuous
  have h := intervalIntegral.intervalIntegral_pos_of_pos (hspd.intervalIntegrable 0 1)
    (fun x => c.speed_pos g hi x t ht) (by norm_num : (0 : ℝ) < 1)
  simpa only [CurveMap.length, CurveMap.integral, one_mul] using h

omit [CompleteSpace E] in
theorem totalCurvature_le_mul_length_of_curvature_le [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {t : ℝ} (ht : t ∈ J) {K : ℝ}
    (hK : ∀ x, c.curvature g x t ≤ K) :
    c.totalCurvature g t ≤ K * c.length g t := by
  have hspd : Continuous fun x => c.speed g x t := (c.speed_contDiff g J hc hi t ht).continuous
  have hcur : Continuous fun x => c.curvatureSq g x t :=
    (c.curvatureSq_contDiff g J hc hi t ht).continuous
  have hcurv : Continuous fun x => c.curvature g x t := Real.continuous_sqrt.comp hcur
  have hint₁ : IntervalIntegrable (fun x => c.curvature g x t * c.speed g x t) volume 0 1 :=
    (hcurv.mul hspd).intervalIntegrable 0 1
  have hint₂ : IntervalIntegrable (fun x => K * c.speed g x t) volume 0 1 :=
    (continuous_const.mul hspd).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint₁ hint₂
    (fun x _ => mul_le_mul_of_nonneg_right (hK x) (c.speed_nonneg g x t))
  have hconst : (∫ x in (0 : ℝ)..1, K * c.speed g x t) = K * ∫ x in (0 : ℝ)..1, c.speed g x t :=
    intervalIntegral.integral_const_mul K _
  calc c.totalCurvature g t
      = ∫ x in (0 : ℝ)..1, c.curvature g x t * c.speed g x t := rfl
    _ ≤ ∫ x in (0 : ℝ)..1, K * c.speed g x t := hmono
    _ = K * c.length g t := by
        rw [hconst]
        simp only [CurveMap.length, CurveMap.integral, one_mul]

omit [CompleteSpace E] in
theorem two_pi_le_mul_length_of_curvature_le_of_totalCurvature_ge [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {t : ℝ} (ht : t ∈ J) {K : ℝ}
    (hK : ∀ x, c.curvature g x t ≤ K)
    (h2π : 2 * Real.pi ≤ c.totalCurvature g t) :
    2 * Real.pi ≤ K * c.length g t :=
  h2π.trans (c.totalCurvature_le_mul_length_of_curvature_le g hc hi ht hK)

end CurveMap

variable [SigmaCompactSpace M] [t2M : T2Space M] [compactM : CompactSpace M]
  [nonemptyM : Nonempty M] [hBoundary : I.Boundaryless]
include t2M compactM nonemptyM hBoundary
variable {D : RealTimeInterval} {a b : ℝ}

namespace CurveMap

end CurveMap

namespace CurveMap

end CurveMap

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
