module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import DifferentialGeometry.Geometry.Conformal.ConformalGaussBonnet
public import DifferentialGeometry.Geometry.Conformal.RegularizedConformalDisk
public import DifferentialGeometry.Geometry.Curvature.CurveReparametrization
public import DifferentialGeometry.Geometry.Curvature.DiskBoundary
public import DifferentialGeometry.Geometry.Curvature.DiskTraceDensity

@[expose] public section

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
theorem deriv_trace_pos_of_coefficient_pos
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {γ : ℝ → M} {φ : ℝ → ℝ} {θ : ℝ}
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (circleMap 0 1 θ))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (φ θ))
    (hφ : DifferentiableAt ℝ φ θ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ)
    (hconf : DiskMapConformalAt g U (circleMap 0 1 θ))
    (ha : 0 < diskMapConformalCoefficient g U (circleMap 0 1 θ)) :
    0 < deriv φ θ := by
  have hspeed : 0 < riemannianCurveSpeed g (U ∘ circleMap 0 1) θ := by
    rw [riemannianCurveSpeed_diskMapBoundary g hU hconf]
    exact Real.sqrt_pos.mpr ha
  by_contra hn
  have hz : deriv φ θ = 0 := le_antisymm (le_of_not_gt hn) hm.deriv_nonneg
  rw [htrace, riemannianCurveSpeed_reparam g hγ hφ, hz, abs_zero, zero_mul] at hspeed
  exact lt_irrefl 0 hspeed

theorem diskMapTraceCurvature_density
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ)
    (θ : ℝ) (ha : 0 < diskMapConformalCoefficient g U (circleMap 0 1 θ)) :
    let z := circleMap 0 1 θ
    g.inner (U z) (riemannianCurveCurvature g γ (φ θ) : E) (diskMapInwardConormal g U z) *
      Real.sqrt (diskMapConformalCoefficient g U z) =
        1 + fderiv ℝ (diskMapConformalCoefficient g U) z z /
          (2 * diskMapConformalCoefficient g U z) := by
  have hz : circleMap 0 1 θ ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right]
  have hpos := deriv_trace_pos_of_coefficient_pos g
    (((hU _ (hDs hz)).contMDiffAt (hs.mem_nhds (hDs hz))).mdifferentiableAt (by simp))
    (hγ.mdifferentiable (by simp) _) (hφ.differentiable (by simp) _) hm htrace (hconf _ hz) ha
  have hcurv : (riemannianCurveCurvature g (U ∘ circleMap 0 1) θ : E) =
      riemannianCurveCurvature g γ (φ θ) := by
    rw [htrace]
    exact riemannianCurveCurvature_reparam_pos g hγ hi hφ hpos
  change g.inner _ _ _ * _ = _
  rw [← hcurv]
  exact diskMapBoundaryCurvature_density g hs hU hDs hconf θ ha

theorem regularizedDisk_boundaryDensity_eq_trace
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ)
    {a f : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (han : ∀ z, 0 ≤ a z) (θ : ℝ)
    (haeq : a =ᶠ[𝓝 (circleMap 0 1 θ)] diskMapConformalCoefficient g U)
    (hfν : fderiv ℝ f (circleMap 0 1 θ) (circleMap 0 1 θ) = -1)
    {ε : ℝ} (hε : ε ≠ 0) :
    let z := circleMap 0 1 θ
    conformalCircleGeodesicCurvature (regularizedConformalLogFactor a f ε)
        (contDiff_regularizedConformalLogFactor ha hf han hε) z *
      Real.sqrt ((regularizedConformalMetric a f ha hf han ε hε).inner z
        (Complex.I * z) (Complex.I * z)) =
      regularizedConformalWeight a f ε z * diskMapTraceBoundaryDensity g U γ φ θ := by
  dsimp only
  rw [regularizedConformalMetric_boundaryDensity ha hf han hε (by simp) hfν]
  by_cases hz : a (circleMap 0 1 θ) = 0
  · simp [regularizedConformalWeight, hz]
  · have hap : 0 < diskMapConformalCoefficient g U (circleMap 0 1 θ) := by
      rw [← haeq.eq_of_nhds]
      exact lt_of_le_of_ne (han _) (Ne.symm hz)
    have hb : diskMapTraceBoundaryDensity g U γ φ θ =
        1 + fderiv ℝ (diskMapConformalCoefficient g U) (circleMap 0 1 θ) (circleMap 0 1 θ) /
          (2 * diskMapConformalCoefficient g U (circleMap 0 1 θ)) :=
      diskMapTraceCurvature_density g hs hU hDs hconf hγ hi hφ hm htrace θ hap
    rw [hb, fderiv.log (ha.differentiable (by simp) _) hz]
    simp only [_root_.smul_apply, smul_eq_mul]
    rw [haeq.fderiv_eq, haeq.eq_of_nhds]
    ring

theorem gaussBonnet_regularizedDisk_trace
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ)
    {a f : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (han : ∀ z, 0 ≤ a z)
    (haeq : ∀ z ∈ Metric.closedBall 0 1, a =ᶠ[𝓝 z] diskMapConformalCoefficient g U)
    (hfν : ∀ z : ℂ, ‖z‖ = 1 → fderiv ℝ f z z = -1)
    {ε : ℝ} (hε : ε ≠ 0) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
      planeGaussianCurvature (regularizedConformalMetric a f ha hf han ε hε) z *
        tangentTwoJacobian (regularizedConformalMetric a f ha hf han ε hε)
          (x := z) (1 : ℂ) Complex.I) +
    (∫ θ in -Real.pi..Real.pi, regularizedConformalWeight a f ε (circleMap 0 1 θ) *
      diskMapTraceBoundaryDensity g U γ φ θ) = 2 * Real.pi := by
  have hgb := gaussBonnet_conformalDisk (contDiff_regularizedConformalLogFactor ha hf han hε)
  have hcircle (θ : ℝ) : Complex.polarCoord.symm (1, θ) = circleMap 0 1 θ := by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  simp_rw [hcircle] at hgb
  convert hgb using 1
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  erw [hcircle θ]
  exact (regularizedDisk_boundaryDensity_eq_trace g hs hU hDs hconf hγ hi hφ hm htrace
    ha hf han θ (haeq _ (by simp [Metric.mem_closedBall, dist_zero_right]))
    (hfν _ (by simp)) hε).symm

end DifferentialGeometry.Geometry
