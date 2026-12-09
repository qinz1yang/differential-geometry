module

public import DifferentialGeometry.Analysis.Calculus.Displacement
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Bernstein
public import DifferentialGeometry.Geometry.Flow.CurveShortening.LocalRegularity.Defs

public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem curvatureSq_sub_le_arcLength (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {p q x y t Λ N : ℝ} (ht : t ∈ J) (hx : x ∈ Icc p q) (hy : y ∈ Icc p q)
    (hcurv : ∀ z ∈ Icc p q, c.curvatureSq g z t ≤ Λ)
    (hderiv : ∀ z ∈ Icc p q, c.normSq g (c.Ds g (c.curvatureVector g)) z t ≤ N) :
    |c.curvatureSq g x t - c.curvatureSq g y t| ≤
      2 * Real.sqrt Λ * Real.sqrt N * c.arcLength g p q t := by
  have hdf (z : ℝ) (hz : z ∈ Icc p q) :
      |c.ds g (c.curvatureSq g) z t| ≤ 2 * Real.sqrt Λ * Real.sqrt N := by
    rw [c.ds_curvatureSq_eq g J hc hi z t ht, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hh := DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt
      (g t) (c.lift z t) (c.Ds g (c.curvatureVector g) z t) (c.curvatureVector g z t)
    have hb := mul_le_mul (Real.sqrt_le_sqrt (hderiv z hz)) (Real.sqrt_le_sqrt (hcurv z hz))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg N)
    have he := mul_le_mul_of_nonneg_left (hh.trans hb) (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [he]
  have hf := c.curvatureSq_contDiff g J hc hi t ht
  have hfd : ContDiff ℝ ∞ (fun z => deriv (fun w => c.curvatureSq g w t) z) := by
    simpa using hf.iterate_deriv 1
  have hsp := (c.speed_contDiff g J hc hi t ht).continuous
  have hbound (z : ℝ) (hz : z ∈ Icc p q) :
      |deriv (fun w => c.curvatureSq g w t) z| ≤
        2 * Real.sqrt Λ * Real.sqrt N * c.speed g z t := by
    have hv := c.speed_pos g hi z t ht
    have he : deriv (fun w => c.curvatureSq g w t) z = c.speed g z t * c.ds g (c.curvatureSq g) z t := by
      dsimp only [CurveMap.ds]
      field_simp
    rw [he, abs_mul, abs_of_pos hv]
    have hh := mul_le_mul_of_nonneg_left (hdf z hz) hv.le
    linarith only [hh]
  have hspi : IntervalIntegrable (fun z => c.speed g z t) volume p q :=
    ContinuousOn.intervalIntegrable_of_Icc (hx.1.trans hx.2)
      (hsp.continuousOn.mono (Set.subset_univ _))
  have h := DifferentialGeometry.Analysis.abs_sub_le_mul_integral_of_abs_deriv_le_mul
    (f := fun z => c.curvatureSq g z t) (v := fun z => c.speed g z t)
    (a := p) (b := q) (C := 2 * Real.sqrt Λ * Real.sqrt N)
    (hx.1.trans hx.2) hf.continuous.continuousOn (hf.differentiable (by simp)).differentiableOn
    hspi (fun z _ => c.speed_nonneg g z t) (by positivity)
    (fun z hz => hbound z (Ioo_subset_Icc_self hz)) hx hy
  simpa only [CurveMap.arcLength] using h

theorem exists_arcTotalCurvature_ge_of_curvatureSq_bounds
    (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {p q t Λ N ell κ : ℝ} (ht : t ∈ J) (hpq : p ≤ q) (hell : 0 ≤ ell)
    (hlen : ell ≤ c.arcLength g p q t)
    (hcurv : ∀ z ∈ Icc p q, c.curvatureSq g z t ≤ Λ)
    (hderiv : ∀ z ∈ Icc p q, c.normSq g (c.Ds g (c.curvatureVector g)) z t ≤ N)
    (hpeak : κ ^ 2 + 2 * Real.sqrt Λ * Real.sqrt N * ell ≤ c.curvatureSq g p t) :
    ∃ v ∈ Icc p q, c.arcLength g p v t = ell ∧ κ * ell ≤ c.arcTotalCurvature g p v t := by
  have hlip : ∀ z ∈ Icc p q, c.curvatureSq g p t -
      (2 * Real.sqrt Λ * Real.sqrt N) * ∫ w in p..z, c.speed g w t ≤
      c.curvatureSq g z t := by
    intro z hz
    have hh := c.curvatureSq_sub_le_arcLength g hc hi ht (p := p) (q := z)
      (x := p) (y := z) ⟨le_rfl, hz.1⟩ ⟨hz.1, le_rfl⟩
      (fun w hw => hcurv w (Icc_subset_Icc le_rfl hz.2 hw))
      (fun w hw => hderiv w (Icc_subset_Icc le_rfl hz.2 hw))
    have hle := (abs_le.mp hh).2
    rw [CurveMap.arcLength] at hle
    linarith
  obtain ⟨v, hv, hveq, hbound⟩ :=
    DifferentialGeometry.Analysis.exists_integral_sqrt_mul_ge_of_lipschitz_of_peak
      (f := fun z => c.curvatureSq g z t) (g := fun z => c.speed g z t)
      hpq (by positivity) hell
      (c.curvatureSq_contDiff g J hc hi t ht).continuous.continuousOn
      (c.speed_contDiff g J hc hi t ht).continuous.continuousOn
      (fun z _ => c.speed_nonneg g z t) hlip
      (by simpa only [CurveMap.arcLength] using hlen) hpeak
  refine ⟨v, hv, ?_, ?_⟩
  · simpa only [CurveMap.arcLength] using hveq
  · simpa only [CurveMap.arcTotalCurvature, CurveMap.curvature] using hbound

theorem exists_arcTotalCurvature_ge_of_curvatureSq_peak
    (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {p q t Λ β : ℝ} (ht : t ∈ J) (hpq : p ≤ q) (hΛ : 0 < Λ) (hβ : 0 < β)
    (hlen : 1 / (32 * Real.sqrt β * Real.sqrt Λ) ≤ c.arcLength g p q t)
    (hcurv : ∀ z ∈ Icc p q, c.curvatureSq g z t ≤ Λ)
    (hderiv : ∀ z ∈ Icc p q, c.normSq g (c.Ds g (c.curvatureVector g)) z t ≤ 4 * β * Λ ^ 2)
    (hpeak : Λ / 2 ≤ c.curvatureSq g p t) :
    ∃ v ∈ Icc p q, c.arcLength g p v t = 1 / (32 * Real.sqrt β * Real.sqrt Λ) ∧
      1 / (64 * Real.sqrt β) ≤ c.arcTotalCurvature g p v t := by
  have hsΛ : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsN : Real.sqrt (4 * β * Λ ^ 2) = 2 * Real.sqrt β * Λ := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * β), Real.sqrt_sq hΛ.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hdrop : (Real.sqrt Λ / 2) ^ 2 + 2 * Real.sqrt Λ * Real.sqrt (4 * β * Λ ^ 2) *
      (1 / (32 * Real.sqrt β * Real.sqrt Λ)) = 3 * Λ / 8 := by
    rw [div_pow, Real.sq_sqrt hΛ.le, hsN]
    field_simp
    ring
  have hmass : (Real.sqrt Λ / 2) * (1 / (32 * Real.sqrt β * Real.sqrt Λ)) = 1 / (64 * Real.sqrt β) := by
    field_simp
    norm_num
  obtain ⟨v, hv, heq, htc⟩ := c.exists_arcTotalCurvature_ge_of_curvatureSq_bounds g hc hi ht hpq
    (by positivity) hlen hcurv hderiv (κ := Real.sqrt Λ / 2) (by
      rw [hdrop]
      linarith only [hpeak, hΛ])
  exact ⟨v, hv, heq, by rwa [hmass] at htc⟩

variable [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    {D : RealTimeInterval} {a b s u : ℝ}

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap
