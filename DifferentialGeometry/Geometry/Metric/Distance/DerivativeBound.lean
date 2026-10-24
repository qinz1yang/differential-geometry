import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem riemannianEDist_toReal_eq_dist (x y : M) :
    (riemannianEDist I x y).toReal = dist x y := by
  rw [← IsRiemannianManifold.out (I := I), edist_dist, ENNReal.toReal_ofReal dist_nonneg]

private theorem deriv_le_of_eventually_sub_le {k : ℝ → ℝ} {D c : ℝ} (hk : HasDerivAt k D 0)
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), k t - k 0 ≤ c * t) : D ≤ c := by
  by_contra hDc
  push Not at hDc
  have hsl : ∀ᶠ t in 𝓝[>] (0 : ℝ), c < slope k 0 t :=
    (hk.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually (lt_mem_nhds hDc)
  obtain ⟨t, ht, hct, hpos⟩ := (hsl.and (hle.and self_mem_nhdsWithin)).exists
  rw [slope_def_field, sub_zero, lt_div_iff₀ hpos] at ht
  linarith [hct]

theorem mvfderiv_sub_le_of_upper_lipschitz (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {F ρ : M → ℝ} {q : M}
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F q) (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ q)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hupper : ∀ᶠ y in 𝓝 q, (F y - ρ y) - (F q - ρ q) ≤ ε * dist y q)
    (v : TangentSpace I q) :
    mvfderiv (I := I) F q v - mvfderiv (I := I) ρ q v ≤ ε * √(g.inner q v v) := by
  let γ := intrinsicGeodesic (I := I) g hEnorm q v
  have hγ0 : γ 0 = q := intrinsicGeodesic_zero (I := I) g hEnorm q v
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := intrinsicGeodesic_contMDiff (I := I) g hEnorm q v
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 := hγ.contMDiffAt.mdifferentiableAt (by simp)
  have hvel : (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) = (v : E) :=
    intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm q v
  have hFd := DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along I F γ 0
    (by rw [hγ0]; exact hF) hγd
  have hρd := DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along I ρ γ 0
    (by rw [hγ0]; exact hρ) hγd
  have hsub := hFd.sub hρd
  change HasDerivAt (fun s => F (γ s) - ρ (γ s))
    (mvfderiv (I := I) F (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) -
      mvfderiv (I := I) ρ (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))) 0 at hsub
  rw [hvel] at hsub
  erw [hγ0] at hsub
  apply deriv_le_of_eventually_sub_le hsub
  have hcont : Continuous γ := hγ.continuous
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), (F (γ t) - ρ (γ t)) - (F q - ρ q) ≤ ε * dist (γ t) q := by
    have h := hcont.continuousAt (x := 0)
    rw [ContinuousAt, hγ0] at h
    exact h.eventually hupper
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with t ht htpos
  have hdist : dist (γ t) q ≤ √(g.inner q v v) * t := by
    have h := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm q v
      (le_of_lt (show (0 : ℝ) < t from htpos))
    change riemannianEDist I (γ 0) (γ t) ≤ _ at h
    rw [hγ0, sub_zero] at h
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [riemannianEDist_toReal_eq_dist (I := I),
      ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt htpos))] at h'
    rwa [dist_comm]
  rw [hγ0]
  calc (F (γ t) - ρ (γ t)) - (F q - ρ q) ≤ ε * dist (γ t) q := ht
    _ ≤ ε * (√(g.inner q v v) * t) := mul_le_mul_of_nonneg_left hdist hε
    _ = ε * √(g.inner q v v) * t := by ring

end DifferentialGeometry.Geometry
