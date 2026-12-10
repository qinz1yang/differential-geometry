module

public import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic

public section

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
theorem inner_self_hasDerivAt_along
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hV : DifferentiableAt ℝ (CovariantDerivativeAlong.chartRepAt (I := I) γ V t) t) :
    HasDerivAt (fun s : ℝ => g.inner (γ s) (V s) (V s))
      (2 * g.inner (γ t) (CovariantDerivativeAlong.covDerivAlong (I := I) g γ V t) (V t)) t := by
  have h := Comparison.Variation.FirstVariation.inner_deriv_at (I := I) hn g γ V V t hγ hV hV
  have hsymm :
      g.inner (γ t) (CovariantDerivativeAlong.covDerivAlong (I := I) g γ V t) (V t) +
        g.inner (γ t) (V t) (CovariantDerivativeAlong.covDerivAlong (I := I) g γ V t) =
        2 * g.inner (γ t) (CovariantDerivativeAlong.covDerivAlong (I := I) g γ V t) (V t) := by
    rw [g.symm (γ t) (V t) (CovariantDerivativeAlong.covDerivAlong (I := I) g γ V t)]
    ring
  rwa [hsymm] at h

omit [NeZero (Module.finrank ℝ E)] in
theorem inner_covDeriv_hasDerivAt_along
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V W : ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hVderiv : DifferentiableAt ℝ
      (CovariantDerivativeAlong.chartRepAt (I := I) γ (fun s => CovariantDerivativeAlong.covDerivAlong (I := I) g γ V s) t) t)
    (hW : DifferentiableAt ℝ (CovariantDerivativeAlong.chartRepAt (I := I) γ W t) t) :
    HasDerivAt (fun s : ℝ => g.inner (γ s) (CovariantDerivativeAlong.covDerivAlong (I := I) g γ V s) (W s))
      (g.inner (γ t) (CovariantDerivativeAlong.covDerivAlong (I := I) g γ
          (fun s => CovariantDerivativeAlong.covDerivAlong (I := I) g γ V s) t) (W t) +
        g.inner (γ t) (CovariantDerivativeAlong.covDerivAlong (I := I) g γ V t)
          (CovariantDerivativeAlong.covDerivAlong (I := I) g γ W t)) t :=
  Comparison.Variation.FirstVariation.inner_deriv_at (I := I) hn g γ
    (fun s => CovariantDerivativeAlong.covDerivAlong (I := I) g γ V s) W t hγ hVderiv hW

omit [NeZero (Module.finrank ℝ E)] in
theorem inner_self_kato_along
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hVderiv : DifferentiableAt ℝ
      (CovariantDerivativeAlong.chartRepAt (I := I) γ (fun s => CovariantDerivativeAlong.covDerivAlong (I := I) g γ V s) t) t)
    (hV : DifferentiableAt ℝ (CovariantDerivativeAlong.chartRepAt (I := I) γ V t) t) :
    HasDerivAt (fun s : ℝ => 2 * g.inner (γ s)
        (CovariantDerivativeAlong.covDerivAlong (I := I) g γ V s) (V s))
      (2 * (g.inner (γ t) (CovariantDerivativeAlong.covDerivAlong (I := I) g γ
          (fun s => CovariantDerivativeAlong.covDerivAlong (I := I) g γ V s) t) (V t) +
        g.inner (γ t) (CovariantDerivativeAlong.covDerivAlong (I := I) g γ V t)
          (CovariantDerivativeAlong.covDerivAlong (I := I) g γ V t))) t :=
  (inner_covDeriv_hasDerivAt_along (I := I) hn g γ V V t hγ hVderiv hV).const_mul 2

omit [NeZero (Module.finrank ℝ E)] in
theorem hasDerivAt_deriv_inner_self_along
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ)
    (hV : ∀ s, DifferentiableAt ℝ (CovariantDerivativeAlong.chartRepAt (I := I) γ V s) s)
    (hVderiv : ∀ s, DifferentiableAt ℝ
      (CovariantDerivativeAlong.chartRepAt (I := I) γ (fun u => CovariantDerivativeAlong.covDerivAlong (I := I) g γ V u) s) s) :
    HasDerivAt (fun s : ℝ => deriv (fun u : ℝ => g.inner (γ u) (V u) (V u)) s)
      (2 * (g.inner (γ t) (CovariantDerivativeAlong.covDerivAlong (I := I) g γ
          (fun s => CovariantDerivativeAlong.covDerivAlong (I := I) g γ V s) t) (V t) +
        g.inner (γ t) (CovariantDerivativeAlong.covDerivAlong (I := I) g γ V t)
          (CovariantDerivativeAlong.covDerivAlong (I := I) g γ V t))) t := by
  have hfun : (fun s : ℝ => deriv (fun u : ℝ => g.inner (γ u) (V u) (V u)) s) =ᶠ[𝓝 t]
      (fun s : ℝ => 2 * g.inner (γ s) (CovariantDerivativeAlong.covDerivAlong (I := I) g γ V s) (V s)) :=
    Filter.Eventually.of_forall fun s =>
      (inner_self_hasDerivAt_along (I := I) hn g γ V s hγ.contMDiffAt (hV s)).deriv
  exact hfun.hasDerivAt_iff.mpr (inner_self_kato_along (I := I) hn g γ V t
    hγ.contMDiffAt (hVderiv t) (hV t))




end DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
