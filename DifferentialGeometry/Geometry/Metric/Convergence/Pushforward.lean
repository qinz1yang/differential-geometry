module

public import DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
public import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
public import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.CoerciveBilinearInverse
public import DifferentialGeometry.Geometry.Bundle.TangentChart

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Manifold Metric
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)]

private local instance pushforwardDual : DifferentialGeometry.ContinuousDualEquiv E :=
  IsCoercive.continuousDualEquivOfFiniteDimensional

omit [FiniteDimensional ℝ E] in
private theorem pushforward_two_le {r : ℕ∞} (hr : 1 ≤ r) : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) + 1 := by
  have h1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  calc (2 : ℕ∞ω) = 1 + 1 := one_add_one_eq_two.symm
    _ ≤ (r : ℕ∞ω) + 1 := add_le_add_left h1 1

omit [FiniteDimensional ℝ E] in
private theorem pushforward_bilin {X : Type*} {l : Filter X}
    {B : X → E →L[ℝ] E →L[ℝ] ℝ} {B₀ : E →L[ℝ] E →L[ℝ] ℝ} {u w : X → E} {u₀ w₀ : E}
    (hB : Tendsto B l (𝓝 B₀)) (hu : Tendsto u l (𝓝 u₀)) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun i => B i (u i) (w i)) l (𝓝 (B₀ u₀ w₀)) := by
  have h1 : Tendsto (fun i => B i (u i)) l (𝓝 (B₀ u₀)) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ)).continuous.tendsto
      (B₀, u₀)).comp (hB.prodMk_nhds hu)
  exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.tendsto
    (B₀ u₀, w₀)).comp (h1.prodMk_nhds hw)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem pushforward_extChartAt_tangent_apply_eq_mfderiv (a p : TangentBundle I N)
    (hp : p.proj ∈ (chartAt H a.proj).source) :
    extChartAt I.tangent a p =
      (extChartAt I a.proj p.proj, mfderiv I 𝓘(ℝ, E) (extChartAt I a.proj) p.proj p.snd) := by
  apply Prod.ext
  · exact TangentBundle.extChartAt_tangent_apply_fst a
  · rw [TangentBundle.extChartAt_tangent_apply_snd a hp,
      TangentBundle.continuousLinearMapAt_trivializationAt hp]
    rfl

omit [FiniteDimensional ℝ E] in
private theorem pushforward_mfderiv_extChartAt_symm_apply_mfderiv (q : N) {x : N}
    (hx : x ∈ (extChartAt I q).source) (v : TangentSpace I x) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I q).symm (extChartAt I q x) : E →L[ℝ] E)
      ((mfderiv I 𝓘(ℝ, E) (extChartAt I q) x : E →L[ℝ] E) v) = v := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I q) x :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hx)
  have h2 := DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.mdifferentiableAt_extChartAt_symm_of_mem (I := I) q ((extChartAt I q).map_source hx)
  have heq : (extChartAt I q).symm ∘ (extChartAt I q) =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_extChartAt_source q).mem_nhds hx] with z hz
    exact (extChartAt I q).left_inv hz
  have hc := (mfderiv_comp x h2 h1).symm.trans (heq.mfderiv_eq.trans mfderiv_id)
  exact congrArg (fun L => L v) hc

omit [FiniteDimensional ℝ E] in
private theorem pushforward_chartCoeff_mfderiv {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : N → Type _)) (q : N) {x : N}
    (hx : x ∈ (extChartAt I q).source) (v w : TangentSpace I x) :
    chartCoeff g q (extChartAt I q x) (mfderiv I 𝓘(ℝ, E) (extChartAt I q) x v)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I q) x w) = g.inner x v w := by
  calc chartCoeff g q (extChartAt I q x) (mfderiv I 𝓘(ℝ, E) (extChartAt I q) x v)
        (mfderiv I 𝓘(ℝ, E) (extChartAt I q) x w)
      = (g.inner ((extChartAt I q).symm (extChartAt I q x)) : E →L[ℝ] E →L[ℝ] ℝ) v w :=
        congrArg₂ (fun a b : E =>
          (g.inner ((extChartAt I q).symm (extChartAt I q x)) : E →L[ℝ] E →L[ℝ] ℝ) a b)
          (pushforward_mfderiv_extChartAt_symm_apply_mfderiv (I := I) q hx v)
          (pushforward_mfderiv_extChartAt_symm_apply_mfderiv (I := I) q hx w)
    _ = g.inner x v w := congrArg (fun z : N => (g.inner z : E →L[ℝ] E →L[ℝ] ℝ) v w)
        ((extChartAt I q).left_inv hx)

omit [FiniteDimensional ℝ E] in
private theorem pushforward_pullbackMetricCoefficients_extChartAt_mfderiv
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
    (g : SmoothRiemannianMetric I M') {K : ℕ} (hK : 1 ≤ K)
    (j : PartialDiffeomorph I I N M' K) (x₀ : N) {y : N}
    (hy : y ∈ (extChartAt I x₀).source) (hyj : y ∈ j.source) (ξ ζ : TangentSpace I y) :
    pullbackMetricCoefficients g ((j : N → M') ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y ξ) (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y ζ) =
    g.inner (j y) (mfderiv I I (j : N → M') y ξ) (mfderiv I I (j : N → M') y ζ) := by
  have hK0 : ((K : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hyφ : (extChartAt I x₀).symm (extChartAt I x₀ y) = y := (extChartAt I x₀).left_inv hy
  have hjd : MDifferentiableAt I I (j : N → M') ((extChartAt I x₀).symm (extChartAt I x₀ y)) := by
    rw [hyφ]; exact j.mdifferentiableAt hK0 hyj
  have hφd : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ y) :=
    DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.mdifferentiableAt_extChartAt_symm_of_mem x₀ ((extChartAt I x₀).map_source hy)
  have hcξ := mfderiv_comp_apply (extChartAt I x₀ y) hjd hφd
    (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y ξ)
  have hcζ := mfderiv_comp_apply (extChartAt I x₀ y) hjd hφd
    (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y ζ)
  refine (pullbackMetricCoefficients_apply g _ _ _ _).trans ?_
  rw [hcξ, hcζ, pushforward_mfderiv_extChartAt_symm_apply_mfderiv x₀ hy ξ,
    pushforward_mfderiv_extChartAt_symm_apply_mfderiv x₀ hy ζ]
  rw [Function.comp_apply, hyφ]

theorem tendsto_pushforward_inner {r : ℕ∞} (hr : 1 ≤ r)
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (g : ∀ i, SmoothRiemannianMetric I (M i)) {K : ℕ} (hK : 1 ≤ K)
    (j : ∀ i, PartialDiffeomorph I I N (M i) K)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hconv : ∀ (x : N) (L : Set E), IsCompact L → L ⊆ (extChartAt I x).target →
      MapCPConvergenceOn L 0
        (fun i => pullbackMetricCoefficients (g i) ((j i : N → M i) ∘ (extChartAt I x).symm))
        (chartCoeff G x))
    {C : Set N} (hC : IsCompact C) (x : ℕ → N) (hx : ∀ k, x k ∈ C)
    (ξ ζ : ∀ k, TangentSpace I (x k)) (x₀ : N) (ξ₀ ζ₀ : TangentSpace I x₀)
    (hξ : Tendsto (fun k => (⟨x k, ξ k⟩ : TangentBundle I N)) atTop
      (𝓝 (⟨x₀, ξ₀⟩ : TangentBundle I N)))
    (hζ : Tendsto (fun k => (⟨x k, ζ k⟩ : TangentBundle I N)) atTop
      (𝓝 (⟨x₀, ζ₀⟩ : TangentBundle I N))) :
    Tendsto (fun k => (g k).inner (j k (x k)) (mfderiv I I (j k : N → M k) (x k) (ξ k))
      (mfderiv I I (j k : N → M k) (x k) (ζ k))) atTop (𝓝 (G.inner x₀ ξ₀ ζ₀)) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hproj := FiberBundle.continuous_proj E (TangentSpace I : N → Type _)
  have hxlim : Tendsto x atTop (𝓝 x₀) := (hproj.tendsto _).comp hξ
  have hxsrc : ∀ᶠ k in atTop, x k ∈ (chartAt H x₀).source :=
    hxlim ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
  have hjsrc : ∀ᶠ k in atTop, x k ∈ (j k).source := by
    filter_upwards [hexh C hC] with k hk
    exact hk (hx k)
  have hread : ∀ (p₀ : TangentSpace I x₀) (p : ∀ k, TangentSpace I (x k)),
      Tendsto (fun k => (⟨x k, p k⟩ : TangentBundle I N)) atTop
        (𝓝 (⟨x₀, p₀⟩ : TangentBundle I N)) →
      Tendsto (fun k => mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (x k) (p k)) atTop
        (𝓝 (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x₀ p₀)) := by
    intro p₀ p hp
    have hsrc : (⟨x₀, p₀⟩ : TangentBundle I N) ∈
        (extChartAt I.tangent (⟨x₀, 0⟩ : TangentBundle I N)).source := by
      rw [extChartAt_source]
      exact (TangentBundle.mem_chart_source_iff _ _).mpr (mem_chart_source H x₀)
    have h := (continuous_snd.tendsto _).comp ((continuousAt_extChartAt' hsrc).tendsto.comp hp)
    rw [pushforward_extChartAt_tangent_apply_eq_mfderiv (⟨x₀, 0⟩ : TangentBundle I N) ⟨x₀, p₀⟩
      (mem_chart_source H x₀)] at h
    refine h.congr' ?_
    filter_upwards [hxsrc] with k hk
    simp only [Function.comp_apply]
    rw [pushforward_extChartAt_tangent_apply_eq_mfderiv (⟨x₀, 0⟩ : TangentBundle I N) ⟨x k, p k⟩ hk]
  have hz₀t : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  have htgt : (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ x₀) :=
    (isOpen_extChartAt_target x₀).mem_nhds hz₀t
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp htgt
  have hconvL := hconv x₀ (closedBall (extChartAt I x₀ x₀) ρ) (isCompact_closedBall _ ρ) hρsub
  have hzlim : Tendsto (fun k => extChartAt I x₀ (x k)) atTop (𝓝 (extChartAt I x₀ x₀)) :=
    (continuousAt_extChartAt x₀).tendsto.comp hxlim
  have hzball : ∀ᶠ k in atTop, extChartAt I x₀ (x k) ∈ closedBall (extChartAt I x₀ x₀) ρ :=
    hzlim (closedBall_mem_nhds _ hρ)
  have hccont : ContinuousAt (chartCoeff G x₀) (extChartAt I x₀ x₀) :=
    ((DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.contDiffOn_chartCoeff G (pushforward_two_le hr) x₀).continuousOn).continuousAt htgt
  have hBlim : Tendsto (fun k => pullbackMetricCoefficients (g k)
      ((j k : N → M k) ∘ (extChartAt I x₀).symm) (extChartAt I x₀ (x k))) atTop
      (𝓝 (chartCoeff G x₀ (extChartAt I x₀ x₀))) := by
    refine (hccont.tendsto.comp hzlim).congr_dist ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k₀, hk₀⟩ := hconvL (ε / 2) (half_pos hε)
    filter_upwards [hzball, eventually_ge_atTop k₀] with k hk hkk
    have h0 := hk₀ k hkk 0 (Nat.zero_le _) _ hk
    rw [mapDerivNorm, norm_iteratedFDeriv_zero] at h0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_eq_norm, norm_sub_rev]
    exact h0.trans_lt (half_lt_self hε)
  have hlim := pushforward_bilin hBlim (hread ξ₀ ξ hξ) (hread ζ₀ ζ hζ)
  rw [pushforward_chartCoeff_mfderiv G x₀ (mem_extChartAt_source x₀) ξ₀ ζ₀] at hlim
  refine hlim.congr' ?_
  filter_upwards [hxsrc, hjsrc] with k hk hkj
  exact pushforward_pullbackMetricCoefficients_extChartAt_mfderiv (g k) hK (j k) x₀
    (by rwa [extChartAt_source]) hkj (ξ k) (ζ k)

end DifferentialGeometry.Geometry
