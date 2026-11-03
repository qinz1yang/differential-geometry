module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Analysis.Calculus.InverseFunction.QuantitativeInjectivity

@[expose] public section

noncomputable section

open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold NNReal ENNReal

namespace DifferentialGeometry
namespace Topology

private theorem exists_pos_norm_le_of_injective {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V →L[ℝ] F) (hL : Function.Injective L) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ ‖L v‖ := by
  obtain ⟨K, hK0, hK⟩ :=
    (L : V →ₗ[ℝ] F).exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hL)
  have hK0' : (0 : ℝ) < K := by exact_mod_cast hK0
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hK0', fun v => ?_⟩
  have h1 := hK.le_mul_dist v 0
  simp only [ContinuousLinearMap.coe_coe, map_zero, dist_zero_right] at h1
  rw [inv_mul_le_iff₀ hK0']
  linarith

private theorem iteratedFDeriv_one_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    iteratedFDeriv ℝ 1 f x = (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ f x) := by
  ext m
  simp only [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]

private theorem tendstoUniformlyOn_comp_of_mapsTo {α β γ : Type*}
    [UniformSpace γ] {F : ℕ → α → γ} {f : α → γ} {S : Set α} {K : Set β} {φ : β → α}
    (h : TendstoUniformlyOn F f atTop S) (hφ : MapsTo φ K S) :
    TendstoUniformlyOn (fun n x => F n (φ x)) (fun x => f (φ x)) atTop K :=
  fun u hu => (h u hu).mono fun _ hn x hx => hn (φ x) (hφ hx)

private theorem tendstoUniformlyOn_fderiv_of_iteratedFDeriv_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℕ → E → F} {g₀ : E → F} {S : Set E}
    (h : TendstoUniformlyOn (fun n => iteratedFDeriv ℝ 1 (g n)) (iteratedFDeriv ℝ 1 g₀)
      atTop S) :
    TendstoUniformlyOn (fun n x => fderiv ℝ (g n) x) (fun x => fderiv ℝ g₀ x) atTop S := by
  have h1 := (continuousMultilinearCurryFin1 ℝ E F).isometry.uniformContinuous
    |>.comp_tendstoUniformlyOn h
  simpa only [iteratedFDeriv_one_eq, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using h1

private theorem tendstoUniformlyOn_of_iteratedFDeriv_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℕ → E → F} {g₀ : E → F} {S : Set E}
    (h : TendstoUniformlyOn (fun n => iteratedFDeriv ℝ 0 (g n)) (iteratedFDeriv ℝ 0 g₀)
      atTop S) :
    TendstoUniformlyOn (fun n x => g n x) (fun x => g₀ x) atTop S := by
  have h1 := (continuousMultilinearCurryFin0 ℝ E F).isometry.uniformContinuous
    |>.comp_tendstoUniformlyOn h
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using h1

section Local

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ V] in
private theorem injective_mfderiv_extChartAt {p y : M}
    (hy : y ∈ (extChartAt I p).source) :
    Function.Injective (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y) := by
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := I) hy
  rw [← he]
  exact e.injective

omit [FiniteDimensional ℝ V] in
private theorem mdifferentiableAt_extChartAt {p y : M}
    (hy : y ∈ (extChartAt I p).source) :
    MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) y :=
  ((contMDiffOn_extChartAt (I := I) (x := p) (n := 1)).mdifferentiableOn
    (by simp)).mdifferentiableAt (by
      rw [← extChartAt_source I p]
      exact (isOpen_extChartAt_source p).mem_nhds hy)

omit [FiniteDimensional ℝ V] in
private theorem fderiv_chart_comp {p : M} {f : V → M} {z : V}
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f z)
    (hz : f z ∈ (extChartAt I p).source) :
    fderiv ℝ (fun w => extChartAt I p (f w)) z =
      (show E →L[ℝ] E from mfderiv I 𝓘(ℝ, E) (extChartAt I p) (f z)).comp
        (show V →L[ℝ] E from mfderiv 𝓘(ℝ, V) I f z) := by
  have h := mfderiv_comp z (mdifferentiableAt_extChartAt hz) hf
  have h2 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (extChartAt I p ∘ f) z =
      fderiv ℝ (fun w => extChartAt I p (f w)) z := mfderiv_eq_fderiv
  exact h2.symm.trans h

theorem exists_eventually_injOn_and_injective_mfderiv_of_tendsto_fderiv
    {B : Set V} (hBc : IsCompact B) (hBv : Convex ℝ B)
    {f0 : V → M} {f : ℕ → V → M}
    (hf0 : ∀ x ∈ B, ContMDiffAt 𝓘(ℝ, V) I 1 f0 x)
    (hfn : ∀ n, ∀ x ∈ B, MDifferentiableAt 𝓘(ℝ, V) I (f n) x)
    (hrank : ∀ x ∈ B, Function.Injective (mfderiv 𝓘(ℝ, V) I f0 x))
    (hC1 : ∀ (p : M) (K : Set V), IsCompact K →
      K ⊆ B ∩ f0 ⁻¹' (extChartAt I p).source →
      (∀ᶠ n in atTop, MapsTo (f n) K (extChartAt I p).source) ∧
      TendstoUniformlyOn (fun n z => fderiv ℝ (fun w => extChartAt I p (f n w)) z)
        (fun z => fderiv ℝ (fun w => extChartAt I p (f0 w)) z) atTop K)
    {x0 : V} (hx0 : x0 ∈ B) :
    ∃ ε > 0, ∀ᶠ n in atTop, InjOn (f n) (Metric.ball x0 ε ∩ B) ∧
      ∀ x ∈ Metric.ball x0 ε ∩ B,
        Function.Injective (mfderiv 𝓘(ℝ, V) I (f n) x) := by
  set p : M := f0 x0 with hp
  set φ := extChartAt I p with hφ
  have hsrc : IsOpen φ.source := isOpen_extChartAt_source p
  have hx0src : f0 x0 ∈ φ.source := mem_extChartAt_source p
  have hf0x : ContMDiffAt 𝓘(ℝ, V) I 1 f0 x0 := hf0 x0 hx0
  have hφsm : ContMDiffAt I 𝓘(ℝ, E) 1 φ (f0 x0) := by
    refine ((contMDiffOn_extChartAt (I := I) (x := p) (n := 1)).contMDiffAt ?_)
    rw [← extChartAt_source I p]
    exact hsrc.mem_nhds hx0src
  have hFd : ContDiffAt ℝ 1 (fun w => φ (f0 w)) x0 :=
    contMDiffAt_iff_contDiffAt.mp (hφsm.comp x0 hf0x)
  have hFcont : ContinuousAt (fderiv ℝ (fun w => φ (f0 w))) x0 :=
    (hFd.fderiv_right (m := 0) (by norm_num)).continuousAt
  set L : V →L[ℝ] E := fderiv ℝ (fun w => φ (f0 w)) x0 with hL
  have hLinj : Function.Injective L := by
    rw [hL, fderiv_chart_comp (hf0x.mdifferentiableAt (by norm_num)) hx0src]
    exact (injective_mfderiv_extChartAt hx0src).comp (hrank x0 hx0)
  obtain ⟨c, hc, hcL⟩ := exists_pos_norm_le_of_injective L hLinj
  obtain ⟨δ₁, hδ₁, hsrcball⟩ : ∃ δ₁ > 0, ∀ x ∈ Metric.ball x0 δ₁, f0 x ∈ φ.source :=
    Metric.eventually_nhds_iff_ball.mp
      (hf0x.continuousAt.eventually_mem (hsrc.mem_nhds hx0src))
  obtain ⟨δ₂, hδ₂, hderball⟩ := Metric.continuousAt_iff.mp hFcont (c / 4) (by positivity)
  set ε : ℝ := min δ₁ δ₂ / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hεδ₁ : ε < δ₁ := by
    have hmin : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have hle : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
    dsimp [ε]
    linarith
  have hεδ₂ : ε < δ₂ := by
    have hmin : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have hle : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
    dsimp [ε]
    linarith
  set K : Set V := Metric.closedBall x0 ε ∩ B with hK
  have hKc : IsCompact K := (isCompact_closedBall x0 ε).inter_right hBc.isClosed
  have hKv : Convex ℝ K := (convex_closedBall x0 ε).inter hBv
  have hKb : ∀ x ∈ K, x ∈ B ∧ dist x x0 < δ₁ ∧ dist x x0 < δ₂ := by
    intro x hx
    have h1 : dist x x0 ≤ ε := Metric.mem_closedBall.mp hx.1
    exact ⟨hx.2, h1.trans_lt hεδ₁, h1.trans_lt hεδ₂⟩
  have hKsub : K ⊆ B ∩ f0 ⁻¹' φ.source := fun x hx =>
    ⟨(hKb x hx).1, hsrcball x (Metric.mem_ball.mpr (hKb x hx).2.1)⟩
  obtain ⟨hmaps, hunif⟩ := hC1 p K hKc hKsub
  clear hC1 hf0 hrank hBc hBv
  have hclose := Metric.tendstoUniformlyOn_iff.mp hunif (c / 4) (by positivity)
  refine ⟨ε, hεpos, ?_⟩
  filter_upwards [hmaps, hclose] with n hn1 hn2
  have hdiff : ∀ x ∈ K, DifferentiableAt ℝ (fun w => φ (f n w)) x := by
    intro x hx
    have := (mdifferentiableAt_extChartAt (hn1 hx)).comp x (hfn n x (hKb x hx).1)
    exact mdifferentiableAt_iff_differentiableAt.mp this
  have hcl : ∀ x ∈ K, ‖fderiv ℝ (fun w => φ (f n w)) x - L‖ ≤ c / 2 := by
    intro x hx
    have h1 := hn2 x hx
    have h2 : dist (fderiv ℝ (fun w => φ (f0 w)) x) L < c / 4 :=
      hderball (Metric.mem_ball.mpr (hKb x hx).2.2)
    rw [dist_eq_norm] at h1 h2
    have h3 : fderiv ℝ (fun w => φ (f n w)) x - L =
        -(fderiv ℝ (fun w => φ (f0 w)) x - fderiv ℝ (fun w => φ (f n w)) x) +
          (fderiv ℝ (fun w => φ (f0 w)) x - L) := by abel
    rw [h3]
    calc _ ≤ ‖-(fderiv ℝ (fun w => φ (f0 w)) x - fderiv ℝ (fun w => φ (f n w)) x)‖ +
          ‖fderiv ℝ (fun w => φ (f0 w)) x - L‖ := norm_add_le _ _
      _ ≤ c / 2 := by rw [norm_neg]; linarith
  obtain ⟨hinjOn, hinjD⟩ :=
    DifferentialGeometry.Analysis.injOn_and_injective_fderiv_of_norm_fderiv_sub_le
      hc hcL hKv hdiff hcl
  have hball : Metric.ball x0 ε ∩ B ⊆ K :=
    fun x hx => ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
  refine ⟨fun a ha b hb hab => hinjOn (hball ha) (hball hb) (by simp only [hab]), ?_⟩
  intro x hx
  have hxK := hball hx
  have hchain := fderiv_chart_comp (hfn n x (hKb x hxK).1) (hn1 hxK)
  have hD := hinjD x hxK
  rw [hchain, ContinuousLinearMap.coe_comp] at hD
  exact hD.of_comp

theorem exists_uniform_injOn_and_injective_mfderiv_of_tendsto_fderiv
    {B : Set V} (hBc : IsCompact B) (hBv : Convex ℝ B)
    {f0 : V → M} {f : ℕ → V → M}
    (hf0 : ∀ x ∈ B, ContMDiffAt 𝓘(ℝ, V) I 1 f0 x)
    (hfn : ∀ n, ∀ x ∈ B, MDifferentiableAt 𝓘(ℝ, V) I (f n) x)
    (hrank : ∀ x ∈ B, Function.Injective (mfderiv 𝓘(ℝ, V) I f0 x))
    (hC1 : ∀ (p : M) (K : Set V), IsCompact K →
      K ⊆ B ∩ f0 ⁻¹' (extChartAt I p).source →
      (∀ᶠ n in atTop, MapsTo (f n) K (extChartAt I p).source) ∧
      TendstoUniformlyOn (fun n z => fderiv ℝ (fun w => extChartAt I p (f n w)) z)
        (fun z => fderiv ℝ (fun w => extChartAt I p (f0 w)) z) atTop K) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      (∀ x ∈ B, ∀ y ∈ B, dist x y < δ → f n x = f n y → x = y) ∧
      ∀ x ∈ B, Function.Injective (mfderiv 𝓘(ℝ, V) I (f n) x) := by
  choose! ε hε hev using fun x0 (hx0 : x0 ∈ B) =>
    exists_eventually_injOn_and_injective_mfderiv_of_tendsto_fderiv
      hBc hBv hf0 hfn hrank hC1 hx0
  clear hC1 hf0 hfn hrank hBv
  obtain ⟨t, htB, hcover⟩ := hBc.elim_nhds_subcover (fun x => Metric.ball x (ε x))
    (fun x hx => Metric.ball_mem_nhds x (hε x hx))
  have hevt : ∀ᶠ n in atTop, ∀ x ∈ t, InjOn (f n) (Metric.ball x (ε x) ∩ B) ∧
      ∀ y ∈ Metric.ball x (ε x) ∩ B,
        Function.Injective (mfderiv 𝓘(ℝ, V) I (f n) y) :=
    (Filter.eventually_all_finset t).mpr fun x hx => hev x (htB x hx)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := B) (ι := t)
    (c := fun i : t => Metric.ball (i : V) (ε i)) hBc (fun _ => Metric.isOpen_ball) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ : ∃ i ∈ t, x ∈ Metric.ball i (ε i) := by simpa using hcover hx
      exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩)
  refine ⟨δ, hδ, hevt.mono fun n hn => ⟨?_, ?_⟩⟩
  · intro x hx y hy hxy hfe
    obtain ⟨i, hi⟩ := hleb x hx
    have hxi : x ∈ Metric.ball (i : V) (ε i) := hi (Metric.mem_ball_self hδ)
    have hyi : y ∈ Metric.ball (i : V) (ε i) := hi (by
      rw [Metric.mem_ball, dist_comm]
      exact hxy)
    exact (hn i i.2).1 ⟨hxi, hx⟩ ⟨hyi, hy⟩ hfe
  · intro x hx
    obtain ⟨i, hi, hxi⟩ : ∃ i ∈ t, x ∈ Metric.ball i (ε i) := by simpa using hcover hx
    exact (hn i hi).2 x ⟨hxi, hx⟩

end Local

end Topology
end DifferentialGeometry

end
