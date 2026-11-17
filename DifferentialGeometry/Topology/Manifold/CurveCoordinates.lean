module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalLinearization
public import DifferentialGeometry.Analysis.Calculus.Derivative.RightDerivative

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem exists_endpoint_chart_displacement_bound
    (α : ℝ → M) (b : ℝ)
    (hα : ContMDiffAt 𝓘(ℝ, ℝ) I 1 α b) :
    let p := α b
    let e := extChartAt I p
    ∃ R : ℝ, 0 < R ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∃ V : ℝ, 0 ≤ V ∧
          Metric.closedBall (e p) R ⊆ interior e.target ∧
          ∀ s ∈ Icc (b - δ) b,
            α s ∈ e.source ∧
            e (α s) ∈ Metric.ball (e p) (R / 2) ∧
            ‖e (α s) - e p‖ ≤ V * |s - b| := by
  let p := α b
  let e := extChartAt I p
  let z := e p
  let F : ℝ → E := e ∘ α
  have hF : ContDiffAt ℝ 1 F b :=
    ((contMDiffAt_extChartAt (I := I) (x := p) (n := 1)).comp b hα).contDiffAt
  have hF0 : F b = z := rfl
  have htarget : interior e.target ∈ 𝓝 z :=
    interior_mem_nhds.mpr (extChartAt_target_mem_nhds (I := I) p)
  obtain ⟨R, hR, hRsub⟩ :=
    (Metric.nhds_basis_closedBall (x := z)).mem_iff.mp htarget
  obtain ⟨K, W, hW, hLip⟩ := hF.exists_lipschitzOnWith
  have hsource : α ⁻¹' e.source ∈ 𝓝 b :=
    hα.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) p)
  have hhalf : F ⁻¹' Metric.ball z (R / 2) ∈ 𝓝 b := by
    apply hF.continuousAt.preimage_mem_nhds
    simpa only [hF0] using Metric.ball_mem_nhds z (half_pos hR)
  have hneighborhood :
      ((W ∩ (α ⁻¹' e.source)) ∩
        (F ⁻¹' Metric.ball z (R / 2))) ∈ 𝓝 b :=
    inter_mem (inter_mem hW hsource) hhalf
  obtain ⟨δ, hδ, hδsub⟩ :=
    (Metric.nhds_basis_closedBall (x := b)).mem_iff.mp hneighborhood
  refine ⟨R, hR, δ, hδ, (K : ℝ), K.2, hRsub, ?_⟩
  intro s hs
  have hsball : s ∈ Metric.closedBall b δ := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    apply abs_le.mpr
    constructor
    · linarith only [hs.1]
    · linarith only [hs.2, hδ]
  have hsneighborhood := hδsub hsball
  refine ⟨hsneighborhood.1.2, hsneighborhood.2, ?_⟩
  have hdist :=
    hLip.dist_le_mul s hsneighborhood.1.1 b (mem_of_mem_nhds hW)
  change ‖F s - z‖ ≤ (K : ℝ) * |s - b|
  simpa only [dist_eq_norm, Real.norm_eq_abs, hF0] using hdist


theorem deriv_comp_ne_zero_of_coordinate {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {γ : ℝ → N} {φ d : N → ℝ} {s₀ : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γ s₀)
    (hφ : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) φ (γ s₀))
    (hdd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) d (γ s₀)) {a c : ℝ} (ha : a ≠ 0)
    (hφγ : (fun s => φ (γ s)) =ᶠ[𝓝 s₀] fun s => a * s + c)
    (hd0 : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) d (γ s₀) ≠ 0) :
    deriv (fun s => d (γ s)) s₀ ≠ 0 := by
  set v := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ s₀ (1 : ℝ) with hv
  have haff : HasDerivAt (fun s : ℝ => a * s + c) a s₀ := by
    simpa using ((hasDerivAt_id s₀).const_mul a).add_const c
  have hφγd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => φ (γ s)) s₀ (1 : ℝ) = a := by
    rw [hφγ.mfderiv_eq, (hasMFDerivAt_iff_hasFDerivAt.mpr haff.hasFDerivAt).mfderiv]
    change ContinuousLinearMap.toSpanSingleton ℝ a (1 : ℝ) = a
    simp
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => φ (γ s)) s₀ =
      (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ (γ s₀)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ s₀) :=
    mfderiv_comp s₀ hφ hγ
  have hv0 : v ≠ 0 := by
    intro h0
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => φ (γ s)) s₀ (1 : ℝ) =
        mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ (γ s₀) v := by
      rw [hcomp]
      rfl
    rw [hφγd, h0, map_zero] at h1
    exact ha h1
  set L := mfderiv (𝓡 1) 𝓘(ℝ, ℝ) d (γ s₀) with hL
  have hLv : L v ≠ 0 := by
    intro hLv
    apply hd0
    ext u
    have hrank : Module.finrank ℝ (TangentSpace (𝓡 1) (γ s₀)) = 1 := finrank_euclideanSpace_fin
    obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).mp hrank u
    rw [← hk, map_smul, hLv, smul_zero]
    rfl
  have hcompd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => d (γ s)) s₀ = L.comp
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ s₀) := mfderiv_comp s₀ hdd hγ
  intro h0
  apply hLv
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => d (γ s)) s₀ (1 : ℝ) = L v := by
    rw [hcompd]
    rfl
  have hdiff : DifferentiableAt ℝ (fun s => d (γ s)) s₀ :=
    mdifferentiableAt_iff_differentiableAt.mp (hdd.comp s₀ hγ)
  rw [(hasMFDerivAt_iff_hasFDerivAt.mpr hdiff.hasDerivAt.hasFDerivAt).mfderiv] at h2
  change ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun s => d (γ s)) s₀) (1 : ℝ) = L v at h2
  rw [h0] at h2
  have h3 : L v = (0 : ℝ) := by
    rw [← h2]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_zero]
    rfl
  exact h3

theorem exists_endProfile_of_curve {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {γ : ℝ → N} {φ d : N → ℝ}
    {Ud : Set N} (hUd : IsOpen Ud) (hd : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ d Ud) (hγ0 : γ 0 ∈ Ud)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ (Ioo (-δ₀) δ₀))
    {Vφ : Set N} (hVφ : IsOpen Vφ) (hφ : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ Vφ) (hγV : γ 0 ∈ Vφ)
    {a c : ℝ} (ha : a ≠ 0) (hφγ : ∀ s ∈ Ioo (-δ₀) δ₀, φ (γ s) = a * s + c)
    (hd0 : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) d (γ 0) ≠ 0) (hdγ0 : d (γ 0) = 0)
    (hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ d (γ s)) {η : ℝ} (hη : 0 < η) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧
      ∀ y ∈ Icc (-3 : ℝ) 3, d (γ (τ y)) = l * y ∧ 0 < deriv τ y ∧ τ y ∈ Ioo (-η) η := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h0 : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨by linarith, hδ₀⟩
  have hγc : ContinuousAt γ 0 := (hγ.continuousOn).continuousAt (isOpen_Ioo.mem_nhds h0)
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ : ∃ δ₁ > 0, ∀ s, |s| < δ₁ → γ s ∈ Ud := by
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ Ud := hγc.eventually (hUd.mem_nhds hγ0)
    obtain ⟨δ₁, hδ₁, h⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨δ₁, hδ₁, fun s hs => h (by rw [Real.dist_eq, sub_zero]; exact hs)⟩
  set δq : ℝ := min (min δ₀ δ₁) η with hδq
  have hδq0 : 0 < δq := lt_min (lt_min hδ₀ hδ₁) hη
  have hsub : ∀ s ∈ Ioo (-δq) δq, s ∈ Ioo (-δ₀) δ₀ ∧ |s| < δ₁ ∧ s ∈ Ioo (-η) η := by
    intro s hs
    have h1 : δq ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δq ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : δq ≤ η := min_le_right _ _
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hqm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => d (γ s)) (Ioo (-δq) δq) :=
    hd.comp (hγ.mono fun s hs => (hsub s hs).1) fun s hs => hδ₁U s (hsub s hs).2.1
  have hq : ContDiffOn ℝ ∞ (fun s => d (γ s)) (Ioo (-δq) δq) := contMDiffOn_iff_contDiffOn.mp hqm
  have h0q : (0 : ℝ) ∈ Ioo (-δq) δq := ⟨by linarith, hδq0⟩
  have hqd : DifferentiableAt ℝ (fun s => d (γ s)) 0 :=
    (hq.contDiffAt (isOpen_Ioo.mem_nhds h0q)).differentiableAt (by simp)
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γ 0 :=
    ((hγ.contMDiffAt (isOpen_Ioo.mem_nhds h0)).mdifferentiableAt hn)
  have hφd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) φ (γ 0) :=
    ((hφ.contMDiffAt (hVφ.mem_nhds hγV)).mdifferentiableAt hn)
  have hdd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) d (γ 0) :=
    ((hd.contMDiffAt (hUd.mem_nhds hγ0)).mdifferentiableAt hn)
  have hφγe : (fun s => φ (γ s)) =ᶠ[𝓝 (0 : ℝ)] fun s => a * s + c :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0) fun s hs => hφγ s hs
  have hne := deriv_comp_ne_zero_of_coordinate hγd hφd hdd ha hφγe hd0
  have hposd := DifferentialGeometry.Analysis.deriv_pos_of_nonneg_right hqd hdγ0 hne hpos
  obtain ⟨l₀, hl₀, hτ⟩ := DifferentialGeometry.Analysis.exists_endProfile hδq0 hq hdγ0 hposd
    (by norm_num : (0 : ℝ) < 3)
  refine ⟨l₀, hl₀, fun l hl hll => ?_⟩
  obtain ⟨τ, hτc, hτ0, hτy⟩ := hτ l hl hll
  exact ⟨τ, hτc, hτ0, fun y hy => ⟨(hτy y hy).1, (hτy y hy).2.1, (hsub _ (hτy y hy).2.2).2.2⟩⟩

end DifferentialGeometry.Topology.Manifold
