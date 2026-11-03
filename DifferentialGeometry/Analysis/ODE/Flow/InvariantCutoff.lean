module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic

@[expose] public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem mfderiv_apply_eq_zero_of_eventually_const
    {V : (x : M) → TangentSpace I x} {Φ : ℝ → M → M} {x : M}
    (hΦ0 : Φ 0 x = x)
    (hΦcurve : IsMIntegralCurve (fun t => Φ t x) V)
    {g : M → ℝ} (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (hconst : ∀ᶠ s in 𝓝 (0 : ℝ), g (Φ s x) = g x) :
    (mfderiv I 𝓘(ℝ, ℝ) g x) (V x) = 0 := by
  have hg' : MDifferentiableAt I 𝓘(ℝ, ℝ) g (Φ 0 x) := by
    rw [hΦ0]
    exact hg
  have hcomp := HasMFDerivAt.comp (0 : ℝ) hg'.hasMFDerivAt (hΦcurve 0)
  have hfd := hasMFDerivAt_iff_hasFDerivAt.1 hcomp
  set a : ℝ := (mfderiv I 𝓘(ℝ, ℝ) g (Φ 0 x)) (V (Φ 0 x)) with ha
  have hDl : (mfderiv I 𝓘(ℝ, ℝ) g (Φ 0 x)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ 0 x))) =
      ContinuousLinearMap.toSpanSingleton ℝ a := by
    apply ContinuousLinearMap.ext
    intro r
    change (mfderiv I 𝓘(ℝ, ℝ) g (Φ 0 x))
      (((1 : ℝ →L[ℝ] ℝ) r) • V (Φ 0 x)) = r • a
    rw [map_smul]
    rfl
  have hfd' : HasDerivAt (g ∘ fun s => Φ s x) a 0 :=
    hasDerivAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv hDl)
  have hconst' : HasDerivAt (g ∘ fun s => Φ s x) 0 0 := by
    refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const (0 : ℝ) (g x)) ?_
    filter_upwards [hconst] with s hs
    simp [Function.comp, hs]
  have key : (mfderiv I 𝓘(ℝ, ℝ) g (Φ 0 x)) (V (Φ 0 x)) = 0 :=
    hfd'.unique hconst'
  rwa [hΦ0] at key

omit [IsManifold I ∞ M] in
theorem exists_contMDiff_flowInvariant_eq_zero_one
    {V : (x : M) → TangentSpace I x} {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦcurve : ∀ x, IsMIntegralCurve (fun t => Φ t x) V)
    (hΦcont : ∀ x, Continuous (fun t => Φ t x))
    {Ω A₀ A₁ Ωπ : Set M}
    (_hΩ : IsOpen Ω) (hA₀ : IsOpen A₀) (hA₁ : IsOpen A₁) (hΩπ : IsOpen Ωπ)
    (hcover : ∀ x, x ∈ Ω → x ∈ A₀ ∨ x ∈ A₁ ∨ x ∈ Ωπ)
    (hdisj : Disjoint A₀ A₁)
    {ν : M → ℝ} (hν : ContMDiff I 𝓘(ℝ, ℝ) ∞ ν)
    (hν01 : ∀ x, ν x ∈ Icc 0 1)
    {π : M → M} (hπ : ContMDiff I I ∞ π)
    (hπflow : ∀ x ∈ Ωπ, ∀ s, Φ s x ∈ Ωπ → π (Φ s x) = π x)
    (hνA₀ : ∀ x ∈ Ωπ, x ∈ A₀ → ν (π x) = 0)
    (hνA₁ : ∀ x ∈ Ωπ, x ∈ A₁ → ν (π x) = 1) :
    ∃ μ : M → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ μ Ω ∧
      (∀ x, μ x ∈ Icc 0 1) ∧
      (∀ x ∈ Ω, (mfderiv I 𝓘(ℝ, ℝ) μ x) (V x) = 0) ∧
      (∀ x ∈ A₀, μ x = 0) ∧
      (∀ x ∈ A₁, μ x = 1) := by
  classical
  let μ : M → ℝ := fun x => if x ∈ A₀ then 0 else if x ∈ A₁ then 1 else
    if x ∈ Ωπ then ν (π x) else 0
  have hμA₀ : ∀ x ∈ A₀, μ x = 0 := fun x hx => by
    simp [μ, hx]
  have hμA₁ : ∀ x ∈ A₁, μ x = 1 := fun x hx => by
    have hx₀ : x ∉ A₀ := fun h => (Set.disjoint_left.1 hdisj) h hx
    simp [μ, hx₀, hx]
  have hμΩ : ∀ x ∈ Ωπ, μ x = ν (π x) := fun x hxπ => by
    by_cases hx₀ : x ∈ A₀
    · rw [hμA₀ x hx₀, hνA₀ x hxπ hx₀]
    by_cases hx₁ : x ∈ A₁
    · rw [hμA₁ x hx₁, hνA₁ x hxπ hx₁]
    · simp [μ, hx₀, hx₁, hxπ]
  have hνπ : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => ν (π x) := hν.comp hπ
  have hsmooth : ∀ x ∈ Ω, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ μ x := by
    intro x hxΩ
    rcases hcover x hxΩ with hx₀ | hx₁ | hxπ
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hA₀.mem_nhds hx₀] with y hy
      exact hμA₀ y hy
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hA₁.mem_nhds hx₁] with y hy
      exact hμA₁ y hy
    · refine (hνπ x).congr_of_eventuallyEq ?_
      filter_upwards [hΩπ.mem_nhds hxπ] with y hy
      exact hμΩ y hy
  have hflow0 : ∀ x, ∀ O : Set M, IsOpen O → x ∈ O →
      ∀ᶠ s in 𝓝 (0 : ℝ), Φ s x ∈ O := by
    intro x O hO hxO
    have : {s : ℝ | Φ s x ∈ O} ∈ 𝓝 (0 : ℝ) :=
      (hΦcont x).continuousAt.preimage_mem_nhds (by
        rw [hΦ0]
        exact hO.mem_nhds hxO)
    exact this
  refine ⟨μ, fun x hx => (hsmooth x hx).contMDiffWithinAt, ?_, ?_, hμA₀, hμA₁⟩
  · intro x
    simp only [μ]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hν01 _
    · exact ⟨le_rfl, zero_le_one⟩
  · intro x hxΩ
    refine mfderiv_apply_eq_zero_of_eventually_const (hΦ0 x) (hΦcurve x)
      ((hsmooth x hxΩ).mdifferentiableAt (by simp)) ?_
    rcases hcover x hxΩ with hx₀ | hx₁ | hxπ
    · filter_upwards [hflow0 x A₀ hA₀ hx₀] with s hs
      rw [hμA₀ _ hs, hμA₀ x hx₀]
    · filter_upwards [hflow0 x A₁ hA₁ hx₁] with s hs
      rw [hμA₁ _ hs, hμA₁ x hx₁]
    · filter_upwards [hflow0 x Ωπ hΩπ hxπ] with s hs
      rw [hμΩ _ hs, hμΩ x hxπ, hπflow x hxπ s hs]

end DifferentialGeometry.Analysis
