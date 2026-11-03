module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

universe u v w x

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {X : Type x} [TopologicalSpace X]

theorem ContinuousWithinAt.eventually_finrank_range_ge
    [FiniteDimensional 𝕜 E]
    {A : X → E →L[𝕜] F} {s : Set X} {x : X}
    (hA : ContinuousWithinAt A s x) :
    ∀ᶠ y in 𝓝[s] x,
      Module.finrank 𝕜 (A x).range ≤ Module.finrank 𝕜 (A y).range := by
  have hopen := isOpen_setOfPred_nat_le_rank (𝕜 := 𝕜) (E := E) (F := F)
    (Module.finrank 𝕜 (A x).range)
  have hmem : A x ∈ {f : E →L[𝕜] F |
      (Module.finrank 𝕜 (A x).range : Cardinal) ≤ (f : E →ₗ[𝕜] F).rank} := by
    change (Module.finrank 𝕜 (A x).range : Cardinal) ≤ Module.rank 𝕜 (A x).range
    rw [Module.finrank_eq_rank']
  have hev := hA.eventually (hopen.mem_nhds hmem)
  filter_upwards [hev] with y hy
  change (Module.finrank 𝕜 (A x).range : Cardinal) ≤ Module.rank 𝕜 (A y).range at hy
  rw [← Module.finrank_eq_rank'] at hy
  exact_mod_cast hy

theorem ContinuousAt.eventually_finrank_range_ge
    [FiniteDimensional 𝕜 E]
    {A : X → E →L[𝕜] F} {x : X} (hA : ContinuousAt A x) :
    ∀ᶠ y in 𝓝 x,
      Module.finrank 𝕜 (A x).range ≤ Module.finrank 𝕜 (A y).range := by
  simpa only [nhdsWithin_univ] using
    hA.continuousWithinAt.eventually_finrank_range_ge (s := Set.univ)

namespace DifferentialGeometry.Analysis

theorem surjective_prod_comp_of_surjective_prod
    {V B : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup B] [Module ℝ B]
    (L₁ : V →ₗ[ℝ] B) (L₂ : V →ₗ[ℝ] ℝ)
    (hL : Function.Surjective fun v => (L₁ v, L₂ v))
    (u : B →ₗ[ℝ] ℝ) (hu : u ≠ 0) :
    Function.Surjective fun v => (u (L₁ v), L₂ v) := by
  obtain ⟨b₀, hb₀⟩ : ∃ b, u b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hu (LinearMap.ext hcon)
  rintro ⟨r, s⟩
  obtain ⟨v, hv⟩ := hL ((r / u b₀) • b₀, s)
  have h2 : L₂ v = s := congrArg Prod.snd hv
  refine ⟨v, Prod.ext ?_ h2⟩
  have h1 : L₁ v = (r / u b₀) • b₀ := congrArg Prod.fst hv
  change u (L₁ v) = r
  rw [h1, map_smul, smul_eq_mul, div_mul_cancel₀ _ hb₀]

theorem surjective_prod_of_injective_comp_prod
    {V B : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup B] [Module ℝ B]
    (L₁ : V →ₗ[ℝ] B) (L₂ : V →ₗ[ℝ] ℝ) (u : B →ₗ[ℝ] ℝ)
    (hu : Function.Injective u)
    (hL : Function.Surjective fun v => (u (L₁ v), L₂ v)) :
    Function.Surjective fun v => (L₁ v, L₂ v) := by
  rintro ⟨b, s⟩
  obtain ⟨v, hv⟩ := hL (u b, s)
  have h2 : L₂ v = s := congrArg Prod.snd hv
  have h1 : u (L₁ v) = u b := congrArg Prod.fst hv
  exact ⟨v, Prod.ext (hu h1) h2⟩

theorem isClosed_setOf_finrank_le_of_eventually_ge
    {X : Type*} [TopologicalSpace X] (r : X → ℕ)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, r x ≤ r y) (k : ℕ) :
    IsClosed {x : X | r x ≤ k} := by
  apply isClosed_of_closure_subset
  intro x hx
  have hne : (𝓝[{x : X | r x ≤ k}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hlow := (h x).filter_mono (nhdsWithin_le_nhds (s := {x : X | r x ≤ k}))
  have hmem : ∀ᶠ y in 𝓝[{x : X | r x ≤ k}] x, y ∈ {x : X | r x ≤ k} :=
    self_mem_nhdsWithin
  obtain ⟨y, hrank, hy⟩ :=
    @Filter.Eventually.exists X _ (𝓝[{x : X | r x ≤ k}] x) hne (hlow.and hmem)
  exact hrank.trans hy

theorem isClosed_setOf_finrank_range_le
    {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : X → E →L[ℝ] F} (hA : Continuous A) (k : ℕ) :
    IsClosed {x | Module.finrank ℝ (LinearMap.range (A x : E →ₗ[ℝ] F)) ≤ k} := by
  exact isClosed_setOf_finrank_le_of_eventually_ge
    (fun x => Module.finrank ℝ (LinearMap.range (A x : E →ₗ[ℝ] F)))
    (fun x => hA.continuousAt.eventually_finrank_range_ge) k

end DifferentialGeometry.Analysis
