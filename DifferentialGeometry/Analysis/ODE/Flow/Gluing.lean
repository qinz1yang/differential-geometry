module

public import DifferentialGeometry.Analysis.ODE.Flow.Defs

public section

section

open Set Function Filter
open scoped ContDiff Topology

namespace DifferentialGeometry
namespace Analysis
namespace ODE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {v : ℝ → V → V} {W₁ W₂ : Set (ℝ × V)} {L₁ L₂ : Set ℝ}
  {Ψ₁ Ψ₂ : (ℝ × V) × ℝ → V}

theorem eqOn_of_localFlow_eq_initial
    (hL₁ : IsOpen L₁) (hL₁c : IsPreconnected L₁)
    (hL₂ : IsOpen L₂) (hL₂c : IsPreconnected L₂)
    (hΨ₁d : ∀ p ∈ W₁, ∀ s ∈ L₁,
      HasDerivAt (fun r => Ψ₁ (p, r)) (v s (Ψ₁ (p, s))) s)
    (hΨ₂d : ∀ p ∈ W₂, ∀ s ∈ L₂,
      HasDerivAt (fun r => Ψ₂ (p, r)) (v s (Ψ₂ (p, s))) s)
    (hv : ∀ p ∈ W₂, ∀ s ∈ L₂,
      ContDiffAt ℝ 1 (Function.uncurry v) (s, Ψ₂ (p, s)))
    {p : ℝ × V} (hp : p ∈ W₁) {s₁ : ℝ} (hs₁ : s₁ ∈ L₁ ∩ L₂)
    (hq : (s₁, Ψ₁ (p, s₁)) ∈ W₂)
    (hinit : Ψ₂ ((s₁, Ψ₁ (p, s₁)), s₁) = Ψ₁ (p, s₁)) :
    EqOn (fun s => Ψ₂ ((s₁, Ψ₁ (p, s₁)), s)) (fun s => Ψ₁ (p, s)) (L₁ ∩ L₂) := by
  let q : ℝ × V := (s₁, Ψ₁ (p, s₁))
  let f : ℝ → V := fun s => Ψ₁ (p, s)
  let g : ℝ → V := fun s => Ψ₂ (q, s)
  have hlocal : ∀ t ∈ L₁ ∩ L₂, f t = g t → f =ᶠ[𝓝 t] g := by
    intro t ht heq
    obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ :=
      DifferentialGeometry.Analysis.ODE.Flow.exists_isPicardLindelof_of_contDiffAt
        v (hv q hq t ht.2)
    let x₀ : V := g t
    have hIcc : Set.Icc (t - ε) (t + ε) ∈ 𝓝 t :=
      Icc_mem_nhds (by linarith) (by linarith)
    have hlip : ∀ᶠ τ in 𝓝 t, LipschitzOnWith K (v τ) (Metric.closedBall x₀ (a : ℝ)) := by
      filter_upwards [hIcc] with τ hτ
      exact hpl.lipschitzOnWith τ hτ
    have hprod_nonneg : (0 : ℝ) ≤ (L : ℝ) * max (t + ε - t) (t - (t - ε)) := by
      apply mul_nonneg L.coe_nonneg
      apply le_max_of_le_left
      linarith
    have hr_le_a : (r : ℝ) ≤ (a : ℝ) := by
      linarith [hpl.mul_max_le, hprod_nonneg]
    have ha : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by exact_mod_cast hr) hr_le_a
    have hfc : ContinuousAt f t := (hΨ₁d p hp t ht.1).continuousAt
    have hgc : ContinuousAt g t := (hΨ₂d q hq t ht.2).continuousAt
    have hmemf : Metric.closedBall x₀ (a : ℝ) ∈ 𝓝 (f t) := by
      rw [heq]
      exact Metric.closedBall_mem_nhds x₀ ha
    have hmemg : Metric.closedBall x₀ (a : ℝ) ∈ 𝓝 (g t) :=
      Metric.closedBall_mem_nhds x₀ ha
    have hf : ∀ᶠ τ in 𝓝 t,
        HasDerivAt f (v τ (f τ)) τ ∧ f τ ∈ Metric.closedBall x₀ (a : ℝ) := by
      filter_upwards [hL₁.mem_nhds ht.1, hfc.preimage_mem_nhds hmemf] with τ hτ hτmem
      exact ⟨hΨ₁d p hp τ hτ, hτmem⟩
    have hg : ∀ᶠ τ in 𝓝 t,
        HasDerivAt g (v τ (g τ)) τ ∧ g τ ∈ Metric.closedBall x₀ (a : ℝ) := by
      filter_upwards [hL₂.mem_nhds ht.2, hgc.preimage_mem_nhds hmemg] with τ hτ hτmem
      exact ⟨hΨ₂d q hq τ hτ, hτmem⟩
    exact ODE_solution_unique_of_eventually hlip hf hg heq
  let S : Set ℝ := L₁ ∩ L₂
  let u : Set ℝ := {t | f t = g t} ∩ S
  have hSconn : IsPreconnected S :=
    (hL₁c.ordConnected.inter hL₂c.ordConnected).isPreconnected
  have hu : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hev := hlocal t ht.2 ht.1
    obtain ⟨T, hT, hTeq⟩ := eventuallyEq_iff_exists_mem.mp hev
    refine mem_of_superset (inter_mem hT ((hL₁.inter hL₂).mem_nhds ht.2)) ?_
    intro τ hτ
    exact ⟨hTeq hτ.1, hτ.2⟩
  have hne : (S ∩ u).Nonempty := ⟨s₁, hs₁, hinit.symm, hs₁⟩
  have hcl : closure u ∩ S ⊆ u := by
    change closure ({t | f t = g t} ∩ S) ∩ S ⊆ {t | f t = g t} ∩ S
    rw [inter_comm, ← Subtype.image_preimage_val, inter_comm,
      ← Subtype.image_preimage_val, image_subset_image_iff Subtype.val_injective,
      preimage_ofPred_eq (p := fun t => f t = g t)]
    intro t ht
    rw [mem_preimage, ← closure_subtype] at ht
    revert ht t
    apply IsClosed.closure_subset (isClosed_eq _ _)
    · rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      exact (hΨ₁d p hp t ht.1).continuousAt.comp'
        (g := fun s : ℝ => Ψ₁ (p, s)) (f := (Subtype.val : S → ℝ))
        continuousAt_subtype_val
    · rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      exact (hΨ₂d q hq t ht.2).continuousAt.comp'
        (g := fun s : ℝ => Ψ₂ (q, s)) (f := (Subtype.val : S → ℝ))
        continuousAt_subtype_val
  have hsub : S ⊆ u := hSconn.subset_of_closure_inter_subset hu hne hcl
  intro t ht
  exact (hsub ht).1.symm

theorem exists_localFlow_union
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hL₁ : IsOpen L₁) (hL₁c : IsPreconnected L₁)
    (hL₂ : IsOpen L₂) (hL₂c : IsPreconnected L₂)
    (hΨ₁sm : ContDiffOn ℝ ∞ Ψ₁ (W₁ ×ˢ L₁))
    (hΨ₁d : ∀ p ∈ W₁, ∀ s ∈ L₁,
      HasDerivAt (fun r => Ψ₁ (p, r)) (v s (Ψ₁ (p, s))) s)
    (hΨ₂0 : ∀ p ∈ W₂, Ψ₂ (p, p.1) = p.2)
    (hΨ₂sm : ContDiffOn ℝ ∞ Ψ₂ (W₂ ×ˢ L₂))
    (hΨ₂d : ∀ p ∈ W₂, ∀ s ∈ L₂,
      HasDerivAt (fun r => Ψ₂ (p, r)) (v s (Ψ₂ (p, s))) s)
    (hv : ∀ p ∈ W₂, ∀ s ∈ L₂,
      ContDiffAt ℝ 1 (Function.uncurry v) (s, Ψ₂ (p, s)))
    {s₁ : ℝ} (hs₁ : s₁ ∈ L₁ ∩ L₂) :
    IsOpen {p | p ∈ W₁ ∧ (s₁, Ψ₁ (p, s₁)) ∈ W₂} ∧
      ∃ Ψ : (ℝ × V) × ℝ → V,
        ContDiffOn ℝ ∞ Ψ
          ({p | p ∈ W₁ ∧ (s₁, Ψ₁ (p, s₁)) ∈ W₂} ×ˢ (L₁ ∪ L₂)) ∧
        ∀ p ∈ W₁, (s₁, Ψ₁ (p, s₁)) ∈ W₂ →
          (∀ s ∈ L₁, Ψ (p, s) = Ψ₁ (p, s)) ∧
          (∀ s ∈ L₂, Ψ (p, s) = Ψ₂ ((s₁, Ψ₁ (p, s₁)), s)) ∧
          ∀ s ∈ L₁ ∪ L₂,
            HasDerivAt (fun r => Ψ (p, r)) (v s (Ψ (p, s))) s := by
  classical
  let W : Set (ℝ × V) := {p | p ∈ W₁ ∧ (s₁, Ψ₁ (p, s₁)) ∈ W₂}
  let a : ℝ × V → ℝ × V := fun p => (s₁, Ψ₁ (p, s₁))
  have ha : ContDiffOn ℝ ∞ a W₁ :=
    contDiffOn_const.prodMk
      (hΨ₁sm.comp (contDiffOn_id.prodMk contDiffOn_const) fun p hp => ⟨hp, hs₁.1⟩)
  have hWo : IsOpen W := ha.continuousOn.isOpen_inter_preimage hW₁ hW₂
  let Ψ : (ℝ × V) × ℝ → V := fun p => if p.2 ∈ L₁ then Ψ₁ p else Ψ₂ (a p.1, p.2)
  have h1 : ∀ p : (ℝ × V) × ℝ, p.2 ∈ L₁ → Ψ p = Ψ₁ p := fun p hp => ite_eq_left hp
  have h2 : ∀ p : (ℝ × V) × ℝ, p.1 ∈ W → p.2 ∈ L₂ →
      Ψ p = Ψ₂ (a p.1, p.2) := by
    intro p hp hp2
    by_cases h : p.2 ∈ L₁
    · rw [h1 p h]
      exact (eqOn_of_localFlow_eq_initial hL₁ hL₁c hL₂ hL₂c hΨ₁d hΨ₂d hv hp.1 hs₁
        hp.2 (hΨ₂0 (a p.1) hp.2)).symm ⟨h, hp2⟩
    · exact ite_eq_right h
  have hG : ContDiffOn ℝ ∞ (fun p : (ℝ × V) × ℝ => Ψ₂ (a p.1, p.2)) (W ×ˢ L₂) :=
    hΨ₂sm.comp ((ha.comp contDiffOn_fst fun p hp => by exact hp.1.1).prodMk contDiffOn_snd)
      fun p hp => ⟨hp.1.2, hp.2⟩
  have hA : ContDiffOn ℝ ∞ Ψ (W ×ˢ L₁) :=
    (hΨ₁sm.mono (prod_mono (fun p hp => by exact hp.1) subset_rfl)).congr fun p hp => h1 p hp.2
  have hB : ContDiffOn ℝ ∞ Ψ (W ×ˢ L₂) := hG.congr fun p hp => h2 p hp.1 hp.2
  refine ⟨hWo, Ψ, ?_, ?_⟩
  · intro p hp
    rcases hp.2 with h | h
    · exact ((hA p ⟨hp.1, h⟩).contDiffAt ((hWo.prod hL₁).mem_nhds ⟨hp.1, h⟩)).contDiffWithinAt
    · exact ((hB p ⟨hp.1, h⟩).contDiffAt ((hWo.prod hL₂).mem_nhds ⟨hp.1, h⟩)).contDiffWithinAt
  intro p hp₁ hp₂
  have hp : p ∈ W := ⟨hp₁, hp₂⟩
  refine ⟨fun s hs => h1 (p, s) hs, fun s hs => h2 (p, s) hp hs, ?_⟩
  intro s hs
  rcases hs with h | h
  · have hd := hΨ₁d p hp₁ s h
    have heq : (fun r => Ψ (p, r)) =ᶠ[𝓝 s] fun r => Ψ₁ (p, r) :=
      eventuallyEq_of_mem (hL₁.mem_nhds h) fun r hr => h1 (p, r) hr
    rw [h1 (p, s) h]
    exact hd.congr_of_eventuallyEq heq
  · have hd := hΨ₂d (a p) hp₂ s h
    have heq : (fun r => Ψ (p, r)) =ᶠ[𝓝 s] fun r => Ψ₂ (a p, r) :=
      eventuallyEq_of_mem (hL₂.mem_nhds h) fun r hr => h2 (p, r) hp hr
    rw [h2 (p, s) hp h]
    exact hd.congr_of_eventuallyEq heq

end ODE
end Analysis
end DifferentialGeometry
