module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem tendsto_snd_atTop_of_tendsto_comp_atTop {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {g : X × ℝ → ℝ} (hg : ContinuousOn g (Set.univ ×ˢ Set.Ici 0))
    {x : ℕ → X} {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (h : Tendsto (fun n => g (x n, t n)) atTop atTop) :
    Tendsto t atTop atTop := by
  rw [tendsto_atTop_atTop] at h ⊢
  intro b
  let U : ℝ := max b 0
  have hc : IsCompact ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) U) :=
    isCompact_univ.prod isCompact_Icc
  have hcont : ContinuousOn g ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) U) :=
    hg.mono (fun p hp => ⟨Set.mem_univ p.1, hp.2.1⟩)
  obtain ⟨B, hB⟩ := hc.bddAbove_image hcont
  obtain ⟨N, hN⟩ := h (B + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hbig : B + 1 ≤ g (x n, t n) := hN n hn
  have htn : U < t n := by
    by_contra hle
    have hmem : (x n, t n) ∈ (Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) U :=
      ⟨Set.mem_univ _, ht n, le_of_not_gt hle⟩
    have hleB : g (x n, t n) ≤ B := hB (Set.mem_image_of_mem g hmem)
    linarith
  exact (le_max_left b 0).trans htn.le

end DifferentialGeometry.Topology
