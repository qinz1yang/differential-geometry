/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.LocalDegree.ChartParityTransport
import DifferentialGeometry.Topology.Manifold.EmbeddingLocalHomeomorph
import DifferentialGeometry.Topology.LocalDegree.EmbeddingParity

open Set Filter
open scoped Topology Manifold

namespace DifferentialGeometry.LocalDegree

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

theorem embeddingOrientationParity_conj_homeomorph
    (c : E ≃ₜ E) {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : ContinuousOn f U) (hfi : InjOn f U) (x : U) :
    embeddingOrientationParity (hU.preimage c.symm.continuous)
      (c.continuous.comp_continuousOn
        (hf.comp c.symm.continuous.continuousOn (fun _ hx => hx)))
      (fun y hy z hz hyz => c.symm.injective (hfi hy hz (c.injective hyz)))
      ⟨c x, by simpa only [mem_preimage, c.symm_apply_apply] using x.2⟩ =
      embeddingOrientationParity hU hf hfi x := by
  let V : Set E := c.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage c.symm.continuous
  have hxV : c x ∈ V := by simpa only [V, mem_preimage, c.symm_apply_apply] using x.2
  have ha : ContinuousOn (fun y => f (c.symm y)) V :=
    hf.comp c.symm.continuous.continuousOn (fun _ hx => hx)
  have hia : InjOn (fun y => f (c.symm y)) V :=
    fun y hy z hz hyz => c.symm.injective (hfi hy hz hyz)
  have eA := embeddingOrientationParity_comp hV isOpen_univ ha hia
    c.continuous.continuousOn c.injective.injOn (fun _ _ => mem_univ _) ⟨c x, hxV⟩
  have eA' : embeddingOrientationParity hV
        (c.continuous.comp_continuousOn ha)
        (fun y hy z hz hyz => c.symm.injective (hfi hy hz (c.injective hyz)))
        ⟨c x, hxV⟩ =
        embeddingOrientationParity hV ha hia ⟨c x, hxV⟩ +
          embeddingOrientationParity isOpen_univ c.continuous.continuousOn
            c.injective.injOn ⟨f x, mem_univ _⟩ := by
    simpa only [c.symm_apply_apply] using eA
  have eB := embeddingOrientationParity_comp hV hU c.symm.continuous.continuousOn
    c.symm.injective.injOn hf hfi (fun _ hy => hy) ⟨c x, hxV⟩
  have eB' : embeddingOrientationParity hV ha hia ⟨c x, hxV⟩ =
      embeddingOrientationParity hV c.symm.continuous.continuousOn
          c.symm.injective.injOn ⟨c x, hxV⟩ +
        embeddingOrientationParity hU hf hfi x := by
    simpa only [c.symm_apply_apply] using eB
  have eC : embeddingOrientationParity isOpen_univ c.continuous.continuousOn
        c.injective.injOn ⟨f x, mem_univ _⟩ =
      embeddingOrientationParity isOpen_univ c.continuous.continuousOn
        c.injective.injOn ⟨x, mem_univ _⟩ :=
    embeddingOrientationParity_eq_of_isPreconnected isOpen_univ c.continuous.continuousOn
      c.injective.injOn isPreconnected_univ (subset_univ _) (mem_univ (f x)) (mem_univ x)
  have eD := embeddingOrientationParity_comp hV isOpen_univ c.symm.continuous.continuousOn
    c.symm.injective.injOn c.continuous.continuousOn c.injective.injOn
    (fun _ _ => mem_univ _) ⟨c x, hxV⟩
  have hD0 : embeddingOrientationParity hV
      (c.continuous.comp_continuousOn c.symm.continuous.continuousOn)
      (fun y hy z hz hyz => c.symm.injective (c.injective hyz))
      ⟨c x, hxV⟩ = 0 := by
    have hcc : (fun y => c (c.symm y)) =ᶠ[𝓝 (c x)] id :=
      Filter.Eventually.of_forall fun y => c.apply_symm_apply y
    rw [embeddingOrientationParity_congr hV isOpen_univ
      (c.continuous.comp_continuousOn c.symm.continuous.continuousOn)
      (fun y hy z hz hyz => c.symm.injective (c.injective hyz))
      continuousOn_id (injOn_id univ) hxV (mem_univ (c x)) hcc]
    exact embeddingOrientationParity_id hV ⟨c x, hxV⟩
  have hD : embeddingOrientationParity hV c.symm.continuous.continuousOn
        c.symm.injective.injOn ⟨c x, hxV⟩ +
      embeddingOrientationParity isOpen_univ c.continuous.continuousOn
        c.injective.injOn ⟨x, mem_univ _⟩ = 0 := by
    have hD' : embeddingOrientationParity hV
        (c.continuous.comp_continuousOn c.symm.continuous.continuousOn)
        (fun y hy z hz hyz => c.symm.injective (c.injective hyz))
        ⟨c x, hxV⟩ =
        embeddingOrientationParity hV c.symm.continuous.continuousOn
          c.symm.injective.injOn ⟨c x, hxV⟩ +
        embeddingOrientationParity isOpen_univ c.continuous.continuousOn
          c.injective.injOn ⟨x, mem_univ _⟩ := by
      simpa only [c.symm_apply_apply] using eD
    exact hD'.symm.trans hD0
  calc
    embeddingOrientationParity hV
        (c.continuous.comp_continuousOn ha)
        (fun y hy z hz hyz => c.symm.injective (hfi hy hz (c.injective hyz)))
        ⟨c x, hxV⟩ =
        embeddingOrientationParity hV ha hia ⟨c x, hxV⟩ +
          embeddingOrientationParity isOpen_univ c.continuous.continuousOn
            c.injective.injOn ⟨f x, mem_univ _⟩ := eA'
    _ = (embeddingOrientationParity hV c.symm.continuous.continuousOn
          c.symm.injective.injOn ⟨c x, hxV⟩ +
          embeddingOrientationParity hU hf hfi x) +
          embeddingOrientationParity isOpen_univ c.continuous.continuousOn
            c.injective.injOn ⟨f x, mem_univ _⟩ := by rw [eB']
    _ = (embeddingOrientationParity hV c.symm.continuous.continuousOn
          c.symm.injective.injOn ⟨c x, hxV⟩ +
          embeddingOrientationParity hU hf hfi x) +
          embeddingOrientationParity isOpen_univ c.continuous.continuousOn
            c.injective.injOn ⟨x, mem_univ _⟩ := by rw [eC]
    _ = embeddingOrientationParity hU hf hfi x := by
      rw [add_assoc, add_comm (embeddingOrientationParity hU hf hfi x)
        (embeddingOrientationParity isOpen_univ c.continuous.continuousOn
          c.injective.injOn ⟨x, mem_univ _⟩), ← add_assoc, hD, zero_add]

end DifferentialGeometry.LocalDegree
