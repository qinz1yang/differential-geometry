/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.LocalDegree.ChartParityGerm
public import DifferentialGeometry.Topology.LocalDegree.ChartParityTransport

@[expose] public section

open Set Filter
open scoped Topology Manifold

namespace DifferentialGeometry.LocalDegree

variable {d : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

theorem chartOrientationParity_comparison
    (H T₁ T₂ : OpenPartialHomeomorph M N) (K : OpenPartialHomeomorph N N)
    (c : OpenPartialHomeomorph N E) (x : M)
    (hxH : x ∈ H.source) (hx₁ : x ∈ T₁.source) (hx₂ : x ∈ T₂.source)
    (hxK : T₂ x ∈ K.source)
    (hcH : H x ∈ c.source) (hc₁ : T₁ x ∈ c.source) (hc₂ : T₂ x ∈ c.source)
    (hcomp : (K ∘ T₂) =ᶠ[𝓝 x] T₁) :
    chartOrientationParity c (K ≫ₕ c) (T₂ x) hc₂
        ⟨hxK, by
          change (K ∘ T₂) x ∈ c.source
          rw [hcomp.self_of_nhds]
          exact hc₁⟩ =
      chartOrientationParity (H ≫ₕ c) (T₁ ≫ₕ c) x ⟨hxH, hcH⟩ ⟨hx₁, hc₁⟩ +
        chartOrientationParity (H ≫ₕ c) (T₂ ≫ₕ c) x ⟨hxH, hcH⟩ ⟨hx₂, hc₂⟩ := by
  have hcK : K (T₂ x) ∈ c.source := by
    change (K ∘ T₂) x ∈ c.source
    rw [hcomp.self_of_nhds]
    exact hc₁
  have hpull := chartOrientationParity_pullback T₂ c (K ≫ₕ c) x hx₂ hc₂ ⟨hxK, hcK⟩
  have heq : (T₂ ≫ₕ (K ≫ₕ c)) =ᶠ[𝓝 x] (T₁ ≫ₕ c) := by
    filter_upwards [hcomp] with y hy
    exact congrArg c hy
  have hchange := chartOrientationParity_right_congr (T₂ ≫ₕ c) (T₂ ≫ₕ (K ≫ₕ c))
    (T₁ ≫ₕ c) x ⟨hx₂, hc₂⟩ ⟨hx₂, hxK, hcK⟩ ⟨hx₁, hc₁⟩ heq
  have hadd := chartOrientationParity_add (H ≫ₕ c) (T₂ ≫ₕ c) (T₁ ≫ₕ c) x
    ⟨hxH, hcH⟩ ⟨hx₂, hc₂⟩ ⟨hx₁, hc₁⟩
  have hsum := congrArg
    (fun z => chartOrientationParity (H ≫ₕ c) (T₂ ≫ₕ c) x ⟨hxH, hcH⟩ ⟨hx₂, hc₂⟩ + z) hadd
  have hz : ∀ s : ZMod 2, s + s = 0 := by decide
  rw [← add_assoc, hz, zero_add] at hsum
  exact hpull.symm.trans (hchange.trans (hsum.trans (add_comm _ _)))

theorem chartOrientationParity_eq_of_eqOn_open_of_isPreconnected {n : ℕ}
    {A W : Set M} (hA : IsPreconnected A) (hW : IsOpen W) (hne : W.Nonempty) (hWA : W ⊆ A)
    (H T R F : OpenPartialHomeomorph M N)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin (n + 1))))
    (hAH : A ⊆ H.source) (hAT : A ⊆ T.source)
    (hHc : MapsTo H A c.source) (hTc : MapsTo T A c.source)
    (hWR : W ⊆ R.source) (hWF : W ⊆ F.source)
    (hHR : EqOn H R W) (hTF : EqOn T F W) {σ : ZMod 2}
    (hσ : ∀ x (hxR : x ∈ R.source) (hxF : x ∈ F.source)
      (hRc : R x ∈ c.source) (hFc : F x ∈ c.source),
      chartOrientationParity (R ≫ₕ c) (F ≫ₕ c) x ⟨hxR, hRc⟩ ⟨hxF, hFc⟩ = σ) :
    ∀ x (hx : x ∈ A), chartOrientationParity (H ≫ₕ c) (T ≫ₕ c) x
      ⟨hAH hx, hHc hx⟩ ⟨hAT hx, hTc hx⟩ = σ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hRc : R x₀ ∈ c.source := (hHR hx₀) ▸ hHc (hWA hx₀)
  have hFc : F x₀ ∈ c.source := (hTF hx₀) ▸ hTc (hWA hx₀)
  have hHRg : (H ≫ₕ c) =ᶠ[𝓝 x₀] (R ≫ₕ c) := by
    filter_upwards [hW.mem_nhds hx₀] with y hy
    exact congrArg c (hHR hy)
  have hTFg : (T ≫ₕ c) =ᶠ[𝓝 x₀] (F ≫ₕ c) := by
    filter_upwards [hW.mem_nhds hx₀] with y hy
    exact congrArg c (hTF hy)
  have hg := chartOrientationParity_congr (H ≫ₕ c) (T ≫ₕ c) (R ≫ₕ c) (F ≫ₕ c) x₀
    ⟨hAH (hWA hx₀), hHc (hWA hx₀)⟩ ⟨hAT (hWA hx₀), hTc (hWA hx₀)⟩
    ⟨hWR hx₀, hRc⟩ ⟨hWF hx₀, hFc⟩ hHRg hTFg
  intro x hx
  exact (chartOrientationParity_eq_of_isPreconnected (H ≫ₕ c) (T ≫ₕ c) hA
    (fun _ hy => ⟨hAH hy, hHc hy⟩) (fun _ hy => ⟨hAT hy, hTc hy⟩) hx (hWA hx₀)).trans
      (hg.trans (hσ x₀ (hWR hx₀) (hWF hx₀) hRc hFc))

end DifferentialGeometry.LocalDegree
