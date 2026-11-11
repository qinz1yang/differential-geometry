module

public import Mathlib.Topology.Connected.PathConnected
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.HittingTime

@[expose] public section

noncomputable section

open Set Filter Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.FiniteSoul (hittingTime)

variable {X : Type*} [TopologicalSpace X]

theorem isPathConnected_level_of_hittingTime {Φ : ℝ → X → X}
    (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x) {η : X → ℝ}
    {a b c : ℝ} (hc : c ∈ Icc a b)
    (hcont : ContinuousOn (fun p : X × ℝ => hittingTime Φ η p.1 p.2) ((η ⁻¹' Icc a b) ×ˢ Icc a b))
    (hspec : ∀ x, η x ∈ Icc a b → η (Φ (hittingTime Φ η x c) x) = c)
    (hself : ∀ x, η x = c → hittingTime Φ η x c = 0) (hne : ∃ x, η x = c)
    (hjoin : ∀ x y, η x = c → η y = c → JoinedIn (η ⁻¹' Icc a b) x y) :
    IsPathConnected {x | η x = c} := by
  refine isPathConnected_iff.2 ⟨hne, fun x hx y hy => ?_⟩
  have hJ := hjoin x y hx hy
  set γ := hJ.somePath with hγ
  have hγmem : ∀ t, γ t ∈ η ⁻¹' Icc a b := hJ.somePath_mem
  have hτ : Continuous (fun t : unitInterval => hittingTime Φ η (γ t) c) := by
    have h1 : Continuous (fun t : unitInterval => ((γ t, c) : X × ℝ)) :=
      γ.continuous.prodMk continuous_const
    exact hcont.comp_continuous h1 fun t => ⟨hγmem t, hc⟩
  refine ⟨⟨⟨fun t => Φ (hittingTime Φ η (γ t) c) (γ t), hΦ.comp (hτ.prodMk γ.continuous)⟩,
    ?_, ?_⟩, fun t => hspec (γ t) (hγmem t)⟩
  · change Φ (hittingTime Φ η (γ 0) c) (γ 0) = x
    rw [γ.source, hself x hx, hΦ0]
  · change Φ (hittingTime Φ η (γ 1) c) (γ 1) = y
    rw [γ.target, hself y hy, hΦ0]

end DifferentialGeometry.Geometry.Collapse
