module

public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

set_option autoImplicit false

open Set
open scoped NNReal

namespace DifferentialGeometry.Geometry.Metric

def BilipschitzOn {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (B : X → Y) (K : Set X) : Prop :=
  ∃ L : ℝ≥0, ∀ x ∈ K, ∀ y ∈ K,
    dist (B x) (B y) ≤ L * dist x y ∧ dist x y ≤ L * dist (B x) (B y)

namespace BilipschitzOn

theorem invFunOn {X Y : Type*} [MetricSpace X] [MetricSpace Y] [Nonempty X] {B : X → Y}
    {K₁ : Set Y} {K₂ : Set X} (hB : BilipschitzOn B K₂) (hBK : BijOn B K₂ K₁)
    (hBfr : BijOn B (frontier K₂) (frontier K₁)) (hfr₂ : frontier K₂ ⊆ K₂) :
    BilipschitzOn (Function.invFunOn B K₂) K₁ ∧
      BijOn (Function.invFunOn B K₂) K₁ K₂ ∧
      BijOn (Function.invFunOn B K₂) (frontier K₁) (frontier K₂) := by
  obtain ⟨L, hL⟩ := hB
  have hmaps : MapsTo (Function.invFunOn B K₂) K₁ K₂ := hBK.surjOn.mapsTo_invFunOn
  have hright : ∀ y ∈ K₁, B (Function.invFunOn B K₂ y) = y :=
    fun y hy => hBK.surjOn.rightInvOn_invFunOn hy
  have hleft : ∀ x ∈ K₂, Function.invFunOn B K₂ (B x) = x :=
    fun x hx => hBK.injOn.leftInvOn_invFunOn hx
  have hbij : BijOn (Function.invFunOn B K₂) K₁ K₂ := hBK.symm hBK.invOn_invFunOn.symm
  have hfr₁ : frontier K₁ ⊆ K₁ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hBfr.surjOn hy
    exact hBK.mapsTo (hfr₂ hx)
  refine ⟨⟨L, fun x hx y hy => ?_⟩, hbij, ⟨?_, hbij.injOn.mono hfr₁, ?_⟩⟩
  · have h := hL _ (hmaps hx) _ (hmaps hy)
    rw [hright x hx, hright y hy] at h
    exact ⟨h.2, h.1⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hBfr.surjOn hy
    rw [hleft x (hfr₂ hx)]
    exact hx
  · intro x hx
    exact ⟨B x, hBfr.mapsTo hx, hleft x (hfr₂ hx)⟩

end BilipschitzOn

end DifferentialGeometry.Geometry.Metric
