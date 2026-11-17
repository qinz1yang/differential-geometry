module

public import Mathlib.Data.Set.Function

@[expose] public section


open Set Function

namespace DifferentialGeometry.Topology

theorem bijOn_and_exhaustion {H M α : Type*} (V : Set H) (κ : H → α) (D : Set α) (f : M → H)
    (B6 : Set M) (hinj : InjOn κ V) (hmaps : MapsTo κ V D)
    (hex : ∀ a ∈ D, ∃ p ∈ B6, f p ∈ V ∧ κ (f p) = a) :
    BijOn κ V D ∧ ∀ w ∈ V, ∃ p ∈ B6, f p = w := by
  refine ⟨⟨hmaps, hinj, fun a ha => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨p, -, hpV, hpa⟩ := hex a ha
    exact ⟨f p, hpV, hpa⟩
  · obtain ⟨p, hp, hpV, hpa⟩ := hex (κ w) (hmaps hw)
    exact ⟨p, hp, hinj hpV hw hpa⟩

theorem bijOn_invOn_of_chart {H E : Type*} (κ : H → E) (ψ : E → H) (A : Set H) (B : Set E)
    (hin : ∀ b ∈ B, ψ b ∈ A ∧ κ (ψ b) = b) (hout : ∀ y ∈ A, κ y ∈ B ∧ ψ (κ y) = y) :
    BijOn κ A B ∧ InvOn ψ κ A B ∧ MapsTo ψ B A := by
  refine ⟨⟨fun y hy => (hout y hy).1, fun y₁ h₁ y₂ h₂ h => ?_, fun b hb =>
    ⟨ψ b, (hin b hb).1, (hin b hb).2⟩⟩, ⟨fun y hy => (hout y hy).2, fun b hb => (hin b hb).2⟩,
    fun b hb => (hin b hb).1⟩
  rw [← (hout y₁ h₁).2, ← (hout y₂ h₂).2, h]

end DifferentialGeometry.Topology
