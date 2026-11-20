module

public import Mathlib.Topology.Path
public import Mathlib.Topology.Maps.Basic
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic

public section

open Set Topology
open DifferentialGeometry.Topology

namespace Topology

namespace IsEmbedding

universe u v

variable {X : Type u} [TopologicalSpace X] {M : Type v} [TopologicalSpace M] {ρ : X → M}

@[expose] noncomputable def liftPath (hρ : IsEmbedding ρ) {a b : X} (γ : Path (ρ a) (ρ b))
    (hγ : ∀ t, γ t ∈ range ρ) : Path a b where
  toFun t := Classical.choose (mem_range.mp (hγ t))
  continuous_toFun := hρ.isInducing.continuous_iff.mpr <| by
    have hspec : (ρ ∘ fun t => Classical.choose (mem_range.mp (hγ t))) = ⇑γ :=
      funext fun t => Classical.choose_spec (mem_range.mp (hγ t))
    rw [hspec]
    exact γ.continuous
  source' := hρ.injective ((Classical.choose_spec (mem_range.mp (hγ 0))).trans γ.source)
  target' := hρ.injective ((Classical.choose_spec (mem_range.mp (hγ 1))).trans γ.target)

theorem liftPath_apply (hρ : IsEmbedding ρ) {a b : X} (γ : Path (ρ a) (ρ b))
    (hγ : ∀ t, γ t ∈ range ρ) (t : unitInterval) : ρ (hρ.liftPath γ hγ t) = γ t :=
  Classical.choose_spec (mem_range.mp (hγ t))

theorem range_liftPath (hρ : IsEmbedding ρ) {a b : X} (γ : Path (ρ a) (ρ b))
    (hγ : ∀ t, γ t ∈ range ρ) :
    range (hρ.liftPath γ hγ) = ρ ⁻¹' range γ := by
  have h : ρ '' range (hρ.liftPath γ hγ) = range γ := by
    rw [← range_comp]
    exact congrArg range (funext fun t => liftPath_apply hρ γ hγ t)
  rw [← h, hρ.injective.preimage_image]

@[expose] noncomputable def liftFreeLoop (hρ : IsEmbedding ρ) (w : freeLoop M)
    (hw : ∀ θ, w θ ∈ range ρ) : freeLoop X :=
  ⟨fun θ => Classical.choose (mem_range.mp (hw θ)),
    hρ.isInducing.continuous_iff.mpr <| by
      have hspec : (ρ ∘ fun θ => Classical.choose (mem_range.mp (hw θ))) = ⇑w :=
        funext fun θ => Classical.choose_spec (mem_range.mp (hw θ))
      rw [hspec]
      exact w.continuous⟩

theorem liftFreeLoop_apply (hρ : IsEmbedding ρ) (w : freeLoop M)
    (hw : ∀ θ, w θ ∈ range ρ) (θ : loopCircle) : ρ (hρ.liftFreeLoop w hw θ) = w θ :=
  Classical.choose_spec (mem_range.mp (hw θ))

end IsEmbedding

end Topology
