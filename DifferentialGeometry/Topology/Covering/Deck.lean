module

public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Topology.Covering.DeckGroup

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology.Covering

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X}

noncomputable def deckMulEquivFundamentalGroup
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (hsurj : Function.Surjective p) (x : X) :
    coveringDeckGroup p ≃* FundamentalGroup X x := by
  classical
  let e : p ⁻¹' {x} := ⟨(hsurj x).choose, (hsurj x).choose_spec⟩
  exact (MulEquiv.inv' (coveringDeckGroup p)).trans
    ((isQuotientCoveringMap_coveringDeckGroup hp hsurj).fundamentalGroupEquiv e).symm

end IsCoveringMap

theorem lift_eq_self_of_translate {Φ : ℝ × ℝ → ℝ × ℝ}
    (hdeck : ∀ (p : ℝ × ℝ) (m n : ℤ), Φ (p.1 + m, p.2 + n) = ((Φ p).1 + m, (Φ p).2 + n))
    {p : ℝ × ℝ} (m n : ℤ) (h : Φ (p.1 - m, p.2 - n) = (p.1 - m, p.2 - n)) : Φ p = p := by
  have h' := hdeck (p.1 - m, p.2 - n) m n
  simp only [sub_add_cancel, h] at h'
  exact h'

end DifferentialGeometry.Topology.Covering

namespace DifferentialGeometry.Topology

open scoped Pointwise

theorem coveringDeckGroup_smul_preimage {N : Type*} {p : EuclideanSpace ℝ (Fin 3) → N}
    (g : coveringDeckGroup p) (S : Set N) : g • (p ⁻¹' S) = p ⁻¹' S := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change p (g • z) ∈ S
    rw [coveringDeckGroup_map (p := p)]
    exact hz
  · intro hy
    refine ⟨g⁻¹ • y, ?_, by simp⟩
    change p (g⁻¹ • y) ∈ S
    rw [coveringDeckGroup_map (p := p)]
    exact hy

end DifferentialGeometry.Topology
