module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Real

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem exists_levelPath_of_flow
    {U B Θ : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {π : U → B} {β : ℝ → B → B} {Φ : ℝ → U → U}
    (hΦ : Continuous fun p : ℝ × U => Φ p.1 p.2)
    (hΦ0 : ∀ y, Φ 0 y = y)
    (hπΦ : ∀ r y, π (Φ r y) = β r (π y))
    {f : B → ℝ} {c : Θ × ℝ → B} {ℓ κ : ℝ} {θ : Θ} {y : U} {w : ℝ}
    (hw : 0 < w)
    (hy0 : π y = c (θ, 0))
    (hβ : ∀ r, |r| < w → β r (c (θ, 0)) = c (θ, r))
    (hf : ∀ r, |r| < w → f (c (θ, r)) = ℓ + κ * r) :
    ∃ γ : ℝ → U, Continuous γ ∧ γ 0 = y ∧
      ∃ w' > 0, ∀ r, |r| < w' → f (π (γ r)) = ℓ + κ * r := by
  refine ⟨fun r => Φ r y, ?_, hΦ0 y, w, hw, ?_⟩
  · exact hΦ.comp (continuous_id.prodMk continuous_const)
  · intro r hr
    rw [hπΦ, hy0, hβ r hr, hf r hr]

theorem f_projection_flow_of_baseFlow
    {U B Θ : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {π : U → B} {β : ℝ → B → B} {Φ : ℝ → U → U}
    (hπΦ : ∀ r y, π (Φ r y) = β r (π y))
    {f : B → ℝ} {c : Θ × ℝ → B} {θ : Θ} {x : U} {s r κ : ℝ}
    (hx : π x = c (θ, s))
    (hβ : β r (c (θ, s)) = c (θ, s + r))
    (hf : f (c (θ, s + r)) = f (c (θ, s)) + κ * r) :
    f (π (Φ r x)) = f (π x) + κ * r := by
  rw [hπΦ, hx, hβ, hf]

end DifferentialGeometry.Analysis
