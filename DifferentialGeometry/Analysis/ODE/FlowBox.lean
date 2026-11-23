module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Real

@[expose] public section

section LevelFlowBody

namespace DifferentialGeometry.Analysis

theorem f_flow_eq_sub_of_fderiv_eq_neg_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {X : E → E} (hf : ContDiff ℝ 1 f)
    (h : ∀ x, fderiv ℝ f x (X x) = -1)
    {Φ : ℝ → E → E} (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) :
    ∀ t x, f (Φ t x) = f x - t := by
  intro t x
  let g : ℝ → ℝ := fun s => f (Φ s x) + s
  have hgderiv : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hf' : HasFDerivAt f (fderiv ℝ f (Φ s x)) (Φ s x) :=
      ((hf.differentiable (by simp)).differentiableAt).hasFDerivAt
    have hcomp : HasDerivAt (fun s => f (Φ s x))
        (fderiv ℝ f (Φ s x) (X (Φ s x))) s :=
      hf'.comp_hasDerivAt s (hΦ s x)
    have hsum : HasDerivAt (fun s => f (Φ s x) + s)
        (fderiv ℝ f (Φ s x) (X (Φ s x)) + 1) s :=
      hcomp.add (hasDerivAt_id s)
    rw [h (Φ s x)] at hsum
    simpa using hsum
  have hgdiff : Differentiable ℝ g := fun s => (hgderiv s).differentiableAt
  have hconst : ∀ s, g s = g 0 := fun s =>
    is_const_of_deriv_eq_zero hgdiff (fun s => (hgderiv s).deriv) s 0
  have hs := hconst t
  dsimp [g] at hs
  rw [hΦ0 x] at hs
  linarith

end DifferentialGeometry.Analysis

end LevelFlowBody

namespace DifferentialGeometry.Analysis

theorem exists_levelPath_of_flow
    {U B Θ : Type*} [TopologicalSpace U]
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
    {U B Θ : Type*}
    {π : U → B} {β : ℝ → B → B} {Φ : ℝ → U → U}
    (hπΦ : ∀ r y, π (Φ r y) = β r (π y))
    {f : B → ℝ} {c : Θ × ℝ → B} {θ : Θ} {x : U} {s r κ : ℝ}
    (hx : π x = c (θ, s))
    (hβ : β r (c (θ, s)) = c (θ, s + r))
    (hf : f (c (θ, s + r)) = f (c (θ, s)) + κ * r) :
    f (π (Φ r x)) = f (π x) + κ * r := by
  rw [hπΦ, hx, hβ, hf]

end DifferentialGeometry.Analysis
