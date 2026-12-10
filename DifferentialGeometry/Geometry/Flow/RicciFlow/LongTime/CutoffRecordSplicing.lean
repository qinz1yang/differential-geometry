module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffParameterGluing

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem nominalRadius_heq_of_neck_heq
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    {E : EventData.MetricCutCapEvent P Q a s} {E' : EventData.MetricCutCapEvent P' Q' a' s'}
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s) (hE : HEq E' E)
    {δ : E.transition.trace.tubes.Index → ℝ} {δ' : E'.transition.trace.tubes.Index → ℝ}
    {k : E.transition.trace.tubes.Index → ℕ} {k' : E'.transition.trace.tubes.Index → ℕ}
    (hδ : HEq δ' δ) (hk : HEq k' k)
    {N : ∀ α, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E.terminal.metric (δ α) (k α)}
    {N' : ∀ α, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E'.terminal.metric (δ' α) (k' α)} (hN : HEq N' N)
    {f : Nonempty E.transition.trace.tubes.Index → ℝ}
    {f' : Nonempty E'.transition.trace.tubes.Index → ℝ}
    (hf : ∀ h, 0 < f h) (hf' : ∀ h, 0 < f' h)
    (hsc : ∀ α, (N α).scale = (f ⟨α⟩ ^ 2)⁻¹)
    (hsc' : ∀ α, (N' α).scale = (f' ⟨α⟩ ^ 2)⁻¹) :
    HEq f' f := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  cases eq_of_heq hδ
  cases eq_of_heq hk
  cases eq_of_heq hN
  refine heq_of_eq (funext fun h => ?_)
  obtain ⟨α⟩ := h
  have h1 : (f' ⟨α⟩ ^ 2)⁻¹ = (f ⟨α⟩ ^ 2)⁻¹ := (hsc' α).symm.trans (hsc α)
  have h2 : f' ⟨α⟩ ^ 2 = f ⟨α⟩ ^ 2 := inv_injective h1
  exact (pow_left_inj₀ (hf' ⟨α⟩).le (hf ⟨α⟩).le two_ne_zero).mp h2

end DifferentialGeometry.RicciFlow.LongTime
