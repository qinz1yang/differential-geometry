module

public import DifferentialGeometry.Topology.Morse.RegularLevel.Components
public import DifferentialGeometry.Topology.Connected.LevelComponentTransport

@[expose] public section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

theorem image_superlevel_component_level_of_no_critical_values
    {E H M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace X]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {e : M → X × ℝ} (he : _root_.Topology.IsEmbedding e)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => (e x).2))
    {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact ((fun x => (e x).2) ⁻¹' Icc a b))
    (hregular : ∀ x, (e x).2 ∈ Icc a b → ¬ IsCriticalPointAt I (fun y => (e y).2) x)
    {p : M} (hp : b ≤ (e p).2) (Φ : ℝ → X → X)
    (hΦ : ∀ x, (e x).2 = a → ContinuousOn (fun t => Φ t (e x).1) (Icc a b))
    (hΦa : EqOn (Φ a) id ((fun x => (e x).1) '' {x | (e x).2 = a}))
    (hlevels : ∀ t ∈ Icc a b,
      Φ t '' ((fun x => (e x).1) '' {x | (e x).2 = a}) =
        (fun x => (e x).1) '' {x | (e x).2 = t}) :
    ∀ t ∈ Icc a b,
      Φ t '' ((fun x => (e x).1) ''
        (connectedComponentIn {x | a ≤ (e x).2} p ∩ {x | (e x).2 = a})) =
      (fun x => (e x).1) ''
        (connectedComponentIn {x | t ≤ (e x).2} p ∩ {x | (e x).2 = t}) := by
  let h : M → ℝ := fun x => (e x).2
  have hheight : ∀ x, (e x).2 = h x := fun x => rfl
  have hcomp : ∀ t ∈ Icc a b,
      connectedComponentIn {x | a ≤ h x} p ∩ {x | t ≤ h x} =
        connectedComponentIn {x | t ≤ h x} p := by
    intro t ht
    exact connectedComponentIn_superlevel_inter_eq_of_no_critical_values hf ht.1
      (hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
        (fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩))
      (fun x hx => hregular x ⟨hx.1, hx.2.trans ht.2⟩) (ht.2.trans hp)
  exact DifferentialGeometry.Topology.image_connectedComponentIn_superlevel_inter_level
    he hheight hab hcomp hΦ hΦa hlevels

end DifferentialGeometry.Topology.Morse
