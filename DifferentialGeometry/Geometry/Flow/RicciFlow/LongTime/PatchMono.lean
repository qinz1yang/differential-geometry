module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PersistentHyperbolicCores

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem persistentModelPatch_mono {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {H : FiniteVolumeHyperbolicModel.{u}} {T T' : ℝ}
    {α α' : ℝ → ℝ} {domain domain' : ℝ → TopologicalSpace.Opens H.Carrier}
    {f : (t : ℝ) → T ≤ t → H.Carrier → (postStage F.observation t).Carrier} {t₀ : ℝ}
    {x₀ : H.Carrier}
    (hp : Nonempty (PersistentModelPatch F H T α domain f t₀ x₀)) (hT : T ≤ T')
    (hα0 : ∀ t, T' ≤ t → 0 ≤ α t) (hα : ∀ t, T' ≤ t → α t ≤ α' t)
    (hdom : ∀ t, T' ≤ t → domain t ≤ domain' t) :
    Nonempty (PersistentModelPatch F H T' α' domain' (fun t ht => f t (hT.trans ht)) t₀ x₀) := by
  obtain ⟨p⟩ := hp
  refine ⟨{
    n := p.n, first := p.first, last := p.last, ordered := p.ordered, a := p.a, b := p.b
    a_nonneg := p.a_nonneg, before := p.before, after := p.after, horizon := p.horizon
    neighborhood := p.neighborhood, mem_neighborhood := p.mem_neighborhood
    in_domain := fun s hs hTs => (p.in_domain s hs (hT.trans hTs)).trans (hdom s hTs)
    stages := p.stages
    map := p.map
    smooth := p.smooth
    agrees := fun s hs hTs y hy => p.agrees s hs (hT.trans hTs) y hy
    speed := fun s hs hTs y hy => ?_ }⟩
  refine (p.speed s hs (hT.trans hTs) y hy).trans_le ?_
  have h0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
  have hsq : α s ^ 2 ≤ α' s ^ 2 :=
    pow_le_pow_left₀ (hα0 s hTs) (hα s hTs) 2
  exact div_le_div_of_nonneg_right hsq h0

end DifferentialGeometry.RicciFlow.LongTime
