module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData.Defs

@[expose] public section

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

structure BackwardPointTrace (H : EventData.ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (endpoint : (H.stage last).Carrier) where
  point : (j : Fin (H.eventCount + 1)) → first ≤ j → j ≤ last → (H.stage j).Carrier
  endpoint_eq : point last hle le_rfl = endpoint
  crossing : ∀ i : Fin H.eventCount, ∀ hf : first ≤ i.castSucc, ∀ hl : i.succ ≤ last,
    (H.event i).RegularCrossing
      (point i.castSucc hf ((Fin.castSucc_lt_succ (i := i)).le.trans hl))
      (point i.succ (hf.trans (Fin.castSucc_lt_succ (i := i)).le) hl)

namespace BackwardPointTrace

variable {H : EventData.ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)}
    {hle : first ≤ last} {endpoint : (H.stage last).Carrier}

def singleton (H : EventData.ObservedHistory.{u}) (j : Fin (H.eventCount + 1))
    (endpoint : (H.stage j).Carrier) : BackwardPointTrace H j j le_rfl endpoint where
  point k hk hk' := (congrArg (fun i => (H.stage i).Carrier) (le_antisymm hk' hk).symm) ▸ endpoint
  endpoint_eq := rfl
  crossing i hf hl := by
    have hlt := Fin.castSucc_lt_succ (i := i)
    exact False.elim ((not_lt_of_ge (hl.trans hf)) hlt)

end BackwardPointTrace

theorem BackwardPointTrace.point_heq {H : EventData.ObservedHistory.{u}}
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {endpoint : (H.stage last).Carrier}
    (tr : BackwardPointTrace H first last hle endpoint) {j k : Fin (H.eventCount + 1)} (h : j = k)
    (a : first ≤ j) (b : j ≤ last) (c : first ≤ k) (d : k ≤ last) :
    HEq (tr.point j a b) (tr.point k c d) := by
  subst h
  rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology
