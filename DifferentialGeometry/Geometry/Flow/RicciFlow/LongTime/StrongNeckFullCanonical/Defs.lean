module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongNeckFull

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

def StronglyCanonicalAtFull (k : Fin (H.eventCount + 1)) {s : ℝ}
    (G : (H.stage k).IncomingSlab (H.time k) s) (ε ε₁ C1 C2 : ℝ) (y : (H.stage k).Carrier)
    (t : ℝ) : Prop :=
  ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (G.flow.metric t) ε C1 C2 y, W.capTubeHasNeckChart ε ∧
    ((∃ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n) → H.toHistory.HistoryStrongNeckFull k G ε₁ y t)

def StronglyCanonicalBeforeFull (k : Fin (H.eventCount + 1)) {s : ℝ}
    (G : (H.stage k).IncomingSlab (H.time k) s) (ε ε₁ C1 C2 qcan t₀ : ℝ) : Prop :=
  ∀ (y : (H.stage k).Carrier) (t : ℝ), t ∈ Ioo (H.time k) t₀ → qcan < G.flow.scalar t y →
    H.StronglyCanonicalAtFull k G ε ε₁ C1 C2 y t

def StronglyCanonicalWhereFull (k : Fin (H.eventCount + 1)) {s : ℝ}
    (G : (H.stage k).IncomingSlab (H.time k) s) (ε ε₁ C1 C2 qcan : ℝ)
    (S : (H.stage k).Carrier → ℝ → Prop) : Prop :=
  ∀ y t, t ∈ Ioo (H.time k) s → qcan < G.flow.scalar t y → S y t →
    H.StronglyCanonicalAtFull k G ε ε₁ C1 C2 y t

def EventSlabsStronglyCanonicalFull (ε ε₁ C1 C2 qcan : ℝ) (k : Fin (H.eventCount + 1)) :
    Prop :=
  ∀ j : Fin H.eventCount, j.castSucc < k →
    H.StronglyCanonicalBeforeFull j.castSucc (H.toHistory.event j).incoming ε ε₁ C1 C2 qcan
      (H.time j.succ)

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
