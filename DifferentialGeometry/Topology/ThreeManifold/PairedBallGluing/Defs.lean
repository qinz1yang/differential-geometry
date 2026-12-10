module

public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology.ThreeManifold.PairedBallGluing

universe u v w

abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)

def flagMap (p : E × Bool) (x : PairedBallGluing.E3) : Σ v, (N v).Carrier :=
  ⟨endpoint p.1 p.2, (chart p.1 p.2).chart x⟩

abbrev PuncturedFactor (v : V) :=
  {x : (N v).Carrier // Sigma.mk v x ∉ ⋃ p, flagMap N endpoint chart p '' ball (0 : PairedBallGluing.E3) 1}

def incidenceChart (v : V) (p : {p : E × Bool // endpoint p.1 p.2 = v}) :
    OrientedBallChart (N v).toClosedOrientedManifold :=
  p.property ▸ chart p.val.1 p.val.2

def remainingIncidenceChart (s : E) (v : V)
    (p : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = v}) :
    OrientedBallChart (N v).toClosedOrientedManifold :=
  incidenceChart N endpoint chart v ⟨p.val, p.property.2⟩

end DifferentialGeometry.Topology.ThreeManifold.PairedBallGluing
