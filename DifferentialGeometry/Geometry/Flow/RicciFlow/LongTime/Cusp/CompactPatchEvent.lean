import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryKernelHistory
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.Surgery DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem regularCrossing_samePresentation {P Q P' Q' : OrientedThreeStage.{u}}
    {a s a' s' : ℝ} {E : Topology.MetricCutCapEvent P Q a s} {F : Topology.MetricCutCapEvent P' Q' a' s'}
    (R : E.SamePresentation F) {p : P.Carrier} {q : Q.Carrier} (h : E.RegularCrossing p q) :
    F.RegularCrossing (carrierHomeo R.incomingStage_eq p)
      (carrierHomeo R.outgoingStage_eq q) := by
  obtain ⟨hP, hQ, ha, hs, hd, hc, ht, -, -, -, -, hold, hch, -, hout⟩ := R
  subst hP hQ ha hs
  cases E
  cases F
  dsimp only at hd hc ht hold hch hout
  subst hd hc
  have ht' := eq_of_heq ht
  subst ht'
  have hold' := eq_of_heq hold
  subst hold'
  have hout' := eq_of_heq hout
  subst hout'
  have hch' := eq_of_heq hch
  subst hch'
  exact h

end DifferentialGeometry.RicciFlow.LongTime
