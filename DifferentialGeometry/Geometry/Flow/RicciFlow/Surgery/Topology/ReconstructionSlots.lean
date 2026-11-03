module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedDiscardedLabels
public import DifferentialGeometry.Topology.Combinatorics.SigmaGet
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv

@[expose] public section

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.Topology
set_option autoImplicit false
universe u
variable {M Q : ClosedOrientedManifold.{u} 3} {E : SphericalCutCapTransition M Q}
  (R : CutCapSumData E)

def componentSlot : (Σ w : R.Group, Fin (R.factors w).length) →
    ConnectedComponents E.capped.Carrier := fun x => (R.factors x.1).get x.2

theorem componentSlot_bijective : Function.Bijective (componentSlot R) := by
  change Function.Bijective
    (fun x : (Σ w : R.Group, Fin (R.factors w).length) => (R.factors x.1).get x.2)
  exact @DifferentialGeometry.Topology.Combinatorics.bijective_sigma_get_of_nodup_of_pairwise_disjoint
    R.Group (ConnectedComponents E.capped.Carrier) R.finite_group R.assign R.factors
    R.nodup_factors (fun K => (R.mem_factors (R.assign K) K).mpr rfl)
    (fun v w h => R.disjoint_factor_lists h)

theorem target_slot_bijective : Function.Bijective
    (presentationComponentEquiv E ∘ componentSlot R) :=
  (presentationComponentEquiv E).bijective.comp (componentSlot_bijective R)

end DifferentialGeometry.RicciFlow.Surgery
