module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutRelocation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.NormalizeTerminalSplit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_capRelocationTarget_inter_interior {Q : CompactCarrier.{u}}
    (R : RawGraphPresentation Q) :
    ∃ (j : Fin R.components.count) (b : (R.fibration j).base.Carrier),
      IsOpen (capRelocationTarget R j b ∩ Q.interior) ∧
        (capRelocationTarget R j b ∩ Q.interior).Nonempty := by
  let j : Fin R.components.count := ⟨0, R.components.count_pos⟩
  obtain ⟨b⟩ := (inferInstance : Nonempty (R.fibration j).base.Carrier)
  exact ⟨j, b, (isOpen_capRelocationTarget R j b).inter Q.interior.isOpen,
    capRelocationTarget_inter_interior_nonempty R j b⟩

theorem sphereTwoTimesCircle_capRelocationTarget_inter_interior :
    ∃ (j : Fin sphereTwoTimesCircleUliftRawGraphPresentation.{u}.components.count)
      (b : (sphereTwoTimesCircleUliftRawGraphPresentation.{u}.fibration j).base.Carrier),
      (capRelocationTarget sphereTwoTimesCircleUliftRawGraphPresentation.{u} j b ∩
        (NoCuts.carrier sphereTwoTimesCircleLift.ulift.{0, u}).interior).Nonempty := by
  obtain ⟨j, b, -, h⟩ := exists_capRelocationTarget_inter_interior
    sphereTwoTimesCircleUliftRawGraphPresentation.{u}
  exact ⟨j, b, h⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
