module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCut
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPremises
public import DifferentialGeometry.Analysis.Calculus.FirstPositiveCrossing

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold Bundle
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
  (g : SmoothRiemannianMetric W.model W.Carrier)
  (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))

theorem firstVolumeScale_cut_eq {a : ℝ} (ha : 0 ≤ a)
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal a ≤ distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (q : W.pieceInterior ⊤) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3)
    (hq : ENNReal.ofReal (Comparison.Volume.firstVolumeScale g q.val w + a) ≤ distanceToBoundary W g q) :
    Comparison.Volume.firstVolumeScale ĝ q w = Comparison.Volume.firstVolumeScale g q.val w := by
  have hint : q.val ∈ W.model.interior W.Carrier := by
    rw [← DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top W]
    exact q.property
  obtain ⟨hpos, hhit, -⟩ := firstVolumeScale_spec_of_distanceToBoundary_pos W g q.val
    (distanceToBoundary_pos_of_mem_interior W g hint) hw hwc
  have hvol := (completion_cut_local_data W g ĝ ha heq (ρ := 1) one_pos).2.2
  unfold Comparison.Volume.firstVolumeScale
  refine (DifferentialGeometry.Analysis.firstPositiveCrossing_congr_of_eqOn_Ioc_of_le hpos
    (fun r hr hle => ?_) (le_of_eq hhit)).symm
  have h := (hvol q hr.le ((ENNReal.ofReal_le_ofReal (by
    simpa only [mul_one] using add_le_add hle le_rfl)).trans hq)).1
  simpa only [mul_one] using congrArg ENNReal.toReal h.symm

end DifferentialGeometry.Geometry.Collapse
