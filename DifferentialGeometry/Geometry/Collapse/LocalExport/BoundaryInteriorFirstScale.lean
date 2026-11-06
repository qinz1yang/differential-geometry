module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCut
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPremises

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold Bundle
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

theorem firstPositiveCrossing_congr_of_witness {V₁ V₂ F : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hagree : ∀ r, 0 < r → r ≤ r₀ → V₁ r = V₂ r) (hwit : V₁ r₀ ≤ F r₀) :
    Real.firstPositiveCrossing V₁ F = Real.firstPositiveCrossing V₂ F := by
  have key : ∀ V : ℝ → ℝ, (∀ r, 0 < r → r ≤ r₀ → V r = V₁ r) →
      Real.firstPositiveCrossing V F =
        sInf ({r : ℝ | 0 < r ∧ V₁ r ≤ F r} ∩ Iic r₀) := by
    intro V hV
    have hS : {r : ℝ | 0 < r ∧ V r ≤ F r} ∩ Iic r₀ = {r : ℝ | 0 < r ∧ V₁ r ≤ F r} ∩ Iic r₀ := by
      ext r
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Iic]
      constructor
      · rintro ⟨⟨hr, hv⟩, hle⟩
        exact ⟨⟨hr, (hV r hr hle) ▸ hv⟩, hle⟩
      · rintro ⟨⟨hr, hv⟩, hle⟩
        exact ⟨⟨hr, (hV r hr hle).symm ▸ hv⟩, hle⟩
    have hmem : r₀ ∈ {r : ℝ | 0 < r ∧ V r ≤ F r} ∩ Iic r₀ :=
      ⟨⟨hr₀, (hV r₀ hr₀ le_rfl).symm ▸ hwit⟩, mem_Iic.mpr le_rfl⟩
    have hbdd : BddBelow {r : ℝ | 0 < r ∧ V r ≤ F r} := ⟨0, fun r hr => hr.1.le⟩
    rw [← hS]
    unfold Real.firstPositiveCrossing
    refine le_antisymm (csInf_le_csInf hbdd ⟨r₀, hmem⟩ inter_subset_left) ?_
    refine le_csInf ⟨r₀, hmem.1⟩ fun x hx => ?_
    rcases le_or_gt x r₀ with hxr | hxr
    · exact csInf_le ⟨0, fun r hr => hr.1.1.le⟩ ⟨hx, hxr⟩
    · exact (csInf_le ⟨0, fun r hr => hr.1.1.le⟩ hmem).trans hxr.le
  rw [key V₁ (fun _ _ _ => rfl), key V₂ (fun r hr hle => (hagree r hr hle).symm)]

variable (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
  (g : SmoothRiemannianMetric W.model W.Carrier)
  (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))

theorem firstVolumeScale_cut_eq {a : ℝ} (ha : 0 ≤ a)
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal a ≤ distanceToBoundary W g x →
      ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x)
    (q : W.pieceInterior ⊤) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3)
    (hq : ENNReal.ofReal (firstVolumeScale g q.val w + a) ≤ distanceToBoundary W g q) :
    firstVolumeScale ĝ q w = firstVolumeScale g q.val w := by
  have hint : q.val ∈ W.model.interior W.Carrier := by
    rw [← DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top W]
    exact q.property
  obtain ⟨hpos, hhit, -⟩ := firstVolumeScale_spec_of_distanceToBoundary_pos W g q.val
    (distanceToBoundary_pos_of_mem_interior W g hint) hw hwc
  have hvol := (completion_cut_local_data W g ĝ ha heq (ρ := 1) one_pos).2.2
  unfold firstVolumeScale
  refine (firstPositiveCrossing_congr_of_witness hpos (fun r hr hle => ?_)
    (le_of_eq hhit)).symm
  have h := (hvol q hr.le ((ENNReal.ofReal_le_ofReal (by
    simpa only [mul_one] using add_le_add hle le_rfl)).trans hq)).1
  simpa only [mul_one] using congrArg ENNReal.toReal h.symm

end DifferentialGeometry.Geometry.Collapse
