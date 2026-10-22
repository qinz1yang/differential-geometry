import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollarAlternative

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A : ℝ → ℝ} {w₀ ε : ℝ}

theorem BoundaryCollarPacket.block_fst_eq_FCF (P : BoundaryCollarPacket W g K A w₀ ε)
    (i : Fin P.cusp.count) (x : W.Carrier) :
    (P.block i x).1 = P.height i x * (P.block i x).2 := by
  by_cases hx : x ∈ (P.cusp.collar i).toFun '' {p : CuspHalfSpace | 2 < p.2.val 0 ∧ p.2.val 0 < 98}
  · rw [BoundaryCollarPacket.block, indicator_of_mem hx, boundaryBlock_fst, boundaryBlock_snd]
  · rw [BoundaryCollarPacket.block, indicator_of_notMem hx]
    simp

theorem BoundaryCollarPacket.cutoff_eq_profile_FCF (P : BoundaryCollarPacket W g K A w₀ ε)
    (i : Fin P.cusp.count) {p : CuspHalfSpace} (h2 : 2 < p.2.val 0) (h98 : p.2.val 0 < 98) :
    P.cutoff i ((P.cusp.collar i).toFun p) =
      boundaryProfile (P.height i ((P.cusp.collar i).toFun p)) := by
  change (P.block i ((P.cusp.collar i).toFun p)).2 = _
  have hmem : (P.cusp.collar i).toFun p ∈
      (P.cusp.collar i).toFun '' {q : CuspHalfSpace | 2 < q.2.val 0 ∧ q.2.val 0 < 98} :=
    mem_image_of_mem _ (show 2 < p.2.val 0 ∧ p.2.val 0 < 98 from ⟨h2, h98⟩)
  rw [BoundaryCollarPacket.block, indicator_of_mem hmem, boundaryBlock_snd]

theorem fc43_collar_block_FCF [ConnectedSpace W.Carrier] (P : BoundaryExportPacket W g K A w₀ ε)
    (i : Fin P.cusp.count) :
    ContMDiff W.model 𝓘(ℝ, ℝ × ℝ) ∞ (P.block i) ∧
      (∀ x, (P.block i x).1 = P.height i x * (P.block i x).2 ∧ (P.block i x).2 = P.cutoff i x) ∧
      (∀ p : CuspHalfSpace, 2 < p.2.val 0 → p.2.val 0 < 98 →
        P.cutoff i ((P.cusp.collar i).toFun p) =
          boundaryProfile (P.height i ((P.cusp.collar i).toFun p))) ∧
      (∀ x, P.cutoff i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, P.block i x ≠ 0 → 20 < P.height i x ∧ P.height i x < 90) ∧
      (∀ p : CuspHalfSpace, 2 < p.2.val 0 → p.2.val 0 < 98 →
        P.height i ((P.cusp.collar i).toFun p) ∈ Icc (30 : ℝ) 80 →
          P.cutoff i ((P.cusp.collar i).toFun p) = 1) ∧
      tsupport (P.block i) ⊆
        (P.cusp.collar i).toFun '' {p : CuspHalfSpace | 20 - ε ≤ p.2.val 0 ∧ p.2.val 0 ≤ 90 + ε} :=
  ⟨P.contMDiff_block i, fun x => ⟨P.block_fst_eq_FCF i x, rfl⟩,
    fun _ h2 h98 => P.cutoff_eq_profile_FCF i h2 h98, P.cutoff_mem_Icc i,
    fun _ hx => P.height_mem_of_block_ne_zero i hx,
    fun _ h2 h98 hη => by rw [P.cutoff_eq_profile_FCF i h2 h98]; exact boundaryProfile_eq_one hη,
    P.tsupport_block_subset i⟩

end DifferentialGeometry.Geometry.Collapse
