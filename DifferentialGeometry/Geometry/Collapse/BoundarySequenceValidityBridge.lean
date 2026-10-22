import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterV2SequenceValidity
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.BoundaryRowBindings

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

structure PartialBoundaryThresholdValidityV3_BQ2 (K : ℕ) (D : BoundaryEarlyData)
    (T : BoundaryThresholdsV2 D) : Prop
    extends PartialBoundaryThresholdValidityV2_BQ K D T where
  C_ge : ∀ j, gafGraphConst j ≤ D.C j
  C₀_eq : D.C₀ = 1000
  bsa01_volume : ∀ (W : CompactCarrier.{0}) (g : SmoothRiemannianMetric W.model W.Carrier)
    (K' : ℕ) (δ : ℝ), 2 ≤ K' → 0 ≤ δ → δ ≤ D.δStar → ∀ B : NearlyCuspidalBoundary W g K' δ,
    ∀ (i : Fin B.count) (p : CuspHalfSpace), p.2.val 0 ≤ 96 → ∀ r : ℝ, r ≤ 1 →
      ballVolume g ((B.collar i).toFun p) r ≤ ENNReal.ofReal (D.C₀ * δ ^ 2 * r)
  bsa01_scale : ∀ (W : CompactCarrier.{0}) (g : SmoothRiemannianMetric W.model W.Carrier)
    (K' : ℕ) (δ : ℝ), 2 ≤ K' → 0 ≤ δ → δ ≤ D.δStar → NearlyCuspidalBoundary W g K' δ →
    ConnectedSpace W.Carrier → ∀ p, distanceToBoundary W g p < ⊤ ∧
      curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3

def boundaryEarlyDataSrc_BQ2 (K : ℕ) (δ : ℝ) (hδ : 0 < δ) : BoundaryEarlyData :=
  { closedEarlyDataV3 K with δStar := δ, δStar_pos := hδ, C₀ := 1000, C₀_pos := by norm_num }

def boundaryThresholdsSrc_BQ2 (D : BoundaryEarlyData) : BoundaryThresholdsV2 D where
  ϑUp := fun _ => 1
  ϑUp_pos := fun _ => one_pos
  shortUp := fun _ _ => 1
  shortUp_pos := fun _ _ => one_pos
  bcgUp := fun _ _ => 1
  bcgUp_pos := fun _ _ => one_pos
  interior := fun _ _ _ =>
    { partialRowsStrategyV2 D.toClosedEarlyData with
      lc18 := threeSplittingExclusionThreshold.{0, 0}
      lc18_pos := threeSplittingExclusionThreshold_pos
      I₁ := ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2
      I₁_pos := integral_sinh_sq_pos_BQ }
  cuspUp := fun _ _ _ _ _ => 1
  cuspUp_pos := fun _ _ _ _ _ => one_pos
  cuspRadii := fun _ _ _ _ _ _ => 0
  productUp := fun _ _ _ _ _ _ _ => 1
  productUp_pos := fun _ _ _ _ _ _ _ => one_pos
  tailLow := fun _ _ _ _ _ _ _ _ => 0
  fixedConstants := ∅

theorem exists_sourced_boundaryEarlyData_BQ2 (K : ℕ) :
    ∃ δB : ℝ, 0 < δB ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ δB →
      PartialBoundaryThresholdValidityV3_BQ2 K (boundaryEarlyDataSrc_BQ2 K δ hδ)
        (boundaryThresholdsSrc_BQ2 (boundaryEarlyDataSrc_BQ2 K δ hδ)) := by
  obtain ⟨δS, hδS, h⟩ := bsa01_clauses_except_II.{0}
  obtain ⟨hN, hP, hPs, hPz, hL, hΞ, hΞr, hC⟩ := closedEarlyDataV3_fields_VAL3 K
  refine ⟨δS, hδS, fun δ hδ hle => ?_⟩
  exact
    { toPartialBoundaryThresholdValidityV2_BQ :=
        { N_ge := hN, P_ge := hP, P_ge_sgp := hPs, P_ge_zero := hPz, L₀_ge := hL, Ξ_cfs15 := hΞ
          Ξ_range := hΞr
          lc18_le := fun _ _ _ => le_rfl
          I₁_eq := fun _ _ _ => rfl }
      C_ge := hC
      C₀_eq := rfl
      bsa01_volume := fun W g K' δ' hK hδ0 hδ' B i p hp r hr =>
        ((h W g K' δ' hK hδ0 (hδ'.trans hle) B).2.2.1 i p hp).2.1 r hr
      bsa01_scale := fun W g K' δ' hK hδ0 hδ' B hc =>
        (h W g K' δ' hK hδ0 (hδ'.trans hle) B).2.2.2.2.1 hc }

namespace PartialBoundaryThresholdValidityV3_BQ2

variable {K : ℕ} {D : BoundaryEarlyData}

theorem of_refines_BQ2 {T U : BoundaryThresholdsV2 D}
    (hv : PartialBoundaryThresholdValidityV3_BQ2 K D U) (h : BoundaryStrategyRefinesV2_BQ T U) :
    PartialBoundaryThresholdValidityV3_BQ2 K D T :=
  { N_ge := hv.N_ge, P_ge := hv.P_ge, P_ge_sgp := hv.P_ge_sgp, P_ge_zero := hv.P_ge_zero
    L₀_ge := hv.L₀_ge, Ξ_cfs15 := hv.Ξ_cfs15, Ξ_range := hv.Ξ_range
    lc18_le := fun ϑ sh bc => (h.interior_refines ϑ sh bc).lc18_le.trans (hv.lc18_le ϑ sh bc)
    I₁_eq := fun ϑ sh bc => (h.interior_refines ϑ sh bc).I₁_eq.trans (hv.I₁_eq ϑ sh bc)
    C_ge := hv.C_ge, C₀_eq := hv.C₀_eq, bsa01_volume := hv.bsa01_volume
    bsa01_scale := hv.bsa01_scale }

variable {T : BoundaryThresholdsV2 D}

theorem ballVolume_le_BQ2 (hv : PartialBoundaryThresholdValidityV3_BQ2 K D T)
    {W : CompactCarrier.{0}} {g : SmoothRiemannianMetric W.model W.Carrier} {K' : ℕ}
    (hK : 2 ≤ K') (n : ℕ)
    (B : NearlyCuspidalBoundary W g K' (boundaryCounterexampleRatio D.δStar (n + 1)))
    (i : Fin B.count) (p : CuspHalfSpace) (hp : p.2.val 0 ≤ 96) (r : ℝ) (hr : r ≤ 1) :
    ballVolume g ((B.collar i).toFun p) r ≤
      ENNReal.ofReal (1000 * boundaryCounterexampleRatio D.δStar (n + 1) ^ 2 * r) := by
  rw [← hv.C₀_eq]
  exact hv.bsa01_volume W g K' _ hK
    (boundaryCounterexampleRatio_pos D.δStar_pos (Nat.le_add_left 1 n)).le
    (boundaryCounterexampleRatio_le _ _) B i p hp r hr

theorem curvatureRadius_le_BQ2 (hv : PartialBoundaryThresholdValidityV3_BQ2 K D T)
    {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
    {g : SmoothRiemannianMetric W.model W.Carrier} {K' : ℕ} (hK : 2 ≤ K') (n : ℕ)
    (B : NearlyCuspidalBoundary W g K' (boundaryCounterexampleRatio D.δStar (n + 1)))
    (p : W.Carrier) :
    curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3 :=
  (hv.bsa01_scale W g K' _ hK
    (boundaryCounterexampleRatio_pos D.δStar_pos (Nat.le_add_left 1 n)).le
    (boundaryCounterexampleRatio_le _ _) B inferInstance p).2

end PartialBoundaryThresholdValidityV3_BQ2

end DifferentialGeometry.Geometry.Collapse
