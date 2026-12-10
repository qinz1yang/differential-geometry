module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterWithDetailedErrors
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRowsStrategy
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterProvenance
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.BoundaryRowBindings

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Collapse

structure PartialBoundaryThresholdValidityWithCollarBounds (K : ℕ) (D : BoundaryEarlyData)
    (T : BoundaryThresholdsWithDetailedErrors D) : Prop
    extends PartialBoundaryThresholdValidity K D T where
  C_ge : ∀ j, gafGraphConst j ≤ D.C j
  C₀_eq : D.C₀ = 1000
  cuspCollarBallVolume_le : ∀ (W : CompactCarrier.{0}) (g : SmoothRiemannianMetric W.model W.Carrier)
    (K' : ℕ) (δ : ℝ), 2 ≤ K' → 0 ≤ δ → δ ≤ D.δStar → ∀ B : NearlyCuspidalBoundary W g K' δ,
    ∀ (i : Fin B.count) (p : CuspHalfSpace), p.2.val 0 ≤ 96 → ∀ r : ℝ, r ≤ 1 →
      DifferentialGeometry.Geometry.Measure.ballVolume g ((B.collar i).toFun p) r ≤ ENNReal.ofReal (D.C₀ * δ ^ 2 * r)
  distanceToBoundary_lt_top_and_curvatureRadius_le_add_three : ∀ (W : CompactCarrier.{0}) (g : SmoothRiemannianMetric W.model W.Carrier)
    (K' : ℕ) (δ : ℝ), 2 ≤ K' → 0 ≤ δ → δ ≤ D.δStar → NearlyCuspidalBoundary W g K' δ →
    ConnectedSpace W.Carrier → ∀ p, distanceToBoundary W g p < ⊤ ∧
      CurvatureRadius.curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3

def boundaryEarlyDataSrc (K : ℕ) (δ : ℝ) (hδ : 0 < δ) : BoundaryEarlyData :=
  { closedEarlyData K with δStar := δ, δStar_pos := hδ, C₀ := 1000, C₀_pos := by norm_num }

def boundaryThresholdsSrc (D : BoundaryEarlyData) : BoundaryThresholdsWithDetailedErrors D where
  ϑUp := fun _ => 1
  ϑUp_pos := fun _ => one_pos
  shortUp := fun _ _ => 1
  shortUp_pos := fun _ _ => one_pos
  bcgUp := fun _ _ => 1
  bcgUp_pos := fun _ _ => one_pos
  interior := fun _ _ _ =>
    { partialRowsStrategy D.toClosedEarlyData with
      threeSplittingExclusionBound := threeSplittingExclusionThreshold.{0, 0}
      threeSplittingExclusionBound_pos := threeSplittingExclusionThreshold_pos
      I₁ := ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2
      I₁_pos := Comparison.Volume.sectionalThree_hyperbolic_integral_pos }
  cuspUp := fun _ _ _ _ _ => 1
  cuspUp_pos := fun _ _ _ _ _ => one_pos
  cuspRadii := fun _ _ _ _ _ _ => 0
  productUp := fun _ _ _ _ _ _ _ => 1
  productUp_pos := fun _ _ _ _ _ _ _ => one_pos
  tailLow := fun _ _ _ _ _ _ _ _ => 0
  fixedConstants := ∅

theorem exists_sourced_boundaryEarlyData (K : ℕ) :
    ∃ δB : ℝ, 0 < δB ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ δB →
      PartialBoundaryThresholdValidityWithCollarBounds K (boundaryEarlyDataSrc K δ hδ)
        (boundaryThresholdsSrc (boundaryEarlyDataSrc K δ hδ)) := by
  obtain ⟨δS, hδS, h⟩ := collar_pinching_and_volume_bounds.{0}
  obtain ⟨hN, hP, hPs, hPz, hL, hΞ, hΞr, hC⟩ := closedEarlyData_fields K
  refine ⟨δS, hδS, fun δ hδ hle => ?_⟩
  exact
    { toPartialBoundaryThresholdValidity :=
        { N_ge := hN, P_ge := hP, P_ge_sgp := hPs, P_ge_zero := hPz, L₀_ge := hL, Ξ_isSmoothingModulus := hΞ
          Ξ_range := hΞr
          threshold_le_threeSplittingExclusionThreshold := fun _ _ _ => le_rfl
          I₁_eq := fun _ _ _ => rfl }
      C_ge := hC
      C₀_eq := rfl
      cuspCollarBallVolume_le := fun W g K' δ' hK hδ0 hδ' B i p hp r hr =>
        ((h W g K' δ' hK hδ0 (hδ'.trans hle) B).2.2.1 i p hp).2.1 r hr
      distanceToBoundary_lt_top_and_curvatureRadius_le_add_three := fun W g K' δ' hK hδ0 hδ' B hc =>
        (h W g K' δ' hK hδ0 (hδ'.trans hle) B).2.2.2.2.1 hc }

namespace PartialBoundaryThresholdValidityWithCollarBounds

variable {K : ℕ} {D : BoundaryEarlyData}

theorem of_refines {T U : BoundaryThresholdsWithDetailedErrors D}
    (hv : PartialBoundaryThresholdValidityWithCollarBounds K D U) (h : BoundaryStrategyRefines T U) :
    PartialBoundaryThresholdValidityWithCollarBounds K D T :=
  { N_ge := hv.N_ge, P_ge := hv.P_ge, P_ge_sgp := hv.P_ge_sgp, P_ge_zero := hv.P_ge_zero
    L₀_ge := hv.L₀_ge, Ξ_isSmoothingModulus := hv.Ξ_isSmoothingModulus, Ξ_range := hv.Ξ_range
    threshold_le_threeSplittingExclusionThreshold := fun ϑ sh bc => (h.interior_refines ϑ sh bc).threeSplittingExclusionBound_le.trans (hv.threshold_le_threeSplittingExclusionThreshold ϑ sh bc)
    I₁_eq := fun ϑ sh bc => (h.interior_refines ϑ sh bc).I₁_eq.trans (hv.I₁_eq ϑ sh bc)
    C_ge := hv.C_ge, C₀_eq := hv.C₀_eq, cuspCollarBallVolume_le := hv.cuspCollarBallVolume_le
    distanceToBoundary_lt_top_and_curvatureRadius_le_add_three := hv.distanceToBoundary_lt_top_and_curvatureRadius_le_add_three }

variable {T : BoundaryThresholdsWithDetailedErrors D}

theorem ballVolume_le (hv : PartialBoundaryThresholdValidityWithCollarBounds K D T)
    {W : CompactCarrier.{0}} {g : SmoothRiemannianMetric W.model W.Carrier} {K' : ℕ}
    (hK : 2 ≤ K') (n : ℕ)
    (B : NearlyCuspidalBoundary W g K' (boundaryCounterexampleRatio D.δStar (n + 1)))
    (i : Fin B.count) (p : CuspHalfSpace) (hp : p.2.val 0 ≤ 96) (r : ℝ) (hr : r ≤ 1) :
    DifferentialGeometry.Geometry.Measure.ballVolume g ((B.collar i).toFun p) r ≤
      ENNReal.ofReal (1000 * boundaryCounterexampleRatio D.δStar (n + 1) ^ 2 * r) := by
  rw [← hv.C₀_eq]
  exact hv.cuspCollarBallVolume_le W g K' _ hK
    (boundaryCounterexampleRatio_pos D.δStar_pos (Nat.le_add_left 1 n)).le
    (boundaryCounterexampleRatio_le _ _) B i p hp r hr

theorem curvatureRadius_le (hv : PartialBoundaryThresholdValidityWithCollarBounds K D T)
    {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
    {g : SmoothRiemannianMetric W.model W.Carrier} {K' : ℕ} (hK : 2 ≤ K') (n : ℕ)
    (B : NearlyCuspidalBoundary W g K' (boundaryCounterexampleRatio D.δStar (n + 1)))
    (p : W.Carrier) :
    CurvatureRadius.curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3 :=
  (hv.distanceToBoundary_lt_top_and_curvatureRadius_le_add_three W g K' _ hK
    (boundaryCounterexampleRatio_pos D.δStar_pos (Nat.le_add_left 1 n)).le
    (boundaryCounterexampleRatio_le _ _) B inferInstance p).2

end PartialBoundaryThresholdValidityWithCollarBounds

end DifferentialGeometry.Geometry.Collapse
