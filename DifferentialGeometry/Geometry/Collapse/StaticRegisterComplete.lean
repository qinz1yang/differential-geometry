import DifferentialGeometry.Geometry.Collapse.StaticRegisterEdgeModel
import DifferentialGeometry.Geometry.Collapse.StaticRegisterGram
import DifferentialGeometry.Geometry.Collapse.StaticRegisterRawDelta
import DifferentialGeometry.Geometry.Collapse.StaticRegisterStaged
import DifferentialGeometry.Geometry.Collapse.StaticRegisterVolumeExit
import DifferentialGeometry.Geometry.Collapse.StaticRegisterWholeSupportCountInstance

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

def closedStrategyCompleteC (D : ClosedEarlyData) : ClosedStaticThresholds D :=
  ((((rowsStrategyNbMaxC D).withRawβ₂).withEdgeStripBounds).withGram).withCollarβ₂

theorem ClosedStrategyBelow.complete_caps {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (h : ClosedStrategyBelow T (closedStrategyCompleteC D)) :
    ClosedStrategyBelow T ((rowsStrategyNbMaxC D).withRawβ₂) ∧
      ClosedStrategyBelow T (((rowsStrategyNbMaxC D).withRawβ₂).withEdgeStripBounds) ∧
      ClosedStrategyBelow T
        ((((rowsStrategyNbMaxC D).withRawβ₂).withEdgeStripBounds).withGram) ∧
      ClosedStrategyBelow T (rowsStrategy D) := by
  have h3 := h.transitive (ClosedStaticThresholds.withCollarβ₂_below _)
  have h2 := h3.transitive (ClosedStaticThresholds.withGram_below _)
  have h1 := h2.transitive (ClosedStaticThresholds.with_edge_strip_bounds_below _)
  exact ⟨h1, h2, h3, (h1.transitive (ClosedStaticThresholds.withRawβ₂_below _)).transitive
    (rowsStrategyNbMaxC_below D)⟩

theorem ClosedStaticRegister.one_le_Δ {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (R : ClosedStaticRegister D T) : 1 ≤ R.later.excl.Δ := by
  have h1 := R.later.Δ_gt
  have h2 := le_max_left (10 ^ 6 : ℝ)
    (max (100 / R.later.excl.β₂) (T.ΔLow R.stage R.later.circle R.later.excl.β₃ R.later.excl.β₂))
  have h3 : (1 : ℝ) ≤ 10 ^ 6 := by norm_num
  linarith

theorem ClosedFamilyInstanceDensity.edge_maps {K : ℕ} {D : ClosedEarlyData}
    {T U : ClosedStaticThresholds D} (h : ClosedStrategyBelow T U.withEdgeStripBounds)
    {R : ClosedStaticRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceDensity K R M δ εr Λz) (j : M.X) (hj : j ∈ F.family.edge.centres) :
    ∃ (Y : Type) (mY : MetricSpace Y) (q : Y) (C : ℝ) (hC : 0 ≤ C),
      200 * R.later.excl.Δ < C ∧
      ∃ (Fj : @KleinerLottApprox M.X (WithLp 2 (ℝ × Y))
          (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) _ j (WithLp.toLp 2 ((0 : ℝ), q))
          R.later.split.b)
        (Gj : @KleinerLottApprox Y (Icc (0 : ℝ) C) mY _ q ⟨0, le_rfl, hC⟩ R.later.err.s),
        edgeStripModel hC F.ρ F.ρ_pos Fj Gj R.later.excl.Δ R.later.err.bd.τ R.later.err.wk.b'
          R.later.err.wk.s' ∧
        ∀ a : M.X, dist a j ≤ 101 * R.later.excl.Δ * F.ρ j →
          dist (@KleinerLottApprox.toFun M.X (WithLp 2 (ℝ × Y))
            (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) _ j _ R.later.split.b Fj a).snd q <
              2 * R.later.split.b →
          @KleinerLottProductApprox M.X (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) Y mY j q C
            R.later.split.b R.later.err.s hC Fj Gj a (F.ρ a / F.ρ j)⁻¹
            (inv_pos.mpr (div_pos (F.ρ_pos a) (F.ρ_pos j))) R.later.excl.Δ R.later.err.wk.b'
            R.later.err.wk.s' := by
  obtain ⟨Y, mY, q, C, hC, hCl, ⟨Fj⟩, ⟨Gj⟩⟩ := F.family.edge.strong j hj
  exact ⟨Y, mY, q, C, hC, hCl, Fj, Gj,
    R.of_below h F.family.lipschitz_scale F.ρ_pos Fj Gj hCl.le, fun a ha hqa =>
    (@kleinerLottProductApprox_rescale M.X M.mX Y mY j a q _ _ _ _ _ _ _ _ F.ρ (R.numeric_of_below h)
      F.family.lipschitz_scale F.ρ_pos R.one_le_Δ hC Fj Gj hCl.le ha hqa).1⟩

end DifferentialGeometry.Geometry.Collapse
