module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterEdgeStrip
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedDensityRealization

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Out

variable {X : Type} [mX : MetricSpace X] {Y : Type} [mY : MetricSpace Y]

end Out

theorem exists_closed_realization_with_edge_approximation (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2)))
    {D : Collapse.ClosedEarlyData} (U : Collapse.ClosedStaticThresholds D) :
    ∃ T : Collapse.ClosedStaticThresholds D, Collapse.ClosedStaticStrategyRefines T U.withEdgeStripBounds ∧
      Collapse.ClosedStrategyBelow T U ∧ Collapse.closedFamilyAtDensity K Wseq gseq T ∧
      ∀ R : Collapse.ClosedStaticRegister D T, ∃ εr δ' Λz : ℝ, ∃ δ : ℝ, δ < δ' ∧ ∀ m, R.later.tail ≤ m →
        ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), ∃ F : Collapse.ClosedFamilyInstanceDensity K R M δ εr Λz,
          ∀ j ∈ F.family.edge.centres,
            ∃ (Y : Type) (mY : MetricSpace Y) (q : Y) (C : ℝ) (hC : 0 ≤ C),
              200 * R.later.excl.Δ < C ∧
              ∃ (Fj : @KleinerLottApprox M.X (WithLp 2 (ℝ × Y))
                  (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) _ j
                  (WithLp.toLp 2 ((0 : ℝ), q)) R.later.split.b)
                (Gj : @KleinerLottApprox Y (Icc (0 : ℝ) C) mY _ q ⟨0, le_rfl, hC⟩
                  R.later.err.s),
                ∀ a : M.X, dist a j ≤ 101 * R.later.excl.Δ * F.ρ j →
                  dist (@KleinerLottApprox.toFun M.X (WithLp 2 (ℝ × Y))
                    (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) _ j _ R.later.split.b
                    Fj a).snd q < 2 * R.later.split.b →
                  @Collapse.KleinerLottProductApprox M.X (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) Y mY j q
                    C R.later.split.b R.later.err.s hC Fj Gj a (F.ρ a / F.ρ j)⁻¹
                    (inv_pos.mpr (div_pos (F.ρ_pos a) (F.ρ_pos j))) R.later.excl.Δ
                    R.later.err.wk.b' R.later.err.wk.s' := by
  obtain ⟨T, hTU, -, -, hfam⟩ :=
    exists_closed_realization_density K hK A hA Wseq gseq hf hg U.withEdgeStripBounds
  have hb : Collapse.ClosedStrategyBelow T U.withEdgeStripBounds := hTU.below
  refine ⟨T, hTU, hb.transitive U.with_edge_strip_bounds_below, hfam, fun R => ?_⟩
  obtain ⟨εrF, δ'F, ΛzF, hF⟩ := hfam
  obtain ⟨-, -, -, -, -, -, δc, -, hδc, ht⟩ := hF R
  refine ⟨εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
    R.later.split.β₁, δ'F R.stage R.later.circle R.later.excl R.later.err R.later.scale
    R.later.split.b R.later.split.β₁, ΛzF R.stage R.later.circle R.later.excl R.later.err
    R.later.scale R.later.split.b R.later.split.β₁, δc, hδc, fun m hm => ?_⟩
  obtain ⟨M, ⟨F⟩, -, -⟩ := ht m hm
  refine ⟨M, F, fun j hj => ?_⟩
  obtain ⟨Y, mY, q, C, hC, hCl, ⟨Fj⟩, ⟨Gj⟩, hout⟩ := F.exists_edge_model_of_mem_edge_centres hb j hj
  exact ⟨Y, mY, q, C, hC, hCl, Fj, Gj, hout Fj Gj⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
