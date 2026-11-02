import DifferentialGeometry.Geometry.Collapse.BoundaryStaticRegister
import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterWithDetailedErrors
import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
import DifferentialGeometry.Geometry.Metric.Approximation.LowDimensionalRankApplications
import DifferentialGeometry.Geometry.Collapse.StaticRegisterNbCw
import DifferentialGeometry.Geometry.Fibration.EdgeCollarCircleApplications
import DifferentialGeometry.Geometry.Collapse.UnitStaticRegister
import DifferentialGeometry.Geometry.Collapse.ThresholdCapBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterNbCw

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

namespace PartialClosedStaticThresholdValidity

variable {K : ℕ} {A : ℝ → ℝ} {Wseq : ℕ → CompactCarrier.{u}}
  {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier}
  {D : ClosedEarlyData} {T : ClosedStaticThresholds D}

end PartialClosedStaticThresholdValidity

theorem exists_partialClosedThresholdValidityRows_with_chart_bounds (K : ℕ) (hK : 10 ≤ K)
    (A : ℝ → ℝ) (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      T.Nb = sharedNb ∧ T.cw = sharedCw ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T,
        3 * R.later.circle.βc ≤ R.β 2 ∧ R.β 3 ≤ threeSplittingExclusionThreshold.{0, 0} ∧
        ∃ δ εr Λz : ℝ, ∀ m, R.later.tail ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m),
          ∃ F : ClosedFamilyInstanceAtRegister K R M δ εr Λz,
          ∀ h : ℝ, h ≤ 1 / 1000 → ∀ j (hj : j ∈ F.family.edge.centres) (x : M.X),
            dist x j < 100 * R.later.excl.Δ * F.ρ j →
            (let c := F.family.edge.chart j hj
             let hMc : CompleteSpace M.X := complete_of_compact
             letI := M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
             letI := radialScaledBundle M.gX (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
             letI : IsContinuousRiemannianBundle E3 (fun x : M.X => TangentSpace 𝓘(ℝ, E3) x) :=
               radialScaledContinuous M.gX (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
             letI : IsRiemannianManifold 𝓘(ℝ, E3) M.X :=
               radialScaledManifold (m := M.mX) M.gX M.hmetric (F.ρ j)⁻¹
                 (inv_pos.mpr (F.ρ_pos j))
             letI : CompleteSpace M.X :=
               (M.mX.rescale_completeSpace_iff (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))).mpr hMc
             |c.coord x| < 401 / 100 * R.later.excl.Δ) →
            |F.family.edge.smoothing x / F.ρ x - 4 * R.later.excl.Δ| < h →
            x ∈ scaledSplittingStratum.{0, 0} F.ρ F.ρ_pos R.β 2 ∧
              ∃ a, ∃ ha : a ∈ F.family.circle.centres, dist x a < 2 * F.ρ a ∧
                (let c := F.family.circle.chart a ha
                 letI := M.mX.rescale (F.ρ a)⁻¹ (inv_pos.mpr (F.ρ_pos a))
                 ‖c.coord x‖ < 2 * (1 + R.later.circle.γ)) := by
  obtain ⟨T, hv, hNb, hcw⟩ :=
    exists_partialClosedThresholdValidityRows_nbcw K hK A hA Wseq gseq hf hg
  exact ⟨T, hv, hNb, hcw, fun R => ⟨R.three_mul_βc_le_β_two,
    hv.toPartialClosedStaticThresholdValidity.β_three_le R,
    hv.toPartialClosedStaticThresholdValidity.on_tail hf R⟩⟩

end DifferentialGeometry.Geometry.Collapse
