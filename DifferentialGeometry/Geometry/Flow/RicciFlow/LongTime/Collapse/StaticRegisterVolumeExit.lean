import DifferentialGeometry.Geometry.Collapse.StaticRegisterNbBinding
import DifferentialGeometry.Geometry.Collapse.StaticRegisterVolumeExit
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterNbBinding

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

theorem exists_partialClosedThresholdValidityRows_volume (K : ℕ) (hK : 10 ≤ K)
    (A : ℝ → ℝ) (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      T.Nb = maxNb ∧ T.cw = maxCw ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T,
        ∃ δ εr Λz : ℝ, ∀ m, R.later.tail ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m),
          ∃ F : ClosedFamilyInstanceAtRegister K R M δ εr Λz, ∀ p : M.X,
            0 < closedStaticVStar T R.later.scale ∧
              closedStaticVStar T R.later.scale ≤ (ballVolume M.gX p (F.ρ p)).toReal / F.ρ p ^ 3 := by
  obtain ⟨T, hv, hNb, hcw, -⟩ :=
    exists_partialClosedThresholdValidityRows_nbmax K hK A hA Wseq gseq hf hg
  exact ⟨T, hv, hNb, hcw,
    fun R => hv.toPartialClosedStaticThresholdValidity.volume_exit_on_tail hf R⟩

end DifferentialGeometry.Geometry.Collapse
