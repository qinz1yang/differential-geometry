import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExt
import DifferentialGeometry.Geometry.Fibration.StageChainERow
import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExtConsequences
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryCollapseZeroSublevelThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRegisterExt

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

attribute [local instance] BoundaryStandingSequence.conn

theorem exists_boundarySequenceAssignmentX_with_compact_pieces {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w}
    {χ : BoundaryChainThresholds} (E : BoundaryEarlyChoicesX K hK A hA χ)
    (Sq : BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar) :
    ∃ V : ℝ, ∃ R : BoundaryRegisterOverX E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Nonempty (BoundaryMemberOutputX Sq n R) ∧
      ∀ (θ : ℝ) (oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W n).pieceInterior ⊤) 3)
        (Sup : BoundarySupply K A E.β R.βd R.εN E.Λ E.w E.Δ E.σs E.σc E.μ E.b E.s E.b' E.s' E.ε
          E.γc E.βc R.Lmax E.τ E.γ R.δlocal E.εr E.e E.T V E.vs E.ζ E.Λz θ (Sq.W n) (Sq.g n)
          (boundaryCounterexampleRatio Sq.δ₀ (n + 1)) (n + 1) (Sq.B n) oM)
        (Φ : BoundaryInteriorSlots Sup) (D : BoundaryAugmentedData Sup Φ) (Kj : ℕ)
        (Ξ Sg eg c cw : Fin 3 → ℝ) (bcut bder κ : ℝ)
        (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) (Bs : BoundaryStageBases C)
        (ZC : BoundaryInitialCoresSpec C) (Kc : BoundaryCompactSlimChoice Bs ZC),
        IsCompact Kc.M₂ ∧ IsCompact Kc.edgePiece ∧ IsCompact Kc.remainder ∧
          IsCompact (Kc.edgePiece ∩ Kc.remainder) := by
  obtain ⟨V, R, n₀, hR⟩ := exists_boundarySequenceAssignmentX E Sq
  refine ⟨V, R, n₀, fun n hn => ⟨hR n hn, ?_⟩⟩
  obtain ⟨⟨-, hidx⟩⟩ := hR n hn
  intro θ oM Sup Φ D Kj Ξ Sg eg c cw bcut bder κ C Bs ZC Kc
  exact R.isCompact_pieces hidx Kc

end DifferentialGeometry.Geometry.Collapse
