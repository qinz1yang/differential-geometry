import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryGraphThresholdInterior
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRim
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryGraphThreshold
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyWithChoice
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRegisterRowPrerequisites
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundaryGraphThresholdOfRim

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

attribute [local instance] BoundaryStandingSequence.conn

theorem rim3_of_member_records {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar)
    {V : ℝ} (R : BoundaryRegisterOverChainScale EW.early V) {m : ℕ}
    (hm : BoundaryMemberOutputWithChainScale Sq m R)
    {oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3}
    {Sup : BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ EW.early.σs
      EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s' EW.early.ε
      EW.early.γc EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr EW.early.e
      EW.early.T V EW.early.vs EW.early.ζ EW.early.Λz EW.θ (Sq.W m) (Sq.g m)
      (boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM}
    {Γ Sg eg Ξ c cw : Fin 3 → ℝ} {Kj : ℕ} {bcut bder κ cadj : ℝ}
    (ea : EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (rr : RegisterRowReady R.toBoundaryRegisterOver (c 2))
    {DP : BoundaryAugmentedPlaneModel Sup (actualSlots Sup) Γ Sg eg}
    (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj) :
    ∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder := by
  obtain ⟨-, hγ, -, hμ, -, hσc, -, -, -, -, -, -⟩ := ea.a4_premises
  obtain ⟨hΔ, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hLΛ, -⟩ := hm.premises.1
  exact C.rim3 R.rd_pos R.toBoundaryRegisterOver.rd_lt_ten_thousandth
    rr.rd_mul (memberPremise hm) EW.θ_lt (by linarith) EW.early.Λ_pos.le hμ hσc
    EW.early.σs_pos.le EW.early.σs_le (by linarith) hLΛ

theorem exists_boundary_graph_threshold (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
        ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
          ∀ i, Set.range (G.external.torusMap (e i)) = B.component i :=
  exists_boundary_graph_threshold_of_rim K hK A hA
    fun _ _ _ _ _ _ EW Sq _ R _ hm _ _ ea _ rr _ C =>
      rim3_of_member_records EW Sq R hm ea rr C

end DifferentialGeometry.Geometry.Collapse
