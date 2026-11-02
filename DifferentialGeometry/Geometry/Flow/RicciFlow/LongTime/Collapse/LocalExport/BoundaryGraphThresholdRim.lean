import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterChainRows
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryMemberRowReadiness
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryMemberLabelledCertificateEdge
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SequenceBindings
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryGraphThresholdCertificate
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyWithChoice
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRegisterChainPrerequisites
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.MemberLabelledCertificate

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

theorem exists_boundary_graph_threshold_of_rim_hint (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w)
    (hrimint : ∀ (Ξ Γ Sg eg c cw : Fin 3 → ℝ)
      (EW : BoundaryEarlyWithChoice K hK A hA (fun e : Fin 3 → ℝ => fun j => e j / 2))
      (Sq : BoundaryStandingSequence K A
        (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar)
      (V : ℝ) (R : BoundaryRegisterOverChainScale EW.early V) (m : ℕ),
      BoundaryMemberOutputWithChainScale Sq m R →
      ∀ (oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3)
      (Sup : BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ
        EW.early.σs EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s'
        EW.early.ε EW.early.γc EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr
        EW.early.e EW.early.T V EW.early.vs EW.early.ζ EW.early.Λz EW.θ (Sq.W m) (Sq.g m)
        (boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM),
      EarlyRowReady EW.early.toBoundaryEarlyOverX
        (100 * (boundaryDerivBound + 1) *
          (1 + boundaryChainCutoffConst + cw 0 / Sg 0)) →
      MemberRowReady EW.early.toBoundaryEarlyOver m →
      RegisterRowReady R.toBoundaryRegisterOver (c 2) →
      ∀ (DP : BoundaryAugmentedPlaneModel Sup (actualSlots Sup) Γ Sg eg)
      (C : BoundaryStageChainWithBounds DP 0 Ξ c cw boundaryChainCutoffConst boundaryDerivBound
        cutoffKappa 1),
      (∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
        BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
        Kc.verticalFace ⊆ Kc.remainder ∧
          Kc.remainder ∩ frontier Kc.M₂ ⊆
            frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
          Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
            Kc.remainder) ∧
      (∀ dec : BoundaryDecompositionSourceBufferedFive C.toChain,
        BoundaryGeometricExportsWithCircleCorners C.toChain dec →
          dec.bases.edgeParent ⊆ ((Sq.W m).interior : Set (Sq.W m).Carrier))) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
        ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
          ∀ i, Set.range (G.external.torusMap (e i)) = B.component i := by
  obtain ⟨Ξ, Γ, Sg, eg, c, cw, -, EW, -, hea, hmain⟩ :=
    exists_boundaryChainE_register_stored_ready K hK A hA 0 (cadj := 1) one_pos
  have hδ := (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar_pos
  refine boundary_graph_threshold_of_sequence_binding_rimProduct.{0} K A hδ ?_
    fun W _ _ _ D hp =>
      exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct W D hp
  intro W hW g B hcoll
  let Sq : BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar :=
    ⟨_, hδ, le_rfl, W, hW, g, B, fun n => (hcoll n).1, fun n => (hcoll n).2⟩
  obtain ⟨V, R, rr, n₀, hR⟩ := hmain Sq
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hm, mr, hsupp⟩ := hR n hn
  obtain ⟨oM⟩ := exists_member_orientation (Sq.W n)
  let Sup := (hm.supply oM).some
  have hpair := fun (DP : BoundaryAugmentedPlaneModel Sup (actualSlots Sup) Γ Sg eg)
      (C : BoundaryStageChainWithBounds DP 0 Ξ c cw boundaryChainCutoffConst boundaryDerivBound
        cutoffKappa 1) =>
    hrimint Ξ Γ Sg eg c cw EW Sq V R n hm oM Sup hea mr rr DP C
  obtain ⟨Et, ⟨Dc, hDc⟩, hEt⟩ := member_output_to_labelled_certificate_of_separated_collar EW Sq R hm
    Sup hea mr rr
    (fun hsep => by
      obtain ⟨DP, C, -⟩ := hsupp oM _ hsep
      exact ⟨DP, ⟨C⟩⟩)
    (fun DP C => (hpair DP C).1)
    (fun DP C => (hpair DP C).2)
  exact ⟨Et, ⟨Dc, hDc⟩, hEt⟩

end DifferentialGeometry.Geometry.Collapse
