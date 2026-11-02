import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryMemberLabelledCertificate
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeCertificate
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryMemberLabelledCertificateEdge
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyWithChoice
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRegisterRowPrerequisites
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundaryDecompositionWithEdgeParentInterior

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

theorem member_separated_to_labelled_certificate_of_rim {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar)
    {V : ℝ} (R : BoundaryRegisterOverChainScale EW.early V) {m : ℕ}
    (hm : BoundaryMemberOutputWithChainScale Sq m R)
    {oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3}
    (Sup : BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ EW.early.σs
      EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s' EW.early.ε
      EW.early.γc EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr EW.early.e
      EW.early.T V EW.early.vs EW.early.ζ EW.early.Λz EW.θ (Sq.W m) (Sq.g m)
      (boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM)
    {Γ Sg eg Ξ c cw : Fin 3 → ℝ} {Kj : ℕ} {bcut bder κ cadj : ℝ}
    (ea : EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (mr : MemberRowReady EW.early.toBoundaryEarlyOver m)
    (rr : RegisterRowReady R.toBoundaryRegisterOver (c 2))
    {DP : BoundaryAugmentedPlaneModel Sup (actualSlots Sup) Γ Sg eg}
    (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
    (hrim : ∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder)
    (hint : ∀ dec : BoundaryDecompositionSourceBufferedFive C.toChain,
      BoundaryGeometricExportsWithCircleCorners C.toChain dec →
        dec.bases.edgeParent ⊆ (Sq.W m).interior) :
    letI := Sq.conn m
    ∃ Et : BoundaryTori (Sq.W m) (Sq.B m).count,
      Nonempty {D : DecompositionCertificate (Sq.W m) Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = (Sq.B m).component i := by
  obtain ⟨hβ2, hγ, hd, hμ, hτ, hσc, hbA, hε0, hε, hγc, hγc1, hβc1⟩ := ea.a4_premises
  obtain ⟨h3βc, -, hγ0, -, hC⟩ := ea.f1_premises
  obtain ⟨hεr, he⟩ := ea.f3_premises
  obtain ⟨hΔ, -, -, -, -, -, hT, -, -, hb, hs, -, hσL, hbη, h3b, hbH, hLΛ, hμΔ⟩ :=
    hm.premises.1
  exact labelledCertificate_of_cuspComponents Sup
    (C.exists_rimProductDecompositionCertificate_of_edgeParent_interior hβ2 hγ hd (by omega) mr.index hμ hτ hσc hbA hC hε0 hε
      hγc hγc1 hβc1 hεr he R.rd_pos R.toBoundaryRegisterOver.rd_lt_ten_thousandth
      rr.rd_mul (memberPremise hm) EW.θ_lt hΔ EW.early.Λ_pos.le hT EW.early.σs_pos.le
      EW.early.σs_le hb hs hσL hbη h3b hbH hLΛ hμΔ h3βc hγ0 hrim hint)

theorem member_output_to_labelled_certificate_of_separated_collar {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar)
    {V : ℝ} (R : BoundaryRegisterOverChainScale EW.early V) {m : ℕ}
    (hm : BoundaryMemberOutputWithChainScale Sq m R)
    {oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3}
    (Sup : BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ EW.early.σs
      EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s' EW.early.ε
      EW.early.γc EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr EW.early.e
      EW.early.T V EW.early.vs EW.early.ζ EW.early.Λz EW.θ (Sq.W m) (Sq.g m)
      (boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM)
    {Γ Sg eg Ξ c cw : Fin 3 → ℝ} {Kj : ℕ} {bcut bder κ cadj : ℝ}
    (ea : EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (mr : MemberRowReady EW.early.toBoundaryEarlyOver m)
    (rr : RegisterRowReady R.toBoundaryRegisterOver (c 2))
    (hch : Sup.SeparatedCollarZero →
      ∃ DP : BoundaryAugmentedPlaneModel Sup (actualSlots Sup) Γ Sg eg,
        Nonempty (BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj))
    (hrim : ∀ (DP : BoundaryAugmentedPlaneModel Sup (actualSlots Sup) Γ Sg eg)
      (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj),
      ∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder)
    (hint : ∀ (DP : BoundaryAugmentedPlaneModel Sup (actualSlots Sup) Γ Sg eg)
      (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
      (dec : BoundaryDecompositionSourceBufferedFive C.toChain),
      BoundaryGeometricExportsWithCircleCorners C.toChain dec →
        dec.bases.edgeParent ⊆ (Sq.W m).interior) :
    letI := Sq.conn m
    ∃ Et : BoundaryTori (Sq.W m) (Sq.B m).count,
      Nonempty {D : DecompositionCertificate (Sq.W m) Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = (Sq.B m).component i := by
  rcases Sup.labelledWholeProduct_or_separatedCollarZero with h | hsep
  · exact labelledCertificate_of_product Sup h
  · obtain ⟨DP, ⟨C⟩⟩ := hch hsep
    exact member_separated_to_labelled_certificate_of_rim EW Sq R hm Sup ea mr rr C (hrim DP C)
      (hint DP C)

end DifferentialGeometry.Geometry.Collapse
