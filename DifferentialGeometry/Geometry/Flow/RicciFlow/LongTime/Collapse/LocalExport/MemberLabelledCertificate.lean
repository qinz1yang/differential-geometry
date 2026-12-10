module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryMemberLabelledCertificate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRegisterRowPrerequisites
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSelectedSmoothCoreRows
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLandingExitsFromGeometricExports
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundaryEdgeRestriction
public import DifferentialGeometry.Geometry.Collapse.BoundaryProductLabels

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] Collapse.BoundaryStandingSequence.conn

section BoundaryDecompositionWithEdgeParentInterior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : Collapse.NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : Collapse.BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : Collapse.BoundaryAugmentedPlaneModel S (Collapse.actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.boundary_rows_of_decomposition_of_edge_parent_subset_interior
    (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2) (hd : γ + β 2 < 1 / 10) (hK : 5 ≤ K)
    (hn : 32 * (1000000 * Δ) ≤ (n : ℝ)) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hbA : b ≤ 1 / (1000 * Δ))
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (hεr : εr < 1 / 2) (he : e ≤ 1 / 1000)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hΔ : 2 ≤ Δ) (hΛ : 0 ≤ Λ) (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hb : b < 1 / 1000000) (hs : s < 1 / 1000000)
    (hσL : (Collapse.edgeReplacementScale Δ)⁻¹ ≤ Lmax) (hbη : b ≤ Collapse.edgeReplacementCutoff Δ)
    (h3b : 3 * b ≤ Collapse.edgeReplacementScale Δ) (hbH : b * (2 * (20 * Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμΔ : μ * Δ < 1 / 10000)
    (h3βc : 3 * βc ≤ β 2) (hγ0 : 0 ≤ γ)
    (hrim : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ Collapse.relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder)
    (hint : ∀ dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain,
      Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec →
        dec.bases.edgeParent ⊆ (W.interior : Set W.Carrier)) :
    ∃ dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain,
      Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec ∧
      ∃ Et : Geometrization.GraphPresentation.BoundaryTori W S.boundaryCollar.cusp.count,
        (∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) ∧
        ∃ Rw : Rows W Et, Collapse.BoundaryRowsLinkSourceBufferedFive C.toChain dec Et Rw := by
  obtain ⟨dec, geom⟩ := C.exists_boundary_geometric_exports_with_edge_restriction hβ2 hγ hd hK hn hμ hτ
    hσc hbA hC hε0 hε hγc hγc1 hβc1 hεr he hrd hrd4 hrdc hprem hθ hΔ hΛ hT hσs hσs1 hb hs hσL
    hbη h3b hbH hLΛ hμΔ h3βc hγ0 hrim
  obtain ⟨Et, hEt, Rw, L⟩ :=
    C.boundary_rows_of_decomposition_with_zeroSelectedCores dec geom hrd hrd4 hrdc hprem hθ
      (fun zc => C.exists_landingExits dec geom.toExportsWithSmoothFibres (hint dec geom) zc hεr hrd hrd4
        hrdc hprem hθ)
  exact ⟨dec, geom, Et, hEt, Rw, L⟩

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.exists_rimProductDecompositionCertificate_of_edgeParent_interior
    (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2) (hd : γ + β 2 < 1 / 10) (hK : 5 ≤ K)
    (hn : 32 * (1000000 * Δ) ≤ (n : ℝ)) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hbA : b ≤ 1 / (1000 * Δ))
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (hεr : εr < 1 / 2) (he : e ≤ 1 / 1000)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hΔ : 2 ≤ Δ) (hΛ : 0 ≤ Λ) (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hb : b < 1 / 1000000) (hs : s < 1 / 1000000)
    (hσL : (Collapse.edgeReplacementScale Δ)⁻¹ ≤ Lmax) (hbη : b ≤ Collapse.edgeReplacementCutoff Δ)
    (h3b : 3 * b ≤ Collapse.edgeReplacementScale Δ) (hbH : b * (2 * (20 * Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμΔ : μ * Δ < 1 / 10000)
    (h3βc : 3 * βc ≤ β 2) (hγ0 : 0 ≤ γ)
    (hrim : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ Collapse.relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder)
    (hint : ∀ dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain,
      Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec →
        dec.bases.edgeParent ⊆ (W.interior : Set W.Carrier)) :
    ∃ Et : Geometrization.GraphPresentation.BoundaryTori W S.boundaryCollar.cusp.count,
      Nonempty {D : DecompositionCertificate W Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i := by
  obtain ⟨-, -, Et, hEt, Rw, -⟩ := C.boundary_rows_of_decomposition_of_edge_parent_subset_interior hβ2 hγ hd hK
    hn hμ hτ hσc hbA hC hε0 hε hγc hγc1 hβc1 hεr he hrd hrd4 hrdc hprem hθ hΔ hΛ hT hσs hσs1 hb
    hs hσL hbη h3b hbH hLΛ hμΔ h3βc hγ0 hrim hint
  exact Collapse.boundary_graphPresentation_of_rows S Rw hEt

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.exists_boundaryDecomposition_with_rimProductCertificate_of_edgeParent_interior
    (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2) (hd : γ + β 2 < 1 / 10) (hK : 5 ≤ K)
    (hn : 32 * (1000000 * Δ) ≤ (n : ℝ)) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hbA : b ≤ 1 / (1000 * Δ))
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (hεr : εr < 1 / 2) (he : e ≤ 1 / 1000)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hΔ : 2 ≤ Δ) (hΛ : 0 ≤ Λ) (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hb : b < 1 / 1000000) (hs : s < 1 / 1000000)
    (hσL : (Collapse.edgeReplacementScale Δ)⁻¹ ≤ Lmax) (hbη : b ≤ Collapse.edgeReplacementCutoff Δ)
    (h3b : 3 * b ≤ Collapse.edgeReplacementScale Δ) (hbH : b * (2 * (20 * Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμΔ : μ * Δ < 1 / 10000)
    (h3βc : 3 * βc ≤ β 2) (hγ0 : 0 ≤ γ)
    (hrim : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ Collapse.relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder)
    (hint : ∀ dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain,
      Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec →
        dec.bases.edgeParent ⊆ (W.interior : Set W.Carrier)) :
    ∃ dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain,
      Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec ∧
      ∃ Et : Geometrization.GraphPresentation.BoundaryTori W S.boundaryCollar.cusp.count,
        (∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) ∧
        ∃ Rw : Rows W Et, Collapse.BoundaryRowsLinkSourceBufferedFive C.toChain dec Et Rw ∧
          Nonempty (StrongCertificate W Et) := by
  obtain ⟨dec, geom, Et, hEt, Rw, L⟩ := C.boundary_rows_of_decomposition_of_edge_parent_subset_interior hβ2 hγ hd
    hK hn hμ hτ hσc hbA hC hε0 hε hγc hγc1 hβc1 hεr he hrd hrd4 hrdc hprem hθ hΔ hΛ hT hσs hσs1
    hb hs hσL hbη h3b hbH hLΛ hμΔ h3βc hγ0 hrim hint
  exact ⟨dec, geom, Et, hEt, Rw, L, Decomposition.exists_strongCertificate_of_rows Rw⟩

end BoundaryStageChainWithBounds

end BoundaryDecompositionWithEdgeParentInterior

theorem member_separated_to_labelled_certificate_of_rim {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : Collapse.BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar)
    {V : ℝ} (R : Collapse.BoundaryRegisterOverChainScale EW.early V) {m : ℕ}
    (hm : Collapse.BoundaryMemberOutputWithChainScale Sq m R)
    {oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3}
    (Sup : Collapse.BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ EW.early.σs
      EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s' EW.early.ε
      EW.early.γc EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr EW.early.e
      EW.early.T V EW.early.vs EW.early.ζ EW.early.Λz EW.θ (Sq.W m) (Sq.g m)
      (Collapse.boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM)
    {Γ Sg eg Ξ c cw : Fin 3 → ℝ} {Kj : ℕ} {bcut bder κ cadj : ℝ}
    (ea : Collapse.EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (mr : Collapse.MemberRowReady EW.early.toBoundaryEarlyOver m)
    (rr : Collapse.RegisterRowReady R.toBoundaryRegisterOver (c 2))
    {DP : Collapse.BoundaryAugmentedPlaneModel Sup (Collapse.actualSlots Sup) Γ Sg eg}
    (C : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
    (hrim : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ Collapse.relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder)
    (hint : ∀ dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain,
      Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec →
        dec.bases.edgeParent ⊆ (Sq.W m).interior) :
    letI := Sq.conn m
    ∃ Et : Geometrization.GraphPresentation.BoundaryTori (Sq.W m) (Sq.B m).count,
      Nonempty {D : DecompositionCertificate (Sq.W m) Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = (Sq.B m).component i := by
  obtain ⟨hβ2, hγ, hd, hμ, hτ, hσc, hbA, hε0, hε, hγc, hγc1, hβc1⟩ := ea.a4_premises
  obtain ⟨h3βc, -, hγ0, -, hC⟩ := ea.f1_premises
  obtain ⟨hεr, he⟩ := ea.f3_premises
  obtain ⟨hΔ, -, -, -, -, -, hT, -, -, hb, hs, -, hσL, hbη, h3b, hbH, hLΛ, hμΔ⟩ :=
    hm.premises.1
  exact Collapse.labelledCertificate_of_cuspComponents Sup.collar Sup.cuspEq
    (C.exists_rimProductDecompositionCertificate_of_edgeParent_interior hβ2 hγ hd (by omega) mr.index hμ hτ hσc hbA hC hε0 hε
      hγc hγc1 hβc1 hεr he R.rd_pos R.toBoundaryRegisterOver.rd_lt_ten_thousandth
      rr.rd_mul (memberPremise hm) EW.θ_lt hΔ EW.early.Λ_pos.le hT EW.early.σs_pos.le
      EW.early.σs_le hb hs hσL hbη h3b hbH hLΛ hμΔ h3βc hγ0 hrim hint)

theorem member_output_to_labelled_certificate_of_separated_collar {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : Collapse.BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar)
    {V : ℝ} (R : Collapse.BoundaryRegisterOverChainScale EW.early V) {m : ℕ}
    (hm : Collapse.BoundaryMemberOutputWithChainScale Sq m R)
    {oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3}
    (Sup : Collapse.BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ EW.early.σs
      EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s' EW.early.ε
      EW.early.γc EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr EW.early.e
      EW.early.T V EW.early.vs EW.early.ζ EW.early.Λz EW.θ (Sq.W m) (Sq.g m)
      (Collapse.boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM)
    {Γ Sg eg Ξ c cw : Fin 3 → ℝ} {Kj : ℕ} {bcut bder κ cadj : ℝ}
    (ea : Collapse.EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (mr : Collapse.MemberRowReady EW.early.toBoundaryEarlyOver m)
    (rr : Collapse.RegisterRowReady R.toBoundaryRegisterOver (c 2))
    (hch : Sup.SeparatedCollarZero →
      ∃ DP : Collapse.BoundaryAugmentedPlaneModel Sup (Collapse.actualSlots Sup) Γ Sg eg,
        Nonempty (Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj))
    (hrim : ∀ (DP : Collapse.BoundaryAugmentedPlaneModel Sup (Collapse.actualSlots Sup) Γ Sg eg)
      (C : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj),
      ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ Collapse.relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder)
    (hint : ∀ (DP : Collapse.BoundaryAugmentedPlaneModel Sup (Collapse.actualSlots Sup) Γ Sg eg)
      (C : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
      (dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain),
      Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec →
        dec.bases.edgeParent ⊆ (Sq.W m).interior) :
    letI := Sq.conn m
    ∃ Et : Geometrization.GraphPresentation.BoundaryTori (Sq.W m) (Sq.B m).count,
      Nonempty {D : DecompositionCertificate (Sq.W m) Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = (Sq.B m).component i := by
  rcases Sup.labelledWholeProduct_or_separatedCollarZero with h | hsep
  · exact Collapse.labelledCertificate_of_product Sup h
  · obtain ⟨DP, ⟨C⟩⟩ := hch hsep
    exact member_separated_to_labelled_certificate_of_rim EW Sq R hm Sup ea mr rr C (hrim DP C)
      (hint DP C)

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport
