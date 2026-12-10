module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryToriRimProduct
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryGeometricExportsExistence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimCuspFrontFibreSublevel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundaryBasesWithWholeFiberSpec

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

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

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.exists_boundaryDecomposition_withGeometricExports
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
    (hG4 : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      ∃ er : Collapse.RelativeEdgeRestriction Kc, ∀ ℓ, ∀ y ∈ Bs.base 1, er.faceFun ℓ y = 0 →
        ∃ O : Set (Collapse.BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧
          y ∈ O ∧ ContDiffOn ℝ ∞ (er.faceFun ℓ) O)
    (hG6 : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ (Kc : Collapse.CompactSlimChoice Bs)
      (er : Collapse.RelativeEdgeRestriction Kc),
      Kc.remainder ⊆ Bs.source 0 ∧ Kc.edgePiece ∩ Kc.remainder = Kc.verticalFace ∧
      Kc.remainder ∩ frontier Kc.M₂ =
        frontier Kc.M₂ \ Collapse.relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Kc.remainder =
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ∧
      ∀ p ∈ Kc.verticalFace ∩ Kc.horizontalFace, ∃! ℓ, er.faceFun ℓ (C.toChain.stageMap 1 p) = 0)
    (hG6c : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Collapse.RelativeEdgeRestriction Kc → Collapse.CircleBaseCornerCharts Kc)
    (hG7 : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Collapse.RelativeEdgeRestriction Kc → ∀ x ∈ frontier Kc.M₂,
      ∃ P : Surface.EmbeddedFacePartition (connectedComponentIn (frontier Kc.M₂) x),
        (∀ i, ∃ y ∈ C.toChain.stageMap 1 '' Kc.horizontalFace,
          Subtype.val '' P.disk i = connectedComponentIn (frontier Kc.M₂) x ∩ Bs.fibre 1 y) ∧
        Subtype.val '' (⋃ j, P.piece j) = connectedComponentIn (frontier Kc.M₂) x ∩ Kc.remainder)
    (hdisk : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      ∀ i : Fin S.boundaryCollar.cusp.count, C.toChain.cuspFront i ∩ Bs.source 2 = ∅ →
        Disjoint (C.toChain.cuspFront i) Kc.edgePiece) :
    ∃ dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain,
      Collapse.BoundaryGeometricExportsSourceBufferedFive C.toChain dec := by
  obtain ⟨Bs, WF⟩ := C.exists_boundaryBases_with_wholeFiberSpec hβ2 hγ hd hK hn hμ hτ hσc hbA
    C.validity.c_two_lt_one_hundred_thousandth hC hε0 hε hγc hγc1 hβc1
  have hn' : 1140 * Δ ≤ 35 * (n : ℝ) := by linarith
  have hβ2' : β 2 < 1 / 1000000 := by linarith
  have hγ34 : γ ≤ 3 / 4 := by linarith
  obtain ⟨dec, -, geom⟩ := C.exists_boundaryGeometricExports_of_bases Bs WF hεr he hrd hrd4 hrdc
    hprem hθ hΔ hΛ hμ hτ hσc hn' hT hσs hσs1 hb hs hβ2' hσL hbη h3b hbH hLΛ hμΔ h3βc hγ0 hγ34 hC
    (hG4 Bs WF) (hG6 Bs WF) (hG6c Bs WF) (hG7 Bs WF) (hdisk Bs WF)
  exact ⟨dec, geom⟩

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.boundary_certificate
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
    (hG4 : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      ∃ er : Collapse.RelativeEdgeRestriction Kc, ∀ ℓ, ∀ y ∈ Bs.base 1, er.faceFun ℓ y = 0 →
        ∃ O : Set (Collapse.BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧
          y ∈ O ∧ ContDiffOn ℝ ∞ (er.faceFun ℓ) O)
    (hG6 : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ (Kc : Collapse.CompactSlimChoice Bs)
      (er : Collapse.RelativeEdgeRestriction Kc),
      Kc.remainder ⊆ Bs.source 0 ∧ Kc.edgePiece ∩ Kc.remainder = Kc.verticalFace ∧
      Kc.remainder ∩ frontier Kc.M₂ =
        frontier Kc.M₂ \ Collapse.relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Kc.remainder =
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ∧
      ∀ p ∈ Kc.verticalFace ∩ Kc.horizontalFace, ∃! ℓ, er.faceFun ℓ (C.toChain.stageMap 1 p) = 0)
    (hG6c : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Collapse.RelativeEdgeRestriction Kc → Collapse.CircleBaseCornerCharts Kc)
    (hG7 : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Collapse.RelativeEdgeRestriction Kc → ∀ x ∈ frontier Kc.M₂,
      ∃ P : Surface.EmbeddedFacePartition (connectedComponentIn (frontier Kc.M₂) x),
        (∀ i, ∃ y ∈ C.toChain.stageMap 1 '' Kc.horizontalFace,
          Subtype.val '' P.disk i = connectedComponentIn (frontier Kc.M₂) x ∩ Bs.fibre 1 y) ∧
        Subtype.val '' (⋃ j, P.piece j) = connectedComponentIn (frontier Kc.M₂) x ∩ Kc.remainder)
    (hdisk : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      ∀ i : Fin S.boundaryCollar.cusp.count, C.toChain.cuspFront i ∩ Bs.source 2 = ∅ →
        Disjoint (C.toChain.cuspFront i) Kc.edgePiece)
    (Q : ∀ k : S.ZeroIdx,
      SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5})
    (hlift : ∀ (dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain)
      (zc : Collapse.BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec),
      ∃ X : Collapse.BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc) :
    ∃ dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain, Collapse.BoundaryGeometricExportsSourceBufferedFive C.toChain dec ∧
      ∃ Et : Geometrization.GraphPresentation.BoundaryTori W S.boundaryCollar.cusp.count,
        (∀ i, range (Et.torusMap i) = S.boundaryCollar.cusp.component i) ∧
        ∃ Rw : Rows W Et, Collapse.BoundaryRowsLinkSourceBufferedFive C.toChain dec Et Rw ∧
          Nonempty (StrongCertificate W Et) := by
  obtain ⟨dec, geom⟩ := C.exists_boundaryDecomposition_withGeometricExports hβ2 hγ hd hK hn hμ hτ hσc hbA hC
    hε0 hε hγc hγc1 hβc1 hεr he hrd hrd4 hrdc hprem hθ hΔ hΛ hT hσs hσs1 hb hs hσL hbη h3b hbH hLΛ
    hμΔ h3βc hγ0 hG4 hG6 hG6c hG7 hdisk
  exact ⟨dec, geom, C.boundary_certificate_of_smoothDecomposition dec geom Q hrd
    hrd4 hrdc hprem hθ (hlift dec)⟩

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.caaMember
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
    (hG4 : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      ∃ er : Collapse.RelativeEdgeRestriction Kc, ∀ ℓ, ∀ y ∈ Bs.base 1, er.faceFun ℓ y = 0 →
        ∃ O : Set (Collapse.BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧
          y ∈ O ∧ ContDiffOn ℝ ∞ (er.faceFun ℓ) O)
    (hG6 : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ (Kc : Collapse.CompactSlimChoice Bs)
      (er : Collapse.RelativeEdgeRestriction Kc),
      Kc.remainder ⊆ Bs.source 0 ∧ Kc.edgePiece ∩ Kc.remainder = Kc.verticalFace ∧
      Kc.remainder ∩ frontier Kc.M₂ =
        frontier Kc.M₂ \ Collapse.relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Kc.remainder =
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ∧
      ∀ p ∈ Kc.verticalFace ∩ Kc.horizontalFace, ∃! ℓ, er.faceFun ℓ (C.toChain.stageMap 1 p) = 0)
    (hG6c : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Collapse.RelativeEdgeRestriction Kc → Collapse.CircleBaseCornerCharts Kc)
    (hG7 : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Collapse.RelativeEdgeRestriction Kc → ∀ x ∈ frontier Kc.M₂,
      ∃ P : Surface.EmbeddedFacePartition (connectedComponentIn (frontier Kc.M₂) x),
        (∀ i, ∃ y ∈ C.toChain.stageMap 1 '' Kc.horizontalFace,
          Subtype.val '' P.disk i = connectedComponentIn (frontier Kc.M₂) x ∩ Bs.fibre 1 y) ∧
        Subtype.val '' (⋃ j, P.piece j) = connectedComponentIn (frontier Kc.M₂) x ∩ Kc.remainder)
    (hdisk : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      ∀ i : Fin S.boundaryCollar.cusp.count, C.toChain.cuspFront i ∩ Bs.source 2 = ∅ →
        Disjoint (C.toChain.cuspFront i) Kc.edgePiece)
    (Q : ∀ k : S.ZeroIdx,
      SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ | S.zeroRadial k q ≤ 2 / 5})
    (hlift : ∀ (dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain)
      (zc : Collapse.BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec),
      ∃ X : Collapse.BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc) :
    ∃ E : Geometrization.GraphPresentation.BoundaryTori W B.count, (∃ Dc : DecompositionCertificate W E, Dc.RimProduct) ∧
      ∀ i, range (E.torusMap i) = B.component i := by
  obtain ⟨dec, geom⟩ := C.exists_boundaryDecomposition_withGeometricExports hβ2 hγ hd hK hn hμ hτ hσc hbA hC
    hε0 hε hγc hγc1 hβc1 hεr he hrd hrd4 hrdc hprem hθ hΔ hΛ hT hσs hσs1 hb hs hσL hbη h3b hbH hLΛ
    hμΔ h3βc hγ0 hG4 hG6 hG6c hG7 hdisk
  exact C.exists_boundaryTori_decompositionCertificate_rimProduct dec geom Q hrd hrd4 hrdc hprem hθ (hlift dec)

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.clause_g3
    (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2) (hd : γ + β 2 < 1 / 10) (hK : 5 ≤ K)
    (hn : 32 * (1000000 * Δ) ≤ (n : ℝ)) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hbA : b ≤ 1 / (1000 * Δ))
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (hεr : εr < 1 / 2) (he : e ≤ 1 / 1000)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs ∧
      ∀ i : Fin S.boundaryCollar.cusp.count, (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty →
      ∃ y₀ ∈ Bs.base 2, C.toChain.cuspFront i = Bs.fibre 2 y₀ ∧
        Collapse.cuspRatioBase i y₀ = 0 ∧
        (∃ O : Set (Collapse.BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧
          y₀ ∈ O ∧ ∀ y ∈ Bs.base 2 ∩ O, (y ∈ Bs.slimBaseDomain ↔ 0 ≤ Collapse.cuspBaseCLM i y)) ∧
        ∃ σ : EuclideanSpace ℝ (Fin 1) →
            Collapse.BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count),
          σ 0 = y₀ ∧ ContDiff ℝ ∞ σ ∧ (∃ O, IsOpen O ∧ range σ = Bs.base 2 ∩ O) ∧
          fderiv ℝ (Collapse.cuspRatioBase i ∘ σ) 0 ≠ 0 := by
  obtain ⟨Bs, WF⟩ := C.exists_boundaryBases_with_wholeFiberSpec hβ2 hγ hd hK hn hμ hτ hσc hbA
    C.validity.c_two_lt_one_hundred_thousandth hC hε0 hε hγc hγc1 hβc1
  obtain ⟨Z⟩ := C.exists_boundaryZeroDomains WF hεr he hrd hrd4 hrdc hprem hθ
  exact ⟨Bs, WF, fun i hX => C.exists_cuspFront_fibre_and_baseDomain_sublevel WF Z hrd hrd4 hrdc hprem hθ i hX⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport
