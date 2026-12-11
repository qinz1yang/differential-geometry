module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeRestriction
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.Corners
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCompactSlimChoice
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryGeometricExportsOfRows
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPiecesRest
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRemainderInSource
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundaryBasesWithWholeFiberSpec

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

namespace BoundaryStageChainWithBounds

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : Collapse.NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : Collapse.BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : Collapse.BoundaryAugmentedPlaneModel S (Collapse.actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.exists_boundary_compact_slim_choice_with_cusp_front
    (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2) (hd : γ + β 2 < 1 / 10) (hK : 5 ≤ K)
    (hn : 32 * (1000000 * Δ) ≤ (n : ℝ)) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b ≤ 1 / (1000 * Δ))
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (hεr : εr < 1 / 2) (he : e ≤ 1 / 1000)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ (Bs : Collapse.Bases C.toChain) (_ : Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs)
      (_ : Collapse.BoundaryZeroDomains C.toChain Bs)
      (Kc : Collapse.CompactSlimChoice Bs),
      (Kc.piece ∩ Kc.M₂ = frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∧
        frontier Kc.M₂ = (frontier C.toChain.zeroDomainCuspCoreInteriorComplement \ Kc.piece) ∪
          (frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement) ∧
        Disjoint (frontier C.toChain.zeroDomainCuspCoreInteriorComplement \ Kc.piece)
          (frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement)) ∧
      (∀ i : Fin S.boundaryCollar.cusp.count, (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty →
        ∃ y ∈ Kc.K₃ ∩ Bs.slimBaseDomain, C.toChain.cuspFront i = Bs.fibre 2 y ∧
          C.toChain.cuspFront i ⊆ Kc.piece ∧
          C.toChain.cuspFront i ⊆ Collapse.relInterior C.toChain.zeroDomainCuspCoreInteriorComplement Kc.piece ∧
          Disjoint (C.toChain.cuspFront i) Kc.M₂) ∧
      Kc.M₂ ⊆ {p | ENNReal.ofReal 35 ≤ Collapse.distanceToBoundary W g p} := by
  obtain ⟨Bs, WF⟩ := C.exists_boundaryBases_with_wholeFiberSpec hβ2 hγ hd hK hn hμ hτ hσc hb
    C.validity.c_two_lt_one_hundred_thousandth hC hε0 hε hγc hγc1 hβc1
  obtain ⟨Z⟩ := C.exists_boundaryZeroDomains WF hεr he hrd hrd4 hrdc hprem hθ
  obtain ⟨Kc, h⟩ := C.exists_boundaryCompactSlimChoice_clauses WF Z hεr hrd hrd4 hrdc
    hprem hθ
  exact ⟨Bs, WF, Z, Kc, h⟩

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.exists_boundaryDecomposition_with_geometricExports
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
      Collapse.RelativeEdgeRestriction Kc → Collapse.CircleBaseCorners Kc) :
    ∃ dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain,
      Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec := by
  have hn' : 1140 * Δ ≤ 35 * (n : ℝ) := by linarith
  have hβ2' : β 2 < 1 / 1000000 := by linarith
  have hγ34 : γ ≤ 3 / 4 := by linarith
  obtain ⟨Bs, WF, Z, Kc, -⟩ := C.exists_boundary_compact_slim_choice_with_cusp_front hβ2 hγ hd hK hn hμ hτ hσc hbA hC hε0 hε
    hγc hγc1 hβc1 hεr he hrd hrd4 hrdc hprem hθ
  obtain ⟨er, her⟩ := hG4 Bs WF Z Kc
  let dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain :=
    { bases := Bs, fibres := WF, zero := Z, slim := Kc, edge := er }
  exact ⟨dec, C.boundaryGeometricExportsWithCircleBaseCorners_of_rows dec hεr hrd hrd4 hrdc hprem hθ hΔ hΛ hμ
    hτ hσc hn' hT hσs hσs1 hb hs hβ2' hσL hbη h3b hbH hLΛ hμΔ h3βc hγ0 hγ34 hC her
    (hG6 Bs WF Z Kc er) (hG6c Bs WF Z Kc er)⟩

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.exists_boundary_geometric_exports_with_circle_base_corners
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
 :
    ∃ dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain,
      Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec := by
  have hn' : 1140 * Δ ≤ 35 * (n : ℝ) := by linarith
  have hβ2' : β 2 < 1 / 1000000 := by linarith
  refine C.exists_boundaryDecomposition_with_geometricExports hβ2 hγ hd hK hn hμ hτ hσc hbA hC hε0 hε
    hγc hγc1 hβc1 hεr he hrd hrd4 hrdc hprem hθ hΔ hΛ hT hσs hσs1 hb hs hσL hbη h3b hbH hLΛ hμΔ
    h3βc hγ0 hG4 hG6 fun Bs WF Z Kc er => ?_
  obtain ⟨hrem, hRPeq, -, hsat, -⟩ := hG6 Bs WF Z Kc er
  exact C.circleBaseCorners WF Z hrd hrd4 hrdc hprem hθ Kc er hrem hsat hRPeq.subset
    (Kc.isClosed_edgePiece Z hΔ hΛ hμ hτ hσc hn' hT hσs hσs1 hb hs hβ2' hσL hbη h3b hbH hLΛ
      hμΔ)

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.exists_boundaryDecomposition_with_geometricExports_of_remainder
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
    (hX1 : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Kc.remainder ⊆ Bs.source 0)
    (hV : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder)
    (hF : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Kc.remainder ∩ frontier Kc.M₂ ⊆
        frontier Kc.M₂ \ Collapse.relInterior (frontier Kc.M₂) Kc.horizontalFace)
    (hsat : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
        Kc.remainder) :
    ∃ dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain,
      Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec :=
  C.exists_boundary_geometric_exports_with_circle_base_corners hβ2 hγ hd hK hn hμ hτ hσc hbA hC hε0 hε hγc hγc1
    hβc1 hεr he hrd hrd4 hrdc hprem hθ hΔ hΛ hT hσs hσs1 hb hs hσL hbη h3b hbH hLΛ hμΔ h3βc hγ0
    hG4 fun Bs WF Z Kc er =>
      Kc.pieces_of_rest er (hX1 Bs WF Z Kc) (hV Bs WF Z Kc) (hF Bs WF Z Kc)
        (hsat Bs WF Z Kc)

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.exists_boundaryDecomposition_with_geometricExports_of_rim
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
    (hrim : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Kc.remainder ⊆ Bs.source 0 ∧ Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ Collapse.relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder) :
    ∃ dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain,
      Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec :=
  C.exists_boundaryDecomposition_with_geometricExports_of_remainder hβ2 hγ hd hK hn hμ hτ hσc hbA hC hε0 hε hγc
    hγc1 hβc1 hεr he hrd hrd4 hrdc hprem hθ hΔ hΛ hT hσs hσs1 hb hs hσL hbη h3b hbH hLΛ hμΔ h3βc
    hγ0 hG4 (fun Bs WF Z Kc => (hrim Bs WF Z Kc).1)
    (fun Bs WF Z Kc => (hrim Bs WF Z Kc).2.1)
    (fun Bs WF Z Kc => (hrim Bs WF Z Kc).2.2.1)
    (fun Bs WF Z Kc => (hrim Bs WF Z Kc).2.2.2)

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.exists_boundaryDecomposition_with_geometricExports_of_rim_without_remainder_subset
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
    (hrim : ∀ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs →
      Collapse.BoundaryZeroDomains C.toChain Bs → ∀ Kc : Collapse.CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ Collapse.relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder) :
    ∃ dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain,
      Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec :=
  C.exists_boundaryDecomposition_with_geometricExports_of_rim hβ2 hγ hd hK hn hμ hτ hσc hbA hC hε0 hε hγc
    hγc1 hβc1 hεr he hrd hrd4 hrdc hprem hθ hΔ hΛ hT hσs hσs1 hb hs hσL hbη h3b hbH hLΛ hμΔ h3βc
    hγ0 hG4 fun Bs WF Z Kc =>
      ⟨Kc.remainder_subset_source Z (by linarith) hΛ hμ hσc hσs hσs1 (by linarith) hLΛ,
        hrim Bs WF Z Kc⟩

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.exists_boundary_geometric_exports_with_edge_restriction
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
          Kc.remainder) :
    ∃ dec : Collapse.BoundaryDecompositionSourceBufferedFive C.toChain,
      Collapse.BoundaryGeometricExportsWithCircleCorners C.toChain dec :=
  C.exists_boundaryDecomposition_with_geometricExports_of_rim_without_remainder_subset hβ2 hγ hd hK hn hμ hτ hσc hbA hC hε0 hε hγc
    hγc1 hβc1 hεr he hrd hrd4 hrdc hprem hθ hΔ hΛ hT hσs hσs1 hb hs hσL hbη h3b hbH hLΛ hμΔ h3βc
    hγ0 (fun _ WF Z Kc => C.exists_boundaryRelativeEdgeRestriction WF Z hrd hrd4 hrdc hprem
      hθ Kc) hrim

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport
