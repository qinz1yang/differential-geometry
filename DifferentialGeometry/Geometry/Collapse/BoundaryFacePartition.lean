module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.BaseFaces
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Decomposition
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.FacePartitionSupport
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.WithBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDiskRimFibreWholeFiber
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgePieceCompact
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryHorizontalFace
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSupply
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Topology.Surface.Recognition.EmbeddedFacePartition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
public import DifferentialGeometry.Topology.Ehresmann.CircleBaseCurveHalfChart
public import DifferentialGeometry.Topology.Surface.Recognition.PartitionOfHalfCharts
public import DifferentialGeometry.Topology.Surface.Recognition.TorusComponentNoDisk

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem circleCornerRecord_unfold {Bs : Bases C.toChain}
    (Kc : CompactSlimChoice Bs) :
    circleFaceSet Kc = Sum.elim Kc.edgeFaceSet (fun _ => Kc.verticalFace) := by
  funext s
  rcases s with ℓ | u <;> rfl

theorem face_partition_part1 {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1 / 1000000)
    (hγ : 0 ≤ γ) (hγ34 : γ ≤ 3 / 4)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hG6 : Kc.remainder ⊆ Bs.source 0 ∧ Kc.edgePiece ∩ Kc.remainder = Kc.verticalFace ∧
      Kc.remainder ∩ frontier Kc.M₂ =
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Kc.remainder = Bs.source 0 ∩
        C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ∧
      ∀ p ∈ Kc.verticalFace ∩ Kc.horizontalFace, ∃! ℓ, er.faceFun ℓ (C.toChain.stageMap 1 p) = 0)
    (hG6c : ∀ y ∈ C.toChain.stageMap 0 '' Kc.remainder,
      y ∉ relInterior (Bs.base 0) (C.toChain.stageMap 0 '' Kc.remainder) →
      ∃ (O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
        (L : Finset (CircleFaceLabel Kc))
        (φ : CircleFaceLabel Kc →
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
        IsOpen O ∧ y ∈ O ∧ 1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContDiffOn ℝ ∞ (φ f) O ∧ φ f y = 0 ∧
          {y' | y' ∈ O ∧ y' ∈ C.toChain.stageMap 0 '' Kc.remainder ∧ φ f y' = 0} =
            {y' | y' ∈ O ∧ y' ∈ C.toChain.stageMap 0 '' Kc.remainder ∧
              Bs.fibre 0 y' ⊆ circleFaceSet Kc f}) ∧
        (∀ p ∈ Bs.fibre 0 y, Surjective fun v : TangentSpace W.model p =>
          fun f : L => mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v) ∧
        (C.toChain.stageMap 0 '' Kc.remainder) ∩ O =
          {y' | y' ∈ O ∩ Bs.base 0 ∧ ∀ f ∈ L, φ f y' ≤ 0} ∧
        (∀ f, Bs.fibre 0 y ⊆ circleFaceSet Kc f → f ∈ L)) :
    ∀ x ∈ frontier Kc.M₂, ∃ P : Surface.EmbeddedFacePartition
        ↥(connectedComponentIn (frontier Kc.M₂) x),
      (∀ i, ∃ y ∈ C.toChain.stageMap 1 '' Kc.horizontalFace,
        Subtype.val '' P.disk i = connectedComponentIn (frontier Kc.M₂) x ∩ Bs.fibre 1 y) ∧
      Subtype.val '' (⋃ j, P.piece j) =
        connectedComponentIn (frontier Kc.M₂) x ∩ Kc.remainder := by
  classical
  obtain ⟨hRX, hVe, -, hRsat, -⟩ := hG6
  have hβ2' : β 2 < 1 := by linarith
  have hF1 := C.wholeDiskBoundary_eq_wholeCircleFiber h3βc hβ2' hγ hγ34
    C.validity.c_two_lt_one_hundred_thousandth hC WF
  have hM₂c : IsClosed Kc.M₂ := Kc.isClosed_M₂
  have hRcc : IsClosed Kc.remainder := isClosed_sdiff_relInterior hM₂c Kc.edgePiece
  have hBdM : frontier Kc.M₂ ⊆ Kc.M₂ := hM₂c.frontier_subset
  have hRM : Kc.remainder ⊆ Kc.M₂ := fun p hp => hp.1
  have hcf := C.circleCornerRecord_unfold Kc
  have hB : ∀ q ∈ Bs.source 0, C.toChain.stageMap 0 q ∈ Bs.base 0 := fun q hq =>
    Bs.image_eq 0 ▸ mem_image_of_mem _ hq
  have hRsat' : ∀ q ∈ Bs.source 0,
      C.toChain.stageMap 0 q ∈ C.toChain.stageMap 0 '' Kc.remainder → q ∈ Kc.remainder :=
    fun q hq h => hRsat ▸ ⟨hq, h⟩
  have hFBd : ∀ ℓ, Kc.edgeFaceSet ℓ ∩ Kc.M₂ ⊆ frontier Kc.M₂ := fun ℓ p hp =>
    C.edgeFaceSet_inter_M₂_subset_frontier Z hrd hrd4 hrdc hprem hθ Kc ℓ hp.2 hp.1
  have hdisj : ∀ ℓ ℓ', ℓ ≠ ℓ' → Disjoint (Kc.edgeFaceSet ℓ ∩ Kc.M₂)
      (Kc.edgeFaceSet ℓ' ∩ Kc.M₂) := fun ℓ ℓ' hne =>
    C.edgeFaceSet_disjoint_inter_M₂ Z hrd hrd4 hrdc hprem hθ Kc ℓ ℓ' hne
  have hKcl : ∀ ℓ, ∃ G : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      IsClosed G ∧ ∀ y ∈ Bs.base 0, (Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ ↔ y ∈ G) := fun ℓ =>
    C.exists_closed_fibreIn WF (C.isClosed_edgeFaceSet Z hrd hrd4 hrdc hprem hθ Kc ℓ)
  have hF1' : ∀ y ∈ Bs.base 1, ∀ p ∈ Bs.fibre 1 y, C.toChain.heightRatio p = 4 * Δ →
      Bs.fibre 1 y ∩ {q | C.toChain.heightRatio q = 4 * Δ} =
        Bs.fibre 0 (C.toChain.stageMap 0 p) := fun y hy p hp hT => (hF1 y hy p hp hT).2
  have hsat1 : ∀ p ∈ frontier Kc.M₂ ∩ Kc.remainder, ∃ ℓ,
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' {C.toChain.stageMap 0 p} ⊆
        Kc.edgeFaceSet ℓ := by
    rintro p ⟨hpBd, hpR⟩
    obtain ⟨O, L, φ, hO, hyO, hL1, -, hφ, -, -, -⟩ := hG6c _ ⟨p, hpR, rfl⟩
      (C.not_mem_relInterior_circleBase Kc hRsat hpBd hpR)
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hL1
    have hmem : C.toChain.stageMap 0 p ∈ {y' | y' ∈ O ∧
        y' ∈ C.toChain.stageMap 0 '' Kc.remainder ∧ φ s y' = 0} :=
      ⟨hyO, ⟨p, hpR, rfl⟩, (hφ s hs).2.1⟩
    rw [(hφ s hs).2.2] at hmem
    have hfib : Bs.fibre 0 (C.toChain.stageMap 0 p) ⊆ circleFaceSet Kc s := hmem.2.2
    rcases s with ℓ | u
    · exact ⟨ℓ, hfib⟩
    · exact C.exists_label_of_vertical_fibre Kc er hF1' hpBd (hRX hpR) hfib
  have hsat : ∀ p ∈ frontier Kc.M₂ ∩ Kc.remainder, ∀ q ∈ Bs.source 0,
      C.toChain.stageMap 0 q = C.toChain.stageMap 0 p → q ∈ frontier Kc.M₂ ∩ Kc.remainder := by
    intro p hp q hq hqp
    obtain ⟨ℓ, hℓ⟩ := hsat1 p hp
    have hqR : q ∈ Kc.remainder := hRsat' q hq (by rw [hqp]; exact ⟨p, hp.2, rfl⟩)
    exact ⟨C.edgeFaceSet_inter_M₂_subset_frontier Z hrd hrd4 hrdc hprem hθ Kc ℓ hqR.1
      (hℓ ⟨hq, hqp⟩), hqR⟩
  have hsatHe := C.horizontalFace_saturated Z hrd hrd4 hrdc hprem hθ Kc er
  have hHe : ∀ p ∈ frontier Kc.M₂ ∩ Bs.source 1, ∀ q ∈ Bs.source 1,
      C.toChain.stageMap 1 q = C.toChain.stageMap 1 p → q ∈ frontier Kc.M₂ ∩ Bs.source 1 :=
    fun p hp q hq hqp => hsatHe p hp q ⟨hq, hqp⟩
  have hdisk : ∀ p ∈ frontier Kc.M₂ ∩ Bs.source 1, ∃ ed : Bs.fibre 1 (C.toChain.stageMap 1 p) ≃ₜ
      ClosedCell 2, Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) =
        Surface.rim (Bs.fibre 1) C.toChain.heightRatio (4 * Δ) (C.toChain.stageMap 1 p) :=
    fun p hp => WF.edge_fibre _ (Bs.image_eq 1 ▸ mem_image_of_mem _ hp.2)
  have hF1'' : ∀ p ∈ frontier Kc.M₂ ∩ Bs.source 1, C.toChain.heightRatio p = 4 * Δ →
      Surface.rim (Bs.fibre 1) C.toChain.heightRatio (4 * Δ) (C.toChain.stageMap 1 p) =
        Bs.fibre 0 (C.toChain.stageMap 0 p) := fun p hp hT =>
    hF1' _ (Bs.image_eq 1 ▸ mem_image_of_mem _ hp.2) p ⟨hp.2, rfl⟩ hT
  have hcover : frontier Kc.M₂ ⊆ (frontier Kc.M₂ ∩ Bs.source 1) ∪
      (frontier Kc.M₂ ∩ Kc.remainder) := by
    intro p hp
    by_cases hpX : p ∈ Bs.source 1
    · exact Or.inl ⟨hp, hpX⟩
    · exact Or.inr ⟨hp, hBdM hp, fun hr => hpX (DifferentialGeometry.Geometry.Collapse.relInterior_subset_right Kc.M₂ Kc.edgePiece hr).2⟩
  have hrim : ∀ p ∈ frontier Kc.M₂ ∩ Bs.source 1, p ∈ Kc.remainder ↔
      C.toChain.heightRatio p = 4 * Δ := by
    intro p hp
    have hpPe : p ∈ Kc.edgePiece := ⟨hBdM hp.1, hp.2⟩
    constructor
    · intro hpR
      have : p ∈ Kc.verticalFace := hVe ▸ ⟨hpPe, hpR⟩
      exact this.2
    · intro hT
      have : p ∈ Kc.edgePiece ∩ Kc.remainder := hVe ▸ ⟨hpPe, hT⟩
      exact this.2
  have hRb1 : ∀ y ∈ C.toChain.stageMap 0 '' (frontier Kc.M₂ ∩ Kc.remainder),
      (∃ p ∈ frontier Kc.M₂ ∩ Bs.source 1, C.toChain.heightRatio p = 4 * Δ ∧
        C.toChain.stageMap 0 p = y) →
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' {y} ⊆ Kc.verticalFace := by
    rintro y - ⟨p, hp, hT, rfl⟩ q hq
    have hrimeq := hF1'' p hp hT
    have hq' : q ∈ Surface.rim (Bs.fibre 1) C.toChain.heightRatio (4 * Δ)
        (C.toChain.stageMap 1 p) := hrimeq ▸ hq
    have hq1 : q ∈ Bs.source 1 := hq'.1.1
    have hqHe : q ∈ frontier Kc.M₂ ∩ Bs.source 1 := hHe p hp q hq1 hq'.1.2
    exact ⟨⟨hBdM hqHe.1, hq1⟩, hq'.2⟩
  have hRb2 : ∀ y ∈ C.toChain.stageMap 0 '' (frontier Kc.M₂ ∩ Kc.remainder),
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' {y} ⊆ Kc.verticalFace →
      ∃ p ∈ frontier Kc.M₂ ∩ Bs.source 1, C.toChain.heightRatio p = 4 * Δ ∧
        C.toChain.stageMap 0 p = y := by
    rintro y ⟨p, hp, rfl⟩ hsub
    have hpV : p ∈ Kc.verticalFace := hsub ⟨hRX hp.2, rfl⟩
    exact ⟨p, ⟨hp.1, hpV.1.2⟩, hpV.2, rfl⟩
  have hhalf : ∀ y ∈ C.toChain.stageMap 0 '' (frontier Kc.M₂ ∩ Kc.remainder),
      ∃ (B : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
        (d : HalfChart B (C.toChain.stageMap 0 '' (frontier Kc.M₂ ∩ Kc.remainder))),
        y ∈ d.O ∧ (d.L y + d.κ = 0 ↔ ∃ p ∈ frontier Kc.M₂ ∩ Bs.source 1,
          C.toChain.heightRatio p = 4 * Δ ∧ C.toChain.stageMap 0 p = y) := by
    intro y hyΓ
    obtain ⟨p, hp, rfl⟩ := hyΓ
    obtain ⟨σ, φc, Oσ, hσ0, hσ, hσe, hσd, hOσ, hrange, hφ, hφr, hf⟩ :=
      C.circleChart_raw WF (hB p (hRX hp.2))
    obtain ⟨O, L, ψ, hO, hyO, -, -, hψ, hsurj, hC₁, hcl⟩ := hG6c _ ⟨p, hp.2, rfl⟩
      (C.not_mem_relInterior_circleBase Kc hRsat hp.1 hp.2)
    rw [hcf] at hψ hcl
    exact exists_halfChart_at (I := W.model) (by simp) (X := Bs.source 0) (Rc := Kc.remainder)
      (Bd := frontier Kc.M₂) (M₂ := Kc.M₂) (B₀ := Bs.base 0) (F := Kc.edgeFaceSet)
      (V := Kc.verticalFace) hRM hRsat' hRX hB hdisj hFBd hKcl hsat1 hRb1 hRb2 ⟨p, hp, rfl⟩ hσ0 hσ
      hσe hσd hOσ hrange hφ hf hφr hO hyO L ψ hψ hsurj hC₁ hcl
  have hΓB : ∀ y ∈ C.toChain.stageMap 0 '' (frontier Kc.M₂ ∩ Kc.remainder), y ∈ Bs.base 0 := by
    rintro _ ⟨q, hq, rfl⟩
    exact hB q (hRX hq.2)
  choose Bsf d hdO hE using fun y : ↥(C.toChain.stageMap 0 '' (frontier Kc.M₂ ∩ Kc.remainder)) =>
    hhalf y.1 y.2
  have hch : ∀ y ∈ C.toChain.stageMap 0 '' (frontier Kc.M₂ ∩ Kc.remainder),
      ∃ (σ : EuclideanSpace ℝ (Fin 2) → BoundaryAmbient S.IntTag
        (Fin S.boundaryCollar.cusp.count)) (φ : EuclideanSpace ℝ (Fin 2) × Circle → W.Carrier)
        (O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
        (x₀ : EuclideanSpace ℝ (Fin 2)), σ x₀ = y ∧ IsEmbedding σ ∧ IsOpen O ∧
        range σ = Bs.base 0 ∩ O ∧ Continuous φ ∧ Injective φ ∧
        range φ = Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' range σ ∧
        ∀ x z, C.toChain.stageMap 0 (φ (x, z)) = σ x := by
    intro y hy
    obtain ⟨σ, φ, O, h0, -, hσ, -, hO, hrange, hφ, hr, hf⟩ := C.circleChart_raw WF (hΓB y hy)
    exact ⟨σ, φ, O, 0, h0, hσ, hO, hrange, hφ.isEmbedding.continuous, hφ.isEmbedding.injective,
      hr, hf⟩
  exact Surface.exists_partition_of_halfCharts (fib₀ := Bs.fibre 0) (fib₁ := Bs.fibre 1)
    (f₁ := C.toChain.stageMap 0) (f₂ := C.toChain.stageMap 1) (T := C.toChain.heightRatio)
    (c := 4 * Δ) (X₁ := Bs.source 0) (X₂ := Bs.source 1) (Bd := frontier Kc.M₂)
    (Rc := Kc.remainder) (B₀ := Bs.base 0) (fun _ => rfl) (fun _ => rfl) isClosed_frontier
    hRcc.isCompact hRX (Bs.continuousOn_stageMap 0) hsat (fun y hy => hΓB y hy) hch hHe hdisk
    hF1'' hcover hrim Bsf d hdO hE

theorem cuspFront_homeomorph_torus {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count) :
    Nonempty (↥(C.toChain.cuspFront i) ≃ₜ Circle × Circle) := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1 i
  have hfc : C.toChain.cuspFront i ⊆ C.toChain.cuspCore i := by
    have h := hcomp.compact_core.isClosed.frontier_subset
    rw [hcomp.relative_frontier_eq] at h
    exact h
  obtain ⟨cs, hcs⟩ := hcomp.labelled_smooth_product
  let _ := cs
  obtain ⟨-, -, -, D, -, hD1⟩ := hcs
  let one : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let gm : Circle × Circle → W.Carrier := fun t => ((D (t, one) : C.toChain.cuspCore i) :
    W.Carrier)
  have hgc : Continuous gm :=
    continuous_subtype_val.comp (D.continuous.comp (by fun_prop))
  have hgi : Injective gm := fun t t' h => by
    have := D.injective (Subtype.ext h)
    exact (Prod.mk.inj this).1
  have hemb : IsClosedEmbedding gm := hgc.isClosedEmbedding hgi
  have hrange : range gm = C.toChain.cuspFront i := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (hD1 (t, one)).mpr rfl
    · intro hx
      obtain ⟨p, hp⟩ := D.surjective ⟨x, hfc hx⟩
      have hp' : ((D p : C.toChain.cuspCore i) : W.Carrier) = x := congrArg Subtype.val hp
      have hp1 : (p.2 : ℝ) = 1 := (hD1 p).mp (by rw [hp']; exact hx)
      have hp2 : p.2 = one := Subtype.ext hp1
      refine ⟨p.1, ?_⟩
      change ((D (p.1, one) : C.toChain.cuspCore i) : W.Carrier) = x
      rw [← hp2]
      exact hp'
  exact ⟨((hemb.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hrange)).symm⟩

theorem cuspFront_disjoint_edgePiece {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc)
    (hVe : Kc.edgePiece ∩ Kc.remainder = Kc.verticalFace)
    (hpart : ∀ x ∈ frontier Kc.M₂, ∃ P : Surface.EmbeddedFacePartition
        ↥(connectedComponentIn (frontier Kc.M₂) x),
      (∀ i, ∃ y ∈ C.toChain.stageMap 1 '' Kc.horizontalFace,
        Subtype.val '' P.disk i = connectedComponentIn (frontier Kc.M₂) x ∩ Bs.fibre 1 y) ∧
      Subtype.val '' (⋃ j, P.piece j) = connectedComponentIn (frontier Kc.M₂) x ∩ Kc.remainder)
    (i : Fin S.boundaryCollar.cusp.count) (hi : C.toChain.cuspFront i ∩ Bs.source 2 = ∅) :
    Disjoint (C.toChain.cuspFront i) Kc.edgePiece := by
  obtain ⟨p, hp⟩ := (C.isConnected_cuspFront hrd hrd4 hrdc hprem hθ i).nonempty
  obtain ⟨hHF, -, hcomp⟩ := C.cuspFront_component_frontier_M₂ Z hrd hrd4 hrdc hprem hθ
    Kc.slimCut i hi hp
  obtain ⟨e⟩ := C.cuspFront_homeomorph_torus hrd hrd4 hrdc hprem hθ i
  have hY : C.toChain.cuspFront i = connectedComponentIn (frontier Kc.M₂) p := hcomp
  let φ : ↥(connectedComponentIn (frontier Kc.M₂) p) ≃ₜ Circle × Circle :=
    (Homeomorph.setCongr hY.symm).trans e
  obtain ⟨P, -, hpieces⟩ := hpart p (hHF hp)
  have hM₂c : IsClosed Kc.M₂ := isClosed_sdiff_relInterior C.toChain.isClosed_M₁ Kc.piece
  have hsat := C.horizontalFace_saturated Z hrd hrd4 hrdc hprem hθ Kc er
  have hempty := Surface.component_inter_source_eq_empty_of_torus
    (fib₁ := Bs.fibre 1) (f₂ := C.toChain.stageMap 1) (T := C.toChain.heightRatio) (c := 4 * Δ)
    (X₂ := Bs.source 1) (Bd := frontier Kc.M₂) (Rc := Kc.remainder) (fun _ => rfl)
    (fun q hq z hz hzq => hsat q hq z ⟨hz, hzq⟩)
    (fun q hq => WF.edge_fibre _ (Bs.image_eq 1 ▸ ⟨q, hq.2, rfl⟩))
    (fun q hq hqR => (hVe ▸ (⟨⟨hM₂c.frontier_subset hq.1, hq.2⟩, hqR⟩ :
      q ∈ Kc.edgePiece ∩ Kc.remainder) : q ∈ Kc.verticalFace).2) φ P hpieces
  refine Set.disjoint_left.mpr fun x hxH hxP => ?_
  have hxY : x ∈ connectedComponentIn (frontier Kc.M₂) p := hY ▸ hxH
  have : x ∈ connectedComponentIn (frontier Kc.M₂) p ∩ Bs.source 1 := ⟨hxY, hxP.2⟩
  rw [hempty] at this
  exact this

theorem hdisk_of_partition {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1 / 1000000)
    (hγ : 0 ≤ γ) (hγ34 : γ ≤ 3 / 4)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hG6 : Kc.remainder ⊆ Bs.source 0 ∧ Kc.edgePiece ∩ Kc.remainder = Kc.verticalFace ∧
      Kc.remainder ∩ frontier Kc.M₂ =
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Kc.remainder = Bs.source 0 ∩
        C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ∧
      ∀ p ∈ Kc.verticalFace ∩ Kc.horizontalFace, ∃! ℓ, er.faceFun ℓ (C.toChain.stageMap 1 p) = 0)
    (hG6c : ∀ y ∈ C.toChain.stageMap 0 '' Kc.remainder,
      y ∉ relInterior (Bs.base 0) (C.toChain.stageMap 0 '' Kc.remainder) →
      ∃ (O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
        (L : Finset (CircleFaceLabel Kc))
        (φ : CircleFaceLabel Kc →
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
        IsOpen O ∧ y ∈ O ∧ 1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContDiffOn ℝ ∞ (φ f) O ∧ φ f y = 0 ∧
          {y' | y' ∈ O ∧ y' ∈ C.toChain.stageMap 0 '' Kc.remainder ∧ φ f y' = 0} =
            {y' | y' ∈ O ∧ y' ∈ C.toChain.stageMap 0 '' Kc.remainder ∧
              Bs.fibre 0 y' ⊆ circleFaceSet Kc f}) ∧
        (∀ p ∈ Bs.fibre 0 y, Surjective fun v : TangentSpace W.model p =>
          fun f : L => mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v) ∧
        (C.toChain.stageMap 0 '' Kc.remainder) ∩ O =
          {y' | y' ∈ O ∩ Bs.base 0 ∧ ∀ f ∈ L, φ f y' ≤ 0} ∧
        (∀ f, Bs.fibre 0 y ⊆ circleFaceSet Kc f → f ∈ L)) :
    ∀ i : Fin S.boundaryCollar.cusp.count, C.toChain.cuspFront i ∩ Bs.source 2 = ∅ →
      Disjoint (C.toChain.cuspFront i) Kc.edgePiece := fun i hi =>
  C.cuspFront_disjoint_edgePiece WF Z hrd hrd4 hrdc hprem hθ Kc er hG6.2.1
    (C.face_partition_part1 WF Z hrd hrd4 hrdc hprem hθ Kc er h3βc hβ2 hγ hγ34 hC hG6
      hG6c) i hi

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : BoundaryStage.Slots P M F}
  {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryStage.AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}
  {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  {C : BoundaryStage.WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj}



theorem circleCornerRecord_unfold {Bs : BoundaryStage.Bases C.toChain}
    (Kc : BoundaryStage.CompactSlimChoice Bs) :
    BoundaryStage.circleFaceSet Kc = Sum.elim Kc.edgeFaceSet (fun _ => Kc.verticalFace) := by
  funext s
  rcases s with ℓ | u <;> rfl



end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse



local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : BoundaryStage.Slots P M F} {D : BoundaryStage.AugmentedData P M Bscale F Φ}
  {Γ Sg eg : Fin 3 → ℝ} {DP : BoundaryStage.AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

local notation "BI" => BoundaryStage.BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
local notation "BA" => BoundaryAmbient BI (Fin P.cusp.count)



theorem hdisk_of_partition
    (C : BoundaryStage.WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = BoundaryStage.boundaryOriginalMap P M Bscale F)
    (h0 : Φ.stageTags 0 = Finset.univ)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = BoundaryStage.circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = BoundaryStage.edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = BoundaryStage.slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : BoundaryStage.MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        BoundaryStage.markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      BoundaryStage.markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : BoundaryStage.ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      BoundaryStage.zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (h1 : BoundaryStage.scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : BoundaryStage.scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : BoundaryStage.Bases C.toChain}
    (WF : BoundaryStage.BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryStage.BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : BoundaryStage.CompactSlimChoice Bs)
    (er : BoundaryStage.RelativeEdgeRestriction Kc) (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1 / 1000000)
    (hγ : 0 ≤ γ) (hγ34 : γ ≤ 3 / 4)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hG6 : Kc.remainder ⊆ Bs.source 0 ∧ Kc.edgePiece ∩ Kc.remainder = Kc.verticalFace ∧
      Kc.remainder ∩ frontier Kc.M₂ =
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Kc.remainder = Bs.source 0 ∩
        C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ∧
      ∀ p ∈ Kc.verticalFace ∩ Kc.horizontalFace, ∃! ℓ, er.faceFun ℓ (C.toChain.stageMap 1 p) = 0)
    (hG6c : ∀ y ∈ C.toChain.stageMap 0 '' Kc.remainder,
      y ∉ relInterior (Bs.base 0) (C.toChain.stageMap 0 '' Kc.remainder) →
      ∃ (O : Set BA)
        (L : Finset (BoundaryStage.CircleFaceLabel Kc))
        (φ : BoundaryStage.CircleFaceLabel Kc → BA → ℝ),
        IsOpen O ∧ y ∈ O ∧ 1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContDiffOn ℝ ∞ (φ f) O ∧ φ f y = 0 ∧
          {y' | y' ∈ O ∧ y' ∈ C.toChain.stageMap 0 '' Kc.remainder ∧ φ f y' = 0} =
            {y' | y' ∈ O ∧ y' ∈ C.toChain.stageMap 0 '' Kc.remainder ∧
              Bs.fibre 0 y' ⊆ BoundaryStage.circleFaceSet Kc f}) ∧
        (∀ p ∈ Bs.fibre 0 y, Surjective fun v : TangentSpace W.model p =>
          fun f : L => mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v) ∧
        (C.toChain.stageMap 0 '' Kc.remainder) ∩ O =
          {y' | y' ∈ O ∩ Bs.base 0 ∧ ∀ f ∈ L, φ f y' ≤ 0} ∧
        (∀ f, Bs.fibre 0 y ⊆ BoundaryStage.circleFaceSet Kc f → f ∈ L)) :
    ∀ i : Fin P.cusp.count, C.toChain.cuspFront i ∩ Bs.source 2 = ∅ →
      Disjoint (C.toChain.cuspFront i) Kc.edgePiece := fun i hi =>
  BoundaryStage.cuspFront_disjoint_edgePiece C hmap hcusp hcircle hedge hslim
    hrow0 hrow1 hrow2 hcore hzt htr hztm WF Z hrd hrd4 hrdc hprem hθ Kc er hG6.2.1
    (BoundaryStage.FacePartitionSupport.face_partition_part1 C hmap h0 hcusp hcircle hedge hslim hrow0 hrow1
      hrow2 hcore hzt h1 h2 htr hztm WF Z hrd hrd4 hrdc hprem hθ Kc er h3βc hβ2 hγ hγ34 hC hG6
      hG6c) i hi





end DifferentialGeometry.Geometry.Collapse
