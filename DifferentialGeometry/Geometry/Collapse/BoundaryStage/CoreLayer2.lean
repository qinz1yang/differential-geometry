module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.CoreLayer1
public import DifferentialGeometry.Topology.Ehresmann.FibreProjectionOpen
public import DifferentialGeometry.Topology.Ehresmann.OpenFibreTube
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimOnlyCutGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStageSource
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BoundaryExitsKernel
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroBlockIsolation
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CornerIndependence
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CornerDiskPlane

@[expose] public section

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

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
  {Φ : Slots P M F}

local notation "BI" => BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
local notation "BA" => BoundaryAmbient BI (Fin P.cusp.count)

section P01cBasic

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

theorem isClosed_M₂ (Kc : CompactSlimChoice Bs) : IsClosed Kc.M₂ :=
  isClosed_sdiff_relInterior (BoundaryStageChain.isClosed_M₁ C) Kc.piece

theorem cuspFront_saturated (st : Fin 3) (i : Fin P.cusp.count) {p q : W.Carrier}
    (hp : p ∈ C.cuspFront i) (hpq : C.stageMap st q = C.stageMap st p) :
    q ∈ C.cuspFront i := by
  have hJ : C.markerPair i q = C.markerPair i p := by
    have h := congrArg (augmentedBoundaryCoord i) hpq
    simp only [Chain.stageMap, Slots.boundaryCoord_stageProj] at h
    exact h
  change (9 / 10 : ℝ) ≤ (C.markerPair i q).2 ∧ (C.markerPair i q).1 = 40 * (C.markerPair i q).2
  rw [hJ]
  exact hp

namespace BoundaryZeroDomains

theorem slimSource_inter_preimage (Z : BoundaryZeroDomains C Bs) :
    Bs.source 2 ∩ C.stageMap 2 ⁻¹' Bs.slimBaseDomain =
      C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2 :=
  (Z.M₁_saturated 2 (by decide)).symm

end BoundaryZeroDomains

end P01cBasic

section P01cFibres

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {Γ : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}
  {bcut bder κ cadj : ℝ}
  (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)

namespace BoundaryStageChainWithBounds

theorem exists_closed_fibreIn {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {F' : Set W.Carrier} (hF : IsClosed F') :
    ∃ G : Set BA, IsClosed G ∧
      ∀ y ∈ Bs.base 0, (Bs.fibre 0 y ⊆ F' ↔ y ∈ G) := by
  have hchart : ∀ y ∈ Bs.base 0, ∃ (σ : EuclideanSpace ℝ (Fin 2) → BA)
      (φ : EuclideanSpace ℝ (Fin 2) × Circle → W.Carrier)
      (O : Set BA) (x₀ : EuclideanSpace ℝ (Fin 2)), σ x₀ = y ∧ IsEmbedding σ ∧ IsOpen O ∧
      range σ = Bs.base 0 ∩ O ∧ Continuous φ ∧
      range φ = Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' range σ ∧
      ∀ x z, C.toChain.stageMap 0 (φ (x, z)) = σ x := by
    intro y hy
    obtain ⟨σ, φ, O, h0, -, hσ, -, hO, hrange, hφ, hr, hf⟩ := BoundaryStageChainWithBounds.circleChart_raw C WF hy
    exact ⟨σ, φ, O, 0, h0, hσ, hO, hrange, hφ.isEmbedding.continuous, hr, hf⟩
  obtain ⟨V, hVo, hV⟩ := exists_open_image_fibreProj (X := Bs.source 0)
    (f := C.toChain.stageMap 0) (Bs := Bs.base 0) (C := Bs.base 0) subset_rfl hchart hF.isOpen_compl
  refine ⟨Vᶜ, hVo.isClosed_compl, fun y hy => ?_⟩
  have hX : ∀ q ∈ Bs.source 0, C.toChain.stageMap 0 q ∈ Bs.base 0 := fun q hq =>
    Bs.image_eq 0 ▸ mem_image_of_mem _ hq
  constructor
  · intro hsub hyV
    have : y ∈ V ∩ Bs.base 0 := ⟨hyV, hy⟩
    rw [hV] at this
    obtain ⟨q, ⟨⟨hqX, -⟩, hqF⟩, hqy⟩ := this
    exact hqF (hsub ⟨hqX, hqy⟩)
  · intro hyV q hq
    by_contra hqF
    apply hyV
    have : y ∈ C.toChain.stageMap 0 '' ((Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' Bs.base 0) ∩ F'ᶜ) :=
      ⟨q, ⟨⟨hq.1, hX q hq.1⟩, hqF⟩, hq.2⟩
    rw [← hV] at this
    exact this.1

theorem exists_open_circleFibre_subset {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {y : BA} (hy : y ∈ Bs.base 0)
    {U : Set W.Carrier} (hU : IsOpen U) (hfib : Bs.fibre 0 y ⊆ U) :
    ∃ O : Set BA, IsOpen O ∧ y ∈ O ∧ ∀ y' ∈ O ∩ Bs.base 0, Bs.fibre 0 y' ⊆ U := by
  obtain ⟨σ, φ, O, h0, -, hσ, -, hO, hrange, hφ, hr, hf⟩ := BoundaryStageChainWithBounds.circleChart_raw C WF hy
  exact exists_open_fibre_subset_of_chart h0 hσ hO hrange hφ.isEmbedding.continuous hr hf hU hfib

end BoundaryStageChainWithBounds

end P01cFibres

section P01cMore

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

namespace BoundaryStageSlot

variable {st : Fin 3} {Ξs cws : ℝ}

theorem map_deriv (σ : StageSlot D st Kj Ξs (Sg st) cws) {x : BA}
    (hx : x ∈ Φ.stageCloud st) {z : BA} (hz : z ∈ ball x (D.stageRadius st (Sg st) x)) :
    ‖fderiv ℝ (StageSlot.map σ) z - (D.stagePlane st x).starProjection‖ ≤ Ξs := by
  cases σ with
  | active O => exact (O.ambient_value_deriv hx hz).2.2
  | inactive hc he =>
    rw [(StageSlot.stageCloud_eq_empty_of_inactive hc he).1] at hx
    exact absurd hx (Set.notMem_empty x)

theorem adjust_active_eq_adjustmentMap (O : CloudManifold (gafStageDim st) Kj Ξs cws (Φ.stageCloud st)
    (Φ.stageCloudEnlarged st) (D.stageRadius st (Sg st)) (D.stagePlane st)) :
    Φ.adjust st (StageSlot.map (StageSlot.active O :
      StageSlot D st Kj Ξs (Sg st) cws)) =
      adjustmentMap (Φ.stageQ st) (fun y => (Φ.stageQ st).starProjection (O.ambient y)) (Φ.cutoff st) := rfl

theorem norm_adjust_inactive_sub_self_le (hΞ : 0 < Ξs) (hsg : 0 < Sg st)
    (p : W.Carrier) (z : BA) (hcore : Φ.stageCore st = ∅) (henl : Φ.stageEnlargement st = ∅) :
    ‖Φ.adjust st (StageSlot.map (StageSlot.inactive hcore henl :
      StageSlot D st Kj Ξs (Sg st) cws)) z - z‖ ≤
        ‖z - Φ.stageMap p‖ + Ξs * (5 / 3 * (Sg st * Bscale.rho p)) := by
  have hid : Φ.adjust st (StageSlot.map (StageSlot.inactive hcore henl :
      StageSlot D st Kj Ξs (Sg st) cws)) = id :=
    Φ.adjust_id st
  rw [hid]
  simp only [id, sub_self, norm_zero]
  have h1 : 0 ≤ Ξs * (5 / 3 * (Sg st * Bscale.rho p)) := by
    have := Bscale.rho_pos p
    positivity
  linarith [norm_nonneg (z - Φ.stageMap p)]

end BoundaryStageSlot

end P01cMore

section P01cFinal

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {Γ : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}
  {bcut bder κ cadj : ℝ}

structure BoundaryStageGeometryOfBufferedDecomposition
    {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}
    {dec : BoundaryDecompositionSourceBufferedFive C}
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C dec) where
  slim : SlimSubmersion W
  edge : EdgeHeightSubmersion W
  circle : SmoothSubmersion W 2
  ιslim : slim.Base → BA
  ιedge : edge.Base → BA
  ιcircle : circle.Base → BA
  slim_ident : StageIdentSrc slim.toSmoothSubmersion (C.stageMap 2) ιslim (dec.bases.source 2)
  edge_ident : StageIdentSrc edge.toSmoothSubmersion (C.stageMap 1) ιedge dec.bases.edgeParent
  circle_ident : StageIdentSrc circle (C.stageMap 0) ιcircle (dec.bases.source 0)
  edge_range : range ιedge ⊆ dec.bases.base 1
  circle_range : range ιcircle ⊆ dec.bases.base 0
  edge_height : ∀ x : edge.parent, edge.height x = C.heightRatio x
  edge_level : edge.level = 4 * Δ
  cut : CutChoice (assembleBoundaryStagesC zc.zero zc.cusp slim edge circle)
  cut_D₃ : ιslim '' cut.D₃ = dec.slim.K₃ ∩ dec.bases.slimBaseDomain
  cut_C₂ : ιedge '' cut.C₂ = C.stageMap 1 '' dec.slim.edgePiece
  cut_C₁ : ιcircle '' cut.C₁ = C.stageMap 0 '' dec.slim.remainder
  comp : Component cut.D₃ ≃ Component (dec.slim.K₃ ∩ dec.bases.slimBaseDomain)
  comp_eq : ∀ c, ιslim '' c.1 = (comp c).1
  edgePiece_eq : dec.slim.edgePiece = dec.bases.edgeParent ∩ C.stageMap 1 ⁻¹' (ιedge '' cut.C₂) ∩
    {p | C.heightRatio p ≤ 4 * Δ}

theorem norm_adjust_sub_self_eq_zero_of_notMem_tsupport {st : Fin 3} {Ξs sgs cws : ℝ}
    (σ : StageSlot D st Kj Ξs sgs cws) {a : BA}
    (ha : a ∉ tsupport (Φ.cutoff st)) : ‖Φ.adjust st (StageSlot.map σ) a - a‖ = 0 := by
  rw [adjust_eq_of_notMem st (StageSlot.map σ) ha, sub_self, norm_zero]

theorem norm_adjust_sub_self_add_of_notMem_tsupport {st : Fin 3} {Ξs sgs cws : ℝ}
    (σ : StageSlot D st Kj Ξs sgs cws) {a c : BA}
    (ha : a ∉ tsupport (Φ.cutoff st)) :
    ‖Φ.adjust st (StageSlot.map σ) a - a + (a - c)‖ = ‖a - c‖ := by
  rw [adjust_eq_of_notMem st (StageSlot.map σ) ha, sub_self, zero_add]

namespace BoundarySupplyCore

theorem row_supply
    (hzero : ∀ (z : zeroIndex (M := M) (Bscale := Bscale) (F := F)) (i : Fin P.cusp.count),
      Disjoint (zeroBall (M := M) (Bscale := Bscale) (F := F) z)
        ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    {u v : Fin P.cusp.count → W.Carrier → ℝ}
    (hu : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (u i))
    {εd c₃ : ℝ} (hεd : εd < 1 / 1000000) (hc₃0 : 0 ≤ c₃) (hc₃ : c₃ < 1 / 100000)
    (hBI : ∀ i x, |u i x - (P.block i x).1| < εd ∧ |v i x - (P.block i x).2| < εd)
    (hBFM : ∀ i, ∀ x ∈ P.safeBand i, v i x = 1)
    (hBD : ∀ i, ∀ x ∈ P.collarBand i, 38 ≤ P.height i x →
      P.height i x ≤ 42 →
      ∀ y : TangentSpace W.model x, |mvfderiv W.model (fun z => u i z - P.height i z) x y| ≤
        c₃ * Real.sqrt (g.inner x y y)) :
    (∀ i, P.toBoundaryCollar.BoundaryCuspCoreComponent u v i) ∧
      BoundaryCollar.BoundaryGeometricOutput P.toBoundaryCollar u v
        (zeroBall (M := M) (Bscale := Bscale) (F := F)) :=
  P.toBoundaryCollar.cuspCore_row (cuspTolerance_le_thousandth _ _ _) hu
    hεd hc₃0 hc₃ hBI hBFM hBD (zeroBall (M := M) (Bscale := Bscale) (F := F))
    (geometric_alternative hzero)

end BoundarySupplyCore

section RegionM1

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}
  {dec : BoundaryDecompositionSourceBufferedFive C}

theorem zeroCuspComplement_eq (zc : BoundaryZeroCuspExitOfBufferedDecomposition C dec) :
    zeroCuspComplement zc.zero zc.cusp = C.zeroDomainCuspCoreInteriorComplement := by
  obtain ⟨σ, hσ⟩ := zc.zero_link
  have h1 : (⋃ i, range (zc.zero.piece i).map) = ⋃ k, C.actualZeroDomain k := by
    rw [← σ.surjective.iUnion_comp (fun k => C.actualZeroDomain k)]
    exact iUnion_congr fun i => (hσ i).1
  have h2 : (⋃ b, range (zc.cusp.piece b).map) = C.cuspCores :=
    iUnion_congr fun b => (zc.cusp_link b).1
  unfold zeroCuspComplement Chain.zeroDomainCuspCoreInteriorComplement
  rw [h1, h2]

end RegionM1

theorem abs_scaleMarker_mvfderiv_le (hΛ : 0 ≤ Λ) (p : W.Carrier)
    (hF : MDifferentiableAt W.model 𝓘(ℝ, BA) (boundaryOriginalMap P M Bscale F) p)
    (v : TangentSpace W.model p) :
    |scaleMarker M Bscale F P (mvfderiv W.model (boundaryOriginalMap P M Bscale F) p v)| ≤
      Λ * Real.sqrt (g.inner p v v) := by
  have e : Bscale.rho = scaleMarker M Bscale F P ∘ boundaryOriginalMap P M Bscale F := by
    funext y
    exact (scaleMarker_boundaryOriginalMap P M Bscale F y).symm
  have h1 := mvfderiv_comp_apply_of_differentiableAt hF
    (scaleMarker M Bscale F P).differentiableAt v
  rw [← e, ContinuousLinearMap.fderiv] at h1
  rw [← h1]
  exact abs_mvfderiv_le_of_lipschitz_riemannianEDistOf g
    ((Bscale.smooth p).of_le (by exact_mod_cast le_top)) hΛ Filter.univ_mem
    (fun x _ y _ => Bscale.lipschitz x y) v

namespace BoundarySlimCut

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
  {Kset : Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count))}

theorem piece_inter_frontier_subset
    (hfaces : C.stageMap 2 '' (frontier C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2) ⊆
      relInterior (Bs.base 2) Kset) :
    Bs.slimPieceOf Kset ∩ frontier C.zeroDomainCuspCoreInteriorComplement ⊆
      relInterior C.zeroDomainCuspCoreInteriorComplement (Bs.slimPieceOf Kset) := by
  rintro x ⟨hxS, hxf⟩
  have hxX : x ∈ Bs.source 2 := hxS.1
  have hy : C.stageMap 2 x ∈ relInterior (Bs.base 2) Kset :=
    hfaces ⟨x, ⟨hxf, hxX⟩, rfl⟩
  obtain ⟨-, O, hO, hyO, hOK⟩ := mem_relInterior_iff.mp hy
  have hnhds : Bs.source 2 ∩ C.stageMap 2 ⁻¹' O ∈ 𝓝 x :=
    inter_mem ((Bs.isOpen_source 2 (by decide)).mem_nhds hxX)
      ((BoundaryStageChain.continuousAt_stageMap C hxX).preimage_mem_nhds (hO.mem_nhds hyO))
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hnhds
  have hxM : x ∈ C.zeroDomainCuspCoreInteriorComplement :=
    (BoundaryStageChain.isClosed_M₁ C).frontier_subset hxf
  refine mem_relInterior_iff.mpr ⟨hxM, U, hU, hxU, ?_⟩
  rintro z ⟨hzU, hzM⟩
  have hzX : z ∈ Bs.source 2 := (hUsub hzU).1
  have hzB : C.stageMap 2 z ∈ Bs.base 2 := Bs.image_eq 2 ▸ mem_image_of_mem _ hzX
  exact ⟨hzX, hOK ⟨(hUsub hzU).2, hzB⟩, z, ⟨hzM, hzX⟩, rfl⟩

end BoundarySlimCut

theorem boundaryBlock_original_eq_zero
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (i : Fin P.cusp.count) {p : W.Carrier} (hp : rd ≤ Bscale.rho p) :
    boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i
      (boundaryOriginalMap P M Bscale F p) = 0 := by
  change boundaryOriginalMap P M Bscale F p (Sum.inr i) = 0
  rw [boundaryOriginalMap_boundary_block,
    BoundarySupplyCore.block_eq_zero_of_le_rho hcusp hrd hprem i hp, map_zero]

theorem zeroBlock_original_of_notMem
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) {y : W.Carrier}
    (hy : ¬ ∃ x : W.pieceInterior ⊤, x.val = y) :
    zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k
      (boundaryOriginalMap P M Bscale F y) = 0 := by
  change intSlotW M Bscale F (zeroTag (M := M) (Bscale := Bscale) (F := F) k) y = 0
  change Subtype.val.extend
    (fun x : W.pieceInterior ⊤ => interiorMapOn M Bscale F x
      (zeroTag (M := M) (Bscale := Bscale) (F := F) k)) 0 y = 0
  rw [Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => hy ⟨x, hx⟩)]
  rfl

end P01cFinal

theorem M₁_inter_open {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
    {bcut bder κ : ℝ} {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}
    (Zd : BoundaryZeroDefining C) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    {U : Set W.Carrier} (hU : IsOpen U) (hZ : ∀ j, j ≠ k → Disjoint U (C.actualZeroDomain j))
    (hcusp : Disjoint U C.cuspCores) :
    C.zeroDomainCuspCoreInteriorComplement ∩ U = {p | 0 ≤ Zd.defFn k p} ∩ U := by
  have hA : ((⋃ j, C.actualZeroDomain j) ∪ C.cuspCores) ∩ U =
      C.actualZeroDomain k ∩ U := by
    ext p
    constructor
    · rintro ⟨hp | hp, hpU⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
        by_cases hjk : j = k
        · exact ⟨hjk ▸ hj, hpU⟩
        · exact absurd hj (Set.disjoint_left.mp (hZ j hjk) hpU)
      · exact absurd hp (Set.disjoint_left.mp hcusp hpU)
    · rintro ⟨hp, hpU⟩
      exact ⟨Or.inl (mem_iUnion.mpr ⟨k, hp⟩), hpU⟩
  have hint : interior ((⋃ j, C.actualZeroDomain j) ∪ C.cuspCores) ∩ U =
      interior (C.actualZeroDomain k) ∩ U := by
    rw [← hU.interior_eq, ← interior_inter, hA, interior_inter, hU.interior_eq]
  ext p
  constructor
  · rintro ⟨hpM, hpU⟩
    refine ⟨?_, hpU⟩
    by_contra hneg
    have hlt : Zd.defFn k p < 0 := lt_of_not_ge hneg
    have hpi : p ∈ interior (C.actualZeroDomain k) := by
      rw [BoundaryZeroDomains.interior_actualZeroDomain (C := C) (M := M) (Bscale := Bscale) (F := F) Zd k]
      exact hlt
    exact hpM (hint.symm.subset ⟨hpi, hpU⟩).1
  · rintro ⟨hp0, hpU⟩
    refine ⟨?_, hpU⟩
    intro hpi
    have hpi0 : p ∈ interior (C.actualZeroDomain k) := (hint.subset ⟨hpi, hpU⟩).1
    have hlt : Zd.defFn k p < 0 := by
      rwa [BoundaryZeroDomains.interior_actualZeroDomain (C := C) (M := M) (Bscale := Bscale) (F := F) Zd k] at hpi0
    have hp0' : 0 ≤ Zd.defFn k p := hp0
    linarith

section P01cHelpers

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ}

namespace BoundaryStageChainWithBounds

theorem frontier_circle_cbase {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}
    {dec : BoundaryDecompositionSourceBufferedFive C}
    {zc : BoundaryZeroCuspExitOfBufferedDecomposition C dec}
    (G : BoundaryStageGeometryOfBufferedDecomposition zc)
    (hS : IsCompact (Subtype.val ⁻¹' G.cut.C₁ : Set G.cut.circleBaseOpen))
    {c' : G.cut.circleBaseOpen}
    (hc : c' ∈ frontier (Subtype.val ⁻¹' G.cut.C₁ : Set G.cut.circleBaseOpen)) :
    c'.1 ∈ G.cut.C₁ ∧ G.ιcircle c'.1 ∈ C.stageMap 0 '' dec.slim.remainder ∧
      G.ιcircle c'.1 ∉ relInterior (dec.bases.base 0)
        (C.stageMap 0 '' dec.slim.remainder) := by
  have hcS : c' ∈ (Subtype.val ⁻¹' G.cut.C₁ : Set G.cut.circleBaseOpen) :=
    hS.isClosed.frontier_subset hc
  have hmem : G.ιcircle c'.1 ∈ C.stageMap 0 '' dec.slim.remainder := by
    rw [← G.cut_C₁]
    exact ⟨c'.1, hcS, rfl⟩
  refine ⟨hcS, hmem, fun hri => ?_⟩
  obtain ⟨y', hy', hy'v⟩ := hri
  have hrange : ∀ b : G.circle.Base, G.ιcircle b ∈ dec.bases.base 0 := fun b =>
    G.circle_range ⟨b, rfl⟩
  let e : G.circle.Base → dec.bases.base 0 := fun b => ⟨G.ιcircle b, hrange b⟩
  have he : Continuous e := G.circle_ident.emb.continuous.subtype_mk _
  have hopen : IsOpen (e ⁻¹' interior (Subtype.val ⁻¹' (C.stageMap 0 ''
      dec.slim.remainder) : Set (dec.bases.base 0))) := isOpen_interior.preimage he
  have hcmem : c'.1 ∈ e ⁻¹' interior (Subtype.val ⁻¹' (C.stageMap 0 ''
      dec.slim.remainder) : Set (dec.bases.base 0)) := by
    have : e c'.1 = y' := Subtype.ext hy'v.symm
    rw [mem_preimage, this]
    exact hy'
  have hsub : e ⁻¹' interior (Subtype.val ⁻¹' (C.stageMap 0 ''
      dec.slim.remainder) : Set (dec.bases.base 0)) ⊆ G.cut.C₁ := by
    intro b hb
    have h1 : e b ∈ (Subtype.val ⁻¹' (C.stageMap 0 '' dec.slim.remainder) :
        Set (dec.bases.base 0)) := interior_subset hb
    have h2 : G.ιcircle b ∈ G.ιcircle '' G.cut.C₁ := by
      rw [G.cut_C₁]
      exact h1
    obtain ⟨b', hb', hbb⟩ := h2
    rw [← G.circle_ident.emb.injective hbb]
    exact hb'
  have hnhds : (Subtype.val ⁻¹' G.cut.C₁ : Set G.cut.circleBaseOpen) ∈ 𝓝 c' := by
    refine Filter.mem_of_superset ((hopen.preimage continuous_subtype_val).mem_nhds hcmem) ?_
    intro b hb
    exact hsub hb
  exact hc.2 (mem_interior_iff_mem_nhds.2 hnhds)

end BoundaryStageChainWithBounds

namespace BoundarySupplyCore

theorem boundaryOriginalMap_smooth (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (he : e ≤ 1 / 10) (htr : boundaryTransportBall M Bscale β Δ V b)
    (hzt : boundaryTransportZeroBallMetrics M F) :
    ContMDiff W.model 𝓘(ℝ, BA) ∞ (boundaryOriginalMap P M Bscale F) :=
  Collapse.boundaryOriginalMap_smooth P.toBoundaryCollar (interiorMapW M Bscale F)
    (contMDiff_interiorMapW hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he htr hzt)

end BoundarySupplyCore

namespace BoundarySupply

theorem zeroBlock_original_eq_zero (hT : 0 < T) (he : e < 1 / 40)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) {y : W.Carrier}
    (hy : 20 * zeroRadius M Bscale F k / T < Bscale.rho y) :
    zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k
      (boundaryOriginalMap P M Bscale F y) = 0 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  by_cases hyr : ∃ x : W.pieceInterior ⊤, x.val = y
  · obtain ⟨x, rfl⟩ := hyr
    change intSlotW M Bscale F (zeroTag (M := M) (Bscale := Bscale) (F := F) k) x.val = 0
    change Subtype.val.extend
      (fun x : W.pieceInterior ⊤ => interiorMapOn M Bscale F x
        (zeroTag (M := M) (Bscale := Bscale) (F := F) k)) 0 x.val = 0
    rw [Subtype.val_injective.extend_apply, BoundarySupplyCore.interiorMapOn_eq_cgpGlobalMap]
    exact globalBlockMap_zeroBlock_eq_zero_of_radius_div_lt_rho
      F.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn
      hT he k hy
  · exact zeroBlock_original_of_notMem k hyr

end BoundarySupply

namespace BoundaryAugmentedPlaneModel

theorem stageRadius_cmp {Γ : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}
    (st : Fin 3) (hsg : 0 ≤ Sg st) {x : BA} (hx : x ∈ Φ.stageCloud st)
    {q : W.pieceInterior ⊤} (hq : Φ.stageProj st (Φ.stageMap q.val) = x) :
    3 / 5 * (Sg st * Bscale.rho q) ≤ DP.stageRadius st (Sg st) x ∧
      DP.stageRadius st (Sg st) x ≤ 5 / 3 * (Sg st * Bscale.rho q) := by
  have key : 3 / 5 * Bscale.rho q ≤ Bscale.rho (DP.stageSel st x) ∧
      Bscale.rho (DP.stageSel st x) ≤ 5 / 3 * Bscale.rho q := by
    fin_cases st
    · exact BoundaryStageReferences.rsel_cmp DP.circle DP.circle_spec _ hx hq
    · exact BoundaryStageReferences.rsel_cmp DP.edge DP.edge_spec _ hx hq
    · exact BoundaryStageReferences.rsel_cmp DP.slim DP.slim_spec _ hx hq
  unfold AugmentedData.stageRadius
  have h1 := mul_le_mul_of_nonneg_left key.1 hsg
  have h2 := mul_le_mul_of_nonneg_left key.2 hsg
  constructor
  · linarith only [h1]
  · linarith only [h2]

end BoundaryAugmentedPlaneModel

namespace BoundaryStageReferences

variable {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
  {row : W.pieceInterior ⊤ → Fin P.cusp.count → E →L[ℝ] ℝ}
  (R : References P M Bscale F Φ st E eta row)

theorem contributor_boundary_zero_slot
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hslot : ∀ a v (i : Fin P.cusp.count), R.planes.prune a v (Sum.inr i) = v (Sum.inr i))
    {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΛC : Λ * boundaryStageDomain Δ st ≤ 1 / 2)
    {y : BA} (hy : y ∈ Φ.stageCloud st)
    (hρ : 3 * rd ≤ Bscale.rho (R.planes.pre ⟨y, hy⟩).val) (i : Fin P.cusp.count) :
    boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i y = 0 ∧
      R.planes.plane y ≤ LinearMap.ker ((boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i :
        BA →L[ℝ] WithLp 2 (ℝ² × ℝ)) : BA →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  have hpre := R.pre_spec ⟨y, hy⟩
  refine ⟨?_, plane_le_ker_boundaryBlock_of_notMem_slot R hslot hy fun hi => ?_⟩
  · have hy' : y = Φ.stageProj st (boundaryOriginalMap P M Bscale F (R.planes.pre ⟨y, hy⟩).val) := by
      rw [← hmap]
      exact hpre.1.symm
    have hb := BoundarySupplyCore.block_eq_zero_of_le_rho hcusp hrd hprem i
      (show rd ≤ Bscale.rho (R.planes.pre ⟨y, hy⟩).val by linarith)
    rw [hy']
    change Φ.stageProj st (boundaryOriginalMap P M Bscale F _) (Sum.inr i) = 0
    rw [Slots.stageProj_inr, boundaryOriginalMap_boundary_block, hb, map_zero]
  · have hmeet := (BoundaryCollar.mem_boundarySupportList_iff_edist
      (P := P.toBoundaryCollar)).mp hi
    have h2 := BoundarySupplyCore.rho_lt_two_of_meets hcusp hrd hprem hΛ hΛC hmeet
    have h3 := BoundarySupplyCore.rho_le_of_dist_lt hΛ hΛC hpre.2
    linarith

theorem pre_ge_rsel {Γ sg eg : ℝ} (hR : BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg)
    (x₀ : W.pieceInterior ⊤) {y : BA} (hy : y ∈ Φ.stageCloud st) :
    3 / 5 * Bscale.rho (R.planes.rsel x₀ y).val ≤ Bscale.rho (R.planes.pre ⟨y, hy⟩).val := by
  have h := rsel_cmp R hR x₀ hy (R.pre_spec ⟨y, hy⟩).1
  linarith [h.2]

end BoundaryStageReferences

end P01cHelpers

section ZeroDefHeight

variable {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

theorem surjective_zeroDefFn_height_of_plane
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj) {Bs : Bases C.toChain}
    (Z : BoundaryZeroDomains C.toChain Bs) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    {p : W.Carrier} (hp : p ∈ Bs.edgeParent) (hT : C.toChain.heightRatio p = 4 * Δ)
    (hpk : p ∈ C.toChain.actualZeroFace k)
    (V : Submodule ℝ (TangentSpace W.model p)) (hV : Module.finrank ℝ V = 2)
    (hFP : ∀ w ∈ V, mvfderiv W.model (Z.defFn k) p w = 0)
    (hfP : ∀ w ∈ V, mvfderiv W.model (C.toChain.stageMap 1) p w = 0) :
    Surjective fun v : TangentSpace W.model p =>
      (mvfderiv W.model (Z.defFn k) p v, mvfderiv W.model C.toChain.heightRatio p v) := by
  have h0 : Z.defFn k p = 0 := by
    rw [Z.face_eq k] at hpk
    exact hpk
  have hFn : mvfderiv W.model (Z.defFn k) p ≠ 0 := by
    intro h
    apply Z.defFn_regular k p h0
    ext v
    have h1 := congrArg (fun L => L v) h
    exact h1
  exact CornerIndependence.surjective_faceFun_height_of_plane (C := C) hp hT (Z.defFn k) hFn
    V hV hFP hfP

theorem surjective_zeroDefFn_height_of_disk
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj) {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) {p : W.Carrier} (hp : p ∈ Bs.source 1)
    (hT : C.toChain.heightRatio p = 4 * Δ)
    (hdisk : Bs.fibre 1 (C.toChain.stageMap 1 p) ⊆ C.toChain.actualZeroFace k) :
    Surjective fun v : TangentSpace W.model p =>
      (mvfderiv W.model (Z.defFn k) p v, mvfderiv W.model C.toChain.heightRatio p v) := by
  obtain ⟨V, hV, hfP, hGP⟩ := CornerDiskPlane.exists_edgeDiskPlane (C := C) WF hp
  have hzero : ∀ q ∈ Bs.fibre 1 (C.toChain.stageMap 1 p), Z.defFn k q = 0 := fun q hq => by
    have h := hdisk hq
    rw [Z.face_eq k] at h
    exact h
  have hpk : p ∈ C.toChain.actualZeroFace k := hdisk ⟨hp, rfl⟩
  have hFP := hGP (Z.defFn k) ((Z.defFn_smooth k p).mdifferentiableAt (by simp))
    fun q hq => by rw [hzero q hq, hzero p ⟨hp, rfl⟩]
  exact surjective_zeroDefFn_height_of_plane C Z k (Bs.source_one_subset_edgeParent hp)
    hT hpk V hV hFP hfP

end BoundaryStageChainWithBounds

end ZeroDefHeight

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
