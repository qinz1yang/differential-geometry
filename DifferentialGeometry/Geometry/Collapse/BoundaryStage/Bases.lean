module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.ChainExtension
public import DifferentialGeometry.Geometry.Metric.CloudManifold

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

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
  {D : AugmentedData P M Bscale F Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace Chain

def nativeStageMap (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) (st : Fin 3) :
    W.Carrier → BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count) :=
  fun p => Φ.stageProj st (C.stage st.succ p)

theorem nativeStageMap_two (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) :
    C.nativeStageMap 2 = C.stageMap 2 := by
  have hstage : C.stage (2 : Fin 3).succ = C.E := rfl
  exact congrArg
    (fun f : W.Carrier → BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
        (Fin P.cusp.count) => fun p => Φ.stageProj 2 (f p))
    hstage

def stageRank (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) (st : Fin 3)
    (p : W.Carrier) : ℕ :=
  Module.finrank ℝ (LinearMap.range
    ((mvfderiv W.model (C.stageMap st) p :
        TangentSpace W.model p →L[ℝ]
          BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
            (Fin P.cusp.count)) :
      TangentSpace W.model p →ₗ[ℝ]
        BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
          (Fin P.cusp.count)))

def edgePairRank (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) (p : W.Carrier) : ℕ :=
  Module.finrank ℝ (LinearMap.range
    ((mvfderiv W.model (fun q => (C.stageMap 1 q, C.heightRatio q)) p :
        TangentSpace W.model p →L[ℝ]
          BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
            (Fin P.cusp.count) × ℝ) :
      TangentSpace W.model p →ₗ[ℝ]
        BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
          (Fin P.cusp.count) × ℝ))

end Chain

structure BasesCore (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) : Type where
  source : Fin 3 → Set W.Carrier
  isOpen_source : ∀ st, st ≠ 1 → IsOpen (source st)
  base : Fin 3 → Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
    (Fin P.cusp.count))
  image_eq : ∀ st, C.stageMap st '' source st = base st
  circle_source_eq : source 0 = C.stageMap 0 ⁻¹' base 0
  edge_source_eq : source 1 = C.stageMap 1 ⁻¹' base 1 ∩ {p | C.heightRatio p ≤ 4 * Δ}
  slim_source_eq : source 2 = C.stageMap 2 ⁻¹' base 2
  circle_original_subset :
    letI := inducedMetricSpace M.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ stageCentres M Bscale F 0,
      dist q j < 200 * Bscale.rho j →
      ‖circleEta M Bscale F j q‖ ≤ 7 / 2 → q.val ∈ source 0
  edge_original_subset :
    letI := inducedMetricSpace M.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ stageCentres M Bscale F 1,
      dist q j < 100 * Δ * Bscale.rho j →
      |edgeEta M Bscale F j q| ≤ 7 / 2 * Δ → edgeHeightRaw M Bscale F q ≤ 7 / 2 * Δ →
        q.val ∈ interior (source 1)
  slim_original_subset :
    letI := inducedMetricSpace M.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ stageCentres M Bscale F 2,
      dist q j < 1000000 * Δ * Bscale.rho j →
      |slimEta M Bscale F j q| ≤ 350000 * Δ → q.val ∈ source 2
  edge_entry :
    letI := inducedMetricSpace M.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ stageCentres M Bscale F 1,
      dist q j < 100 * Δ * Bscale.rho j → |edgeEta M Bscale F j q| ≤ 7 / 2 * Δ →
      edgeHeightRaw M Bscale F q < 5 * Δ → C.heightRatio q.val ≤ 4 * Δ → q.val ∈ source 1
  heightRatio_continuous : Continuous C.heightRatio
  circle_localization :
    letI := inducedMetricSpace M.metric
    ∀ p ∈ source 0, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ stageCentres M Bscale F 0,
      dist q j < 200 * Bscale.rho j ∧ ‖circleEta M Bscale F j q‖ < 401 / 100
  edge_localization :
    letI := inducedMetricSpace M.metric
    ∀ p ∈ source 1, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ stageCentres M Bscale F 1,
      dist q j < 100 * Δ * Bscale.rho j ∧ |edgeEta M Bscale F j q| < 401 / 100 * Δ ∧
        edgeHeightRaw M Bscale F q < 401 / 100 * Δ
  slim_localization :
    letI := inducedMetricSpace M.metric
    ∀ p ∈ source 2, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ stageCentres M Bscale F 2,
      dist q j < 1000000 * Δ * Bscale.rho j ∧ |slimEta M Bscale F j q| < 401 / 100 * (10 ^ 5 * Δ)
  proper : ∀ st, ∀ Kc ⊆ base st, IsCompact Kc → IsCompact (source st ∩ C.stageMap st ⁻¹' Kc)
  rank_eq : ∀ st, ∀ p ∈ source st, Module.finrank ℝ (LinearMap.range
    ((mvfderiv W.model (C.stageMap st) p :
        TangentSpace W.model p →L[ℝ]
          BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
            (Fin P.cusp.count)) :
      TangentSpace W.model p →ₗ[ℝ]
        BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
          (Fin P.cusp.count))) = gafStageDim st
  inactive_empty : ∀ st (hc : Φ.stageCore st = ∅) (he : Φ.stageEnlargement st = ∅),
    C.slot st = .inactive hc he → source st = ∅ ∧ base st = ∅

structure LaterSplit (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (source : Fin 3 → Set W.Carrier)
    (base : Fin 3 → Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count))) : Type where
  nativeBase : Fin 3 → Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
    (Fin P.cusp.count))
  later : Fin 3 → BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count) →
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count)
  native_image_eq : ∀ st, C.nativeStageMap st '' source st = nativeBase st
  base_eq : ∀ st, base st = later st '' nativeBase st
  stageMap_eq_later_nativeStageMap : ∀ st p, C.stageMap st p = later st (C.nativeStageMap st p)
  later_last : later 2 = id
  later_isEmbedding : ∀ st, IsEmbedding (fun x : nativeBase st => later st x)
  later_contDiffAt : ∀ st, ∀ y ∈ nativeBase st, ContDiffAt ℝ ∞ (later st) y
  later_retains : ∀ st (m : MarkerIdx (M := M) (Bscale := Bscale) (F := F)),
    markerStage (M := M) (Bscale := Bscale) (F := F) m = st →
    ∀ x : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
        (Fin P.cusp.count),
      later st x (Sum.inl (markerTag (M := M) (Bscale := Bscale) (F := F) m)) =
        x (Sum.inl (markerTag (M := M) (Bscale := Bscale) (F := F) m))

structure EdgeParent (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (source : Fin 3 → Set W.Carrier)
    (base : Fin 3 → Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count))) : Type where
  edgeParent : Set W.Carrier
  isOpen_edgeParent : IsOpen edgeParent
  edgeParent_cut : source 1 = edgeParent ∩ {p | C.heightRatio p ≤ 4 * Δ}
  edgeParent_subset : edgeParent ⊆ C.stageMap 1 ⁻¹' base 1
  edgeParent_smooth : ∀ p ∈ edgeParent,
    ContMDiffAt W.model 𝓘(ℝ, BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
        (Fin P.cusp.count)) ∞ (C.stageMap 1) p ∧
      ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ C.heightRatio p
  edgeParent_rank : ∀ p ∈ edgeParent, C.stageRank 1 p = 1
  edgeParent_rank_two : ∀ p ∈ edgeParent, C.heightRatio p = 4 * Δ → C.edgePairRank p = 2

structure Bases (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) : Type
    extends BasesCore C where
  split : LaterSplit C source base
  parent : EdgeParent C source base

namespace Bases

variable {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} (Bs : Bases C)

abbrev nativeBase : Fin 3 → Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
    (Fin P.cusp.count)) :=
  Bs.split.nativeBase

abbrev later : Fin 3 → BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count) →
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) :=
  Bs.split.later

abbrev edgeParent : Set W.Carrier :=
  Bs.parent.edgeParent

def fibre (st : Fin 3) (y : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
    (Fin P.cusp.count)) : Set W.Carrier :=
  Bs.source st ∩ C.stageMap st ⁻¹' {y}

theorem base_two_eq_nativeBase : Bs.base 2 = Bs.nativeBase 2 := by
  rw [Bs.split.base_eq, Bs.split.later_last, image_id]

theorem later_injOn (st : Fin 3) : InjOn (Bs.later st) (Bs.nativeBase st) := by
  intro x hx y hy hxy
  have h := (Bs.split.later_isEmbedding st).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy
  exact congrArg Subtype.val h

theorem image_later_native (st : Fin 3) :
    Bs.later st '' (C.nativeStageMap st '' Bs.source st) = Bs.base st := by
  rw [Bs.split.native_image_eq, Bs.split.base_eq]

theorem source_one_subset_edgeParent : Bs.source 1 ⊆ Bs.edgeParent := by
  rw [Bs.parent.edgeParent_cut]
  exact inter_subset_left

end Bases

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
