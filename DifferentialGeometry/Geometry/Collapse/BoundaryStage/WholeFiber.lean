module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Chain
public import DifferentialGeometry.Geometry.Metric.CloudManifold
public import DifferentialGeometry.Topology.Fibration.LocalProductChart
public import DifferentialGeometry.Topology.Manifold.OneManifold.Embedding

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Boundary.connectedSpace_pieceInterior_top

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

namespace Slots

theorem stageTagsAug_zero (h0 : Φ.stageTags 0 = Finset.univ) :
    Φ.stageTagsAug 0 = Finset.univ := by
  unfold stageTagsAug
  rw [h0]
  ext x
  rcases x with x | i <;> simp

theorem stageProj_zero (h0 : Φ.stageTags 0 = Finset.univ) :
    Φ.stageProj 0 =
      ContinuousLinearMap.id ℝ
        (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
          (Fin P.cusp.count)) := by
  unfold stageProj
  rw [stageTagsAug_zero h0]
  exact DifferentialGeometry.Geometry.Metric.blockRestrict_univ

end Slots

namespace Chain

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)

theorem stageMap_zero_eq_E (h0 : Φ.stageTags 0 = Finset.univ) (p : W.Carrier) :
    C.stageMap 0 p = C.E p := by
  change Φ.stageProj 0 (C.E p) = C.E p
  rw [Slots.stageProj_zero (M := M) (Bscale := Bscale) (F := F) (P := P) h0]
  rfl

def zeroMarker (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) (p : W.Carrier) : ℝ :=
  (C.E p (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).snd

def zeroCoord (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) (p : W.Carrier) : ℝ :=
  ((C.E p (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).fst : ℝ²) 0

def actualZeroDomain (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) : Set W.Carrier :=
  (letI := inducedMetricSpace M.metric
   Subtype.val '' ball k.1 (35 / 100 * zeroRadius M Bscale F k)) ∪
  {p | 9 / 10 * zeroRadius M Bscale F k ≤ C.zeroMarker k p ∧
    C.zeroCoord k p ≤ 2 / 5 * C.zeroMarker k p}

def actualZeroFace (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) : Set W.Carrier :=
  {p | 9 / 10 * zeroRadius M Bscale F k ≤ C.zeroMarker k p ∧
    C.zeroCoord k p = 2 / 5 * C.zeroMarker k p}

def zeroBall (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) : Set W.Carrier :=
  riemannianBallOf g k.1.val (zeroRadius M Bscale F k)

def zeroDomainCuspCoreInteriorComplement : Set W.Carrier :=
  (interior ((⋃ k, C.actualZeroDomain k) ∪ C.cuspCores))ᶜ

end Chain

def zeroRatio
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (z : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count)) : ℝ :=
  ((z (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).fst : ℝ²) 0 /
    (z (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).snd - 2 / 5

theorem contDiffOn_zeroRatio
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) :
    ContDiffOn ℝ ∞ (zeroRatio (P := P) M Bscale F k)
      {z | (z (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).snd ≠ 0} := by
  have hu : ContDiff ℝ ∞ fun z : BoundaryAmbient
      (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) =>
      ((z (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).fst : ℝ²) 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff.comp
      (blockVectorCLM (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
        Fin P.cusp.count => ℝ²)
        (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).contDiff
  have hv : ContDiff ℝ ∞ fun z : BoundaryAmbient
      (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) =>
      (z (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).snd :=
    (blockMarkerCLM (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
      Fin P.cusp.count => ℝ²)
      (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).contDiff
  exact (hu.contDiffOn.div hv.contDiffOn fun z hz => hz).sub contDiffOn_const

namespace Chain

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)

theorem zeroRatio_comp (h0 : Φ.stageTags 0 = Finset.univ)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) (p : W.Carrier) :
    zeroRatio (P := P) M Bscale F k (C.stageMap 0 p) =
      C.zeroCoord k p / C.zeroMarker k p - 2 / 5 := by
  rw [C.stageMap_zero_eq_E h0]
  rfl

theorem blockMarker_comp (h0 : Φ.stageTags 0 = Finset.univ)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) (p : W.Carrier) :
    blockMarkerCLM (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
        Fin P.cusp.count => ℝ²)
      (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k)) (C.stageMap 0 p) =
      C.zeroMarker k p := by
  rw [C.stageMap_zero_eq_E h0]
  rfl

end Chain

open _root_.Topology
open DifferentialGeometry.Topology

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ}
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

section
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}

structure BoundaryZeroDefining (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) : Type where
  defFn : ZeroIdx (M := M) (Bscale := Bscale) (F := F) → W.Carrier → ℝ
  defFn_smooth : ∀ k, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (defFn k)
  defFn_regular : ∀ k p, defFn k p = 0 → mfderiv W.model 𝓘(ℝ, ℝ) (defFn k) p ≠ 0
  domain_eq : ∀ k, C.actualZeroDomain k = {p | defFn k p ≤ 0}
  face_eq : ∀ k, C.actualZeroFace k = {p | defFn k p = 0}
  frontier_eq : ∀ k, frontier (C.actualZeroDomain k) = C.actualZeroFace k
  ratio_near : ∀ k, ∃ O : Set W.Carrier, IsOpen O ∧ C.actualZeroFace k ⊆ O ∧
    ∀ p ∈ O, 99 / 100 * zeroRadius M Bscale F k < C.zeroMarker k p ∧
      defFn k p = C.zeroCoord k p / C.zeroMarker k p - 2 / 5
  transport : ∀ k, ∃ Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier,
    Ψ '' (Subtype.val '' {q | zeroRadial M Bscale F k q ≤ 2 / 5}) = C.actualZeroDomain k ∧
      Ψ '' (Subtype.val '' {q | zeroRadial M Bscale F k q = 2 / 5}) = C.actualZeroFace k

structure BoundaryZeroDomains (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (Bs : Bases C) : Type extends BoundaryZeroDefining C where
  domain_subset_ball : ∀ k, C.actualZeroDomain k ⊆
    riemannianBallOf g k.1.val (zeroRadius M Bscale F k)
  zero_cover : ∀ k (q : W.pieceInterior ⊤),
    (letI := inducedMetricSpace M.metric; dist q k.1) < 38 / 100 * zeroRadius M Bscale F k →
      q.val ∈ interior (C.actualZeroDomain k)
  isCompact_domain : ∀ k, IsCompact (C.actualZeroDomain k)
  pairwise_disjoint : Pairwise (Disjoint on C.actualZeroDomain)
  face_param : ∀ k,
    (∃ e : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → W.Carrier,
        IsSmoothEmbedding (𝓡 2) W.model ∞ e ∧ range e = C.actualZeroFace k) ∨
      ∃ e : Circle × Circle → W.Carrier, IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) W.model ∞ e ∧
        range e = C.actualZeroFace k
  face_saturated : ∀ st : Fin 3, st ≠ 1 → ∀ p ∈ Bs.source st, ∀ q ∈ Bs.source st,
    C.stageMap st q = C.stageMap st p →
    p ∉ interior ((⋃ k, C.actualZeroDomain k) ∪ C.cuspCores) →
    q ∉ interior ((⋃ k, C.actualZeroDomain k) ∪ C.cuspCores)

namespace BoundaryZeroDomains

variable {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
  (Z : Collapse.BoundaryStage.BoundaryZeroDomains C Bs)

include Z in
theorem nonempty_frontier_homeomorph (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) :
    Nonempty (frontier (C.actualZeroDomain k) ≃ₜ Metric.sphere (0 : E3) 1) ∨
      Nonempty (frontier (C.actualZeroDomain k) ≃ₜ Circle × Circle) := by
  rcases Collapse.BoundaryStage.BoundaryZeroDomains.face_param Z k with ⟨e, he, hr⟩ | ⟨e, he, hr⟩
  · exact Or.inl ⟨(Homeomorph.setCongr (Z.frontier_eq k)).trans
      (((he.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)).symm.trans
        Homeomorph.ulift)⟩
  · exact Or.inr ⟨(Homeomorph.setCongr (Z.frontier_eq k)).trans
      ((he.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)).symm⟩

end BoundaryZeroDomains

end

section
open DifferentialGeometry.Topology.Handle

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc

namespace Chain

variable (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)

theorem edgeData_eq_of_stageMap_zero_eq (h0 : Φ.stageTags 0 = Finset.univ) {p q : W.Carrier}
    (h : C.stageMap 0 q = C.stageMap 0 p) :
    C.stageMap 1 q = C.stageMap 1 p ∧ C.heightRatio q = C.heightRatio p := by
  have hE : C.E q = C.E p := by
    rw [← C.stageMap_zero_eq_E h0, ← C.stageMap_zero_eq_E h0]
    exact h
  refine ⟨?_, ?_⟩
  · change Φ.stageProj 1 (C.E q) = Φ.stageProj 1 (C.E p)
    rw [hE]
  · change heightCoord M Bscale F P (C.E q) / scaleMarker M Bscale F P (C.E q) =
      heightCoord M Bscale F P (C.E p) / scaleMarker M Bscale F P (C.E p)
    rw [hE]

end Chain

structure BoundarySmoothWholeFiberSpec (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (Bs : Bases C) : Prop where
  circle_chart : ∀ y ∈ Bs.base 0, SmoothProductChartAt W.model (𝓡 1) (F := Circle) 2
    (C.stageMap 0) (Bs.source 0) (Bs.base 0) y
  slim_chart : ∀ y ∈ Bs.base 2,
    SmoothProductChartAt W.model (𝓡 2) (F := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0}) 1
        (C.stageMap 2) (Bs.source 2) (Bs.base 2) y ∨
      SmoothProductChartAt W.model ((𝓡 1).prod (𝓡 1)) (F := Circle × Circle) 1
        (C.stageMap 2) (Bs.source 2) (Bs.base 2) y
  edge_chart : ∀ y ∈ Bs.base 1, SmoothDiskChartAt W.model 1 (C.stageMap 1) C.heightRatio
    (4 * Δ) (Bs.source 1) (Bs.base 1) y
  source_buffered : ∀ st, Bs.source st ⊆ {p | ENNReal.ofReal 5 < distanceToBoundary W g p}

namespace BoundarySmoothWholeFiberSpec

variable {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
  (WF : BoundarySmoothWholeFiberSpec C Bs)
include WF

theorem circle_fibre : ∀ y ∈ Bs.base 0, Nonempty (Bs.fibre 0 y ≃ₜ Circle) :=
  fun y hy => (WF.circle_chart y hy).nonempty_fibre_homeomorph

theorem slim_fibre : ∀ y ∈ Bs.base 2,
    Nonempty (Bs.fibre 2 y ≃ₜ Metric.sphere (0 : E3) 1) ∨
      Nonempty (Bs.fibre 2 y ≃ₜ Circle × Circle) := by
  intro y hy
  rcases WF.slim_chart y hy with h | h
  · obtain ⟨e⟩ := h.nonempty_fibre_homeomorph
    exact Or.inl ⟨e.trans Homeomorph.ulift⟩
  · exact Or.inr h.nonempty_fibre_homeomorph

theorem edge_fibre : ∀ y ∈ Bs.base 1, ∃ ed : Bs.fibre 1 y ≃ₜ ClosedCell 2,
    Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) =
      Bs.fibre 1 y ∩ {p | C.heightRatio p = 4 * Δ} :=
  fun y hy => (WF.edge_chart y hy).fibre_disk_rim

omit WF in
theorem circleFibre_subset_rim (h0 : Φ.stageTags 0 = Finset.univ)
    {y : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count)} (hy : y ∈ Bs.base 1)
    {p : W.Carrier} (hp : p ∈ Bs.fibre 1 y) (hT : C.heightRatio p = 4 * Δ) :
    Bs.fibre 0 (C.stageMap 0 p) ⊆ Bs.fibre 1 y ∩ {q | C.heightRatio q = 4 * Δ} := by
  intro q hq
  have hpy : C.stageMap 1 p = y := hp.2
  have hqp : C.stageMap 0 q = C.stageMap 0 p := hq.2
  obtain ⟨h1, h2⟩ := C.edgeData_eq_of_stageMap_zero_eq h0 hqp
  have hqy : C.stageMap 1 q = y := h1.trans hpy
  have hqT : C.heightRatio q = 4 * Δ := h2.trans hT
  refine ⟨⟨?_, hqy⟩, hqT⟩
  rw [Bs.edge_source_eq]
  exact ⟨by rw [mem_preimage, hqy]; exact hy, le_of_eq hqT⟩

theorem rim_eq_circleFibre_of_mem_source (h0 : Φ.stageTags 0 = Finset.univ)
    {y : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count)} (hy : y ∈ Bs.base 1)
    {p : W.Carrier} (hp : p ∈ Bs.fibre 1 y) (hT : C.heightRatio p = 4 * Δ)
    (h0p : p ∈ Bs.source 0) :
    Bs.fibre 1 y ∩ {q | C.heightRatio q = 4 * Δ} = Bs.fibre 0 (C.stageMap 0 p) := by
  have hb0 : C.stageMap 0 p ∈ Bs.base 0 := by
    rw [← Bs.image_eq 0]
    exact mem_image_of_mem _ h0p
  obtain ⟨ec⟩ := WF.circle_fibre _ hb0
  obtain ⟨ed, hed⟩ := WF.edge_fibre y hy
  let f : Circle → W.Carrier := fun z => (ec.symm z).val
  let d : CellBoundary 2 → W.Carrier := fun x => (ed.symm (cellBoundaryInclusion 2 x)).val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp ec.symm.isEmbedding
  have hd : IsEmbedding d := IsEmbedding.subtypeVal.comp
    (ed.symm.isEmbedding.comp ((show Isometry (cellBoundaryInclusion 2) from fun _ _ => rfl).isEmbedding))
  have hrf : range f = Bs.fibre 0 (C.stageMap 0 p) := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact (ec.symm z).2
    · intro hq
      exact ⟨ec ⟨q, hq⟩, by simp [f]⟩
  have hrd : range d = Bs.fibre 1 y ∩ {q | C.heightRatio q = 4 * Δ} := by
    rw [← hed]
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨ed.symm (cellBoundaryInclusion 2 x), ?_, rfl⟩
      change ‖(ed (ed.symm (cellBoundaryInclusion 2 x))).1‖ = 1
      rw [Homeomorph.apply_symm_apply]
      exact x.2
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨(ed u).1, hu⟩, ?_⟩
      change (ed.symm ⟨(ed u).1, _⟩).val = u.val
      have : (⟨(ed u).1, le_of_eq hu⟩ : ClosedCell 2) = ed u := rfl
      rw [this, Homeomorph.symm_apply_apply]
  have hsub : range f ⊆ range d := by
    rw [hrf, hrd]
    exact circleFibre_subset_rim (C := C) (Bs := Bs) h0 hy hp hT
  rw [← hrd, ← hrf]
  exact (DifferentialGeometry.Topology.Manifold.OneManifold.circle_range_eq_cellBoundary_range hf hd hsub).symm

theorem diskRim_of_rim_subset_source (h0 : Φ.stageTags 0 = Finset.univ)
    (hrim : ∀ y ∈ Bs.base 1, ∀ p ∈ Bs.fibre 1 y, C.heightRatio p = 4 * Δ → p ∈ Bs.source 0) :
    ∀ y ∈ Bs.base 1, ∀ p ∈ Bs.fibre 1 y, C.heightRatio p = 4 * Δ → p ∈ Bs.source 0 ∧
      Bs.fibre 1 y ∩ {q | C.heightRatio q = 4 * Δ} = Bs.fibre 0 (C.stageMap 0 p) :=
  fun y hy p hp hT => ⟨hrim y hy p hp hT,
    WF.rim_eq_circleFibre_of_mem_source h0 hy hp hT (hrim y hy p hp hT)⟩

end BoundarySmoothWholeFiberSpec

end

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
