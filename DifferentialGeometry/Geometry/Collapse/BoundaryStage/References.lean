module

public import DifferentialGeometry.Analysis.Calculus.AdjustmentFactorization
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Maps
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspSaturation
public import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockModel
public import DifferentialGeometry.Geometry.Collapse.Fibration.StagePlaneData

@[expose] public section

set_option autoImplicit false

noncomputable section

section SlotsSource

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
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

def isSlimEdgeOrZero
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr _))) => false

def isSlimOrZero
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr _))) => false

def stageTags
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    Fin 3 → Finset (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) :=
  ![Finset.univ,
    Finset.univ.filter fun t => isSlimEdgeOrZero (M := M) (Bscale := Bscale) (F := F) t = true,
    Finset.univ.filter fun t => isSlimOrZero (M := M) (Bscale := Bscale) (F := F) t = true]

theorem mem_stageTags_one
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    {t : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)} :
    t ∈ stageTags M Bscale F 1 ↔ isSlimEdgeOrZero (M := M) (Bscale := Bscale) (F := F) t = true := by
  change t ∈ Finset.univ.filter _ ↔ _
  simp

theorem mem_stageTags_two
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    {t : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)} :
    t ∈ stageTags M Bscale F 2 ↔ isSlimOrZero (M := M) (Bscale := Bscale) (F := F) t = true := by
  change t ∈ Finset.univ.filter _ ↔ _
  simp

theorem stageTags_two_subset_one
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    stageTags M Bscale F 2 ⊆ stageTags M Bscale F 1 := by
  intro t ht
  have ht' := (mem_stageTags_two M Bscale F).mp ht
  refine (mem_stageTags_one M Bscale F).mpr ?_
  rcases t with t | t | t | t | t <;> simp_all [isSlimEdgeOrZero, isSlimOrZero]

structure Slots
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    Type where
  stageTags : Fin 3 → Finset (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
  stageCore : Fin 3 → Set (W.pieceInterior ⊤)
  stageEnlargement : Fin 3 → Set (W.pieceInterior ⊤)
  cutoff : Fin 3 → BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
    (Fin P.cusp.count) → ℝ
  stageMap : W.Carrier → BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
    (Fin P.cusp.count)

namespace Slots

variable {Φ : Slots P M F}

def stageTagsAug (st : Fin 3) :
    Finset (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕ Fin P.cusp.count) :=
  (Φ.stageTags st).disjSum Finset.univ

def stageProj (st : Fin 3) :
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) →L[ℝ]
      BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) :=
  DifferentialGeometry.Geometry.Metric.blockRestrict (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
    Fin P.cusp.count => ℝ²) (Φ.stageTagsAug st)

def stageQ (st : Fin 3) :
    Submodule ℝ (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count)) :=
  LinearMap.range (Φ.stageProj st :
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) →ₗ[ℝ]
      BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count))

def stageCloud (st : Fin 3) :
    Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count)) :=
  (fun p : W.pieceInterior ⊤ => Φ.stageProj st (Φ.stageMap p.val)) '' Φ.stageCore st

def stageCloudEnlarged (st : Fin 3) :
    Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count)) :=
  (fun p : W.pieceInterior ⊤ => Φ.stageProj st (Φ.stageMap p.val)) '' Φ.stageEnlargement st

def adjust (st : Fin 3)
    (a : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) →
      BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count)) :
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) →
      BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) :=
  adjustmentMap (Φ.stageQ st) (fun y => (Φ.stageQ st).starProjection (a y)) (Φ.cutoff st)

theorem adjust_id (st : Fin 3) : Φ.adjust st (fun y => y) = id := by
  funext x
  have h : (Φ.stageQ st).starProjection ((Φ.stageQ st).starProjection x) =
      (Φ.stageQ st).starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _)
  simp [adjust, adjustmentMap, h]

end Slots

end DifferentialGeometry.Geometry.Collapse.BoundaryStage

end SlotsSource

section Host

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

def smallBlockFactor : Fin 3 → ℝ :=
  ![1 / 2, 99 / 100, 99 / 100]

end DifferentialGeometry.Geometry.Collapse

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


def markerCLM (m : MarkerIdx (M := M) (Bscale := Bscale) (F := F)) :
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
      Fin P.cusp.count => ℝ²) (Sum.inl (markerTag (M := M) (Bscale := Bscale) (F := F) m))

def markerBlockCLM (m : MarkerIdx (M := M) (Bscale := Bscale) (F := F)) :
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) →L[ℝ]
      WithLp 2 (ℝ² × ℝ) :=
  blockProjCLM (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
      Fin P.cusp.count => ℝ²) (Sum.inl (markerTag (M := M) (Bscale := Bscale) (F := F) m))

def zeroBlockCLM (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) :
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) →L[ℝ]
      WithLp 2 (ℝ² × ℝ) :=
  blockProjCLM (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
      Fin P.cusp.count => ℝ²) (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))

def scaleCLM :
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
      Fin P.cusp.count => ℝ²) (Sum.inl (scaleTag (M := M) (Bscale := Bscale) (F := F)))

def boundaryBlockCLM (i : Fin P.cusp.count) :
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) →L[ℝ]
      WithLp 2 (ℝ² × ℝ) :=
  blockProjCLM (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
      Fin P.cusp.count => ℝ²) (Sum.inr i)

def boundaryMarkerCLM (i : Fin P.cusp.count) :
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
      Fin P.cusp.count => ℝ²) (Sum.inr i)

structure References
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (Φ : Slots P M F) (st : Fin 3) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E)
    (row : W.pieceInterior ⊤ → Fin P.cusp.count → E →L[ℝ] ℝ) : Type where
  planes : StagePlaneData (W.pieceInterior ⊤)
    (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count))
    E (W.pieceInterior ⊤) (Φ.stageCloud st) (Φ.stageCloudEnlarged st)
  ref_mem : ∀ x, planes.ref x ∈ stageCentres M Bscale F st
  coord_eq : ∀ a ∈ stageCentres M Bscale F st, planes.coord a = eta a
  rpre_spec : ∀ x : Φ.stageCloudEnlarged st,
    Φ.stageProj st (Φ.stageMap (planes.rpre x).val) = x.1
  pre_spec : ∀ x : Φ.stageCloud st,
    Φ.stageProj st (Φ.stageMap (planes.pre x).val) = x.1 ∧
      (letI := inducedMetricSpace M.metric
       dist (planes.pre x) (planes.ref x) < boundaryStageDomain Δ st * Bscale.rho (planes.ref x))
  model_listed : ∀ a ∈ stageCentres M Bscale F st, ∀ i ∈ boundaryList P Bscale (Δ := Δ) st a, ∀ z : E,
    planes.model a z (Sum.inr i) = planeBlockEmbed
      (boundaryModel (P.height i a) (Bscale.rho a) (row a i) (eta a a) z)
  model_unlisted : ∀ a ∈ stageCentres M Bscale F st, ∀ i ∉ boundaryList P Bscale (Δ := Δ) st a, ∀ z : E,
    planes.model a z (Sum.inr i) = 0
  prune_boundary : ∀ a, ∀ v ∈ (augmentedBoundarySubmodule :
    Submodule ℝ (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count))),
    planes.prune a v = v

variable {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
  {row : W.pieceInterior ⊤ → Fin P.cusp.count → E →L[ℝ] ℝ}

structure BoundaryEnhancedPlaneSpecWithComparableRadii
    (R : References P M Bscale F Φ st E eta row) (Γ sg eg : ℝ) : Prop where
  prune_slot : ∀ a v (i : Fin P.cusp.count),
    R.planes.prune a v (Sum.inr i) = v (Sum.inr i)
  cloud_subset : Φ.stageCore st ⊆ Φ.stageEnlargement st
  radius_mcb : ∀ sel : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count) → W.pieceInterior ⊤,
    (∀ x ∈ Φ.stageCloudEnlarged st,
      Φ.stageProj st (Φ.stageMap (sel x).val) = x) →
    ∀ L' : ℝ, 0 ≤ L' → L' * sg ≤ 1 / 5 →
    ∀ x ∈ Φ.stageCloudEnlarged st, ∀ y ∈ Φ.stageCloudEnlarged st,
      dist y x ≤ L' * max (sg * Bscale.rho (sel y)) (sg * Bscale.rho (sel x)) →
      sg * Bscale.rho (sel x) / (5 / 3) ≤ sg * Bscale.rho (sel y) ∧
        sg * Bscale.rho (sel y) ≤ 5 / 3 * (sg * Bscale.rho (sel x))
  preimage_comparable : ∀ x ∈ Φ.stageCloudEnlarged st, ∀ q₁ q₂ : W.pieceInterior ⊤,
    Φ.stageProj st (Φ.stageMap q₁.val) = x →
    Φ.stageProj st (Φ.stageMap q₂.val) = x →
      Bscale.rho q₁ ≤ 5 / 3 * Bscale.rho q₂
  dimension : ∀ x ∈ Φ.stageCloud st,
    Module.finrank ℝ (R.planes.plane x) = gafStageDim st ∧ R.planes.plane x ≤ Φ.stageQ st
  cloudy : ∀ sel : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count) → W.pieceInterior ⊤,
    (∀ x ∈ Φ.stageCloudEnlarged st,
      Φ.stageProj st (Φ.stageMap (sel x).val) = x) →
    ∀ x ∈ Φ.stageCloud st,
      hausdorffEDist (Φ.stageCloudEnlarged st ∩ ball x (sg * Bscale.rho (sel x) / Γ))
        ((AffineSubspace.mk' x (R.planes.plane x) :
            Set (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
              (Fin P.cusp.count))) ∩
          ball x (sg * Bscale.rho (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * Bscale.rho (sel x)))
  normal : ∀ x ∈ Φ.stageCloud st, ∀ q : W.pieceInterior ⊤,
    Φ.stageProj st (Φ.stageMap q.val) = x →
    ∀ v : TangentSpace W.model q.val,
      ‖(R.planes.plane x)ᗮ.starProjection (Φ.stageProj st
          (mvfderiv W.model (Φ.stageMap) q.val v))‖ ≤
        eg * Real.sqrt (g.inner q.val v v)
  small_pp : ∀ x ∈ Φ.stageCloud st, ∀ q : W.pieceInterior ⊤,
    Φ.stageProj st (Φ.stageMap q.val) = x →
    ∀ m : MarkerIdx (M := M) (Bscale := Bscale) (F := F),
      Bscale.rho (markerCentre (M := M) (Bscale := Bscale) (F := F) m) < Bscale.rho q / 5 →
      R.planes.plane x ≤ LinearMap.ker ((markerCLM (P := P) (M := M) (Bscale := Bscale) (F := F) m :
          BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
            (Fin P.cusp.count) →ₗ[ℝ] ℝ))
  scale_zero : st = 0 → ∀ x ∈ Φ.stageCloud st,
    R.planes.plane x ≤ LinearMap.ker ((scaleCLM (P := P) (M := M) (Bscale := Bscale) (F := F) :
        BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
          (Fin P.cusp.count) →ₗ[ℝ] ℝ))
  small_block : ∀ x (hx : x ∈ Φ.stageCloud st)
    (m : MarkerIdx (M := M) (Bscale := Bscale) (F := F)),
    Bscale.rho (markerCentre (M := M) (Bscale := Bscale) (F := F) m) ≤
      DifferentialGeometry.Geometry.Collapse.smallBlockFactor st * Bscale.rho (R.planes.ref ⟨x, hx⟩) →
      R.planes.plane x ≤ LinearMap.ker ((markerBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) m :
          BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
            (Fin P.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)))
  full_marker : ∀ εc σ : ℝ, 0 < εc → 0 ≤ σ → σ ≤ εc / 10000 →
    ∀ (x₀ : W.pieceInterior ⊤) (m : MarkerIdx (M := M) (Bscale := Bscale) (F := F)),
    markerStage (M := M) (Bscale := Bscale) (F := F) m = st →
    ∀ p ∈ markerCore7 M Bscale F m,
    ∀ y ∈ Φ.stageCloud st,
      (closedBall y (80 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => Bscale.rho q) y) ∩
        ball (Φ.stageProj st (Φ.stageMap p.val)) (8 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => Bscale.rho q)
            (Φ.stageProj st (Φ.stageMap p.val)))).Nonempty →
      markerCLM (P := P) (M := M) (Bscale := Bscale) (F := F) m y =
          Bscale.rho (markerCentre (M := M) (Bscale := Bscale) (F := F) m) ∧
        R.planes.plane y ≤ LinearMap.ker ((markerCLM (P := P) (M := M) (Bscale := Bscale) (F := F) m :
          BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
            (Fin P.cusp.count) →ₗ[ℝ] ℝ))
  zero_block : ∀ εc σ : ℝ, 0 < εc → σ ≤ εc / 10000 →
    ∀ (x₀ : W.pieceInterior ⊤) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
      (p : W.pieceInterior ⊤),
    Φ.stageProj st (Φ.stageMap p.val) ∈ Φ.stageCloud st →
    200 * zeroRadius M Bscale F k / T < Bscale.rho p →
    ∀ y ∈ Φ.stageCloud st,
      (closedBall y (80 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => Bscale.rho q) y) ∩
        ball (Φ.stageProj st (Φ.stageMap p.val)) (8 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => Bscale.rho q)
            (Φ.stageProj st (Φ.stageMap p.val)))).Nonempty →
      zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k y = 0 ∧
        R.planes.plane y ≤ LinearMap.ker ((zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k :
          BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
            (Fin P.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)))

end DifferentialGeometry.Geometry.Collapse.BoundaryStage

end Host
