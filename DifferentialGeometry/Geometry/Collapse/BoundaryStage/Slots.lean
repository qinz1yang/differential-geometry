module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Maps
public import DifferentialGeometry.Analysis.Calculus.AdjustmentFactorization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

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
  blockRestrict (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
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
