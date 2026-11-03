module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockModel
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedInterior
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedSupportSlot
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspSaturation
public import DifferentialGeometry.Geometry.Fibration.StagePlaneData

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

abbrev BoundaryAmbient (ι κ : Type) : Type :=
  BlockSpace (fun _ : ι ⊕ κ => ℝ²)

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

def boundaryStageDomain (Δ : ℝ) : Fin 3 → ℝ :=
  ![10, 20 * Δ, 950000 * Δ]

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def LabelledWholeProduct : Prop :=
  ∃ (i j : Fin S.boundaryCollar.cusp.count), i ≠ j ∧
    ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1) W.Carrier ∞,
      (∀ p, D p ∈ S.boundaryCollar.cusp.component i ↔ p.2.1 = 0) ∧
        ∀ p, D p ∈ S.boundaryCollar.cusp.component j ↔ p.2.1 = 1

def SeparatedCollarZero : Prop :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  (∀ i j : Fin S.boundaryCollar.cusp.count, i ≠ j →
    Disjoint ((S.boundaryCollar.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
      ((S.boundaryCollar.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
    Disjoint {x | S.boundaryCollar.level i x ≤ 90} {y | S.boundaryCollar.level j y ≤ 90} ∧
    ∀ x y, S.boundaryCollar.level i x ≤ 90 → S.boundaryCollar.level j y ≤ 90 →
      ENNReal.ofReal 1 ≤ riemannianEDistOf g x y) ∧
  (∀ z (hz : z ∈ S.family.zero.centres) (i : Fin S.boundaryCollar.cusp.count),
    Disjoint (riemannianBallOf g z.val (S.family.zero.zero z hz).radius)
      ((S.boundaryCollar.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
  Disjoint (⋃ z, ⋃ hz : z ∈ S.family.zero.centres,
      riemannianBallOf g z.val (S.family.zero.zero z hz).radius)
    (⋃ i, tsupport (S.boundaryCollar.toBoundaryCollar.block i))

theorem labelledWholeProduct_or_separatedCollarZero : S.LabelledWholeProduct ∨ S.SeparatedCollarZero := by
  unfold LabelledWholeProduct SeparatedCollarZero
  exact S.geometric_cases

open Classical in
def circleEta (j : W.pieceInterior ⊤) : W.pieceInterior ⊤ → ℝ² :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if hj : j ∈ S.family.circle.centres then
    (let c := S.family.circle.chart j hj
     letI := (inducedMetricSpace S.completion.metric).rescale (S.rho j)⁻¹
       (inv_pos.mpr (S.rho_pos j))
     c.coord)
  else fun _ => 0

open Classical in
def edgeEta (j : W.pieceInterior ⊤) : W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if hj : j ∈ S.family.edgeB.centres then S.family.edgeB.coordOfMem j hj else fun _ => 0

open Classical in
def slimEta (j : W.pieceInterior ⊤) : W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if hj : j ∈ S.family.slim.centres then (S.family.slim.centre j hj).coord else fun _ => 0

def stageCentres : Fin 3 → Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  ![S.family.circle.centres, S.family.edgeB.centres, S.family.slim.centres]

end BoundarySupplyCore

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

open Classical in
def circleRow (j : W.pieceInterior ⊤) (i : Fin S.boundaryCollar.cusp.count) : ℝ² →L[ℝ] ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if h : j ∈ S.family.forgetZeroSublevelTypes.circle.centres ∧
      ∃ x ∈ tsupport (S.boundaryCollar.toBoundaryCollar.block i),
        riemannianEDistOf g j.val x < ENNReal.ofReal (10 * S.rho j) then
    (EuclideanSpace.proj (0 : Fin 1)).comp (Classical.choose (S.ba_spec.1 j h.1 i h.2))
  else 0

open Classical in
def edgeRow (j : W.pieceInterior ⊤) (i : Fin S.boundaryCollar.cusp.count) : ℝ →L[ℝ] ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if h : j ∈ S.family.forgetZeroSublevelTypes.edgeB.centres ∧
      ∃ x ∈ tsupport (S.boundaryCollar.toBoundaryCollar.block i),
        riemannianEDistOf g j.val x < ENNReal.ofReal (20 * Δ * S.rho j) then
    Classical.choose (S.ba_spec.2.1 j h.1 i h.2) • ContinuousLinearMap.id ℝ ℝ
  else 0

open Classical in
def slimRow (j : W.pieceInterior ⊤) (i : Fin S.boundaryCollar.cusp.count) : ℝ →L[ℝ] ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if h : j ∈ S.family.forgetZeroSublevelTypes.slim.centres ∧
      ∃ x ∈ tsupport (S.boundaryCollar.toBoundaryCollar.block i),
        riemannianEDistOf g j.val x < ENNReal.ofReal (950000 * Δ * S.rho j) then
    Classical.choose (S.ba_spec.2.2 j h.1 i h.2) • ContinuousLinearMap.id ℝ ℝ
  else 0

def boundaryList (st : Fin 3) (a : W.pieceInterior ⊤) : Set (Fin S.boundaryCollar.cusp.count) :=
  S.boundaryCollar.toBoundaryCollar.boundarySupportList a.val (boundaryStageDomain Δ st * S.rho a)

end BoundarySupply

noncomputable instance decEqIntTag (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s'
    ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W g δn n B oM) : DecidableEq S.IntTag :=
  Classical.decEq _

structure BoundaryInteriorSlots (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc
    βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM) : Type where
  stageTags : Fin 3 → Finset S.IntTag
  stageCore : Fin 3 → Set (W.pieceInterior ⊤)
  stageEnlargement : Fin 3 → Set (W.pieceInterior ⊤)
  cutoff : Fin 3 → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ

namespace BoundaryInteriorSlots

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} (Φ : Collapse.BoundaryInteriorSlots S)

def stageTagsAug (st : Fin 3) : Finset (S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) :=
  (Φ.stageTags st).disjSum Finset.univ

def stageProj (st : Fin 3) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ]
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) :=
  blockRestrict (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) (Φ.stageTagsAug st)

def stageQ (st : Fin 3) :
    Submodule ℝ (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  LinearMap.range (Φ.stageProj st :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ]
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))

def stageCloud (st : Fin 3) : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  (fun p : W.pieceInterior ⊤ => Φ.stageProj st (S.boundaryOriginalMap p.val)) '' Φ.stageCore st

def stageCloudEnlarged (st : Fin 3) :
    Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  (fun p : W.pieceInterior ⊤ => Φ.stageProj st (S.boundaryOriginalMap p.val)) ''
    Φ.stageEnlargement st

end BoundaryInteriorSlots

theorem BoundarySupplyCore.augmentedBoundaryCoord_boundaryOriginalMap
    (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      W g δn n B oM) (p : W.Carrier) (i : Fin S.boundaryCollar.cusp.count) :
    augmentedBoundaryCoord i (S.boundaryOriginalMap p) =
      S.boundaryCollar.toBoundaryCollar.block i p :=
  augmentedBoundaryCoord_boundaryAugmentedMap S.interiorMapW
    S.boundaryCollar.toBoundaryCollar.block p i

section References

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM}

structure BoundaryStageReferences (Φ : BoundaryInteriorSlots S) (st : Fin 3) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E)
    (row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ) : Type where
  planes : StagePlaneData (W.pieceInterior ⊤) (BoundaryAmbient S.IntTag
    (Fin S.boundaryCollar.cusp.count)) E (W.pieceInterior ⊤) (Φ.stageCloud st) (Φ.stageCloudEnlarged st)
  ref_mem : ∀ x, planes.ref x ∈ S.stageCentres st
  coord_eq : ∀ a ∈ S.stageCentres st, planes.coord a = eta a
  rpre_spec : ∀ x : Φ.stageCloudEnlarged st,
    Φ.stageProj st (S.boundaryOriginalMap (planes.rpre x).val) = x.1
  pre_spec : ∀ x : Φ.stageCloud st,
    Φ.stageProj st (S.boundaryOriginalMap (planes.pre x).val) = x.1 ∧
      (letI := inducedMetricSpace S.completion.metric
       dist (planes.pre x) (planes.ref x) < boundaryStageDomain Δ st * S.rho (planes.ref x))
  model_listed : ∀ a ∈ S.stageCentres st, ∀ i ∈ S.boundaryList st a, ∀ z : E,
    planes.model a z (Sum.inr i) = planeBlockEmbed
      (boundaryModel (S.boundaryCollar.height i a) (S.rho a) (row a i) (eta a a) z)
  model_unlisted : ∀ a ∈ S.stageCentres st, ∀ i ∉ S.boundaryList st a, ∀ z : E,
    planes.model a z (Sum.inr i) = 0
  prune_boundary : ∀ a, ∀ v ∈ (augmentedBoundarySubmodule :
    Submodule ℝ (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))),
    planes.prune a v = v

end References

structure BoundaryAugmentedData (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) : Type where
  separated : S.SeparatedCollarZero
  circle : BoundaryStageReferences Φ 0 ℝ² S.circleEta S.circleRow
  edge : BoundaryStageReferences Φ 1 ℝ S.edgeEta S.edgeRow
  slim : BoundaryStageReferences Φ 2 ℝ S.slimEta S.slimRow

namespace BoundaryAugmentedData

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} (D : BoundaryAugmentedData S Φ)

def stagePlane : Fin 3 → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
    Submodule ℝ (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  ![D.circle.planes.plane, D.edge.planes.plane, D.slim.planes.plane]

def stageSel :
    Fin 3 → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → W.pieceInterior ⊤ :=
  ![D.circle.planes.rsel (Classical.arbitrary _), D.edge.planes.rsel (Classical.arbitrary _),
    D.slim.planes.rsel (Classical.arbitrary _)]

def stageRadius (st : Fin 3) (sg : ℝ)
    (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    ℝ :=
  sg * S.rho (D.stageSel st x)

end BoundaryAugmentedData

end DifferentialGeometry.Geometry.Collapse
