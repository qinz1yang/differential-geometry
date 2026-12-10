module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockModel
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedInterior
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedSupportSlot
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspSaturation
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Maps
public import DifferentialGeometry.Geometry.Collapse.Fibration.StagePlaneData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeAffineComparison
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimZeroComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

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
  DifferentialGeometry.Geometry.Metric.blockRestrict (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) (Φ.stageTagsAug st)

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

section PortEdgeRowsSupplyBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

theorem BoundarySupplyCore.edgeEta_eq_coord_of_mem {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
    {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
    {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
    (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      W g δn n B oM) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    ∀ {i : W.pieceInterior ⊤}, i ∈ S.family.edgeB.centres →
      S.edgeEta i = S.family.edgeB.coord i := by
  intro i hi
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  unfold Collapse.BoundarySupplyCore.edgeEta
  rw [dite_eq_left hi, EdgeFamilyOn.coord_eq_coordOfMem_of_mem _ hi]

theorem edge_supply {Δ β₂ θ : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂)
    (hβ₂1 : β₂ < 1 / 1000000) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn} {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
          ζ Λz W g δn n B oM),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 → σc ≤ θ ^ 2 / 10 ^ 8 →
        μ * Δ < θ / 100 →
        letI := inducedMetricSpace S.completion.metric
        letI := S.completion.complete
        ∀ i ∈ S.family.edgeB.centres,
          ∀ j ∈ edgeComparisonList S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.toLocalChartFamilyWithEdgeFamilyOn i,
          ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ x ∈ ball i (20 * Δ * S.rho i),
            |S.rho j / S.rho i * S.edgeEta j x -
              (a * S.edgeEta i x + S.rho j / S.rho i * edgeGraphCoordinate S.family.edgeB j i)| < θ := by
  obtain ⟨Lc, η₀, hLc, hη₀, hrow⟩ := edge hΔ hβ₂ hβ₂1 hθ hθ1
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W _ g δn n B oM S
    hb hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro i hi j hj
  have h := hrow (W.pieceInterior ⊤) S.completion.metric
    (inducedMetricSpace_hmetric S.completion.metric) (fun x => S.rho x) (fun x => S.rho_pos x) Λ
    β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs _ _ _ _
    S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.toLocalChartFamilyWithEdgeFamilyOn hb hs hβ1 hLmax hΛ hLΛ hμ hτ
    hσc hμΔ i hi j hj
  refine h.elim fun a ha => ⟨a, ha.1, fun x hx => ?_⟩
  rw [S.edgeEta_eq_coord_of_mem hi, S.edgeEta_eq_coord_of_mem hj.1]
  exact (ha.2 x hx).1

end DifferentialGeometry.Geometry.Collapse

end PortEdgeRowsSupplyBody

section PortSlimRowsSupplyBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

theorem BoundarySupplyCore.slimEta_eq_coord_of_mem {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
    {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
    {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
    (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      W g δn n B oM) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    ∀ {i : W.pieceInterior ⊤} (hi : i ∈ S.family.slim.centres),
      S.slimEta i = (S.family.slim.centre i hi).coord := by
  intro i hi
  unfold Collapse.BoundarySupplyCore.slimEta
  rw [dite_eq_left hi]

theorem slim_value_supply {Δ β₂ θ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hE : 0 < E) (hEθ : E < θ ^ 2 / 10 ^ 6) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn} {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
          ζ Λz W g δn n B oM),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        0 < σs → σs < θ ^ 2 / 10 ^ 6 → vs < θ / 100 →
        letI := inducedMetricSpace S.completion.metric
        letI := S.completion.complete
        ∀ i ∈ S.family.slim.centres, ∀ j ∈ slimList S.family.slim i,
          ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * S.rho i), x ∈ ball j (1000000 * Δ * S.rho j) →
              |S.rho j / S.rho i * S.slimEta j x -
                (a * S.slimEta i x + S.rho j / S.rho i * slimRaw S.family.slim j i)| < θ := by
  obtain ⟨Lc, η₀, hLc, hη₀, hrow⟩ := exists_slim_chart_derivative_comparison hΔ hβ₂ hβ₂1 hθ hθ1 hE hEθ
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W _ g δn n B oM S
    hβ2 hβ1 hLmax hΛ hLΛ hσs hσθ hvθ
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro i hi j hj
  have h := hrow (W.pieceInterior ⊤) S.completion.metric
    (inducedMetricSpace_hmetric S.completion.metric) (fun x => S.rho x) (fun x => S.rho_pos x) Λ
    β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz _ _ _ _
    S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn hβ2 hβ1 hLmax hΛ hLΛ hσs hσθ hvθ i hi j hj
  refine h.elim fun a ha => ⟨a, ha.1, fun x hx hxj => ?_⟩
  exact (congrArg₂ (fun u v : ℝ =>
    |S.rho j / S.rho i * v -
      (a * u + S.rho j / S.rho i * slimRaw S.family.slim j i)| < θ)
    (congrFun (S.slimEta_eq_coord_of_mem hi) x)
    (congrFun (S.slimEta_eq_coord_of_mem hj.1) x)).mpr (ha.2.2.2.2 x hx hxj)

theorem zero_value_supply {Δ β₂ θ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hE : 0 < E) (hEθ : E < θ ^ 2 / 10 ^ 6) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn} {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
          ζ Λz W g δn n B oM),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
        0 < σs → σs < θ ^ 2 / 10 ^ 6 → vs < θ / 100 →
        0 < ζ → ζ < θ ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θ / (100 * (1000000 * Δ)) →
        letI := inducedMetricSpace S.completion.metric
        letI := S.completion.complete
        letI := S.family.instMetricN
        letI := S.family.instChartedN
        letI := S.family.instMetricC
        ∀ i ∈ S.family.slim.centres, ∀ k (hk : k ∈ S.family.zero.centres),
          (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
            ((S.family.zero.zero k hk).radial y)) ∩
              ball i (95 / 100 * (1000000 * Δ) * S.rho i)).Nonempty →
          ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧ ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * S.rho i),
            |(S.family.zero.zero k hk).radius / S.rho i * (S.family.zero.zero k hk).radial x -
              (a₀ * S.slimEta i x + (S.family.zero.zero k hk).radius / S.rho i *
                (S.family.zero.zero k hk).radial i)| < θ := by
  obtain ⟨Lc, η₀, hLc, hη₀, hrow⟩ := exists_zero_coordinate_comparison hΔ hβ₂ hβ₂1 hθ hθ1 hE hEθ
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W _ g δn n B oM S
    hβ2 hβ1 hLmax hΛ hLΛ he hT hΛzT hσs hσθ hvθ hζ hζθ hζL hεr
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  intro i hi k hk hmeet
  have h := hrow (W.pieceInterior ⊤) S.completion.metric
    (inducedMetricSpace_hmetric S.completion.metric) (fun x => S.rho x) (fun x => S.rho_pos x) Λ
    β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz _ _ _ _
    S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn hβ2 hβ1 hLmax hΛ hLΛ he hT hΛzT hσs hσθ hvθ hζ
    hζθ hζL hεr i hi k hk hmeet
  refine h.elim fun a₀ ha => ⟨a₀, ha.1, fun x hx => ?_⟩
  exact (congrArg (fun u : ℝ =>
    |(S.family.zero.zero k hk).radius / S.rho i * (S.family.zero.zero k hk).radial x -
      (a₀ * u + (S.family.zero.zero k hk).radius / S.rho i *
        (S.family.zero.zero k hk).radial i)| < θ)
    (congrFun (S.slimEta_eq_coord_of_mem hi) x)).mpr (ha.2.2.2 x hx)

end DifferentialGeometry.Geometry.Collapse

end PortSlimRowsSupplyBody
