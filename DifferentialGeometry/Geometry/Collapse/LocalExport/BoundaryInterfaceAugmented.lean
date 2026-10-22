import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedInterior
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspSaturationBC7C
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedSupportSlot
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightEdge
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalSlimValue
import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockModel
import DifferentialGeometry.Geometry.Fibration.ActualStagePlaneData
import DifferentialGeometry.Geometry.Fibration.ActualStageOneCutoff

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

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

abbrev BoundaryAmbient_BIF (ι κ : Type) : Type :=
  BlockSpace (fun _ : ι ⊕ κ => ℝ²)

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

def stageDomain_BIF (Δ : ℝ) : Fin 3 → ℝ :=
  ![10, 20 * Δ, 950000 * Δ]

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def LabelledWholeProduct_BIF : Prop :=
  ∃ (i j : Fin S.packet.cusp.count), i ≠ j ∧
    ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1) W.Carrier ∞,
      (∀ p, D p ∈ S.packet.cusp.component i ↔ p.2.1 = 0) ∧
        ∀ p, D p ∈ S.packet.cusp.component j ↔ p.2.1 = 1

def SeparatedCollarZero_BIF : Prop :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  (∀ i j : Fin S.packet.cusp.count, i ≠ j →
    Disjoint ((S.packet.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
      ((S.packet.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
    Disjoint {x | S.packet.level i x ≤ 90} {y | S.packet.level j y ≤ 90} ∧
    ∀ x y, S.packet.level i x ≤ 90 → S.packet.level j y ≤ 90 →
      ENNReal.ofReal 1 ≤ riemannianEDistOf g x y) ∧
  (∀ z (hz : z ∈ S.family.zero.centres) (i : Fin S.packet.cusp.count),
    Disjoint (riemannianBallOf g z.val (S.family.zero.zero z hz).radius)
      ((S.packet.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
  Disjoint (⋃ z, ⋃ hz : z ∈ S.family.zero.centres,
      riemannianBallOf g z.val (S.family.zero.zero z hz).radius)
    (⋃ i, tsupport (S.packet.toBoundaryCollarPacket.block i))

theorem geometric_cases_BIF : S.LabelledWholeProduct_BIF ∨ S.SeparatedCollarZero_BIF := by
  unfold LabelledWholeProduct_BIF SeparatedCollarZero_BIF
  exact S.geometric_cases

open Classical in
def circleEta_BIF (j : W.pieceInterior ⊤) : W.pieceInterior ⊤ → ℝ² :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if hj : j ∈ S.family.circle.centres then
    (let c := S.family.circle.chart j hj
     letI := (inducedMetricSpace S.completion.metric).rescale (S.rho j)⁻¹
       (inv_pos.mpr (S.rho_pos j))
     c.coord)
  else fun _ => 0

open Classical in
def edgeEta_BIF (j : W.pieceInterior ⊤) : W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if hj : j ∈ S.family.edgeB.centres then S.family.edgeB.coord_BCG1 j hj else fun _ => 0

open Classical in
def slimEta_BIF (j : W.pieceInterior ⊤) : W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if hj : j ∈ S.family.slim.centres then (S.family.slim.centre j hj).coord_BCG2 else fun _ => 0

def stageCentres_BIF : Fin 3 → Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  ![S.family.circle.centres, S.family.edgeB.centres, S.family.slim.centres]

end BoundarySupplyCore

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

open Classical in
def circleRow_BIF (j : W.pieceInterior ⊤) (i : Fin S.packet.cusp.count) : ℝ² →L[ℝ] ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if h : j ∈ S.family.forgetBFR_BFZD.circle.centres ∧
      ∃ x ∈ tsupport (S.packet.toBoundaryCollarPacket.block i),
        riemannianEDistOf g j.val x < ENNReal.ofReal (10 * S.rho j) then
    (EuclideanSpace.proj (0 : Fin 1)).comp (Classical.choose (S.ba_spec.1 j h.1 i h.2))
  else 0

open Classical in
def edgeRow_BIF (j : W.pieceInterior ⊤) (i : Fin S.packet.cusp.count) : ℝ →L[ℝ] ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if h : j ∈ S.family.forgetBFR_BFZD.edgeB.centres ∧
      ∃ x ∈ tsupport (S.packet.toBoundaryCollarPacket.block i),
        riemannianEDistOf g j.val x < ENNReal.ofReal (20 * Δ * S.rho j) then
    Classical.choose (S.ba_spec.2.1 j h.1 i h.2) • ContinuousLinearMap.id ℝ ℝ
  else 0

open Classical in
def slimRow_BIF (j : W.pieceInterior ⊤) (i : Fin S.packet.cusp.count) : ℝ →L[ℝ] ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if h : j ∈ S.family.forgetBFR_BFZD.slim.centres ∧
      ∃ x ∈ tsupport (S.packet.toBoundaryCollarPacket.block i),
        riemannianEDistOf g j.val x < ENNReal.ofReal (950000 * Δ * S.rho j) then
    Classical.choose (S.ba_spec.2.2 j h.1 i h.2) • ContinuousLinearMap.id ℝ ℝ
  else 0

def boundaryList_BIF (st : Fin 3) (a : W.pieceInterior ⊤) : Set (Fin S.packet.cusp.count) :=
  S.packet.toBoundaryCollarPacket.boundarySupportList_BCG8b a.val (stageDomain_BIF Δ st * S.rho a)

end BoundarySupply

noncomputable instance decEqIntTag_BIF (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s'
    ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W g δn n B oM) : DecidableEq S.IntTag_BAUGA :=
  Classical.decEq _

structure BoundaryInteriorSlots_BIF (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc
    βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM) : Type where
  stageTags : Fin 3 → Finset S.IntTag_BAUGA
  stageCore : Fin 3 → Set (W.pieceInterior ⊤)
  stageEnlargement : Fin 3 → Set (W.pieceInterior ⊤)
  cutoff : Fin 3 → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) → ℝ

namespace BoundaryInteriorSlots_BIF

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} (Φ : BoundaryInteriorSlots_BIF S)

def stageTagsAug (st : Fin 3) : Finset (S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count) :=
  (Φ.stageTags st).disjSum Finset.univ

def stageProj (st : Fin 3) :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ]
      BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) :=
  blockRestrict (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²) (Φ.stageTagsAug st)

def stageQ (st : Fin 3) :
    Submodule ℝ (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  LinearMap.range (Φ.stageProj st :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →ₗ[ℝ]
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))

def stageCloud (st : Fin 3) : Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  (fun p : W.pieceInterior ⊤ => Φ.stageProj st (S.boundaryOriginalMap p.val)) '' Φ.stageCore st

def stageCloudEnlarged (st : Fin 3) :
    Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  (fun p : W.pieceInterior ⊤ => Φ.stageProj st (S.boundaryOriginalMap p.val)) ''
    Φ.stageEnlargement st

end BoundaryInteriorSlots_BIF

theorem BoundarySupplyCore.augmentedBoundaryCoord_boundaryOriginalMap_BIF
    (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      W g δn n B oM) (p : W.Carrier) (i : Fin S.packet.cusp.count) :
    augmentedBoundaryCoord_BC7C i (S.boundaryOriginalMap p) =
      S.packet.toBoundaryCollarPacket.block i p :=
  augmentedBoundaryCoord_boundaryAugmentedMap_BC7C S.interiorMapW_BAUGA
    S.packet.toBoundaryCollarPacket.block p i

section References

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM}

structure BoundaryStageReferences_BIF (Φ : BoundaryInteriorSlots_BIF S) (st : Fin 3) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E)
    (row : W.pieceInterior ⊤ → Fin S.packet.cusp.count → E →L[ℝ] ℝ) : Type where
  planes : StagePlaneData_PLN (W.pieceInterior ⊤) (BoundaryAmbient_BIF S.IntTag_BAUGA
    (Fin S.packet.cusp.count)) E (W.pieceInterior ⊤) (Φ.stageCloud st) (Φ.stageCloudEnlarged st)
  ref_mem : ∀ x, planes.ref x ∈ S.stageCentres_BIF st
  coord_eq : ∀ a ∈ S.stageCentres_BIF st, planes.coord a = eta a
  rpre_spec : ∀ x : Φ.stageCloudEnlarged st,
    Φ.stageProj st (S.boundaryOriginalMap (planes.rpre x).val) = x.1
  pre_spec : ∀ x : Φ.stageCloud st,
    Φ.stageProj st (S.boundaryOriginalMap (planes.pre x).val) = x.1 ∧
      (letI := inducedMetricSpace S.completion.metric
       dist (planes.pre x) (planes.ref x) < stageDomain_BIF Δ st * S.rho (planes.ref x))
  model_listed : ∀ a ∈ S.stageCentres_BIF st, ∀ i ∈ S.boundaryList_BIF st a, ∀ z : E,
    planes.model a z (Sum.inr i) = planeBlockEmbed_BAUGA
      (boundaryModel_BCG8b (S.packet.height i a) (S.rho a) (row a i) (eta a a) z)
  model_unlisted : ∀ a ∈ S.stageCentres_BIF st, ∀ i ∉ S.boundaryList_BIF st a, ∀ z : E,
    planes.model a z (Sum.inr i) = 0
  prune_boundary : ∀ a, ∀ v ∈ (augmentedBoundarySubmodule_BC7C :
    Submodule ℝ (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))),
    planes.prune a v = v

end References

structure BoundaryAugmentedData (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM) (Φ : BoundaryInteriorSlots_BIF S) : Type where
  separated : S.SeparatedCollarZero_BIF
  circle : BoundaryStageReferences_BIF Φ 0 ℝ² S.circleEta_BIF S.circleRow_BIF
  edge : BoundaryStageReferences_BIF Φ 1 ℝ S.edgeEta_BIF S.edgeRow_BIF
  slim : BoundaryStageReferences_BIF Φ 2 ℝ S.slimEta_BIF S.slimRow_BIF

namespace BoundaryAugmentedData

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots_BIF S} (D : BoundaryAugmentedData S Φ)

def stagePlane : Fin 3 → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →
    Submodule ℝ (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  ![D.circle.planes.plane, D.edge.planes.plane, D.slim.planes.plane]

def stageSel :
    Fin 3 → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) → W.pieceInterior ⊤ :=
  ![D.circle.planes.rsel (Classical.arbitrary _), D.edge.planes.rsel (Classical.arbitrary _),
    D.slim.planes.rsel (Classical.arbitrary _)]

def stageRadius (st : Fin 3) (sg : ℝ)
    (x : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :
    ℝ :=
  sg * S.rho (D.stageSel st x)

end BoundaryAugmentedData

end DifferentialGeometry.Geometry.Collapse
