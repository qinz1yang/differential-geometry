module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.References
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreDefs
public import DifferentialGeometry.Geometry.Metric.CloudManifold

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Boundary.connectedSpace_pieceInterior_top

section

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

structure AugmentedData
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (Φ : Slots P M F) : Type where
  separated : BoundarySeparatedCollar P M F
  circleRow : W.pieceInterior ⊤ → Fin P.cusp.count → ℝ² →L[ℝ] ℝ
  edgeRow : W.pieceInterior ⊤ → Fin P.cusp.count → ℝ →L[ℝ] ℝ
  slimRow : W.pieceInterior ⊤ → Fin P.cusp.count → ℝ →L[ℝ] ℝ
  circle : References P M Bscale F Φ 0 ℝ² (circleEta M Bscale F) circleRow
  edge : References P M Bscale F Φ 1 ℝ (edgeEta M Bscale F) edgeRow
  slim : References P M Bscale F Φ 2 ℝ (slimEta M Bscale F) slimRow

structure AugmentedPlaneModel
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (Φ : Slots P M F) (Γ Sg eg : Fin 3 → ℝ)
    extends AugmentedData P M Bscale F Φ where
  circle_spec : BoundaryEnhancedPlaneSpecWithComparableRadii circle (Γ 0) (Sg 0) (eg 0)
  edge_spec : BoundaryEnhancedPlaneSpecWithComparableRadii edge (Γ 1) (Sg 1) (eg 1)
  slim_spec : BoundaryEnhancedPlaneSpecWithComparableRadii slim (Γ 2) (Sg 2) (eg 2)

namespace AugmentedData

variable {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g} {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F}

def EnhancedPlaneSpecWithComparableRadii (D : AugmentedData P M Bscale F Φ)
    (Γ Sg eg : Fin 3 → ℝ) : Fin 3 → Prop :=
  Fin.cases (BoundaryEnhancedPlaneSpecWithComparableRadii D.circle (Γ 0) (Sg 0) (eg 0))
    (Fin.cases (BoundaryEnhancedPlaneSpecWithComparableRadii D.edge (Γ 1) (Sg 1) (eg 1))
      (Fin.cases (BoundaryEnhancedPlaneSpecWithComparableRadii D.slim (Γ 2) (Sg 2) (eg 2))
        (fun i => Fin.elim0 i)))

end AugmentedData

namespace AugmentedData

variable {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g} {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F} (D : AugmentedData P M Bscale F Φ)

def stagePlane : Fin 3 → BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
    (Fin P.cusp.count) → Submodule ℝ (BoundaryAmbient
      (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count)) :=
  ![D.circle.planes.plane, D.edge.planes.plane, D.slim.planes.plane]

def stageSel :
    Fin 3 → BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count) → W.pieceInterior ⊤ :=
  ![D.circle.planes.rsel (Classical.arbitrary _), D.edge.planes.rsel (Classical.arbitrary _),
    D.slim.planes.rsel (Classical.arbitrary _)]

def stageRadius (st : Fin 3) (sg : ℝ)
    (x : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count)) : ℝ :=
  sg * Bscale.rho (D.stageSel st x)

end AugmentedData

namespace AugmentedPlaneModel

variable {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g} {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F} {Γ Sg eg : Fin 3 → ℝ}

theorem spec (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg) (st : Fin 3) :
    DP.toAugmentedData.EnhancedPlaneSpecWithComparableRadii Γ Sg eg st := by
  exact Fin.cases DP.circle_spec
    (Fin.cases DP.edge_spec (Fin.cases DP.slim_spec (fun i => Fin.elim0 i))) st

theorem preimage_comparable (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg) (st : Fin 3) :
    ∀ x ∈ Φ.stageCloudEnlarged st, ∀ q₁ q₂ : W.pieceInterior ⊤,
      Φ.stageProj st (Φ.stageMap q₁.val) = x →
      Φ.stageProj st (Φ.stageMap q₂.val) = x →
        Bscale.rho q₁ ≤ 5 / 3 * Bscale.rho q₂ := by
  exact Fin.cases DP.circle_spec.preimage_comparable
    (Fin.cases DP.edge_spec.preimage_comparable
      (Fin.cases DP.slim_spec.preimage_comparable (fun i => Fin.elim0 i))) st

theorem cloud_subset (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg) (st : Fin 3) :
    Φ.stageCore st ⊆ Φ.stageEnlargement st := by
  exact Fin.cases DP.circle_spec.cloud_subset
    (Fin.cases DP.edge_spec.cloud_subset
      (Fin.cases DP.slim_spec.cloud_subset (fun i => Fin.elim0 i))) st

end AugmentedPlaneModel

end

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

inductive StageSlot (D : AugmentedData P M Bscale F Φ) (st : Fin 3) (Kj : ℕ)
    (Ξ sg cw : ℝ) : Type
  | active (O : CloudManifold (gafStageDim st) Kj Ξ cw (Φ.stageCloud st)
        (Φ.stageCloudEnlarged st) (D.stageRadius st sg) (D.stagePlane st)) :
      StageSlot D st Kj Ξ sg cw
  | inactive (hcore : Φ.stageCore st = ∅) (henl : Φ.stageEnlargement st = ∅) :
      StageSlot D st Kj Ξ sg cw

namespace StageSlot

variable {D : AugmentedData P M Bscale F Φ} {st : Fin 3} {Kj : ℕ} {Ξ sg cw : ℝ}

def map : StageSlot D st Kj Ξ sg cw →
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) →
      BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count)
  | .active O => O.ambient
  | .inactive _ _ => fun y => y

theorem stageCloud_eq_empty_of_inactive (hc : Φ.stageCore st = ∅)
    (he : Φ.stageEnlargement st = ∅) :
    Φ.stageCloud st = ∅ ∧ Φ.stageCloudEnlarged st = ∅ := by
  exact ⟨Set.image_eq_empty.mpr hc, Set.image_eq_empty.mpr he⟩

end StageSlot

def StageCutoffBindings
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (Φ : Slots P M F) (bcut : ℝ)
    {Kj : ℕ} {Ξ Sg cw : Fin 3 → ℝ}
    (D : AugmentedData P M Bscale F Φ)
    (slot : ∀ st, StageSlot D st Kj (Ξ st) (Sg st) (cw st)) : Prop :=
  letI := inducedMetricSpace M.metric
  (ContDiff ℝ ∞ (Φ.cutoff 0) ∧ (∀ z, Φ.cutoff 0 z ∈ Icc (0 : ℝ) 1) ∧
    (∀ p : W.pieceInterior ⊤, (∃ j ∈ stageCentres M Bscale F 0, dist p j < 200 * Bscale.rho j ∧
        ‖circleEta M Bscale F j p‖ < 6) → Φ.cutoff 0 (Φ.stageMap p.val) = 1) ∧
    (∀ p : W.Carrier, Φ.stageMap p ∈ tsupport (Φ.cutoff 0) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ stageCentres M Bscale F 0,
        dist q j < 200 * Bscale.rho j ∧ ‖circleEta M Bscale F j q‖ ≤ 13 / 2) ∧
    ∀ p : W.Carrier, ‖fderiv ℝ (Φ.cutoff 0) (Φ.stageMap p)‖ ≤ bcut / Bscale.rho p) ∧
  (ContDiffOn ℝ ∞ (Φ.cutoff 1) {z | 0 < scaleMarker M Bscale F P z} ∧
    (∀ z, Φ.cutoff 1 z ∈ Icc (0 : ℝ) 1) ∧
    (∀ p : W.pieceInterior ⊤, (∃ j ∈ stageCentres M Bscale F 1, dist p j < 100 * Δ * Bscale.rho j ∧
        |edgeEta M Bscale F j p| < 6 * Δ ∧ edgeHeightRaw M Bscale F p < 6 * Δ) →
      Φ.cutoff 1 (Φ.adjust 0 (slot 0).map (Φ.stageMap p.val)) = 1) ∧
    (∀ p : W.Carrier, Φ.adjust 0 (slot 0).map (Φ.stageMap p) ∈ tsupport (Φ.cutoff 1) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ stageCentres M Bscale F 1,
        dist q j < 100 * Δ * Bscale.rho j ∧ |edgeEta M Bscale F j q| < 7 * Δ ∧
          edgeHeightRaw M Bscale F q < 7 * Δ) ∧
    ∀ p : W.Carrier, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < scaleMarker M Bscale F P ((1 - t) • Φ.stageMap p +
        t • Φ.adjust 0 (slot 0).map (Φ.stageMap p)) ∧
      ‖fderiv ℝ (Φ.cutoff 1) ((1 - t) • Φ.stageMap p +
        t • Φ.adjust 0 (slot 0).map (Φ.stageMap p))‖ ≤ bcut / Bscale.rho p) ∧
  (ContDiff ℝ ∞ (Φ.cutoff 2) ∧ (∀ z, Φ.cutoff 2 z ∈ Icc (0 : ℝ) 1) ∧
    (∀ p : W.pieceInterior ⊤, (∃ j ∈ stageCentres M Bscale F 2,
        dist p j < 1000000 * Δ * Bscale.rho j ∧ |slimEta M Bscale F j p| < 6 * (10 ^ 5 * Δ)) →
      Φ.cutoff 2 (Φ.adjust 1 (slot 1).map (Φ.adjust 0 (slot 0).map
        (Φ.stageMap p.val))) = 1) ∧
    (∀ p : W.Carrier,
      Φ.adjust 1 (slot 1).map (Φ.adjust 0 (slot 0).map (Φ.stageMap p)) ∈
        tsupport (Φ.cutoff 2) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ stageCentres M Bscale F 2,
        dist q j < 1000000 * Δ * Bscale.rho j ∧ |slimEta M Bscale F j q| < 7 * (10 ^ 5 * Δ)) ∧
    ∀ p : W.Carrier, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (Φ.cutoff 2) ((1 - t) • Φ.stageMap p +
        t • Φ.adjust 1 (slot 1).map (Φ.adjust 0 (slot 0).map (Φ.stageMap p)))‖ ≤
        bcut / Bscale.rho p)

structure Chain (D : AugmentedData P M Bscale F Φ) (Kj : ℕ) (Ξ Sg eg c cw : Fin 3 → ℝ)
    (bcut bder κ : ℝ) : Type where
  numbers : (∀ j, 0 < Ξ j ∧ 0 < Sg j ∧ 128 * (Ξ j)⁻¹ * Sg j ≤ 1 / 5 ∧ 0 ≤ eg j ∧
      Sg j ≤ Ξ j / 10000 ∧ 0 ≤ cw j) ∧
    5 / 3 * Ξ 0 * Sg 0 < c 0 ∧ c 0 ≤ 1 / 512 ∧
    (5 / 3 * Ξ 0 * Sg 0 * bcut * bder + Ξ 0 * bder + eg 0) < c 0 ∧
    c 0 ≤ 4 * κ / 5 ∧ c 0 ≤ 3 * Sg 1 / 10 ∧
    (c 0 + (5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0)) < c 1 ∧ c 1 ≤ 1 / 512 ∧
    ((5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0) * bcut * (bder + c 0) +
        Ξ 1 * (bder + c 0) + eg 1 + 2 * c 0) < c 1 ∧
    c 1 ≤ 4 * κ / 5 ∧ c 1 ≤ 3 * Sg 2 / 10 ∧
    (c 1 + (5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1)) < c 2 ∧ c 2 ≤ 1 / 512 ∧
    ((5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1) * bcut * (bder + c 1) +
        Ξ 2 * (bder + c 1) + eg 2 + 2 * c 1) < c 2
  slot : ∀ st, StageSlot D st Kj (Ξ st) (Sg st) (cw st)
  cutoff_bindings : StageCutoffBindings P M Bscale F Φ bcut D (fun st => slot st)

namespace Chain

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)

def Ψ (st : Fin 3) :
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) →
      BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) :=
  Φ.adjust st (C.slot st).map

def g₁ : W.Carrier →
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) :=
  C.Ψ 0 ∘ boundaryOriginalMap P M Bscale F

def g₂ : W.Carrier →
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) :=
  C.Ψ 1 ∘ C.g₁

def E : W.Carrier →
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) :=
  C.Ψ 2 ∘ C.g₂

def stage : Fin 4 → W.Carrier →
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) :=
  ![boundaryOriginalMap P M Bscale F, C.g₁, C.g₂, C.E]

def scale (p : W.Carrier) : ℝ :=
  scaleMarker M Bscale F P (C.E p)

def height (p : W.Carrier) : ℝ :=
  heightCoord M Bscale F P (C.E p)

def heightRatio (p : W.Carrier) : ℝ :=
  C.height p / C.scale p

def markerPair (i : Fin P.cusp.count) (p : W.Carrier) : ℝ × ℝ :=
  augmentedBoundaryCoord i (C.E p)

def cuspCore (i : Fin P.cusp.count) : Set W.Carrier :=
  P.toBoundaryCollar.cuspCore i (fun k p => (C.markerPair k p).1)
    (fun k p => (C.markerPair k p).2)

def cuspFront (i : Fin P.cusp.count) : Set W.Carrier :=
  P.toBoundaryCollar.cuspFront i (fun k p => (C.markerPair k p).1)
    (fun k p => (C.markerPair k p).2)

def cuspCores : Set W.Carrier :=
  ⋃ i, C.cuspCore i

def stageMap (st : Fin 3) :
    W.Carrier →
      BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) :=
  fun p => Φ.stageProj st (C.E p)

theorem stage_zero : C.stage 0 = boundaryOriginalMap P M Bscale F :=
  rfl

theorem E_eq : C.E = C.Ψ 2 ∘ C.Ψ 1 ∘ C.Ψ 0 ∘ boundaryOriginalMap P M Bscale F :=
  rfl

theorem Ψ_eq_id_of_inactive (st : Fin 3) {hc : Φ.stageCore st = ∅}
    {he : Φ.stageEnlargement st = ∅} (h : C.slot st = StageSlot.inactive hc he) : C.Ψ st = id := by
  rw [Ψ, h]
  exact Φ.adjust_id st

theorem markerPair_eq (i : Fin P.cusp.count) (p : W.Carrier) :
    C.markerPair i p = ((C.E p (Sum.inr i)).fst 0, (C.E p (Sum.inr i)).snd) :=
  rfl

end Chain

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
