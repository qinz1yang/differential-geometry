module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Existence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainWithBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupplySlots

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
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
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundaryCompletion

def ofSupply (C : BoundaryCompletionData W g) : BoundaryCompletion W g where
  metric := C.metric
  agree := C.agree
  isOpen_agree := C.isOpen_agree
  far_subset_agree := C.far_subset_agree
  inner_eq_on_agree := C.inner_eq_on_agree
  inner_le := C.inner_le
  complete := C.complete

end BoundaryCompletion

namespace BoundaryScale

def ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) : BoundaryScale W g w Λ where
  rho := S.rho
  rho_pos := S.rho_pos
  smooth := S.scale_spec.1
  lipschitz := S.scale_spec.2.1
  volume_sandwich := S.scale_spec.2.2.1

theorem rho_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (p : W.Carrier) :
    (ofSupply S).rho p = S.rho p :=
  rfl

end BoundaryScale

namespace BoundaryCharts

def ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    BoundaryCharts W g (BoundaryCompletion.ofSupply S.completion) w Λ (BoundaryScale.ofSupply S) β Δ σs K σc μ b s b' s' ε
      γc βc Lmax τ γ δ εr e T V vs ζ Λz oM :=
  S.family

end BoundaryCharts

namespace Slots

def ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) :
    Slots S.boundaryCollar (BoundaryCompletion.ofSupply S.completion)
      (BoundaryCharts.ofSupply S) where
  stageTags := Φ.stageTags
  stageCore := Φ.stageCore
  stageEnlargement := Φ.stageEnlargement
  cutoff := Φ.cutoff
  stageMap := S.boundaryOriginalMap

theorem stageMap_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) :
    (ofSupply S Φ).stageMap = S.boundaryOriginalMap :=
  rfl

end Slots


namespace BoundarySeparatedCollar

theorem ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    BoundarySeparatedCollar S.boundaryCollar (BoundaryCompletion.ofSupply S.completion)
      (BoundaryCharts.ofSupply S) ↔ S.SeparatedCollarZero :=
  Iff.rfl

end BoundarySeparatedCollar

namespace Slots

theorem stageProj_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) (st : Fin 3) :
    (ofSupply S Φ).stageProj st = Φ.stageProj st :=
  rfl

theorem stageQ_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) (st : Fin 3) :
    (ofSupply S Φ).stageQ st = Φ.stageQ st :=
  rfl

theorem adjust_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) (st : Fin 3)
    (a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    (ofSupply S Φ).adjust st a = Φ.adjust st a :=
  rfl

theorem stageCloud_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) (st : Fin 3) :
    (ofSupply S Φ).stageCloud st = Φ.stageCloud st :=
  rfl

theorem stageCloudEnlarged_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) (st : Fin 3) :
    (ofSupply S Φ).stageCloudEnlarged st = Φ.stageCloudEnlarged st :=
  rfl

theorem cutoff_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) (st : Fin 3) :
    (ofSupply S Φ).cutoff st = Φ.cutoff st :=
  rfl

theorem stageCore_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) (st : Fin 3) :
    (ofSupply S Φ).stageCore st = Φ.stageCore st :=
  rfl

theorem stageEnlargement_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) (st : Fin 3) :
    (ofSupply S Φ).stageEnlargement st = Φ.stageEnlargement st :=
  rfl

theorem stageTags_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) (st : Fin 3) :
    (ofSupply S Φ).stageTags st = Φ.stageTags st :=
  rfl

end Slots

namespace BoundarySupplyCore

theorem stageCentres_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    stageCentres (BoundaryCompletion.ofSupply S.completion) (BoundaryScale.ofSupply S)
      (BoundaryCharts.ofSupply S) = S.stageCentres :=
  rfl

theorem scaleMarker_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    scaleMarker (BoundaryCompletion.ofSupply S.completion) (BoundaryScale.ofSupply S)
      (BoundaryCharts.ofSupply S) S.boundaryCollar = S.scaleMarker :=
  rfl

end BoundarySupplyCore

theorem zeroTag_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (k : ZeroIdx (M := BoundaryCompletion.ofSupply S.completion)
      (Bscale := BoundaryScale.ofSupply S) (F := BoundaryCharts.ofSupply S)) :
    zeroTag k = S.zeroTag k :=
  rfl

theorem zeroRadius_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (k : ZeroIdx (M := BoundaryCompletion.ofSupply S.completion)
      (Bscale := BoundaryScale.ofSupply S) (F := BoundaryCharts.ofSupply S)) :
    zeroRadius (BoundaryCompletion.ofSupply S.completion) (BoundaryScale.ofSupply S)
      (BoundaryCharts.ofSupply S) k = S.zeroRadius k :=
  rfl

theorem scaleCLM_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    (scaleCLM (P := S.boundaryCollar) (M := BoundaryCompletion.ofSupply S.completion)
      (Bscale := BoundaryScale.ofSupply S) (F := BoundaryCharts.ofSupply S)) = S.scaleCLM :=
  rfl

theorem circleRow_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    circleRow S.boundaryCollar (BoundaryCompletion.ofSupply S.completion) (BoundaryScale.ofSupply S)
      (BoundaryCharts.ofSupply S) (h := S.ba_spec.1) = S.circleRow :=
  rfl

theorem edgeRow_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    edgeRow S.boundaryCollar (BoundaryCompletion.ofSupply S.completion) (BoundaryScale.ofSupply S)
      (BoundaryCharts.ofSupply S) (h := S.ba_spec.2.1) = S.edgeRow :=
  rfl

theorem slimRow_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    slimRow S.boundaryCollar (BoundaryCompletion.ofSupply S.completion) (BoundaryScale.ofSupply S)
      (BoundaryCharts.ofSupply S) (h := S.ba_spec.2.2) = S.slimRow :=
  rfl

theorem boundaryList_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (st : Fin 3) (a : W.pieceInterior ⊤) :
    boundaryList S.boundaryCollar (BoundaryScale.ofSupply S) (Δ := Δ) st a =
      S.boundaryList st a :=
  rfl

namespace BoundarySupplyCore

theorem intSlotW_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    (t : BoundaryIntTag (M := BoundaryCompletion.ofSupply S.completion)
      (Bscale := BoundaryScale.ofSupply S) (F := BoundaryCharts.ofSupply S)) (y : W.Carrier) :
    intSlotW (BoundaryCompletion.ofSupply S.completion) (BoundaryScale.ofSupply S)
        (BoundaryCharts.ofSupply S) t y = S.intSlotW t y := by
  rcases t with j | j | j | i | b
  · have h : (Sum.inl j : S.IntTag) ≠ S.scaleTag := by
      simp [BoundarySupplyCore.scaleTag]
    simp only [intSlotW, BoundarySupplyCore.intSlotW, h, ite_false,
      BoundaryCompletion.ofSupply, BoundaryScale.ofSupply, BoundaryCharts.ofSupply]
    rfl
  · have h : (Sum.inr (Sum.inl j) : S.IntTag) ≠ S.scaleTag := by
      simp [BoundarySupplyCore.scaleTag]
    simp only [intSlotW, BoundarySupplyCore.intSlotW, h, ite_false,
      BoundaryCompletion.ofSupply, BoundaryScale.ofSupply, BoundaryCharts.ofSupply]
    rfl
  · have h : (Sum.inr (Sum.inr (Sum.inl j)) : S.IntTag) ≠ S.scaleTag := by
      simp [BoundarySupplyCore.scaleTag]
    simp only [intSlotW, BoundarySupplyCore.intSlotW, h, ite_false,
      BoundaryCompletion.ofSupply, BoundaryScale.ofSupply, BoundaryCharts.ofSupply]
    rfl
  · have h : (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) : S.IntTag) ≠ S.scaleTag := by
      simp [BoundarySupplyCore.scaleTag]
    simp only [intSlotW, BoundarySupplyCore.intSlotW, h, ite_false,
      BoundaryCompletion.ofSupply, BoundaryScale.ofSupply, BoundaryCharts.ofSupply]
    rfl
  · cases b
    · simp only [intSlotW, BoundarySupplyCore.intSlotW, BoundarySupplyCore.scaleTag, ite_true,
        BoundaryCompletion.ofSupply, BoundaryScale.ofSupply, BoundaryCharts.ofSupply]
    · have h : (Sum.inr (Sum.inr (Sum.inr (Sum.inr true))) : S.IntTag) ≠ S.scaleTag := by
        simp [BoundarySupplyCore.scaleTag]
      simp only [intSlotW, BoundarySupplyCore.intSlotW, h, ite_false,
        BoundaryCompletion.ofSupply, BoundaryScale.ofSupply, BoundaryCharts.ofSupply]
      rfl

end BoundarySupplyCore

theorem boundaryOriginalMap_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    boundaryOriginalMap S.boundaryCollar (BoundaryCompletion.ofSupply S.completion)
        (BoundaryScale.ofSupply S) (BoundaryCharts.ofSupply S) = S.boundaryOriginalMap := by
  funext y
  unfold boundaryOriginalMap Collapse.boundaryOriginalMap boundaryAugmentedMap
  congr 1
  funext t
  rcases t with t | b
  · exact BoundarySupplyCore.intSlotW_ofSupply S t y
  · rfl

theorem circleEta_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    circleEta (BoundaryCompletion.ofSupply S.completion) (BoundaryScale.ofSupply S)
      (BoundaryCharts.ofSupply S) = S.circleEta :=
  rfl

theorem edgeEta_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    edgeEta (BoundaryCompletion.ofSupply S.completion) (BoundaryScale.ofSupply S)
      (BoundaryCharts.ofSupply S) = S.edgeEta :=
  rfl

theorem slimEta_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    slimEta (BoundaryCompletion.ofSupply S.completion) (BoundaryScale.ofSupply S)
      (BoundaryCharts.ofSupply S) = S.slimEta :=
  rfl

theorem edgeHeightRaw_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    edgeHeightRaw (BoundaryCompletion.ofSupply S.completion) (BoundaryScale.ofSupply S)
      (BoundaryCharts.ofSupply S) = S.edgeHeightRaw :=
  rfl

namespace References

def ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
    {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}
    (R : BoundaryStageReferences (S := S) Φ st E eta row) :
    References S.boundaryCollar (BoundaryCompletion.ofSupply S.completion)
      (BoundaryScale.ofSupply S) (BoundaryCharts.ofSupply S) (Slots.ofSupply S Φ) st E eta row :=
  { planes := R.planes
    ref_mem := R.ref_mem
    coord_eq := R.coord_eq
    rpre_spec := R.rpre_spec
    pre_spec := R.pre_spec
    model_listed := R.model_listed
    model_unlisted := R.model_unlisted
    prune_boundary := R.prune_boundary }

theorem planes_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
    {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}
    (R : BoundaryStageReferences (S := S) Φ st E eta row) :
    (ofSupply S Φ R).planes = R.planes :=
  rfl

end References

namespace AugmentedData

def ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    (D : BoundaryAugmentedData (S := S) Φ) :
    AugmentedData S.boundaryCollar (BoundaryCompletion.ofSupply S.completion)
      (BoundaryScale.ofSupply S) (BoundaryCharts.ofSupply S) (Slots.ofSupply S Φ) where
  separated := D.separated
  circleRow := S.circleRow
  edgeRow := S.edgeRow
  slimRow := S.slimRow
  circle := References.ofSupply S Φ D.circle
  edge := References.ofSupply S Φ D.edge
  slim := References.ofSupply S Φ D.slim

end AugmentedData



namespace StageSlot

def ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) {D : BoundaryAugmentedData (S := S) Φ}
    {st : Fin 3} {Kj : ℕ} {Ξ sg cw : ℝ} :
    BoundaryStageSlot (S := S) D st Kj Ξ sg cw →
      StageSlot (AugmentedData.ofSupply S Φ D) st Kj Ξ sg cw
  | .active O => .active O
  | .inactive hc he => .inactive hc he

theorem map_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) {D : BoundaryAugmentedData (S := S) Φ}
    {st : Fin 3} {Kj : ℕ} {Ξ sg cw : ℝ}
    (σ : BoundaryStageSlot (S := S) D st Kj Ξ sg cw) :
    (ofSupply S Φ σ).map = σ.map := by
  cases σ <;> rfl

end StageSlot



end DifferentialGeometry.Geometry.Collapse.BoundaryStage
