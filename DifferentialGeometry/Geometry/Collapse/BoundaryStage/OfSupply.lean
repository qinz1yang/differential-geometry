module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Existence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainWithBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlot
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageNativeOutput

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
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace OfSupply.BoundaryCompletion

def ofSupply (C : BoundaryCompletionData W g) : BoundaryCompletion W g where
  metric := C.metric
  agree := C.agree
  isOpen_agree := C.isOpen_agree
  far_subset_agree := C.far_subset_agree
  inner_eq_on_agree := C.inner_eq_on_agree
  inner_le := C.inner_le
  complete := C.complete

theorem metric_ofSupply (C : BoundaryCompletionData W g) :
    (ofSupply C).metric = C.metric :=
  rfl

theorem complete_ofSupply (C : BoundaryCompletionData W g) :
    (ofSupply C).complete = C.complete :=
  rfl

end OfSupply.BoundaryCompletion

namespace OfSupply.BoundaryScale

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

end OfSupply.BoundaryScale

namespace OfSupply.BoundaryCharts

def ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    BoundaryCharts W g (BoundaryCompletion.ofSupply S.completion) w Λ (BoundaryScale.ofSupply S) β Δ σs K σc μ b s b' s' ε
      γc βc Lmax τ γ δ εr e T V vs ζ Λz oM :=
  S.family

theorem ofSupply_eq (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    ofSupply S = S.family :=
  rfl

theorem family_eq_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    S.family = BoundaryCharts.ofSupply S :=
  rfl

end OfSupply.BoundaryCharts

namespace Slots

def ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S) :
    Slots S.boundaryCollar (OfSupply.BoundaryCompletion.ofSupply S.completion)
      (OfSupply.BoundaryCharts.ofSupply S) where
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
    BoundarySeparatedCollar S.boundaryCollar (OfSupply.BoundaryCompletion.ofSupply S.completion)
      (OfSupply.BoundaryCharts.ofSupply S) ↔ S.SeparatedCollarZero :=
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



theorem stageCentres_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    stageCentres (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
      (OfSupply.BoundaryCharts.ofSupply S) = S.stageCentres :=
  rfl

theorem scaleMarker_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    scaleMarker (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
      (OfSupply.BoundaryCharts.ofSupply S) S.boundaryCollar = S.scaleMarker :=
  rfl



theorem zeroTag_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (k : ZeroIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) :
    zeroTag k = S.zeroTag k :=
  rfl

theorem zeroRadius_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (k : ZeroIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) :
    zeroRadius (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
      (OfSupply.BoundaryCharts.ofSupply S) k = S.zeroRadius k :=
  rfl

theorem scaleCLM_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    (scaleCLM (P := S.boundaryCollar) (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) = S.scaleCLM :=
  rfl

theorem circleRow_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    circleRow S.boundaryCollar (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
      (OfSupply.BoundaryCharts.ofSupply S) (h := S.ba_spec.1) = S.circleRow :=
  rfl

theorem edgeRow_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    edgeRow S.boundaryCollar (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
      (OfSupply.BoundaryCharts.ofSupply S) (h := S.ba_spec.2.1) = S.edgeRow :=
  rfl

theorem slimRow_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    slimRow S.boundaryCollar (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
      (OfSupply.BoundaryCharts.ofSupply S) (h := S.ba_spec.2.2) = S.slimRow :=
  rfl

theorem boundaryList_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (st : Fin 3) (a : W.pieceInterior ⊤) :
    boundaryList S.boundaryCollar (OfSupply.BoundaryScale.ofSupply S) (Δ := Δ) st a =
      S.boundaryList st a :=
  rfl



theorem intSlotW_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    (t : BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) (y : W.Carrier) :
    intSlotW (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
        (OfSupply.BoundaryCharts.ofSupply S) t y = S.intSlotW t y := by
  rcases t with j | j | j | i | b
  · have h : (Sum.inl j : S.IntTag) ≠ S.scaleTag := by
      simp [BoundarySupplyCore.scaleTag]
    simp only [intSlotW, BoundarySupplyCore.intSlotW, h, ite_false,
      OfSupply.BoundaryCompletion.ofSupply, OfSupply.BoundaryScale.ofSupply, OfSupply.BoundaryCharts.ofSupply]
    rfl
  · have h : (Sum.inr (Sum.inl j) : S.IntTag) ≠ S.scaleTag := by
      simp [BoundarySupplyCore.scaleTag]
    simp only [intSlotW, BoundarySupplyCore.intSlotW, h, ite_false,
      OfSupply.BoundaryCompletion.ofSupply, OfSupply.BoundaryScale.ofSupply, OfSupply.BoundaryCharts.ofSupply]
    rfl
  · have h : (Sum.inr (Sum.inr (Sum.inl j)) : S.IntTag) ≠ S.scaleTag := by
      simp [BoundarySupplyCore.scaleTag]
    simp only [intSlotW, BoundarySupplyCore.intSlotW, h, ite_false,
      OfSupply.BoundaryCompletion.ofSupply, OfSupply.BoundaryScale.ofSupply, OfSupply.BoundaryCharts.ofSupply]
    rfl
  · have h : (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) : S.IntTag) ≠ S.scaleTag := by
      simp [BoundarySupplyCore.scaleTag]
    simp only [intSlotW, BoundarySupplyCore.intSlotW, h, ite_false,
      OfSupply.BoundaryCompletion.ofSupply, OfSupply.BoundaryScale.ofSupply, OfSupply.BoundaryCharts.ofSupply]
    rfl
  · cases b
    · simp only [intSlotW, BoundarySupplyCore.intSlotW, BoundarySupplyCore.scaleTag, ite_true,
        OfSupply.BoundaryCompletion.ofSupply, OfSupply.BoundaryScale.ofSupply, OfSupply.BoundaryCharts.ofSupply]
    · have h : (Sum.inr (Sum.inr (Sum.inr (Sum.inr true))) : S.IntTag) ≠ S.scaleTag := by
        simp [BoundarySupplyCore.scaleTag]
      simp only [intSlotW, BoundarySupplyCore.intSlotW, h, ite_false,
        OfSupply.BoundaryCompletion.ofSupply, OfSupply.BoundaryScale.ofSupply, OfSupply.BoundaryCharts.ofSupply]
      rfl



theorem boundaryOriginalMap_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    boundaryOriginalMap S.boundaryCollar (OfSupply.BoundaryCompletion.ofSupply S.completion)
        (OfSupply.BoundaryScale.ofSupply S) (OfSupply.BoundaryCharts.ofSupply S) = S.boundaryOriginalMap := by
  funext y
  unfold boundaryOriginalMap Collapse.boundaryOriginalMap boundaryAugmentedMap
  congr 1
  funext t
  rcases t with t | b
  · exact BoundaryStage.intSlotW_ofSupply S t y
  · rfl

theorem circleEta_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    circleEta (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
      (OfSupply.BoundaryCharts.ofSupply S) = S.circleEta :=
  rfl

theorem edgeEta_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    edgeEta (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
      (OfSupply.BoundaryCharts.ofSupply S) = S.edgeEta :=
  rfl

theorem slimEta_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    slimEta (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
      (OfSupply.BoundaryCharts.ofSupply S) = S.slimEta :=
  rfl

theorem edgeHeightRaw_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    edgeHeightRaw (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
      (OfSupply.BoundaryCharts.ofSupply S) = S.edgeHeightRaw :=
  rfl

theorem intTag_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) = S.IntTag :=
  rfl

theorem boundaryAmbient_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
      (Fin S.boundaryCollar.cusp.count) =
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) :=
  rfl

theorem markerIdx_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) :
    MarkerIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) = S.MarkerIdx :=
  rfl

theorem markerTag_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    (m : MarkerIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) :
    markerTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) m = S.markerTag m := by
  rcases m with j | j | j <;> rfl

theorem markerCentre_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    (m : MarkerIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) :
    markerCentre (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) m = S.markerCentre m := by
  rcases m with j | j | j <;> rfl

theorem markerStage_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    (m : MarkerIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) :
    markerStage (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) m = S.markerStage m := by
  rcases m with j | j | j <;> rfl

theorem markerCore7_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    (m : MarkerIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) :
    markerCore7 (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
      (OfSupply.BoundaryCharts.ofSupply S) m = S.markerCore7 m := by
  rcases m with j | j | j <;> rfl

theorem markerCLM_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    (m : MarkerIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) :
    markerCLM (P := S.boundaryCollar) (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) m = S.markerCLM m := by
  rcases m with j | j | j <;> rfl

theorem markerBlockCLM_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    (m : MarkerIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) :
    markerBlockCLM (P := S.boundaryCollar) (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) m = S.markerBlockCLM m := by
  rcases m with j | j | j <;> rfl

theorem zeroBlockCLM_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    (k : ZeroIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)) :
    zeroBlockCLM (P := S.boundaryCollar) (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) k = S.zeroBlockCLM k := by
  rfl

namespace References

def ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
    {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}
    (R : BoundaryStageReferences (S := S) Φ st E eta row) :
    References S.boundaryCollar (OfSupply.BoundaryCompletion.ofSupply S.completion)
      (OfSupply.BoundaryScale.ofSupply S) (OfSupply.BoundaryCharts.ofSupply S) (Slots.ofSupply S Φ) st E eta row :=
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

theorem full_marker_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
    {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}
    {R : BoundaryStageReferences (S := S) Φ st E eta row} {Γ sg eg : ℝ}
    (hR : Collapse.BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg) :
    ∀ εc σ : ℝ, 0 < εc → 0 ≤ σ → σ ≤ εc / 10000 →
      ∀ (x₀ : W.pieceInterior ⊤)
        (m : MarkerIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
          (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)),
        markerStage (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
            (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) m = st →
        ∀ p ∈ markerCore7 (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
            (OfSupply.BoundaryCharts.ofSupply S) m,
        ∀ y ∈ (Slots.ofSupply S Φ).stageCloud st,
          (closedBall y (80 * εc⁻¹ *
              (References.ofSupply S Φ R).planes.radius x₀ σ
                (fun q : W.pieceInterior ⊤ => (OfSupply.BoundaryScale.ofSupply S).rho q) y) ∩
            ball ((Slots.ofSupply S Φ).stageProj st
                ((Slots.ofSupply S Φ).stageMap p.val)) (8 * εc⁻¹ *
              (References.ofSupply S Φ R).planes.radius x₀ σ
                (fun q : W.pieceInterior ⊤ => (OfSupply.BoundaryScale.ofSupply S).rho q)
                ((Slots.ofSupply S Φ).stageProj st
                  ((Slots.ofSupply S Φ).stageMap p.val)))).Nonempty →
          markerCLM (P := S.boundaryCollar) (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
              (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) m y =
              (OfSupply.BoundaryScale.ofSupply S).rho (markerCentre m) ∧
            (References.ofSupply S Φ R).planes.plane y ≤
              LinearMap.ker (markerCLM (P := S.boundaryCollar)
                (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
                (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) m :
                BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
                  (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
                  (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ) := by
  intro εc σ hε hσ hσε x₀ m hm p hp y hy hmeet
  rw [markerStage_ofSupply] at hm
  rw [markerCore7_ofSupply] at hp
  have hy' : y ∈ Φ.stageCloud st := by
    rw [Slots.stageCloud_ofSupply] at hy
    exact hy
  have hmeet' : (closedBall y (80 * εc⁻¹ *
        R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
      ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
        R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q)
        (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty := by
    cases boundaryAmbient_ofSupply S
    change (closedBall y (80 * εc⁻¹ *
        R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
      ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
        R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q)
        (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty at hmeet
    exact hmeet
  have h := hR.full_marker εc σ hε hσ hσε x₀ m hm p hp y hy' hmeet'
  convert h using 1
  · rw [markerCLM_ofSupply, OfSupply.BoundaryScale.rho_ofSupply, markerCentre_ofSupply]
    rfl
  · simp only [References.planes_ofSupply, markerCLM_ofSupply]
    rfl

theorem zero_block_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
    {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}
    {R : BoundaryStageReferences (S := S) Φ st E eta row} {Γ sg eg : ℝ}
    (hR : Collapse.BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg) :
    ∀ εc σ : ℝ, 0 < εc → σ ≤ εc / 10000 →
      ∀ (x₀ : W.pieceInterior ⊤)
        (k : ZeroIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
          (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
        (p : W.pieceInterior ⊤),
        (Slots.ofSupply S Φ).stageProj st ((Slots.ofSupply S Φ).stageMap p.val) ∈
          (Slots.ofSupply S Φ).stageCloud st →
        200 * zeroRadius (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
            (OfSupply.BoundaryCharts.ofSupply S) k / T < (OfSupply.BoundaryScale.ofSupply S).rho p →
        ∀ y ∈ (Slots.ofSupply S Φ).stageCloud st,
          (closedBall y (80 * εc⁻¹ *
              (References.ofSupply S Φ R).planes.radius x₀ σ
                (fun q : W.pieceInterior ⊤ => (OfSupply.BoundaryScale.ofSupply S).rho q) y) ∩
            ball ((Slots.ofSupply S Φ).stageProj st
                ((Slots.ofSupply S Φ).stageMap p.val)) (8 * εc⁻¹ *
              (References.ofSupply S Φ R).planes.radius x₀ σ
                (fun q : W.pieceInterior ⊤ => (OfSupply.BoundaryScale.ofSupply S).rho q)
                ((Slots.ofSupply S Φ).stageProj st
                  ((Slots.ofSupply S Φ).stageMap p.val)))).Nonempty →
          zeroBlockCLM (P := S.boundaryCollar) (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
              (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) k y = 0 ∧
            (References.ofSupply S Φ R).planes.plane y ≤
              LinearMap.ker (zeroBlockCLM (P := S.boundaryCollar)
                (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
                (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) k :
                BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
                  (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
                  (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  intro εc σ hε hσε x₀ k p hx hρ y hy hmeet
  have hx' : Φ.stageProj st (S.boundaryOriginalMap p.val) ∈ Φ.stageCloud st := by
    rw [Slots.stageCloud_ofSupply] at hx
    exact hx
  have hy' : y ∈ Φ.stageCloud st := by
    rw [Slots.stageCloud_ofSupply] at hy
    exact hy
  have hρ' : 200 * S.zeroRadius k / T < S.rho p := by
    simpa only [zeroRadius_ofSupply, OfSupply.BoundaryScale.rho_ofSupply] using hρ
  have hmeet' : (closedBall y (80 * εc⁻¹ *
        R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
      ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
        R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q)
        (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty := by
    cases boundaryAmbient_ofSupply S
    change (closedBall y (80 * εc⁻¹ *
        R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
      ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
        R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q)
        (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty at hmeet
    exact hmeet
  have h := hR.zero_block εc σ hε hσε x₀ k p hx' hρ' y hy' hmeet'
  convert h using 1
  · simp only [zeroBlockCLM_ofSupply]
    rfl
  · simp only [References.planes_ofSupply, zeroBlockCLM_ofSupply]
    rfl

theorem normal_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
    {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}
    {R : BoundaryStageReferences (S := S) Φ st E eta row} {Γ sg eg : ℝ}
    (hR : Collapse.BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg) :
    ∀ x ∈ (Slots.ofSupply S Φ).stageCloud st,
      ∀ q : W.pieceInterior ⊤,
        (Slots.ofSupply S Φ).stageProj st
          ((Slots.ofSupply S Φ).stageMap q.val) = x →
        ∀ v : TangentSpace W.model q.val,
          ‖((References.ofSupply S Φ R).planes.plane x)ᗮ.starProjection
              ((Slots.ofSupply S Φ).stageProj st
                (mvfderiv W.model (Slots.ofSupply S Φ).stageMap q.val v))‖ ≤
            eg * Real.sqrt (g.inner q.val v v) := by
  intro x hx q hq v
  convert hR.normal x hx q hq v using 2
  · exact boundaryAmbient_ofSupply S
  · rfl
  · simp only [References.planes_ofSupply, Slots.stageMap_ofSupply,
      Slots.stageProj_ofSupply]
    rfl

theorem scale_zero_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
    {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}
    {R : BoundaryStageReferences (S := S) Φ st E eta row} {Γ sg eg : ℝ}
    (hR : Collapse.BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg) :
    st = 0 → ∀ x ∈ (Slots.ofSupply S Φ).stageCloud st,
      (References.ofSupply S Φ R).planes.plane x ≤
        LinearMap.ker (scaleCLM (P := S.boundaryCollar)
          (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
          (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) :
          BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
            (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
            (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ) := by
  intro hst x hx
  rw [scaleCLM_ofSupply]
  change (R.planes.plane x) ≤
    LinearMap.ker (S.scaleCLM : BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ)
  exact hR.scale_zero hst x hx

theorem small_pp_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
    {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}
    {R : BoundaryStageReferences (S := S) Φ st E eta row} {Γ sg eg : ℝ}
    (hR : Collapse.BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg) :
    ∀ x ∈ (Slots.ofSupply S Φ).stageCloud st,
      ∀ q : W.pieceInterior ⊤,
        (Slots.ofSupply S Φ).stageProj st
          ((Slots.ofSupply S Φ).stageMap q.val) = x →
        ∀ m : MarkerIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
            (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S),
          (OfSupply.BoundaryScale.ofSupply S).rho (markerCentre m) <
              (OfSupply.BoundaryScale.ofSupply S).rho q / 5 →
            (References.ofSupply S Φ R).planes.plane x ≤
              LinearMap.ker (markerCLM (P := S.boundaryCollar)
                (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
                (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) m :
                BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
                  (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
                  (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ) := by
  intro x hx q hq m hm
  rw [OfSupply.BoundaryScale.rho_ofSupply, markerCentre_ofSupply] at hm
  rw [markerCLM_ofSupply]
  change (R.planes.plane x) ≤
    LinearMap.ker (S.markerCLM m :
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ)
  exact hR.small_pp x hx q hq m hm

theorem small_block_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
    {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}
    {R : BoundaryStageReferences (S := S) Φ st E eta row} {Γ sg eg : ℝ}
    (hR : Collapse.BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg) :
    ∀ x (hx : x ∈ (Slots.ofSupply S Φ).stageCloud st)
      (m : MarkerIdx (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
        (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)),
      (OfSupply.BoundaryScale.ofSupply S).rho (markerCentre m) ≤
        smallBlockFactor st * (OfSupply.BoundaryScale.ofSupply S).rho
          ((References.ofSupply S Φ R).planes.ref ⟨x, hx⟩) →
      (References.ofSupply S Φ R).planes.plane x ≤
        LinearMap.ker (markerBlockCLM (P := S.boundaryCollar)
          (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
          (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S) m :
          BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
            (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
            (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  intro x hx m hm
  rw [References.planes_ofSupply] at hm
  rw [OfSupply.BoundaryScale.rho_ofSupply, markerCentre_ofSupply] at hm
  rw [markerBlockCLM_ofSupply]
  change (R.planes.plane x) ≤
    LinearMap.ker (S.markerBlockCLM m : BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))
  exact hR.small_block x hx m hm

namespace BoundaryEnhancedPlaneSpecWithComparableRadii

theorem ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
    {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}
    {R : BoundaryStageReferences (S := S) Φ st E eta row} {Γ sg eg : ℝ}
    (hR : Collapse.BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg) :
    BoundaryEnhancedPlaneSpecWithComparableRadii
      (P := S.boundaryCollar) (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
      (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S)
      (Φ := Slots.ofSupply S Φ) (st := st) (E := E) (eta := eta) (row := row)
      (References.ofSupply S Φ R) Γ sg eg :=
  { prune_slot := hR.prune_slot
    cloud_subset := hR.cloud_subset
    radius_mcb := hR.radius_mcb
    preimage_comparable := hR.preimage_comparable
    dimension := hR.dimension
    cloudy := hR.cloudy
    normal := normal_ofSupply S Φ hR
    small_pp := small_pp_ofSupply S Φ hR
    scale_zero := scale_zero_ofSupply S Φ hR
    small_block := small_block_ofSupply S Φ hR
    full_marker := full_marker_ofSupply S Φ hR
    zero_block := zero_block_ofSupply S Φ hR }

end BoundaryEnhancedPlaneSpecWithComparableRadii

namespace AugmentedData

def ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    (D : BoundaryAugmentedData (S := S) Φ) :
    AugmentedData S.boundaryCollar (OfSupply.BoundaryCompletion.ofSupply S.completion)
      (OfSupply.BoundaryScale.ofSupply S) (OfSupply.BoundaryCharts.ofSupply S) (Slots.ofSupply S Φ) where
  separated := D.separated
  circleRow := S.circleRow
  edgeRow := S.edgeRow
  slimRow := S.slimRow
  circle := References.ofSupply S Φ D.circle
  edge := References.ofSupply S Φ D.edge
  slim := References.ofSupply S Φ D.slim

end AugmentedData

namespace AugmentedPlaneModel

def ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    {Γ Sg eg : Fin 3 → ℝ}
    (DP : Collapse.BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg) :
    AugmentedPlaneModel S.boundaryCollar (OfSupply.BoundaryCompletion.ofSupply S.completion)
      (OfSupply.BoundaryScale.ofSupply S) (OfSupply.BoundaryCharts.ofSupply S)
      (Slots.ofSupply S (actualSlots S)) Γ Sg eg where
  toAugmentedData := AugmentedData.ofSupply S (actualSlots S) DP.toBoundaryAugmentedData
  circle_spec := BoundaryEnhancedPlaneSpecWithComparableRadii.ofSupply S (actualSlots S) DP.circle_spec
  edge_spec := BoundaryEnhancedPlaneSpecWithComparableRadii.ofSupply S (actualSlots S) DP.edge_spec
  slim_spec := BoundaryEnhancedPlaneSpecWithComparableRadii.ofSupply S (actualSlots S) DP.slim_spec

end AugmentedPlaneModel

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

theorem stageZeroCutoff_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {D : BoundaryAugmentedData (S := S) Φ} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) :
    letI := inducedMetricSpace (OfSupply.BoundaryCompletion.ofSupply S.completion).metric
    (ContDiff ℝ ∞ ((Slots.ofSupply S Φ).cutoff 0) ∧
      (∀ z : BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
          (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
          (Fin S.boundaryCollar.cusp.count), (Slots.ofSupply S Φ).cutoff 0 z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : W.pieceInterior ⊤,
        (∃ j ∈ stageCentres (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
            (OfSupply.BoundaryCharts.ofSupply S) 0,
          dist p j < 200 * (OfSupply.BoundaryScale.ofSupply S).rho j ∧
            ‖circleEta (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
              (OfSupply.BoundaryCharts.ofSupply S) j p‖ < 6) →
        (Slots.ofSupply S Φ).cutoff 0 ((Slots.ofSupply S Φ).stageMap p.val) = 1) ∧
      (∀ p : W.Carrier, (Slots.ofSupply S Φ).stageMap p ∈ tsupport ((Slots.ofSupply S Φ).cutoff 0) →
        ∃ q : W.pieceInterior ⊤, q.val = p ∧
          ∃ j ∈ stageCentres (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
              (OfSupply.BoundaryCharts.ofSupply S) 0,
            dist q j < 200 * (OfSupply.BoundaryScale.ofSupply S).rho j ∧
              ‖circleEta (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
                (OfSupply.BoundaryCharts.ofSupply S) j q‖ ≤ 13 / 2) ∧
      ∀ p : W.Carrier,
        ‖fderiv ℝ ((Slots.ofSupply S Φ).cutoff 0) ((Slots.ofSupply S Φ).stageMap p)‖ ≤
          bcut / (OfSupply.BoundaryScale.ofSupply S).rho p) := by
  convert C.cutoff_bindings.1 using 1
  · exact Iff.rfl
  · simp only [boundaryAmbient_ofSupply S]
    exact Iff.rfl

theorem stageOneCutoff_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {D : BoundaryAugmentedData (S := S) Φ} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) :
    letI := inducedMetricSpace (OfSupply.BoundaryCompletion.ofSupply S.completion).metric
    (ContDiffOn ℝ ∞ ((Slots.ofSupply S Φ).cutoff 1)
        {z | 0 < scaleMarker (OfSupply.BoundaryCompletion.ofSupply S.completion)
          (OfSupply.BoundaryScale.ofSupply S) (OfSupply.BoundaryCharts.ofSupply S) S.boundaryCollar z} ∧
      (∀ z : BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
          (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
          (Fin S.boundaryCollar.cusp.count), (Slots.ofSupply S Φ).cutoff 1 z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : W.pieceInterior ⊤,
        (∃ j ∈ stageCentres (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
            (OfSupply.BoundaryCharts.ofSupply S) 1,
          dist p j < 100 * Δ * (OfSupply.BoundaryScale.ofSupply S).rho j ∧
            |edgeEta (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
              (OfSupply.BoundaryCharts.ofSupply S) j p| < 6 * Δ ∧
            edgeHeightRaw (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
              (OfSupply.BoundaryCharts.ofSupply S) p < 6 * Δ) →
        (Slots.ofSupply S Φ).cutoff 1
          ((Slots.ofSupply S Φ).adjust 0
            ((fun st => StageSlot.ofSupply S Φ (C.slot st)) 0).map
            ((Slots.ofSupply S Φ).stageMap p.val)) = 1) ∧
      (∀ p : W.Carrier,
        (Slots.ofSupply S Φ).adjust 0
            ((fun st => StageSlot.ofSupply S Φ (C.slot st)) 0).map
            ((Slots.ofSupply S Φ).stageMap p) ∈ tsupport ((Slots.ofSupply S Φ).cutoff 1) →
        ∃ q : W.pieceInterior ⊤, q.val = p ∧
          ∃ j ∈ stageCentres (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
              (OfSupply.BoundaryCharts.ofSupply S) 1,
            dist q j < 100 * Δ * (OfSupply.BoundaryScale.ofSupply S).rho j ∧
              |edgeEta (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
                (OfSupply.BoundaryCharts.ofSupply S) j q| < 7 * Δ ∧
              edgeHeightRaw (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
                (OfSupply.BoundaryCharts.ofSupply S) q < 7 * Δ) ∧
      ∀ p : W.Carrier, ∀ t ∈ Icc (0 : ℝ) 1,
        0 < scaleMarker (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
          (OfSupply.BoundaryCharts.ofSupply S) S.boundaryCollar
          ((1 - t) • (Slots.ofSupply S Φ).stageMap p +
            t • (Slots.ofSupply S Φ).adjust 0
              ((fun st => StageSlot.ofSupply S Φ (C.slot st)) 0).map
              ((Slots.ofSupply S Φ).stageMap p)) ∧
        ‖fderiv ℝ ((Slots.ofSupply S Φ).cutoff 1)
          ((1 - t) • (Slots.ofSupply S Φ).stageMap p +
            t • (Slots.ofSupply S Φ).adjust 0
              ((fun st => StageSlot.ofSupply S Φ (C.slot st)) 0).map
              ((Slots.ofSupply S Φ).stageMap p))‖ ≤
          bcut / (OfSupply.BoundaryScale.ofSupply S).rho p) := by
  convert C.cutoff_bindings.2.1 using 1
  · simp only [BoundaryStage.scaleMarker_ofSupply, boundaryAmbient_ofSupply S]
    exact Iff.rfl
  · simp only [BoundaryStage.scaleMarker_ofSupply, boundaryAmbient_ofSupply S,
      Slots.cutoff_ofSupply, Slots.stageMap_ofSupply, Slots.adjust_ofSupply,
      StageSlot.map_ofSupply, BoundaryStage.stageCentres_ofSupply,
      edgeEta_ofSupply, edgeHeightRaw_ofSupply, OfSupply.BoundaryScale.rho_ofSupply]
    exact Iff.rfl

theorem stageTwoCutoff_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {D : BoundaryAugmentedData (S := S) Φ} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) :
    letI := inducedMetricSpace (OfSupply.BoundaryCompletion.ofSupply S.completion).metric
    (ContDiff ℝ ∞ ((Slots.ofSupply S Φ).cutoff 2) ∧
      (∀ z : BoundaryAmbient (BoundaryIntTag (M := OfSupply.BoundaryCompletion.ofSupply S.completion)
          (Bscale := OfSupply.BoundaryScale.ofSupply S) (F := OfSupply.BoundaryCharts.ofSupply S))
          (Fin S.boundaryCollar.cusp.count), (Slots.ofSupply S Φ).cutoff 2 z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : W.pieceInterior ⊤,
        (∃ j ∈ stageCentres (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
            (OfSupply.BoundaryCharts.ofSupply S) 2,
          dist p j < 1000000 * Δ * (OfSupply.BoundaryScale.ofSupply S).rho j ∧
            |slimEta (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
              (OfSupply.BoundaryCharts.ofSupply S) j p| < 6 * (10 ^ 5 * Δ)) →
        (Slots.ofSupply S Φ).cutoff 2
          ((Slots.ofSupply S Φ).adjust 1
            ((fun st => StageSlot.ofSupply S Φ (C.slot st)) 1).map
            ((Slots.ofSupply S Φ).adjust 0
              ((fun st => StageSlot.ofSupply S Φ (C.slot st)) 0).map
              ((Slots.ofSupply S Φ).stageMap p.val))) = 1) ∧
      (∀ p : W.Carrier,
        (Slots.ofSupply S Φ).adjust 1
            ((fun st => StageSlot.ofSupply S Φ (C.slot st)) 1).map
            ((Slots.ofSupply S Φ).adjust 0
              ((fun st => StageSlot.ofSupply S Φ (C.slot st)) 0).map
              ((Slots.ofSupply S Φ).stageMap p)) ∈ tsupport ((Slots.ofSupply S Φ).cutoff 2) →
        ∃ q : W.pieceInterior ⊤, q.val = p ∧
          ∃ j ∈ stageCentres (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
              (OfSupply.BoundaryCharts.ofSupply S) 2,
            dist q j < 1000000 * Δ * (OfSupply.BoundaryScale.ofSupply S).rho j ∧
              |slimEta (OfSupply.BoundaryCompletion.ofSupply S.completion) (OfSupply.BoundaryScale.ofSupply S)
                (OfSupply.BoundaryCharts.ofSupply S) j q| < 7 * (10 ^ 5 * Δ)) ∧
      ∀ p : W.Carrier, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ ((Slots.ofSupply S Φ).cutoff 2)
          ((1 - t) • (Slots.ofSupply S Φ).stageMap p +
            t • (Slots.ofSupply S Φ).adjust 1
              ((fun st => StageSlot.ofSupply S Φ (C.slot st)) 1).map
              ((Slots.ofSupply S Φ).adjust 0
                ((fun st => StageSlot.ofSupply S Φ (C.slot st)) 0).map
                ((Slots.ofSupply S Φ).stageMap p)))‖ ≤
          bcut / (OfSupply.BoundaryScale.ofSupply S).rho p) := by
  convert C.cutoff_bindings.2.2 using 1
  · exact Iff.rfl
  · simp only [boundaryAmbient_ofSupply S, Slots.cutoff_ofSupply,
      Slots.stageMap_ofSupply, Slots.adjust_ofSupply, StageSlot.map_ofSupply,
      BoundaryStage.stageCentres_ofSupply, slimEta_ofSupply,
      OfSupply.BoundaryScale.rho_ofSupply]
    exact Iff.rfl

theorem stageCutoffBindings_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {D : BoundaryAugmentedData (S := S) Φ} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) :
    StageCutoffBindings S.boundaryCollar (OfSupply.BoundaryCompletion.ofSupply S.completion)
      (OfSupply.BoundaryScale.ofSupply S) (OfSupply.BoundaryCharts.ofSupply S) (Slots.ofSupply S Φ) bcut
      (AugmentedData.ofSupply S Φ D)
      (fun st => StageSlot.ofSupply S Φ (C.slot st)) := by
  unfold StageCutoffBindings
  exact ⟨stageZeroCutoff_ofSupply S Φ C, stageOneCutoff_ofSupply S Φ C,
    stageTwoCutoff_ofSupply S Φ C⟩

namespace Chain

def ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {D : BoundaryAugmentedData (S := S) Φ} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) :
    Chain (AugmentedData.ofSupply S Φ D) Kj Ξ Sg eg c cw bcut bder κ where
  numbers := C.numbers
  slot := fun st => StageSlot.ofSupply S Φ (C.slot st)
  cutoff_bindings := stageCutoffBindings_ofSupply S Φ C

theorem numbers_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {D : BoundaryAugmentedData (S := S) Φ} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) :
    (ofSupply S Φ C).numbers = C.numbers :=
  rfl

theorem slot_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    {D : BoundaryAugmentedData (S := S) Φ} {Kj : ℕ}
    {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : Collapse.BoundaryStageChain (S := S) D Kj Ξ Sg eg c cw bcut bder κ) (st : Fin 3) :
    (ofSupply S Φ C).slot st = StageSlot.ofSupply S Φ (C.slot st) :=
  rfl

end Chain

namespace WithBounds

def ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    {Γ Sg eg : Fin 3 → ℝ}
    {DP : Collapse.BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg}
    {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
    (W : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj) :
    WithBounds S.boundaryCollar (OfSupply.BoundaryCompletion.ofSupply S.completion)
      (OfSupply.BoundaryScale.ofSupply S) (OfSupply.BoundaryCharts.ofSupply S)
      (Slots.ofSupply S (actualSlots S)) (AugmentedPlaneModel.ofSupply S DP)
      Kj Ξ c cw bcut bder κ cadj where
  toChain := Chain.ofSupply S (actualSlots S) W.toChain
  std := W.std
  validity := W.validity
  deriv_bound := by
    intro p
    convert W.deriv_bound p using 1
    rw [Slots.stageMap_ofSupply]
    exact Iff.rfl

end WithBounds

namespace AugmentedPlaneModel

theorem toAugmentedData_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    {Γ Sg eg : Fin 3 → ℝ}
    (DP : Collapse.BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg) :
    (ofSupply S DP).toAugmentedData =
      AugmentedData.ofSupply S (actualSlots S) DP.toBoundaryAugmentedData :=
  rfl

end AugmentedPlaneModel

namespace WithBounds

theorem toChain_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    {Γ Sg eg : Fin 3 → ℝ}
    {DP : Collapse.BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg}
    {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
    (W : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj) :
    (ofSupply S W).toChain = Chain.ofSupply S (actualSlots S) W.toChain :=
  rfl

theorem std_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    {Γ Sg eg : Fin 3 → ℝ}
    {DP : Collapse.BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg}
    {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
    (W : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj) :
    (ofSupply S W).std = W.std :=
  rfl

theorem validity_ofSupply (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM)
    {Γ Sg eg : Fin 3 → ℝ}
    {DP : Collapse.BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg}
    {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
    (W : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj) :
    (ofSupply S W).validity = W.validity :=
  rfl

end WithBounds

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
