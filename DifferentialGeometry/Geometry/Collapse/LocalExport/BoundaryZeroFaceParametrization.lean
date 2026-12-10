module

public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelFaceStandard
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainDerivativeBounds
public import DifferentialGeometry.Topology.Embedding.CrossModelPartial
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.Manifold.ConnectedInterior
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreGeometry
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.FacesLabelsLayer
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.OfSupply
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.OfSupplyAgreement
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeSupportLink
import all Mathlib.Geometry.Manifold.Immersion

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

universe u

theorem not_compactSpace_pieceInterior_top {W : CompactCarrier.{u}}
    [ConnectedSpace W.Carrier] (x₀ : W.pieceInterior ⊤) {y : W.Carrier}
    (hy : W.model.IsBoundaryPoint y) : ¬ CompactSpace (W.pieceInterior ⊤) := by
  have hx : x₀.1 ∈ W.model.interior W.Carrier := by
    rw [← DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top]
    exact x₀.2
  have h := not_compactSpace_interior_of_isBoundaryPoint (I := W.model) (M := W.Carrier)
    ⟨x₀.1, hx⟩ hy
  change ¬ CompactSpace ↥((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) : Set W.Carrier)
  rw [DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top]
  exact h

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : BoundaryStage.Slots P M F}
  {Γ Sg eg : Fin 3 → ℝ} {DP : BoundaryStage.AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}


namespace LocalExport


theorem face_param
    (C : BoundaryStage.WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = BoundaryStage.boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : BoundaryStage.MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        BoundaryStage.markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      BoundaryStage.markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (k : BoundaryStage.ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (hzt : ∀ st, BoundaryStage.zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BoundaryStage.BoundaryIntTag (M := M) (Bscale := Bscale)
        (F := F) => ℝ²)) ∞ (Collapse.BoundaryStage.zeroBindMap C.toChain))
    {Hd : ℝ} (hHd : Hd < 1 / 100)
    (hder : letI := inducedMetricSpace M.metric
      let _ := M.complete
      let _ := F.instMetricN
      let _ := F.instChartedN
      let _ := F.instMetricC
      ∀ p (v : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) (Collapse.BoundaryStage.zeroBindMap C.toChain) p v -
          mvfderiv 𝓘(ℝ, E3)
            (globalBlockMap F.toLocalChartFamilyWithEdgeFamilyOn F.zero) p v‖ ≤
        Hd * Real.sqrt (M.metric.inner p v v))
    (hεr : εr < 1 / 2) :
    (∃ e : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → W.Carrier,
        IsSmoothEmbedding (𝓡 2) W.model ∞ e ∧ range e = C.toChain.actualZeroFace k) ∨
      ∃ e : Circle × Circle → W.Carrier, IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) W.model ∞ e ∧
        range e = C.toChain.actualZeroFace k := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  obtain ⟨hΛ, hΔ, hμ, hτ, hΔΛ, hV, hβ1, hb, he10, hΔ1, hLΛ, hLmax, he, hT, -, -, -, -⟩ := C.std
  have hΔ0 : 0 < Δ := by linarith only [hΔ1]
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ1]
  have hT0 : 0 < T := by linarith only [hT1]
  have hδ₀ : 200 * c 2 / T < 1 / 1000 :=
    Collapse.BoundaryStage.delta_zero_lt C.toChain hΔ1 hT
  have hZE := BoundaryStage.FacesLabelsLayer.BoundaryStageChain.zeroBind C.toChain hmap hcore hT0 he k hzt
  have hF : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BoundaryStage.BoundaryIntTag (M := M)
        (Bscale := Bscale) (F := F) => ℝ²)) ∞
      (globalBlockMap F.toLocalChartFamilyWithEdgeFamilyOn F.zero) :=
    contMDiff_globalBlockMap F.toLocalChartFamilyWithEdgeFamilyOn F.zero hΛ hΔ0 hμ hτ hΔΛ
      (by linarith only [he])
  have hS : IsCompact ((F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial ⁻¹'
      Icc (398 / 1000 : ℝ) (402 / 1000)) := by
    have hP : ProperSpace (W.pieceInterior ⊤) :=
      inducedMetricSpace_properSpace_of_riemannianMetricComplete
        ((riemannianMetricComplete_iff_completeSpace
          (inducedMetricSpace_hmetric M.metric)).mpr M.complete)
    obtain ⟨hηc, hcl, -⟩ := radial_facts F.zero k
    have hR := (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
    refine (isCompact_closedBall (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
      ((402 / 1000 + e) * (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)
      ).of_isClosed_subset (isClosed_Icc.preimage hηc) fun x hx => ?_
    rw [mem_closedBall]
    have h1 := (abs_lt.mp (hcl x)).1
    have h2 : (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤
        402 / 1000 := hx.2
    have h3 : ((F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
        dist x (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center <
        402 / 1000 + e := by linarith
    rw [inv_mul_lt_iff₀ hR] at h3
    linarith
  obtain ⟨K', Φ, hK', hband, hcont, h0, hid, hdom, hface⟩ :=
    exists_supported_isotopy_zeroDomain F.toLocalChartFamilyWithEdgeFamilyOn F.zero k
      (Collapse.BoundaryStage.zeroBindMap C.toChain) hf hF hδ₀ hZE hHd hder hεr he hS
  let Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier :=
    extendDiffeomorph (Φ 1) hK' (fun x hx => hid 1 x hx)
  have himg : ∀ A : Set (W.pieceInterior ⊤),
      Ψ '' (Subtype.val '' A) = Subtype.val '' (Φ 1 '' A) := fun A => by
    rw [image_image, image_image]
    refine image_congr fun x _ => ?_
    rw [extendDiffeomorph_apply, extendInterior_apply_val]
  have hface_act : Ψ '' (Subtype.val '' {q | BoundaryStage.zeroRadial M Bscale F k q = 2 / 5}) =
      C.toChain.actualZeroFace k := by
    rw [himg]
    change Subtype.val '' (Φ 1 '' {q |
      (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q = 2 / 5}) =
        C.toChain.actualZeroFace k
    rw [hface, ← BoundaryStage.FacesLabelsLayer.BoundaryStageChain.actualZeroFace_eq_image C.toChain
      hmap hcore hT1 he k hzt]
  rw [← hface_act]
  have hstd : CompactSpace (W.pieceInterior ⊤) ∨
      (∃ e₀ : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} →
          W.pieceInterior ⊤,
        IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₀ ∧ range e₀ = {q | BoundaryStage.zeroRadial M Bscale F k q = 2 / 5}) ∨
      (∃ e₀ : Topology.Torus → W.pieceInterior ⊤, IsSmoothEmbedding torusModel (𝓡 3) ∞ e₀ ∧
        range e₀ = {q | BoundaryStage.zeroRadial M Bscale F k q = 2 / 5}) := by
    exact F.zero_face_standard_param ((Set.Finite.mem_toFinset _).mp k.2)
      ⟨by norm_num, by norm_num⟩
  obtain ⟨-, -, -, hbd⟩ := (P.cusp.collar ⟨0, P.cusp.count_pos⟩).boundary_param
  rcases hstd with hc | ⟨e₀, he₀, hr₀⟩ | ⟨e₀, he₀, hr₀⟩
  · exact absurd hc (not_compactSpace_pieceInterior_top k.1 (hbd (1, 1)))
  · have hs : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      simp at h1
    refine Or.inl ⟨Ψ ∘ (Subtype.val ∘ e₀), ?_, ?_⟩
    · exact (CompactCarrier.isSmoothEmbedding_subtype_val_comp _ hs
        (fun _ => modelWithCornersSelf_shift_range _) he₀).diffeomorph_comp Ψ
    · rw [range_comp, range_comp, hr₀]
  · have hs : ((EuclideanSpace.single 0 1, 0) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
      intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        v.1 0) h
      simp at h1
    have hsI : ∀ v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        v + (EuclideanSpace.single 0 1, 0) ∈ range torusModel ↔ v ∈ range torusModel := by
      intro v
      rw [ModelWithCorners.range_prod]
      simp
    refine Or.inr ⟨Ψ ∘ (Subtype.val ∘ e₀), ?_, ?_⟩
    · exact (CompactCarrier.isSmoothEmbedding_subtype_val_comp _ hs hsI he₀).diffeomorph_comp Ψ
    · rw [range_comp, range_comp, hr₀]


theorem face_param_of_transport
    (C : BoundaryStage.WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (k : BoundaryStage.ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier)
    (hΨ : Ψ '' (Subtype.val '' {q | BoundaryStage.zeroRadial M Bscale F k q = 2 / 5}) =
      C.toChain.actualZeroFace k) :
    (∃ e : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → W.Carrier,
        IsSmoothEmbedding (𝓡 2) W.model ∞ e ∧ range e = C.toChain.actualZeroFace k) ∨
      ∃ e : Circle × Circle → W.Carrier, IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) W.model ∞ e ∧
        range e = C.toChain.actualZeroFace k := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  rw [← hΨ]
  have hstd : CompactSpace (W.pieceInterior ⊤) ∨
      (∃ e₀ : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} →
          W.pieceInterior ⊤,
        IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₀ ∧ range e₀ = {q | BoundaryStage.zeroRadial M Bscale F k q = 2 / 5}) ∨
      (∃ e₀ : Topology.Torus → W.pieceInterior ⊤, IsSmoothEmbedding torusModel (𝓡 3) ∞ e₀ ∧
        range e₀ = {q | BoundaryStage.zeroRadial M Bscale F k q = 2 / 5}) := by
    exact F.zero_face_standard_param ((Set.Finite.mem_toFinset _).mp k.2)
      ⟨by norm_num, by norm_num⟩
  obtain ⟨-, -, -, hbd⟩ := (P.cusp.collar ⟨0, P.cusp.count_pos⟩).boundary_param
  rcases hstd with hc | ⟨e₀, he₀, hr₀⟩ | ⟨e₀, he₀, hr₀⟩
  · exact absurd hc (not_compactSpace_pieceInterior_top k.1 (hbd (1, 1)))
  · have hs : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      simp at h1
    refine Or.inl ⟨Ψ ∘ (Subtype.val ∘ e₀), ?_, ?_⟩
    · exact (CompactCarrier.isSmoothEmbedding_subtype_val_comp _ hs
        (fun _ => modelWithCornersSelf_shift_range _) he₀).diffeomorph_comp Ψ
    · rw [range_comp, range_comp, hr₀]
  · have hs : ((EuclideanSpace.single 0 1, 0) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
      intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        v.1 0) h
      simp at h1
    have hsI : ∀ v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        v + (EuclideanSpace.single 0 1, 0) ∈ range torusModel ↔ v ∈ range torusModel := by
      intro v
      rw [ModelWithCorners.range_prod]
      simp
    refine Or.inr ⟨Ψ ∘ (Subtype.val ∘ e₀), ?_, ?_⟩
    · exact (CompactCarrier.isSmoothEmbedding_subtype_val_comp _ hs hsI he₀).diffeomorph_comp Ψ
    · rw [range_comp, range_comp, hr₀]



end LocalExport

end
namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem face_param (hεr : εr < 1 / 2) (k : S.ZeroIdx) :
    (∃ e : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → W.Carrier,
        IsSmoothEmbedding (𝓡 2) W.model ∞ e ∧ range e = C.toChain.actualZeroFace k) ∨
      ∃ e : Circle × Circle → W.Carrier, IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) W.model ∞ e ∧
        range e = C.toChain.actualZeroFace k := by
  let C' : BoundaryStage.WithBounds S.boundaryCollar
      (BoundaryStage.OfSupply.BoundaryCompletion.ofSupply S.completion) (BoundaryStage.OfSupply.BoundaryScale.ofSupply S)
      (BoundaryStage.OfSupply.BoundaryCharts.ofSupply S) (BoundaryStage.Slots.ofSupply S (actualSlots S))
      (BoundaryStage.AugmentedPlaneModel.ofSupply S DP) Kj Ξ c cw bcut bder κ cadj :=
    BoundaryStage.WithBounds.ofSupply S C
  obtain ⟨Ψ, -, hΨ⟩ := C.exists_transport_to_actualZeroDomain hεr k
  have hface : C'.toChain.actualZeroFace k = C.toChain.actualZeroFace k := by
    rw [show C'.toChain = BoundaryStage.Chain.ofSupply (S := S) (Φ := actualSlots S)
      (D := DP.toBoundaryAugmentedData) C.toChain from BoundaryStage.WithBounds.toChain_ofSupply S C]
    exact BoundaryStage.Chain.actualZeroFace_ofSupply (S := S) (Φ := actualSlots S)
      (D := DP.toBoundaryAugmentedData) C.toChain k
  have hΨ' : Ψ '' (Subtype.val '' {q | BoundaryStage.zeroRadial
      (BoundaryStage.OfSupply.BoundaryCompletion.ofSupply S.completion) (BoundaryStage.OfSupply.BoundaryScale.ofSupply S)
      (BoundaryStage.OfSupply.BoundaryCharts.ofSupply S) k q = 2 / 5}) = C'.toChain.actualZeroFace k := by
    rw [hface]
    simpa only [BoundarySupplyCore.zeroRadial, BoundaryStage.zeroRadial,
      BoundaryStage.OfSupply.BoundaryCharts.ofSupply_eq] using hΨ
  rcases Collapse.LocalExport.face_param_of_transport C' k Ψ hΨ'
    with ⟨e, he, hr⟩ | ⟨e, he, hr⟩
  · exact Or.inl ⟨e, he, hr.trans hface⟩
  · exact Or.inr ⟨e, he, hr.trans hface⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
