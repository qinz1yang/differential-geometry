module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.VerticalLocalModel
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleNesting
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParent
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgePieceCompact
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeRestriction
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPiecesCorners
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRemainderInSource
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimArcsFromIntervals
public import DifferentialGeometry.Topology.Continuous.EventuallySection
public import DifferentialGeometry.Topology.Fibration.LocalProductChart
public import DifferentialGeometry.Topology.Manifold.LocalSection
public import DifferentialGeometry.Topology.Maps.SaturatedFaces
public import DifferentialGeometry.Topology.Separation.NormalClosureSeparation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

theorem relInterior_saturated_of_openMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {U : Set X} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hopen : ∀ V : Set X, IsOpen V → V ⊆ U → ∀ p ∈ V, ∃ O : Set Y, IsOpen O ∧ f p ∈ O ∧
      O ∩ f '' U ⊆ f '' V)
    {A D : Set X} (hA : ∀ x ∈ A ∩ U, ∀ y ∈ U, f y = f x → y ∈ A)
    (hD : ∀ x ∈ D ∩ U, ∀ y ∈ U, f y = f x → y ∈ D)
    {x y : X} (hx : x ∈ U) (hxr : x ∈ relInterior A D) (hy : y ∈ U) (hxy : f y = f x) :
    y ∈ relInterior A D := by
  obtain ⟨hxA, O, hOo, hxO, hOsub⟩ := mem_relInterior_iff.mp hxr
  obtain ⟨O', hO'o, hfxO', hO'sub⟩ :=
    hopen (O ∩ U) (hOo.inter hU) inter_subset_right x ⟨hxO, hx⟩
  refine mem_relInterior_iff.mpr ⟨hA x ⟨hxA, hx⟩ y hy hxy, U ∩ f ⁻¹' O',
    hf.isOpen_inter_preimage hU hO'o, ⟨hy, ?_⟩, ?_⟩
  · change f y ∈ O'
    rw [hxy]
    exact hfxO'
  · rintro z ⟨⟨hzU, hzO'⟩, hzA⟩
    obtain ⟨z₀, ⟨hz₀O, hz₀U⟩, hz₀z⟩ := hO'sub ⟨hzO', mem_image_of_mem f hzU⟩
    have hz₀A : z₀ ∈ A := hA z ⟨hzA, hzU⟩ z₀ hz₀U hz₀z
    have hz₀D : z₀ ∈ D := hOsub ⟨hz₀O, hz₀A⟩
    exact hD z₀ ⟨hz₀D, hz₀U⟩ z hzU hz₀z.symm

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
    Λz θ W g δn n B oM} {D : BoundaryAugmentedData S (actualSlots S)} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

namespace CompactSlimChoice

theorem remainder_saturated (WF : BoundarySmoothWholeFiberSpec C Bs)
    (Z : BoundaryZeroDomains C Bs) (Kc : CompactSlimChoice Bs)
    (hX1 : Kc.remainder ⊆ Bs.source 0) :
    Bs.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' Kc.remainder) ⊆ Kc.remainder := by
  have hU : IsOpen (Bs.source 0) := Bs.isOpen_source 0 (by decide)
  have hf : ContinuousOn (C.stageMap 0) (Bs.source 0) := Bs.continuousOn_stageMap 0
  have hopen : ∀ V : Set W.Carrier, IsOpen V → V ⊆ Bs.source 0 → ∀ p ∈ V, ∃ O : Set _,
      IsOpen O ∧ C.stageMap 0 p ∈ O ∧ O ∩ C.stageMap 0 '' Bs.source 0 ⊆ C.stageMap 0 '' V := by
    intro V hV hVU p hp
    have hb : C.stageMap 0 p ∈ Bs.base 0 := Bs.image_eq 0 ▸ mem_image_of_mem _ (hVU hp)
    obtain ⟨O, hOo, hpO, hOsub⟩ :=
      SmoothProductChartAt.exists_relOpen_subset_image (WF.circle_chart _ hb) hVU hV hp rfl
    exact ⟨O, hOo, hpO, by rw [Bs.image_eq 0]; exact hOsub⟩
  have hnest : ∀ {x y : W.Carrier}, C.stageMap 0 y = C.stageMap 0 x →
      (∀ st : Fin 3, C.stageMap st y = C.stageMap st x) ∧ C.heightRatio y = C.heightRatio x :=
    fun h => C.data_eq_of_circle_eq h
  have hM₁ : ∀ x ∈ C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 0, ∀ y ∈ Bs.source 0,
      C.stageMap 0 y = C.stageMap 0 x → y ∈ C.zeroDomainCuspCoreInteriorComplement :=
    fun x hx y hy hxy => Z.face_saturated 0 (by decide) x hx.2 y hy hxy hx.1
  have hS : ∀ x ∈ Kc.piece ∩ Bs.source 0, ∀ y ∈ Bs.source 0,
      C.stageMap 0 y = C.stageMap 0 x → y ∈ Kc.piece := by
    intro x hx y hy hxy
    obtain ⟨⟨hx2, hxK⟩, -⟩ := hx
    have h3 : C.stageMap 2 y = C.stageMap 2 x := (hnest hxy).1 2
    refine ⟨?_, ?_⟩
    · rw [Bs.slim_source_eq] at hx2 ⊢
      change C.stageMap 2 y ∈ Bs.base 2
      rw [h3]
      exact hx2
    · change C.stageMap 2 y ∈ Kc.K₃ ∩ Bs.slimBaseDomain
      rw [h3]
      exact hxK
  have hrM₁ : ∀ x ∈ Bs.source 0, x ∈ relInterior C.zeroDomainCuspCoreInteriorComplement Kc.piece →
      ∀ y ∈ Bs.source 0, C.stageMap 0 y = C.stageMap 0 x →
        y ∈ relInterior C.zeroDomainCuspCoreInteriorComplement Kc.piece :=
    fun x hx hxr y hy hxy => relInterior_saturated_of_openMap hU hf hopen hM₁ hS hx hxr hy hxy
  have hM₂ : ∀ x ∈ Kc.M₂ ∩ Bs.source 0, ∀ y ∈ Bs.source 0,
      C.stageMap 0 y = C.stageMap 0 x → y ∈ Kc.M₂ := by
    intro x hx y hy hxy
    refine ⟨hM₁ x ⟨hx.1.1, hx.2⟩ y hy hxy, fun hyr => hx.1.2 ?_⟩
    exact hrM₁ y hy hyr x hx.2 hxy.symm
  have hP : ∀ x ∈ Kc.edgePiece ∩ Bs.source 0, ∀ y ∈ Bs.source 0,
      C.stageMap 0 y = C.stageMap 0 x → y ∈ Kc.edgePiece := by
    intro x hx y hy hxy
    obtain ⟨⟨hxM, hx1⟩, hx0⟩ := hx
    refine ⟨hM₂ x ⟨hxM, hx0⟩ y hy hxy, ?_⟩
    obtain ⟨hf2, hT⟩ := hnest hxy
    rw [Bs.edge_source_eq] at hx1 ⊢
    refine ⟨?_, ?_⟩
    · change C.stageMap 1 y ∈ Bs.base 1
      rw [hf2 1]
      exact hx1.1
    · change C.heightRatio y ≤ 4 * Δ
      rw [hT]
      exact hx1.2
  have hrM₂ : ∀ x ∈ Bs.source 0, x ∈ relInterior Kc.M₂ Kc.edgePiece →
      ∀ y ∈ Bs.source 0, C.stageMap 0 y = C.stageMap 0 x →
        y ∈ relInterior Kc.M₂ Kc.edgePiece :=
    fun x hx hxr y hy hxy => relInterior_saturated_of_openMap hU hf hopen hM₂ hP hx hxr hy hxy
  rintro x ⟨hx0, r, hr, hrx⟩
  have hr0 : r ∈ Bs.source 0 := hX1 hr
  have hxr : C.stageMap 0 x = C.stageMap 0 r := hrx.symm
  refine ⟨hM₂ r ⟨hr.1, hr0⟩ x hx0 hxr, fun hxrel => hr.2 ?_⟩
  exact hrM₂ x hx0 hxrel r hr0 hrx

end CompactSlimChoice

end DifferentialGeometry.Geometry.Collapse
end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
    Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

namespace RelativeEdgeRestriction

variable {Kc : CompactSlimChoice Bs} (er : RelativeEdgeRestriction Kc)

theorem mem_M₂_iff_faces_nonneg {p : W.Carrier} (hp : p ∈ Bs.source 1) :
    p ∈ Kc.M₂ ↔ ∀ ℓ, 0 ≤ er.faceFun ℓ (C.stageMap 1 p) := by
  have hb : C.stageMap 1 p ∈ Bs.base 1 := Bs.image_eq 1 ▸ mem_image_of_mem _ hp
  constructor
  · intro hM
    have h2 : C.stageMap 1 p ∈ C.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1) :=
      mem_image_of_mem _ ⟨hM, hp⟩
    rw [er.base_eq] at h2
    exact h2.2
  · intro hnn
    have h2 : C.stageMap 1 p ∈ C.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1) := by
      rw [er.base_eq]
      exact ⟨hb, hnn⟩
    have h3 : p ∈ Bs.source 1 ∩ C.stageMap 1 ⁻¹' (C.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1)) :=
      ⟨hp, h2⟩
    rw [← er.saturated] at h3
    exact h3.1

theorem mem_interior_M₂_of_faces_pos {p : W.Carrier} (hp : p ∈ Bs.source 1)
    (hpos : ∀ ℓ, 0 < er.faceFun ℓ (C.stageMap 1 p)) : p ∈ interior Kc.M₂ := by
  have hsub : Kc.M₂ ∩ Bs.source 1 =
      {x | x ∈ Bs.source 1 ∧ ∀ ℓ, 0 ≤ er.faceFun ℓ (C.stageMap 1 x)} := by
    ext x
    constructor
    · rintro ⟨hxM, hxS⟩
      exact ⟨hxS, (er.mem_M₂_iff_faces_nonneg hxS).mp hxM⟩
    · rintro ⟨hxS, hxnn⟩
      exact ⟨(er.mem_M₂_iff_faces_nonneg hxS).mpr hxnn, hxS⟩
  exact mem_interior_of_forall_pos_of_frontier_exists_eq_zero hsub
    (fun x hx => er.face_complete x ⟨hx.1, hx.2⟩) hp hpos

end RelativeEdgeRestriction

end DifferentialGeometry.Geometry.Collapse
end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem exists_corner_section {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {Kc : CompactSlimChoice Bs}
    (er : RelativeEdgeRestriction Kc) {p : W.Carrier} (hpH : p ∈ Kc.horizontalFace)
    (hT : C.toChain.heightRatio p = 4 * Δ) {N : Set W.Carrier} (hN : N ∈ 𝓝 p) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ ((0 : ℝ), 4 * Δ) ∈ V ∧ ∃ s : ℝ × ℝ → W.Carrier,
      ContinuousOn s V ∧
      (∀ y ∈ V, s y ∈ N ∧ s y ∈ Bs.edgeParent ∧ C.toChain.heightRatio (s y) = y.2) ∧
      (∀ y ∈ V, y.2 ≤ 4 * Δ → 0 < y.1 → s y ∈ interior Kc.M₂) ∧
      (∀ y ∈ V, y.2 ≤ 4 * Δ → y.1 < 0 → s y ∉ Kc.M₂) := by
  have hpX : p ∈ Bs.source 1 := hpH.2
  have hpU : p ∈ Bs.edgeParent := Bs.source_one_subset_edgeParent hpX
  have hpM : p ∈ Kc.M₂ := Kc.isClosed_M₂.frontier_subset hpH.1
  obtain ⟨ℓ, hℓ⟩ := er.face_complete p hpH
  obtain ⟨Ol, hOlo, hpOl, hOl⟩ :=
    er.local_single (C.toChain.stageMap 1 p) ⟨p, ⟨hpM, hpX⟩, rfl⟩ ℓ hℓ
  have hint : W.model.IsInteriorPoint p :=
    (W.model.isInteriorPoint_iff_not_isBoundaryPoint p).mpr
      (not_isBoundaryPoint_of_mem_source WF hpX)
  have hf₂ : Continuous (C.toChain.stageMap 1) := (C.contMDiff_stageMap 1).continuous
  have hN' : N ∩ Bs.edgeParent ∩ C.toChain.stageMap 1 ⁻¹' Ol ∈ 𝓝 p :=
    inter_mem (inter_mem hN (Bs.parent.isOpen_edgeParent.mem_nhds hpU))
      ((hOlo.preimage hf₂).mem_nhds hpOl)
  have hu : ContMDiffAt W.model 𝓘(ℝ, ℝ) 1
      (fun q => er.faceFun ℓ (C.toChain.stageMap 1 q)) p :=
    (er.face_smooth ℓ p hpX hℓ).of_le (by simp)
  have hTs : ContMDiffAt W.model 𝓘(ℝ, ℝ) 1 C.toChain.heightRatio p :=
    (C.heightRatio_contMDiff p).of_le (by simp)
  obtain ⟨V, hV, hVp, s, hsc, hspec⟩ := DifferentialGeometry.Topology.Manifold.exists_continuousOn_section_of_surjective_pair hint hu hTs
    (er.transverse ℓ p hpX hℓ hT) hN'
  have hq : ∀ y ∈ V, y.2 ≤ 4 * Δ → s y ∈ Bs.source 1 ∧
      ∀ ℓ', ℓ' ≠ ℓ → 0 < er.faceFun ℓ' (C.toChain.stageMap 1 (s y)) := by
    intro y hy hy2
    obtain ⟨⟨⟨-, hqU⟩, hqO⟩, hqu, hqT⟩ := hspec y hy
    have hqX : s y ∈ Bs.source 1 := by
      rw [Bs.parent.edgeParent_cut]
      exact ⟨hqU, show C.toChain.heightRatio (s y) ≤ 4 * Δ from hqT ▸ hy2⟩
    have hb : C.toChain.stageMap 1 (s y) ∈ Bs.base 1 :=
      Bs.image_eq 1 ▸ mem_image_of_mem _ hqX
    exact ⟨hqX, fun ℓ' hne => hOl ℓ' hne _ ⟨hqO, hb⟩⟩
  refine ⟨V, hV, ?_, s, hsc, fun y hy => ?_, fun y hy hy2 hy1 => ?_, fun y hy hy2 hy1 => ?_⟩
  · have h0 : (er.faceFun ℓ (C.toChain.stageMap 1 p), C.toChain.heightRatio p) =
        ((0 : ℝ), 4 * Δ) := by rw [hℓ, hT]
    exact h0 ▸ hVp
  · obtain ⟨⟨⟨hqN, hqU⟩, -⟩, -, hqT⟩ := hspec y hy
    exact ⟨hqN, hqU, hqT⟩
  · obtain ⟨hqX, hpos⟩ := hq y hy hy2
    refine er.mem_interior_M₂_of_faces_pos hqX fun ℓ' => ?_
    by_cases hne : ℓ' = ℓ
    · subst hne
      rw [(hspec y hy).2.1]
      exact hy1
    · exact hpos ℓ' hne
  · intro hqM
    obtain ⟨hqX, -⟩ := hq y hy hy2
    have h1 := (er.mem_M₂_iff_faces_nonneg hqX).mp hqM ℓ
    rw [(hspec y hy).2.1] at h1
    exact absurd h1 (not_le.mpr hy1)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem verticalFace_subset_remainder {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) : Kc.verticalFace ⊆ Kc.remainder := by
  rintro p ⟨⟨hpM, hpX⟩, hpT⟩
  have hpT : C.toChain.heightRatio p = 4 * Δ := hpT
  refine ⟨hpM, fun hrel => ?_⟩
  obtain ⟨-, O, hOo, hpO, hOsub⟩ := mem_relInterior_iff.mp hrel
  have hpU : p ∈ Bs.edgeParent := Bs.source_one_subset_edgeParent hpX
  have key : ∀ q, q ∈ O → q ∈ Kc.M₂ → 4 * Δ < C.toChain.heightRatio q → False := by
    intro q hqO hqM hqT
    have hqX : q ∈ Bs.source 1 := (hOsub ⟨hqO, hqM⟩).2
    rw [Bs.parent.edgeParent_cut] at hqX
    exact absurd hqX.2 (not_le.mpr hqT)
  have hint : W.model.IsInteriorPoint p :=
    (W.model.isInteriorPoint_iff_not_isBoundaryPoint p).mpr
      (not_isBoundaryPoint_of_mem_source WF hpX)
  by_cases hpF : p ∈ frontier Kc.M₂
  · obtain ⟨V, hV, hV0, s, hsc, hs1, hs2, -⟩ :=
      C.exists_corner_section WF er ⟨hpF, hpX⟩ hpT (hOo.mem_nhds hpO)
    have hσ : ∀ᶠ σ in 𝓝[>] (0 : ℝ), (σ, 4 * Δ) ∈ V := by
      have hc : Tendsto (fun σ : ℝ => (σ, 4 * Δ)) (𝓝 0) (𝓝 ((0 : ℝ), 4 * Δ)) := by
        simpa using (continuous_id.prodMk continuous_const :
          Continuous fun σ : ℝ => (σ, 4 * Δ)).tendsto 0
      exact (hc.eventually (hV.mem_nhds hV0)).filter_mono nhdsWithin_le_nhds
    obtain ⟨σ, hσV, hσ0⟩ := (hσ.and
      (eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ))).exists
    have hqpos : s (σ, 4 * Δ) ∈ interior Kc.M₂ := hs2 _ hσV le_rfl hσ0
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ((σ, 4 * Δ + ε) ∈ V ∧ s (σ, 4 * Δ + ε) ∈ interior Kc.M₂) ∧ ε ∈ Ioi (0 : ℝ) :=
      ((DifferentialGeometry.Topology.eventually_section_mem hV hsc hσV
        (isOpen_interior.mem_nhds hqpos)).filter_mono
        nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ))
    obtain ⟨ε, ⟨hεV, hεint⟩, hε0⟩ := hev.exists
    obtain ⟨hqO, -, hqT⟩ := hs1 _ hεV
    refine key _ hqO (interior_subset hεint) ?_
    rw [hqT]
    change 4 * Δ < 4 * Δ + ε
    exact lt_add_of_pos_right _ hε0
  · have hpint : p ∈ interior Kc.M₂ := by
      by_contra h
      exact hpF ⟨subset_closure hpM, h⟩
    have hTs : ContMDiffAt W.model 𝓘(ℝ, ℝ) 1 C.toChain.heightRatio p :=
      (C.heightRatio_contMDiff p).of_le (by simp)
    have hN : O ∩ interior Kc.M₂ ∈ 𝓝 p :=
      inter_mem (hOo.mem_nhds hpO) (isOpen_interior.mem_nhds hpint)
    obtain ⟨V, hV, hVp, s, hsc, hs⟩ := DifferentialGeometry.Topology.Manifold.exists_continuousOn_section_of_ne_zero_mvfderiv hint hTs
      (C.mvfderiv_heightRatio_ne_zero hpU hpT) hN
    rw [hpT] at hVp
    have hVev : ∀ᶠ y in 𝓝 (4 * Δ), y ∈ V := hV.mem_nhds hVp
    have hev : ∀ᶠ y in 𝓝[>] (4 * Δ), y ∈ V ∧ y ∈ Ioi (4 * Δ) :=
      (hVev.filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (4 * Δ), x ∈ Ioi (4 * Δ))
    obtain ⟨y, hyV, hy⟩ := hev.exists
    obtain ⟨⟨hqO, hqint⟩, hqt⟩ := hs y hyV
    refine key _ hqO (interior_subset hqint) ?_
    rw [hqt]
    exact hy

theorem remainder_inter_frontier_subset {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) :
    Kc.remainder ∩ frontier Kc.M₂ ⊆
      frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace := by
  rintro p ⟨hpR, hpF⟩
  refine ⟨hpF, fun hrel => ?_⟩
  obtain ⟨-, O, hOo, hpO, hOsub⟩ := mem_relInterior_iff.mp hrel
  have hpH : p ∈ Kc.horizontalFace := hOsub ⟨hpO, hpF⟩
  have hpM : p ∈ Kc.M₂ := Kc.isClosed_M₂.frontier_subset hpF
  have hpV : p ∈ Kc.verticalFace :=
    Kc.edgePiece_inter_remainder_subset ⟨⟨hpM, hpH.2⟩, hpR⟩
  have hpT : C.toChain.heightRatio p = 4 * Δ := hpV.2
  obtain ⟨V, hV, hV0, s, hsc, hs1, hs2, hs3⟩ :=
    C.exists_corner_section WF er hpH hpT (hOo.mem_nhds hpO)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV _ hV0
  have hσ : 0 < r / 2 := half_pos hr
  have hmem : ∀ τ ε : ℝ, |τ| ≤ r / 2 → |ε| < r / 2 → (τ, 4 * Δ + ε) ∈ V := by
    intro τ ε hτ hε
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, sub_zero, add_sub_cancel_left]
    exact ⟨by linarith, by linarith⟩
  have h0 : ∀ τ : ℝ, |τ| ≤ r / 2 → (τ, 4 * Δ + 0) ∈ V := fun τ hτ => hmem τ 0 hτ (by simpa using hσ)
  have hVσ : (r / 2, 4 * Δ) ∈ V := by simpa using h0 (r / 2) (by rw [abs_of_pos hσ])
  have hVσ' : (-(r / 2), 4 * Δ) ∈ V := by
    simpa using h0 (-(r / 2)) (by rw [abs_neg, abs_of_pos hσ])
  have hin : s (r / 2, 4 * Δ) ∈ interior Kc.M₂ := hs2 _ hVσ le_rfl hσ
  have hneg : (-(r / 2), 4 * Δ).1 < 0 := neg_neg_of_pos hσ
  have hout : s (-(r / 2), 4 * Δ) ∉ Kc.M₂ := hs3 _ hVσ' le_rfl hneg
  have hev₁ := DifferentialGeometry.Topology.eventually_section_mem hV hsc hVσ
    (isOpen_interior.mem_nhds hin)
  have hev₂ := DifferentialGeometry.Topology.eventually_section_mem hV hsc hVσ'
    (Kc.isClosed_M₂.isOpen_compl.mem_nhds hout)
  have hev₃ : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < r / 2 := by
    have := Metric.ball_mem_nhds (0 : ℝ) hσ
    filter_upwards [this] with ε hε
    simpa [Real.dist_eq] using hε
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (((r / 2, 4 * Δ + ε) ∈ V ∧ s (r / 2, 4 * Δ + ε) ∈ interior Kc.M₂) ∧
        ((-(r / 2), 4 * Δ + ε) ∈ V ∧ s (-(r / 2), 4 * Δ + ε) ∈ Kc.M₂ᶜ) ∧ |ε| < r / 2) ∧
        ε ∈ Ioi (0 : ℝ) :=
    ((hev₁.and (hev₂.and hev₃)).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ))
  obtain ⟨ε, ⟨⟨-, hint₁⟩, ⟨-, hout₂⟩, hε⟩, hε0⟩ := hev.exists
  have hε0' : 0 < ε := hε0
  have hγ : ContinuousOn (fun τ : ℝ => s (τ, 4 * Δ + ε)) (Icc (-(r / 2)) (r / 2)) := by
    refine hsc.comp (continuous_id.prodMk continuous_const).continuousOn fun τ hτ => ?_
    exact hmem τ ε (abs_le.mpr ⟨hτ.1, hτ.2⟩) hε
  have hS : IsPreconnected ((fun τ : ℝ => s (τ, 4 * Δ + ε)) '' Icc (-(r / 2)) (r / 2)) :=
    isPreconnected_Icc.image _ hγ
  have hne : (((fun τ : ℝ => s (τ, 4 * Δ + ε)) '' Icc (-(r / 2)) (r / 2)) ∩ Kc.M₂).Nonempty :=
    ⟨s (r / 2, 4 * Δ + ε), ⟨r / 2, ⟨by linarith, le_rfl⟩, rfl⟩, interior_subset hint₁⟩
  have hnt : (((fun τ : ℝ => s (τ, 4 * Δ + ε)) '' Icc (-(r / 2)) (r / 2)) \ Kc.M₂).Nonempty :=
    ⟨s (-(r / 2), 4 * Δ + ε), ⟨-(r / 2), ⟨le_rfl, by linarith⟩, rfl⟩, hout₂⟩
  obtain ⟨x, ⟨τ, hτ, rfl⟩, hxF⟩ := Topology.inter_frontier_nonempty_of_isPreconnected hS hne hnt
  obtain ⟨hxO, -, hxT⟩ := hs1 (τ, 4 * Δ + ε) (hmem τ ε (abs_le.mpr ⟨hτ.1, hτ.2⟩) hε)
  have hxX : s (τ, 4 * Δ + ε) ∈ Bs.source 1 := (hOsub ⟨hxO, hxF⟩).2
  rw [Bs.parent.edgeParent_cut] at hxX
  have hle : C.toChain.heightRatio (s (τ, 4 * Δ + ε)) ≤ 4 * Δ := hxX.2
  rw [hxT] at hle
  change 4 * Δ + ε ≤ 4 * Δ at hle
  linarith

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem rim3 {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100) (hγ34 : γ ≤ 3 / 4)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) :
    ∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder := by
  intro Bs WF Z Kc
  obtain ⟨er, -⟩ := C.exists_boundaryRelativeEdgeRestriction WF Z hrd hrd4 hrdc hprem hθ Kc
  exact ⟨C.verticalFace_subset_remainder WF Kc er,
    C.remainder_inter_frontier_subset WF Kc er,
    Kc.remainder_saturated WF Z
      (Kc.remainder_subset_source Z hΔ hΛ hμ hσc hσs hσs1 hγ34 hLΛ)⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
end
