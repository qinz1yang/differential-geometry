module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleNesting
public import DifferentialGeometry.Topology.Fibration.LocalProductChart
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimArcsFromIntervals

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
