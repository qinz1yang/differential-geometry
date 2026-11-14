module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParent
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Decomposition
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.WithBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import DifferentialGeometry.Geometry.Submanifold.ProductChart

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

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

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

theorem exists_edgeDiskPlane {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {p : W.Carrier} (hp : p ∈ Bs.source 1) :
    ∃ P : Submodule ℝ (TangentSpace W.model p), Module.finrank ℝ P = 2 ∧
      (∀ v ∈ P, mvfderiv W.model (C.toChain.stageMap 1) p v = 0) ∧
      ∀ G : W.Carrier → ℝ, MDifferentiableAt W.model 𝓘(ℝ, ℝ) G p →
        (∀ q ∈ Bs.fibre 1 (C.toChain.stageMap 1 p), G q = G p) →
        ∀ v ∈ P, mvfderiv W.model G p v = 0 := by
  have hy : C.toChain.stageMap 1 p ∈ Bs.base 1 := Bs.image_eq 1 ▸ mem_image_of_mem _ hp
  obtain ⟨σ, φ, O, h0, -, hσ, -, -, -, hφ, hr, hf, -⟩ := WF.edge_chart _ hy
  have hpr : p ∈ range φ := by
    rw [hr]
    exact ⟨hp, ⟨0, h0⟩⟩
  obtain ⟨⟨x₀, w₀⟩, rfl⟩ := hpr
  have hx₀ : x₀ = 0 := hσ.injective (by rw [← hf x₀ w₀, h0])
  subst hx₀
  have hφd : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 2)) W.model φ (0, w₀) :=
    hφ.contMDiff.mdifferentiableAt (by simp)
  have hslice : ∀ w, φ (0, w) ∈ Bs.fibre 1 (C.toChain.stageMap 1 (φ (0, w₀))) := fun w => by
    have hmem : φ (0, w) ∈ range φ := mem_range_self _
    rw [hr] at hmem
    exact ⟨hmem.1, by rw [mem_preimage, mem_singleton_iff, hf, hf]⟩
  refine ⟨DifferentialGeometry.Geometry.Submanifold.slicePlane
    (IF := 𝓡∂ 2) (I := W.model) φ 0 w₀, ?_, ?_, ?_⟩
  · rw [DifferentialGeometry.Geometry.Submanifold.finrank_slicePlane hφ]
    exact finrank_euclideanSpace_fin
  · intro v hv
    have hf₂ : MDifferentiableAt W.model
        𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
        (C.toChain.stageMap 1) (φ (0, w₀)) :=
      (C.contMDiff_stageMap 1 _).mdifferentiableAt (by simp)
    have h := DifferentialGeometry.Geometry.Submanifold.mfderiv_eq_zero_of_mem_slicePlane hφd hf₂ (fun w => by rw [hf, hf]) v hv
    have h' : mvfderiv W.model (C.toChain.stageMap 1) (φ (0, w₀)) v =
        mfderiv W.model 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
          (C.toChain.stageMap 1) (φ (0, w₀)) v := rfl
    rw [h', h]
    rfl
  · intro G hG hconst v hv
    have h := DifferentialGeometry.Geometry.Submanifold.mfderiv_eq_zero_of_mem_slicePlane hφd hG
      (fun w => hconst _ (hslice w)) v hv
    have h' : mvfderiv W.model G (φ (0, w₀)) v = mfderiv W.model 𝓘(ℝ, ℝ) G (φ (0, w₀)) v := rfl
    rw [h', h]
    rfl

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold
attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellIsManifold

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
  {Γ Sg eg : Fin 3 → ℝ}
  {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}
  {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  {C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj}

namespace CornerDiskPlane

theorem exists_edgeDiskPlane {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {p : W.Carrier} (hp : p ∈ Bs.source 1) :
    ∃ P : Submodule ℝ (TangentSpace W.model p), Module.finrank ℝ P = 2 ∧
      (∀ v ∈ P, mvfderiv W.model (C.toChain.stageMap 1) p v = 0) ∧
      ∀ G : W.Carrier → ℝ, MDifferentiableAt W.model 𝓘(ℝ, ℝ) G p →
        (∀ q ∈ Bs.fibre 1 (C.toChain.stageMap 1 p), G q = G p) →
        ∀ v ∈ P, mvfderiv W.model G p v = 0 := by
  have hy : C.toChain.stageMap 1 p ∈ Bs.base 1 := Bs.image_eq 1 ▸ mem_image_of_mem _ hp
  obtain ⟨σ, φ, O, h0, -, hσ, -, -, -, hφ, hr, hf, -⟩ := WF.edge_chart _ hy
  have hpr : p ∈ range φ := by
    rw [hr]
    exact ⟨hp, ⟨0, h0⟩⟩
  obtain ⟨⟨x₀, w₀⟩, rfl⟩ := hpr
  have hx₀ : x₀ = 0 := hσ.injective (by rw [← hf x₀ w₀, h0])
  subst hx₀
  have hφd : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 2)) W.model φ (0, w₀) :=
    hφ.contMDiff.mdifferentiableAt (by simp)
  have hslice : ∀ w, φ (0, w) ∈ Bs.fibre 1 (C.toChain.stageMap 1 (φ (0, w₀))) := fun w => by
    have hmem : φ (0, w) ∈ range φ := mem_range_self _
    rw [hr] at hmem
    exact ⟨hmem.1, by rw [mem_preimage, mem_singleton_iff, hf, hf]⟩
  refine ⟨DifferentialGeometry.Geometry.Submanifold.slicePlane
    (IF := 𝓡∂ 2) (I := W.model) φ 0 w₀, ?_, ?_, ?_⟩
  · rw [DifferentialGeometry.Geometry.Submanifold.finrank_slicePlane hφ]
    exact finrank_euclideanSpace_fin
  · intro v hv
    have hf₂ : MDifferentiableAt W.model
        𝓘(ℝ, BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
          (Fin P.cusp.count))
        (C.toChain.stageMap 1) (φ (0, w₀)) :=
      ((Bs.parent.edgeParent_smooth (φ (0, w₀))
        (Bs.source_one_subset_edgeParent hp)).1).mdifferentiableAt (by simp)
    have h := DifferentialGeometry.Geometry.Submanifold.mfderiv_eq_zero_of_mem_slicePlane
      hφd hf₂ (fun w => by rw [hf, hf]) v hv
    have h' : mvfderiv W.model (C.toChain.stageMap 1) (φ (0, w₀)) v =
        mfderiv W.model 𝓘(ℝ, BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
          (Fin P.cusp.count)) (C.toChain.stageMap 1) (φ (0, w₀)) v := rfl
    rw [h', h]
    rfl
  · intro G hG hconst v hv
    have h := DifferentialGeometry.Geometry.Submanifold.mfderiv_eq_zero_of_mem_slicePlane hφd hG
      (fun w => hconst _ (hslice w)) v hv
    have h' : mvfderiv W.model G (φ (0, w₀)) v =
        mfderiv W.model 𝓘(ℝ, ℝ) G (φ (0, w₀)) v := rfl
    rw [h', h]
    rfl

end CornerDiskPlane

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
