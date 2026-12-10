module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspDefiningFunction
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.Injectivity
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
public import DifferentialGeometry.Topology.Connected.ComponentIn

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem iccEnd_true_val : ((iccEnd true : Icc (0 : ℝ) 1) : ℝ) = 1 := by simp [iccEnd]

theorem iccEnd_false_val : ((iccEnd false : Icc (0 : ℝ) 1) : ℝ) = 0 := by simp [iccEnd]

section Generic

variable {W : CompactCarrier.{0}} {X : Set W.Carrier} [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X]

omit [IsManifold (𝓡∂ 3) ∞ X] in
theorem mfderiv_val_bijective_of_product
    (D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Torus × Icc (0 : ℝ) 1) X ∞)
    (hemb : IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞
      (fun p => (D p : W.Carrier))) (q : X) :
    Bijective (mfderiv (𝓡∂ 3) W.model (fun y : X => (y : W.Carrier)) q) := by
  have hDs : MDifferentiableAt (𝓡∂ 3) (torusModel.prod (𝓡∂ 1)) D.symm q :=
    D.symm.contMDiff.mdifferentiableAt (by simp)
  have hE : MDifferentiableAt (torusModel.prod (𝓡∂ 1)) W.model
      (fun p => (D p : W.Carrier)) (D.symm q) :=
    hemb.isImmersion.contMDiff.mdifferentiableAt (by simp)
  have hinj : Injective (mfderiv (𝓡∂ 3) W.model (fun y : X => (y : W.Carrier)) q) := by
    have hfun : (fun y : X => (y : W.Carrier)) =
        (fun p => (D p : W.Carrier)) ∘ D.symm := by
      funext y
      simp
    have h2 := DifferentialGeometry.Geometry.Manifold.mfderiv_comp_injective (f := D.symm)
      (g := fun p => (D p : W.Carrier)) hDs
      (by simpa using hE) (D.symm.mfderiv_injective q)
      (by simpa using hemb.isImmersion.mfderiv_injective (by simp) (D.symm q))
    rw [← hfun] at h2
    exact h2
  refine ⟨hinj, ?_⟩
  have := (LinearMap.injective_iff_surjective
    (f := (mfderiv (𝓡∂ 3) W.model (fun y : X => (y : W.Carrier)) q).toLinearMap)).mp hinj
  exact this

def pieceOfProduct (hX : IsCompact X)
    (D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Torus × Icc (0 : ℝ) 1) X ∞)
    (hval : ContMDiff (𝓡∂ 3) W.model ∞ (fun y : X => (y : W.Carrier)))
    (hemb : IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞
      (fun p => (D p : W.Carrier))) : PieceEmbedding W :=
  haveI : CompactSpace X := isCompact_iff_compactSpace.mp hX
  haveI : ConnectedSpace X := D.surjective.connectedSpace D.continuous
  { Piece := X
    map := Subtype.val
    smooth := hval
    mfderiv_bijective := mfderiv_val_bijective_of_product D hemb
    injective := Subtype.val_injective }

omit [IsManifold (𝓡∂ 3) ∞ X] in
theorem range_end_of_product
    (D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Torus × Icc (0 : ℝ) 1) X ∞)
    {E : Set W.Carrier} (e : Icc (0 : ℝ) 1) (hEX : E ⊆ X)
    (hDE : ∀ p, (D p : W.Carrier) ∈ E ↔ (p.2 : ℝ) = (e : ℝ)) :
    (range fun t : Torus => (D (t, e) : W.Carrier)) = E := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact (hDE (t, e)).mpr rfl
  · intro hx
    obtain ⟨p, hp⟩ := D.surjective ⟨x, hEX hx⟩
    have hpx : (D p : W.Carrier) = x := congrArg Subtype.val hp
    rw [← hpx] at hx
    have hp2 : p.2 = e := Subtype.ext ((hDE p).mp hx)
    refine ⟨p.1, ?_⟩
    have hpe : p = (p.1, e) := Prod.ext rfl hp2
    rw [← hpx, hpe]

theorem exists_modelFaces_of_product (hX : IsCompact X)
    (D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Torus × Icc (0 : ℝ) 1) X ∞)
    (hval : ContMDiff (𝓡∂ 3) W.model ∞ (fun y : X => (y : W.Carrier)))
    (hemb : IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ (fun p => (D p : W.Carrier)))
    {Comp Front : Set W.Carrier}
    (hbd : ∀ y : X, (𝓡∂ 3).IsBoundaryPoint y ↔
      ((y : W.Carrier) ∈ Comp ∨ (y : W.Carrier) ∈ Front))
    (h0 : ∀ p, (D p : W.Carrier) ∈ Comp ↔ (p.2 : ℝ) = 0)
    (h1 : ∀ p, (D p : W.Carrier) ∈ Front ↔ (p.2 : ℝ) = 1) :
    ∃ F0 F1 : ModelBoundaryFace (pieceOfProduct hX D hval hemb),
      F1.1 = range (fun t : Torus => D (t, iccEnd true)) ∧
      F0.1 = range (fun t : Torus => D (t, iccEnd false)) ∧
      ∀ F : ModelBoundaryFace (pieceOfProduct hX D hval hemb), F = F1 ∨ F = F0 := by
  change ∃ F0 F1 : Component ((𝓡∂ 3).boundary X), F1.1 = _ ∧ F0.1 = _ ∧ ∀ F, F = F1 ∨ F = F0
  let B0 : Set X := range (fun t : Torus => D (t, iccEnd false))
  let B1 : Set X := range (fun t : Torus => D (t, iccEnd true))
  have hc0 : Continuous (fun t : Torus => D (t, iccEnd false)) :=
    D.continuous.comp (continuous_id.prodMk continuous_const)
  have hc1 : Continuous (fun t : Torus => D (t, iccEnd true)) :=
    D.continuous.comp (continuous_id.prodMk continuous_const)
  have hB0c : IsClosed B0 := (isCompact_range hc0).isClosed
  have hB1c : IsClosed B1 := (isCompact_range hc1).isClosed
  have hB0 : IsConnected B0 := isConnected_range hc0
  have hB1 : IsConnected B1 := isConnected_range hc1
  have hdisj : Disjoint B1 B0 := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    have h2 := congrArg (fun p : Torus × Icc (0 : ℝ) 1 => (p.2 : ℝ)) (D.injective ht')
    simp only [iccEnd_true_val, iccEnd_false_val] at h2
    norm_num at h2
  have hbound : (𝓡∂ 3).boundary X = B1 ∪ B0 := by
    ext y
    obtain ⟨p, rfl⟩ := D.surjective y
    change (𝓡∂ 3).IsBoundaryPoint (D p) ↔ _
    rw [hbd, h0, h1]
    constructor
    · rintro (h | h)
      · refine Or.inr ⟨p.1, ?_⟩
        have hp : p = (p.1, iccEnd false) :=
          Prod.ext rfl (Subtype.ext (by rw [h, iccEnd_false_val]))
        exact congrArg D hp.symm
      · refine Or.inl ⟨p.1, ?_⟩
        have hp : p = (p.1, iccEnd true) :=
          Prod.ext rfl (Subtype.ext (by rw [h, iccEnd_true_val]))
        exact congrArg D hp.symm
    · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
      · exact Or.inr (by rw [← D.injective ht]; exact iccEnd_true_val)
      · exact Or.inl (by rw [← D.injective ht]; exact iccEnd_false_val)
  obtain ⟨t₀⟩ := (inferInstance : Nonempty Torus)
  have hx0 : D (t₀, iccEnd false) ∈ (𝓡∂ 3).boundary X := by
    rw [hbound]
    exact Or.inr ⟨t₀, rfl⟩
  have hx1 : D (t₀, iccEnd true) ∈ (𝓡∂ 3).boundary X := by
    rw [hbound]
    exact Or.inl ⟨t₀, rfl⟩
  have hcomp1 : ∀ x ∈ B1, connectedComponentIn ((𝓡∂ 3).boundary X) x = B1 := fun x hx =>
    DifferentialGeometry.Topology.connectedComponentIn_eq_of_closed_pair hbound hB1c hB0c hdisj hB1 hx
  have hcomp0 : ∀ x ∈ B0, connectedComponentIn ((𝓡∂ 3).boundary X) x = B0 := fun x hx =>
    DifferentialGeometry.Topology.connectedComponentIn_eq_of_closed_pair (hbound.trans (Set.union_comm _ _)) hB0c hB1c
      hdisj.symm hB0 hx
  refine ⟨Component.of hx0, Component.of hx1, hcomp1 _ ⟨t₀, rfl⟩,
    hcomp0 _ ⟨t₀, rfl⟩, ?_⟩
  intro F
  obtain ⟨C, x, hx, rfl⟩ := F
  have hxU : x ∈ B1 ∪ B0 := hbound ▸ hx
  rcases hxU with h | h
  · left
    apply Subtype.ext
    change connectedComponentIn _ x = connectedComponentIn _ _
    rw [hcomp1 x h, hcomp1 _ ⟨t₀, rfl⟩]
  · right
    apply Subtype.ext
    change connectedComponentIn _ x = connectedComponentIn _ _
    rw [hcomp0 x h, hcomp0 _ ⟨t₀, rfl⟩]

end Generic

end DifferentialGeometry.Geometry.Collapse

section FromProduct

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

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

theorem cuspPiece_of_same_product {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count)
    (hE : ∃ cs : ChartedSpace (EuclideanHalfSpace 3) (C.toChain.cuspCore i),
      letI := cs
      IsManifold (𝓡∂ 3) ∞ (C.toChain.cuspCore i) ∧
      ContMDiff (𝓡∂ 3) W.model ∞ (fun y : C.toChain.cuspCore i => (y : W.Carrier)) ∧
      (∀ y : C.toChain.cuspCore i, (𝓡∂ 3).IsBoundaryPoint y ↔
        ((y : W.Carrier) ∈ S.boundaryCollar.cusp.component i ∨
          (y : W.Carrier) ∈ C.toChain.cuspFront i)) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Torus × Icc (0 : ℝ) 1)
          (C.toChain.cuspCore i) ∞,
        (∀ p, (D p : W.Carrier) ∈ S.boundaryCollar.cusp.component i ↔ (p.2 : ℝ) = 0) ∧
        (∀ p, (D p : W.Carrier) ∈ C.toChain.cuspFront i ↔ (p.2 : ℝ) = 1) ∧
        IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ (fun p => (D p : W.Carrier))) :
    ∃ (P : PieceEmbedding W)
      (prod : (Torus × Icc (0 : ℝ) 1) ≃ₘ⟮torusModel.prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece),
      range P.map = C.toChain.cuspCore i ∧
      (range fun t : Torus => P.map (prod (t, iccEnd false))) = S.boundaryCollar.cusp.component i ∧
      (range fun t : Torus => P.map (prod (t, iccEnd true))) = C.toChain.cuspFront i ∧
      ∃ F0 F1 : ModelBoundaryFace P,
        F1.1 = range (fun t : Torus => prod (t, iccEnd true)) ∧
        F0.1 = range (fun t : Torus => prod (t, iccEnd false)) ∧
        ∀ F : ModelBoundaryFace P, F = F1 ∨ F = F0 := by
  obtain ⟨cs, hman, hval, hbd, D, h0, h1, hemb⟩ := hE
  let _ := cs
  have hcomp := (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1 i
  have hX : IsCompact (C.toChain.cuspCore i) := hcomp.compact_core
  obtain ⟨F0, F1, hF1, hF0, hall⟩ := exists_modelFaces_of_product hX D hval hemb hbd h0 h1
  have hcompSub : S.boundaryCollar.cusp.component i ⊆ C.toChain.cuspCore i := by
    intro x hx
    rw [← hcomp.boundary_label] at hx
    exact hx.1
  have hfrontSub : C.toChain.cuspFront i ⊆ C.toChain.cuspCore i := by
    have h := hX.isClosed.frontier_subset
    have hf : frontier (C.toChain.cuspCore i) = C.toChain.cuspFront i :=
      hcomp.relative_frontier_eq
    rw [hf] at h
    exact h
  refine ⟨pieceOfProduct hX D hval hemb, D, ?_, ?_, ?_, F0, F1, hF1, hF0, hall⟩
  · exact Subtype.range_coe
  · exact range_end_of_product D _ hcompSub (fun p => by rw [h0 p, iccEnd_false_val])
  · exact range_end_of_product D _ hfrontSub (fun p => by rw [h1 p, iccEnd_true_val])

theorem cuspCoresData_of_same_product {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hE : ∀ i : Fin S.boundaryCollar.cusp.count,
      ∃ cs : ChartedSpace (EuclideanHalfSpace 3) (C.toChain.cuspCore i),
      letI := cs
      IsManifold (𝓡∂ 3) ∞ (C.toChain.cuspCore i) ∧
      ContMDiff (𝓡∂ 3) W.model ∞ (fun y : C.toChain.cuspCore i => (y : W.Carrier)) ∧
      (∀ y : C.toChain.cuspCore i, (𝓡∂ 3).IsBoundaryPoint y ↔
        ((y : W.Carrier) ∈ S.boundaryCollar.cusp.component i ∨
          (y : W.Carrier) ∈ C.toChain.cuspFront i)) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Torus × Icc (0 : ℝ) 1)
          (C.toChain.cuspCore i) ∞,
        (∀ p, (D p : W.Carrier) ∈ S.boundaryCollar.cusp.component i ↔ (p.2 : ℝ) = 0) ∧
        (∀ p, (D p : W.Carrier) ∈ C.toChain.cuspFront i ↔ (p.2 : ℝ) = 1) ∧
        IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ (fun p => (D p : W.Carrier))) :
    ∃ (piece : Fin S.boundaryCollar.cusp.count → PieceEmbedding W)
      (product : ∀ i, (Torus × Icc (0 : ℝ) 1) ≃ₘ⟮torusModel.prod (𝓡∂ 1), 𝓡∂ 3⟯ (piece i).Piece),
      (∀ i, range (piece i).map = C.toChain.cuspCore i) ∧
      (∀ i, (range fun t : Torus => (piece i).map (product i (t, iccEnd false))) =
        S.boundaryCollar.cusp.component i) ∧
      (∀ i, (range fun t : Torus => (piece i).map (product i (t, iccEnd true))) =
        C.toChain.cuspFront i) ∧
      (Pairwise fun i j => Disjoint (range (piece i).map) (range (piece j).map)) ∧
      ∀ Et : Geometrization.GraphPresentation.BoundaryTori W S.boundaryCollar.cusp.count,
        (∀ i t, (piece i).map (product i (t, iccEnd false)) = Et.torusMap i t) →
        (∀ i, (Et.collar i).target ⊆ range (piece i).map) →
        (∀ i, Disjoint (closure (Et.collar i).target)
          (range fun t : Torus => (piece i).map (product i (t, iccEnd true)))) →
        Nonempty (CuspCores W Et) := by
  have hpt := fun i => C.cuspPiece_of_same_product hrd hrd4 hrdc hprem hθ i (hE i)
  choose piece product hrange hend0 hend1 hfaces using hpt
  choose F0 F1 hF1 hF0 hFall using hfaces
  have hfn := fun i => C.cuspFnData hrd hrd4 hrdc hprem hθ i
  choose near fn hnear hsm hreg hfront hcore using hfn
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  have hdisj : Pairwise fun i j => Disjoint (range (piece i).map) (range (piece j).map) :=
    fun i j hij => by
      change Disjoint (range (piece i).map) (range (piece j).map)
      rw [hrange, hrange]
      exact hspec.pairwise_disjoint i j hij
  refine ⟨piece, product, hrange, hend0, hend1, hdisj, ?_⟩
  intro Et hext hown hclos
  refine ⟨{ ports := ?_
            piece := piece
            product := product
            external_end := hext
            collar_owned := hown
            collar_closure_off := hclos
            disjoint := hdisj
            cuspFn := fn
            near := near
            near_interior := hnear
            fn_smooth := hsm
            fn_regular := hreg
            internal_eq := fun i => by rw [hend1 i]; exact hfront i
            near_eq := fun i => by rw [hrange i]; exact hcore i
            internalModelFace := F1
            internalModelFace_eq := hF1
            externalModelFace := F0
            externalModelFace_eq := hF0
            modelFace_cases := hFall }⟩
  rw [← S.boundaryCollar.cusp.covers]
  ext x
  simp only [Geometrization.GraphPresentation.BoundaryTori.image, mem_iUnion]
  constructor
  · rintro ⟨i, hx⟩
    rw [← hend0 i] at hx
    obtain ⟨t, rfl⟩ := hx
    exact ⟨i, t, (hext i t).symm⟩
  · rintro ⟨i, t, ht⟩
    refine ⟨i, ?_⟩
    rw [← hend0 i, ← ht]
    exact ⟨t, hext i t⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

end

end FromProduct

