module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParent
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Decomposition
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.WithBounds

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

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

theorem surjective_pair_of_witnesses {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c b : V →ₗ[ℝ] ℝ) {u w : V} (hu : c u ≠ 0) (hw : c w = 0) (hbw : b w ≠ 0) :
    Surjective fun v : V => (c v, b v) := by
  intro ⟨α, β⟩
  refine ⟨(α / c u) • u + ((β - α / c u * b u) / b w) • w, ?_⟩
  simp only [map_add, map_smul, smul_eq_mul, hw, mul_zero, add_zero, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp
    ring

theorem exists_mem_ne_zero_of_finrank_range {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup F] [Module ℝ F] (A : V →ₗ[ℝ] F) (b : V →ₗ[ℝ] ℝ)
    (hV : Module.finrank ℝ V = 3) (P : Submodule ℝ V) (hP : Module.finrank ℝ P = 2)
    (hA : ∀ w ∈ P, A w = 0) (hrk : Module.finrank ℝ (LinearMap.range (A.prod b)) = 2) :
    ∃ w ∈ P, b w ≠ 0 := by
  by_contra h
  have h' : ∀ w ∈ P, b w = 0 := fun w hw => not_not.mp fun hb => h ⟨w, hw, hb⟩
  have hker : P ≤ LinearMap.ker (A.prod b) := fun w hw =>
    LinearMap.mem_ker.mpr (Prod.ext (hA w hw) (h' w hw))
  have h1 := LinearMap.finrank_range_add_finrank_ker (A.prod b)
  have h2 := Submodule.finrank_mono hker
  omega

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem surjective_faceFun_height_of_plane {Bs : Bases C.toChain}
    {p : W.Carrier} (hp : p ∈ Bs.edgeParent) (hT : C.toChain.heightRatio p = 4 * Δ)
    (Fn : W.Carrier → ℝ) (hFn : mvfderiv W.model Fn p ≠ 0)
    (P : Submodule ℝ (TangentSpace W.model p)) (hP : Module.finrank ℝ P = 2)
    (hFP : ∀ w ∈ P, mvfderiv W.model Fn p w = 0)
    (hfP : ∀ w ∈ P, mvfderiv W.model (C.toChain.stageMap 1) p w = 0) :
    Surjective fun v : TangentSpace W.model p =>
      (mvfderiv W.model Fn p v, mvfderiv W.model C.toChain.heightRatio p v) := by
  have hrk2 := Bs.parent.edgeParent_rank_two p hp hT
  have hf : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (C.toChain.stageMap 1) p :=
    (C.contMDiff_stageMap 1 p).mdifferentiableAt (by simp)
  have hTd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio p :=
    (C.heightRatio_contMDiff p).mdifferentiableAt (by simp)
  have hpair : (mvfderiv W.model
      (fun q => (C.toChain.stageMap 1 q, C.toChain.heightRatio q)) p :
        TangentSpace W.model p →L[ℝ]
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) × ℝ) =
      (mvfderiv W.model (C.toChain.stageMap 1) p).prod (mvfderiv W.model C.toChain.heightRatio p) :=
    ContinuousLinearMap.ext fun v => mvfderiv_pair hf hTd v
  have hc := congrArg (fun L : TangentSpace W.model p →L[ℝ]
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) × ℝ =>
    Module.finrank ℝ (LinearMap.range (L : TangentSpace W.model p →ₗ[ℝ]
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) × ℝ))) hpair
  have h2 : Module.finrank ℝ (LinearMap.range ((mvfderiv W.model
      (fun q => (C.toChain.stageMap 1 q, C.toChain.heightRatio q)) p :
        TangentSpace W.model p →L[ℝ]
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) × ℝ) :
      TangentSpace W.model p →ₗ[ℝ]
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) × ℝ)) = 2 := hrk2
  have hrk : Module.finrank ℝ (LinearMap.range
      (((mvfderiv W.model (C.toChain.stageMap 1) p : TangentSpace W.model p →L[ℝ]
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
        TangentSpace W.model p →ₗ[ℝ]
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)).prod
        (mvfderiv W.model C.toChain.heightRatio p : TangentSpace W.model p →ₗ[ℝ] ℝ))) = 2 := by
    rw [ContinuousLinearMap.coe_prod] at hc
    exact hc.symm.trans h2
  have hdim : Module.finrank ℝ (TangentSpace W.model p) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    exact finrank_euclideanSpace_fin
  obtain ⟨w, hwP, hbw⟩ := exists_mem_ne_zero_of_finrank_range _ _ hdim P hP hfP hrk
  obtain ⟨u, hu⟩ : ∃ u, mvfderiv W.model Fn p u ≠ 0 := by
    by_contra h
    exact hFn (ContinuousLinearMap.ext fun u => not_not.mp fun hu => h ⟨u, hu⟩)
  exact surjective_pair_of_witnesses (mvfderiv W.model Fn p : TangentSpace W.model p →ₗ[ℝ] ℝ)
    (mvfderiv W.model C.toChain.heightRatio p : TangentSpace W.model p →ₗ[ℝ] ℝ) hu
    (hFP w hwP) hbw

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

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

namespace CornerIndependence

theorem surjective_faceFun_height_of_plane {Bs : Bases C.toChain}
    {p : W.Carrier} (hp : p ∈ Bs.edgeParent) (hT : C.toChain.heightRatio p = 4 * Δ)
    (Fn : W.Carrier → ℝ) (hFn : mvfderiv W.model Fn p ≠ 0)
    (V : Submodule ℝ (TangentSpace W.model p)) (hV : Module.finrank ℝ V = 2)
    (hFP : ∀ w ∈ V, mvfderiv W.model Fn p w = 0)
    (hfP : ∀ w ∈ V, mvfderiv W.model (C.toChain.stageMap 1) p w = 0) :
    Surjective fun v : TangentSpace W.model p =>
      (mvfderiv W.model Fn p v, mvfderiv W.model C.toChain.heightRatio p v) := by
  have hrk2 := Bs.parent.edgeParent_rank_two p hp hT
  have hf : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
        (Fin P.cusp.count))
      (C.toChain.stageMap 1) p :=
    (Bs.parent.edgeParent_smooth p hp).1.mdifferentiableAt (by simp)
  have hTd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio p :=
    (Bs.parent.edgeParent_smooth p hp).2.mdifferentiableAt (by simp)
  have hpair : (mvfderiv W.model
      (fun q => (C.toChain.stageMap 1 q, C.toChain.heightRatio q)) p :
        TangentSpace W.model p →L[ℝ]
          BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
            (Fin P.cusp.count) × ℝ) =
      (mvfderiv W.model (C.toChain.stageMap 1) p).prod
        (mvfderiv W.model C.toChain.heightRatio p) :=
    ContinuousLinearMap.ext fun v =>
      DifferentialGeometry.Geometry.Collapse.mvfderiv_pair hf hTd v
  have hc := congrArg (fun L : TangentSpace W.model p →L[ℝ]
      BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
        (Fin P.cusp.count) × ℝ =>
    Module.finrank ℝ (LinearMap.range (L : TangentSpace W.model p →ₗ[ℝ]
      BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
        (Fin P.cusp.count) × ℝ))) hpair
  have h2 : Module.finrank ℝ (LinearMap.range ((mvfderiv W.model
      (fun q => (C.toChain.stageMap 1 q, C.toChain.heightRatio q)) p :
        TangentSpace W.model p →L[ℝ]
          BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
            (Fin P.cusp.count) × ℝ) :
      TangentSpace W.model p →ₗ[ℝ]
        BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
          (Fin P.cusp.count) × ℝ)) = 2 := hrk2
  have hrk : Module.finrank ℝ (LinearMap.range
      (((mvfderiv W.model (C.toChain.stageMap 1) p : TangentSpace W.model p →L[ℝ]
          BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
            (Fin P.cusp.count)) :
        TangentSpace W.model p →ₗ[ℝ]
          BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
            (Fin P.cusp.count)).prod
        (mvfderiv W.model C.toChain.heightRatio p : TangentSpace W.model p →ₗ[ℝ] ℝ))) = 2 := by
    rw [ContinuousLinearMap.coe_prod] at hc
    exact hc.symm.trans h2
  have hdim : Module.finrank ℝ (TangentSpace W.model p) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    exact finrank_euclideanSpace_fin
  obtain ⟨w, hwP, hbw⟩ := exists_mem_ne_zero_of_finrank_range _ _ hdim V hV hfP hrk
  obtain ⟨u, hu⟩ : ∃ u, mvfderiv W.model Fn p u ≠ 0 := by
    by_contra h
    exact hFn (ContinuousLinearMap.ext fun u => not_not.mp fun hu => h ⟨u, hu⟩)
  exact surjective_pair_of_witnesses (mvfderiv W.model Fn p : TangentSpace W.model p →ₗ[ℝ] ℝ)
    (mvfderiv W.model C.toChain.heightRatio p : TangentSpace W.model p →ₗ[ℝ] ℝ) hu
    (hFP w hwP) hbw

end CornerIndependence

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
