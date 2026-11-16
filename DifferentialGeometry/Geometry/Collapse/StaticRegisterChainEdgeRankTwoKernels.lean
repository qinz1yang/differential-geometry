module

public import DifferentialGeometry.Geometry.Collapse.ClosedStageCut
public import DifferentialGeometry.Geometry.Fibration.EdgeRankTwoSubmersion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem pair_realized_of_comp {E₁ H₁ E₂ H₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {N₁ N₂ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [TopologicalSpace N₂]
    [ChartedSpace H₂ N₂] {φ : N₁ → N₂} {p : N₁} {q : N₂} (hq : φ p = q)
    (hφ : MDifferentiableAt I₁ I₂ φ p) {G₁ G₂ : N₂ → ℝ} {f₁ f₂ : N₁ → ℝ}
    (hG₁ : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) G₁ q) (hG₂ : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) G₂ q)
    (hf₁ : G₁ ∘ φ = f₁) (hf₂ : G₂ ∘ φ = f₂)
    (h : ∀ r s : ℝ, ∃ v : TangentSpace I₁ p, mvfderiv I₁ f₁ p v = r ∧ mvfderiv I₁ f₂ p v = s) :
    ∀ r s : ℝ, ∃ w : TangentSpace I₂ q, mvfderiv I₂ G₁ q w = r ∧ mvfderiv I₂ G₂ q w = s := by
  subst hq hf₁ hf₂
  intro r s
  obtain ⟨v, h1, h2⟩ := h r s
  refine ⟨mfderiv I₁ I₂ φ p v, ?_, ?_⟩
  · rw [← _root_.mvfderiv_comp_apply p hG₁ hφ]
    exact h1
  · rw [← _root_.mvfderiv_comp_apply p hG₂ hφ]
    exact h2

private theorem exists_descended_functional_of_linear_factorization_ORK
    {E₁ H₁ E₂ H₂ Z : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {N₁ N₂ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
    [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
    (F : N₁ → N₂) (ι : N₂ → Z) (ℓ : Z →L[ℝ] ℝ) (G : N₁ → ℝ) (x : N₁)
    (hι : MDifferentiableAt I₂ 𝓘(ℝ, Z) ι (F x))
    (hF : MDifferentiableAt I₁ I₂ F x)
    (hfactor : ∀ z : N₁, ℓ (ι (F z)) = G z) :
    ∃ u : TangentSpace I₂ (F x) →ₗ[ℝ] ℝ,
      ∀ w : TangentSpace I₁ x,
        u (mfderiv I₁ I₂ F x w) = mvfderiv I₁ G x w := by
  have hcomp : MDifferentiableAt I₁ 𝓘(ℝ, Z) (ι ∘ F) x := hι.comp x hF
  have hchain : mvfderiv I₁ (ι ∘ F) x =
      (mvfderiv I₂ ι (F x)).comp (mfderiv I₁ I₂ F x) := _root_.mvfderiv_comp x hι hF
  have heq : (fun z : N₁ => ℓ ((ι ∘ F) z)) = G := funext hfactor
  let u : TangentSpace I₂ (F x) →L[ℝ] ℝ := ℓ.comp (mvfderiv I₂ ι (F x))
  refine ⟨u.toLinearMap, fun w => ?_⟩
  calc u (mfderiv I₁ I₂ F x w)
      = ℓ (mvfderiv I₁ (ι ∘ F) x w) :=
        (congrArg (fun L => ℓ (L w)) hchain).symm
    _ = mvfderiv I₁ (fun z : N₁ => ℓ ((ι ∘ F) z)) x w :=
        (mvfderiv_clm_comp_apply_of_mdifferentiableAt ℓ hcomp w).symm
    _ = mvfderiv I₁ G x w := congrArg (fun f => mvfderiv I₁ f x w) heq

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section Stage

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (A : SmoothStageBases S)

theorem exists_descended_functional_W (V : TopologicalSpace.Opens (S.edgeStageProjection A).Base)
    (k : S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.edge.finite_centres.toFinset)
    (x : (S.edgeStageProjection A).restrictParent V) :
    ∃ u : TangentSpace (𝓡 1) ((S.edgeStageProjection A).restrictProj V x) →ₗ[ℝ] ℝ,
      ∀ w : TangentSpace W.model (x : W.Carrier),
        u (mfderiv W.model (𝓡 1) ((S.edgeStageProjection A).restrictProj V) x w) =
          mvfderiv W.model (S.chain.toStageChainWithPlanes.edgeCoordG k ∘ M.ψ.symm)
            (x : W.Carrier) w := by
  let valV : V → S.blockSpace := fun c =>
    ((show ↥(S.chain.toChain.finalBase 1) from (c : (S.edgeStageProjection A).Base)) :
      S.blockSpace)
  have hι : ContMDiff (𝓡 1) 𝓘(ℝ, S.blockSpace) ∞ (fun c : (S.edgeStageProjection A).Base =>
      ((show ↥(S.chain.toChain.finalBase 1) from c) : S.blockSpace)) := by
    let _ := A.edgeChartedSpace1
    exact A.edge_isManifold1.2.1
  have hval : ContMDiff (𝓡 1) 𝓘(ℝ, S.blockSpace) ∞ valV :=
    hι.comp (contMDiff_subtype_val (I := 𝓡 1) (U := V))
  let F := (S.edgeStageProjection A).restrictProj V
  have hF : ContMDiff W.model (𝓡 1) ∞ F := (S.edgeStageProjection A).restrictProj_smooth V
  let ℓ : S.blockSpace →L[ℝ] ℝ := (S.F.ρ k.1)⁻¹ • axisCoordCLM.comp
    (gafEdgeVector S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero k)
  have hℓ : ∀ z : (S.edgeStageProjection A).restrictParent V,
      ℓ (valV (F z)) = (S.chain.toStageChainWithPlanes.edgeCoordG k ∘ M.ψ.symm) (z : W.Carrier) :=
    fun z => by
    change (S.F.ρ k.1)⁻¹ * EuclideanSpace.proj (0 : Fin 2) (blockVectorCLM (V := fun _ :
      GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => EuclideanSpace ℝ (Fin 2))
        (.inr (.inr (.inl k)))
        ((gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
          S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 1).starProjection
          (S.chain.toChain.E (M.ψ.symm (z : W.Carrier))))) =
      EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero k
        (S.chain.toChain.E (M.ψ.symm (z : W.Carrier)))) / S.F.ρ k.1
    rw [gafStageQ_edgeVector S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas k
      (S.chain.toChain.E (M.ψ.symm (z : W.Carrier))), div_eq_inv_mul]
    rfl
  have hmd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, S.blockSpace) valV (F x) :=
    (hval (F x)).mdifferentiableAt (by simp)
  have hpd : MDifferentiableAt W.model (𝓡 1) F x := (hF x).mdifferentiableAt (by simp)
  have hG : ContMDiff W.model 𝓘(ℝ, ℝ) ∞
      (S.chain.toStageChainWithPlanes.edgeCoordG k ∘ M.ψ.symm) :=
    (S.chain.toStageChainWithPlanes.contMDiff_edgeCoordG k).comp M.ψ.symm.contMDiff
  have h1 : mvfderiv W.model (fun z : (S.edgeStageProjection A).restrictParent V =>
      (S.chain.toStageChainWithPlanes.edgeCoordG k ∘ M.ψ.symm) (z : W.Carrier)) x =
      mvfderiv W.model (S.chain.toStageChainWithPlanes.edgeCoordG k ∘ M.ψ.symm) (x : W.Carrier) :=
    mvfderiv_comp_subtype_val ((S.edgeStageProjection A).restrictParent V) (fun _ => rfl) x
      (hG.contMDiffAt.mdifferentiableAt (by simp))
  obtain ⟨u, hu⟩ := exists_descended_functional_of_linear_factorization_ORK
    (I₁ := W.model) (I₂ := 𝓡 1) F valV ℓ
    (fun z : (S.edgeStageProjection A).restrictParent V =>
      (S.chain.toStageChainWithPlanes.edgeCoordG k ∘ M.ψ.symm) (z : W.Carrier)) x hmd hpd hℓ
  exact ⟨u, fun w => (hu w).trans (congrArg (fun L => L w) h1)⟩

end Stage

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

theorem edge_height_eq_global (x : (S.closedStagesAt B hT hεr A zero).cut.edgeSource) :
    (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x =
      S.chain.toStageChainWithPlanes.edgeHeightGlobal (M.ψ.symm (x : W.Carrier)) := by
  change S.edgeHeightW (x : W.Carrier) = _
  rw [S.edgeHeightW_eq]
  rfl

theorem edgeHeight_mfderiv (x : (S.closedStagesAt B hT hεr A zero).cut.edgeSource)
    (w : TangentSpace W.model (x : W.Carrier)) :
    mfderiv W.model 𝓘(ℝ, ℝ) (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x w =
      mvfderiv W.model (S.chain.toStageChainWithPlanes.edgeHeightGlobal ∘ M.ψ.symm)
        (x : W.Carrier) w := by
  have hG : ContMDiff W.model 𝓘(ℝ, ℝ) ∞
      (S.chain.toStageChainWithPlanes.edgeHeightGlobal ∘ M.ψ.symm) :=
    S.chain.toStageChainWithPlanes.contMDiff_edgeHeightGlobal.comp M.ψ.symm.contMDiff
  have h := mfderiv_comp_subtype_val (I := W.model)
    (S.closedStagesAt B hT hεr A zero).cut.edgeSource
    (f := S.chain.toStageChainWithPlanes.edgeHeightGlobal ∘ M.ψ.symm)
    (g := (S.closedStagesAt B hT hεr A zero).cut.edgeHeight)
    (fun z => S.edge_height_eq_global B hT hεr A zero z) x
    (hG.contMDiffAt.mdifferentiableAt (by simp))
  exact congrArg (fun L => L w) h

theorem rim_point_symm (x : (S.closedStagesAt B hT hεr A zero).cut.edgeSource)
    (hx : (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x =
      (S.closedStagesAt B hT hεr A zero).A.edge.level) :
    ∃ hp : M.ψ.symm (x : W.Carrier) ∈ S.chain.toStageChainWithPlanes.edgeSource,
      S.chain.toStageChainWithPlanes.edgeHeight ⟨M.ψ.symm (x : W.Carrier), hp⟩ =
        4 * R.later.excl.Δ := by
  obtain ⟨h, hV⟩ := (S.edgeStageProjection A).exists_of_mem_restrictParent x.2
  have h1 : M.ψ.symm (x : W.Carrier) ∈ S.edgeDomain := (mem_edgeParent (S := S)).1 h
  have hV' : S.stageProjW 1 (x : W.Carrier) ∈ (S.goodCut B hT hεr).edgeBaseOpen := hV
  have h2 := ((S.goodCut_bases B hT hεr).1 hV').2
  refine ⟨⟨h1, h2⟩, ?_⟩
  exact (S.edge_height_eq_global B hT hεr A zero x).symm.trans hx

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
