module

public import DifferentialGeometry.Geometry.Collapse.CircleCutFacts
public import DifferentialGeometry.Geometry.Bundle.Trivialization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

section Generic

variable {EN HN EN' HN' : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [NormedAddCommGroup EN'] [NormedSpace ℝ EN'] [TopologicalSpace HN']
  {I : ModelWithCorners ℝ EN HN} {I' : ModelWithCorners ℝ EN' HN'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace HN N]

def _root_.Diffeomorph.opensTop : (⊤ : Opens N) ≃ₘ⟮I, I⟯ N where
  toFun x := x.1
  invFun y := ⟨y, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_id

variable {Dw Dx Bw Bx : Type*} [TopologicalSpace Dw] [ChartedSpace HN Dw]
  [TopologicalSpace Dx] [ChartedSpace HN' Dx]
  [TopologicalSpace Bw] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Bw]
  [TopologicalSpace Bx] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Bx]

def trivPullback (πw : C(Dw, Bw)) (πx : C(Dx, Bx)) (α : Dw ≃ₘ⟮I, I'⟯ Dx)
    (β : Bw ≃ₘ⟮𝓡 2, 𝓡 2⟯ Bx) (hcomm : ∀ x, πx (α x) = β (πw x)) (Q : Opens Bx)
    (Ψ : (Opens.comap πx Q) ≃ₘ⟮I', (𝓡 2).prod (𝓡 1)⟯ (Q × Circle)) :
    (Opens.comap πw (Opens.comap ⟨β, β.continuous⟩ Q))
      ≃ₘ⟮I, (𝓡 2).prod (𝓡 1)⟯ ((Opens.comap ⟨β, β.continuous⟩ Q) × Circle) :=
  Diffeomorph.trivializationPullback πw πx α β hcomm Q Ψ

theorem trivPullback_proj_val (πw : C(Dw, Bw)) (πx : C(Dx, Bx)) (α : Dw ≃ₘ⟮I, I'⟯ Dx)
    (β : Bw ≃ₘ⟮𝓡 2, 𝓡 2⟯ Bx) (hcomm : ∀ x, πx (α x) = β (πw x)) (Q : Opens Bx)
    (Ψ : (Opens.comap πx Q) ≃ₘ⟮I', (𝓡 2).prod (𝓡 1)⟯ (Q × Circle))
    (hΨ : ∀ x, (Ψ x).1.1 = πx x.1)
    (x : Opens.comap πw (Opens.comap ⟨β, β.continuous⟩ Q)) :
    ((trivPullback πw πx α β hcomm Q Ψ x).1).val = πw x.val :=
  Diffeomorph.trivializationPullback_fst πw πx α β hcomm Q Ψ hΨ x

end Generic

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

theorem circleParent_eq :
    (S.closedStagesAt B hT hεr A zero).A.circle.restrictParent
        (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen =
      M.ψ.imageOpens S.chain.circleDomain := by
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨hp, -⟩ :=
      (S.closedStagesAt B hT hεr A zero).A.circle.exists_of_mem_restrictParent hx
    obtain ⟨hq, hR⟩ := (S.circleStageProjection A).exists_of_mem_restrictParent hp
    exact ⟨M.ψ.symm x, S.chain.mem_circleDomain_of_projection_mem_base_and_circleRatio (S.circleProj A ⟨x, hq⟩).2 hR,
      M.ψ.apply_symm_apply x⟩
  · rintro ⟨p, hp, hpx⟩
    have hU : p ∈ gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 0 := by
      refine (S.goodCut_circleSource B hT hεr).2 ?_
      rw [(S.goodCut_circleSource B hT hεr).1]
      exact hp
    have hq : M.ψ p ∈ S.circleParent := ⟨p, hU, rfl⟩
    have hR : S.circleProj A ⟨M.ψ p, hq⟩ ∈ S.circleBsOpens := by
      change S.chain.toStageChainWithPlanes.cutQ 0 (M.ψ.symm (M.ψ p)) ∈
        circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas
      rw [M.ψ.symm_apply_apply]
      exact (S.chain.circleDomain_mem hp).2
    exact hpx ▸ (S.closedStagesAt B hT hεr A zero).A.circle.mem_restrictParent_of
      ((S.circleStageProjection A).mem_restrictParent_of hq hR) trivial

def circleTotal :
    (S.closedStagesAt B hT hεr A zero).A.circle.restrictParent
        (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen
      ≃ₘ⟮W.model, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ S.chain.circleDomain :=
  (Diffeomorph.opensCongr (S.circleParent_eq B hT hεr A zero)).trans
    (M.ψ.restrictOpens S.chain.circleDomain)

theorem circleTotal_comm
    (x : (S.closedStagesAt B hT hεr A zero).A.circle.restrictParent
      (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen) :
    S.chain.circleProjC (S.circleTotal B hT hεr A zero x) =
      Diffeomorph.opensTop (I := 𝓡 2)
        (N := (S.closedStagesAt B hT hεr A zero).A.circle.Base)
        ((S.closedStagesAt B hT hεr A zero).A.circle.restrictProj
        (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen x) := by
  rfl

def circleCutFactsOfSaturation (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (hsat : (S.closedStagesAt B hT hεr A zero).cut.M₃ =
      (S.closedStagesAt B hT hεr A zero).cut.circleRegion) :
    CircleCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥(S.chain.toChain.finalBase 0) :=
    A.circleChartedSpace
  have htriv := S.chain.circleProj_trivial A (R.numerics hT).1
    (R.numerics hT).2
  let P := S.closedStagesAt B hT hεr A zero
  let β := Diffeomorph.opensTop (I := 𝓡 2) (N := (S.closedStagesAt B hT hεr A zero).A.circle.Base)
  let Q : ↥(S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen →
      Opens ↥S.chain.circleBaseOpens :=
    fun c => Classical.choose (htriv (β c))
  let πx := S.chain.circleProjC
  let α := S.circleTotal B hT hεr A zero
  let hcomm := S.circleTotal_comm B hT hεr A zero
  exact S.circleCutFactsAt B hT hεr A zero Htail
    (fun c => Opens.comap ⟨β, β.continuous⟩ (Q c))
    (fun c => (Classical.choose_spec (htriv (β c))).1)
    (fun c => trivPullback (P.A.circle.restrictProj P.cut.circleBaseOpen)
      πx α β hcomm (Q c)
      (Classical.choose (Classical.choose_spec (htriv (β c))).2))
    (fun c x => trivPullback_proj_val (P.A.circle.restrictProj P.cut.circleBaseOpen)
      πx α β hcomm (Q c)
      (Classical.choose (Classical.choose_spec (htriv (β c))).2)
      (Classical.choose_spec (Classical.choose_spec (htriv (β c))).2) x)
    hsat

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
