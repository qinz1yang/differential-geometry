import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCircleFactsAtOCL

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

def _root_.Diffeomorph.opensCongr {U U' : Opens N} (h : U = U') : U ≃ₘ⟮I, I⟯ U' where
  toFun x := ⟨x.1, by rw [← h]; exact x.2⟩
  invFun y := ⟨y.1, by rw [h]; exact y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U' _).mp contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U _).mp contMDiff_subtype_val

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
  (Diffeomorph.opensCongr (I := I) (show Opens.comap πw (Opens.comap ⟨β, β.continuous⟩ Q) =
      Opens.comap ⟨α, α.continuous⟩ (Opens.comap πx Q) from
    Opens.ext (Set.ext fun x => by
      change β (πw x) ∈ Q ↔ πx (α x) ∈ Q
      rw [hcomm]))).trans
    ((α.restrictPreimage74 (Opens.comap πx Q)).trans
      (Ψ.trans ((β.restrictPreimage74 Q).symm.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞))))

theorem trivPullback_OCL_proj (πw : C(Dw, Bw)) (πx : C(Dx, Bx)) (α : Dw ≃ₘ⟮I, I'⟯ Dx)
    (β : Bw ≃ₘ⟮𝓡 2, 𝓡 2⟯ Bx) (hcomm : ∀ x, πx (α x) = β (πw x)) (Q : Opens Bx)
    (Ψ : (Opens.comap πx Q) ≃ₘ⟮I', (𝓡 2).prod (𝓡 1)⟯ (Q × Circle))
    (hΨ : ∀ x, (Ψ x).1.1 = πx x.1)
    (x : Opens.comap πw (Opens.comap ⟨β, β.continuous⟩ Q)) :
    ((trivPullback πw πx α β hcomm Q Ψ x).1).val = πw x.val := by
  change β.symm (Ψ _).1.1 = πw x.val
  exact (congrArg β.symm (hΨ _)).trans
    ((congrArg β.symm (hcomm x.1)).trans (β.symm_apply_apply (πw x.1)))

end Generic

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (zero : ZeroDomainExit S)

theorem circleParent_eq :
    (S.closedStagesAt B hT hεr A zero).A.circle.restrictParent
        (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen =
      M.ψ.imageOpens74 S.chain.circleDomain := by
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨hp, -⟩ :=
      (S.closedStagesAt B hT hεr A zero).A.circle.exists_of_mem_restrictParent hx
    obtain ⟨hq, hR⟩ := (S.circleStage74 A).exists_of_mem_restrictParent hp
    exact ⟨M.ψ.symm x, S.chain.mem_circleDomain_of_projection_mem_base_and_circleRatio (S.circleProj A ⟨x, hq⟩).2 hR,
      M.ψ.apply_symm_apply x⟩
  · rintro ⟨p, hp, hpx⟩
    have hU : p ∈ gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets 0 := by
      refine (S.goodCut_circleSource B hT hεr).2 ?_
      rw [(S.goodCut_circleSource B hT hεr).1]
      exact hp
    have hq : M.ψ p ∈ S.circleParent := ⟨p, hU, rfl⟩
    have hR : S.circleProj A ⟨M.ψ p, hq⟩ ∈ S.circleBsOpens := by
      change S.chain.toGaf02ChainE.cutQ 0 (M.ψ.symm (M.ψ p)) ∈
        gaf07CircleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets
      rw [M.ψ.symm_apply_apply]
      exact (S.chain.circleDomain_mem hp).2
    exact hpx ▸ (S.closedStagesAt B hT hεr A zero).A.circle.mem_restrictParent_of
      ((S.circleStage74 A).mem_restrictParent_of hq hR) trivial

def circleTotal :
    (S.closedStagesAt B hT hεr A zero).A.circle.restrictParent
        (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen
      ≃ₘ⟮W.model, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ S.chain.circleDomain :=
  (Diffeomorph.opensCongr (S.circleParent_eq B hT hεr A zero)).trans
    (M.ψ.restrictOpens74 S.chain.circleDomain)

theorem circleTotal_comm
    (x : (S.closedStagesAt B hT hεr A zero).A.circle.restrictParent
      (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen) :
    S.chain.circleProjC (S.circleTotal B hT hεr A zero x) =
      Diffeomorph.opensTop (I := 𝓡 2)
        (N := (S.closedStagesAt B hT hεr A zero).A.circle.Base)
        ((S.closedStagesAt B hT hεr A zero).A.circle.restrictProj
        (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen x) := by
  rfl

def circleCutFactsOfSaturation (Htail : ClosedFdcFacts74 (S.goodCut B hT hεr))
    (hsat : (S.closedStagesAt B hT hεr A zero).cut.M₃ =
      (S.closedStagesAt B hT hεr A zero).cut.circleRegion) :
    CircleCutFacts74 (S.closedStagesAt B hT hεr A zero).A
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
    (fun c x => trivPullback_OCL_proj (P.A.circle.restrictProj P.cut.circleBaseOpen)
      πx α β hcomm (Q c)
      (Classical.choose (Classical.choose_spec (htriv (β c))).2)
      (Classical.choose_spec (Classical.choose_spec (htriv (β c))).2) x)
    hsat

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
