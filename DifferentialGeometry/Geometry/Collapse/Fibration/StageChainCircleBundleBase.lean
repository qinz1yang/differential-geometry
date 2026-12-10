module

public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleSlimFibreProperties
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleSlimLocalTriviality
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSmoothBases
public import DifferentialGeometry.Topology.Ehresmann.CircleBundleTrivialization
public import DifferentialGeometry.Topology.Manifold.LinearChartAtlas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace SmoothStageBasis

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

theorem circle_contMDiff_of_val (A : SmoothStageBasis C) (F : M → C.finalBase 0)
    (hF : ContMDiff I
      𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (fun z => (F z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))) :
    let _ := A.circleChartedSpace
    ContMDiff I 𝓘(ℝ, ℝ²) ∞ F :=
  contMDiff_of_val _ _ _ _ _ _ _ _ _ _ F hF

theorem circle_surjective_mfderiv (A : SmoothStageBasis C) (F : M → C.finalBase 0)
    (x : M) (j : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (hx : (F x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∈
      markedCondition (gafCircleVector P.toLocalChartAtlas j)
        (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1)
    (hFs : let _ := A.circleChartedSpace
      ContMDiffAt I 𝓘(ℝ, ℝ²) ∞ F x)
    (hsur : Surjective (mfderiv I 𝓘(ℝ, ℝ²) (fun z =>
      ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
        (F z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) x)) :
    let _ := A.circleChartedSpace
    Surjective (mfderiv I 𝓘(ℝ, ℝ²) F x) :=
  by
    dsimp only [SmoothStageBasis.circleChartedSpace] at hFs hsur ⊢
    exact surjective_mfderiv_of_chart _ _ _ _ _ _ _ _ _ _ F x j hx hFs hsur

end SmoothStageBasis

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

def circleDomain (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) : TopologicalSpace.Opens X :=
  ⟨⋃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
    {p | p ∈ circleChartDomain P.toLocalChartAtlas i ∧
      ‖C.toChain.circleChartCoord i p‖ < 4},
    isOpen_iUnion fun i => C.toChain.isOpen_circleChartSource i⟩

def circleBaseOpens (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    TopologicalSpace.Opens (C.toChain.finalBase 0) :=
  ⟨Subtype.val ⁻¹' circleRatio P.toLocalChartAtlas,
    (isOpen_circleRatio P.toLocalChartAtlas).preimage continuous_subtype_val⟩

theorem circleDomain_mem (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) {p : X}
    (hp : p ∈ C.circleDomain) :
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
        C.toChain.finalBase 0 ∧
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
        circleRatio P.toLocalChartAtlas := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  have h := (Set.ext_iff.mp (C.toStageChainWithPlanes.circle_piece_preimage C.c_two_lt i) p).mpr
    hi
  exact ⟨h.1, mem_iUnion.mpr ⟨i, h.2⟩⟩

theorem mem_circleDomain_of_projection_mem_base_and_circleRatio (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) {p : X}
    (hW : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
      C.toChain.finalBase 0)
    (hR : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
      circleRatio P.toLocalChartAtlas) : p ∈ C.circleDomain := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hR
  exact mem_iUnion.mpr ⟨i, (Set.ext_iff.mp
    (C.toStageChainWithPlanes.circle_piece_preimage C.c_two_lt i) p).mp ⟨hW, hi⟩⟩

def circleProj (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    C.circleDomain → C.circleBaseOpens := fun x =>
  ⟨⟨(gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E x.1),
      (C.circleDomain_mem x.2).1⟩, (C.circleDomain_mem x.2).2⟩

theorem circleProj_val (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) (x : C.circleDomain) :
    (((C.circleProj x : C.circleBaseOpens) : C.toChain.finalBase 0) :
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) =
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E x.1) :=
  rfl

theorem circleDomain_eq (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) :
    (C.circleDomain : Set X) =
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) ⁻¹'
        C.toChain.circleBase := by
  obtain ⟨⟨hB1, -⟩, -⟩ := C.circle_row hβ hd
  rw [hB1]
  exact Set.ext fun p =>
    ⟨fun h => C.circleDomain_mem h, fun h => C.mem_circleDomain_of_projection_mem_base_and_circleRatio h.1 h.2⟩

theorem circleBaseOpens_eq (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) :
    (C.circleBaseOpens : Set (C.toChain.finalBase 0)) =
      (Subtype.val : C.toChain.finalBase 0 →
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ⁻¹'
        C.toChain.circleBase := by
  obtain ⟨⟨hB1, -⟩, -⟩ := C.circle_row hβ hd
  rw [hB1]
  exact Set.ext fun w => ⟨fun h => ⟨w.2, h⟩, fun h => h.2⟩

theorem circleProjW_contMDiff (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain) :
    let _ := A.circleChartedSpace
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ (fun z : C.circleDomain =>
      ((C.circleProj z : C.circleBaseOpens) : C.toChain.finalBase 0)) := by
  intro _
  have hFval : ContMDiff 𝓘(ℝ, E3)
      𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (fun z : C.circleDomain => (((C.circleProj z : C.circleBaseOpens) :
        C.toChain.finalBase 0) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) :=
    (A.proj.contMDiff_stageProjection 0).comp (contMDiff_subtype_val (I := 𝓘(ℝ, E3)))
  exact A.circle_contMDiff_of_val _ hFval

theorem circleProj_contMDiff (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain) :
    let _ := A.circleChartedSpace
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ C.circleProj := by
  intro _
  exact (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff C.circleBaseOpens
    C.circleProj).mp (C.circleProjW_contMDiff A)

theorem circleProj_mfderiv_surjective (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain) (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) :
    let _ := A.circleChartedSpace
    ∀ x, Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) C.circleProj x) := by
  intro _ x
  have hFs := C.circleProjW_contMDiff A
  have hx : x.1 ∈ ⋃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      {p | p ∈ circleChartDomain P.toLocalChartAtlas i ∧
        ‖C.toChain.circleChartCoord i p‖ < 4} := x.2
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hxY : x.1 ∈ circleChartDomain P.toLocalChartAtlas i := hi.1
  have hsubF : Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun z : C.circleDomain =>
      ((C.circleProj z : C.circleBaseOpens) : C.toChain.finalBase 0)) x) := by
    refine A.circle_surjective_mfderiv _ x i ?_ (hFs.contMDiffAt) ?_
    · exact (C.toStageChainWithPlanes.mem_circleBase i hxY).2
    · have h1 := C.toChain.circle_submersion_of_mem C.c_two_lt hβ hd i hxY
      have h2 := DifferentialGeometry.mfderiv_restrict_open (I := 𝓘(ℝ, E3)) (J := 𝓘(ℝ, ℝ²))
        (C.toChain.circleChartCoord i) C.circleDomain x
      exact h2.symm ▸ h1
  have h := DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (I := 𝓘(ℝ, E3))
    (J := 𝓘(ℝ, ℝ²)) C.circleBaseOpens C.circleProj x
  rw [← h]
  exact hsubF

theorem circleProj_continuous (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    Continuous C.circleProj := by
  have hπc : Continuous (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
      (C.toChain.E p)) :=
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection.continuous.comp
      C.toChain.stage_smooth.2.2.continuous
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr
    (Topology.IsInducing.subtypeVal.continuous_iff.mpr (hπc.comp continuous_subtype_val))

theorem circleProj_isProper (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    IsProperMap C.circleProj := by
  have hπc : Continuous (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
      (C.toChain.E p)) :=
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection.continuous.comp
      C.toChain.stage_smooth.2.2.continuous
  rw [_root_.isProperMap_iff_isCompact_preimage]
  refine ⟨C.circleProj_continuous, fun Kc hKc => ?_⟩
  have hK' : IsCompact ((fun v : C.circleBaseOpens => ((v : C.toChain.finalBase 0) :
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) '' Kc) :=
    hKc.image (continuous_subtype_val.comp continuous_subtype_val)
  have hcl : IsCompact ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
      (C.toChain.E p)) ⁻¹' ((fun v : C.circleBaseOpens => ((v : C.toChain.finalBase 0) :
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) '' Kc)) :=
    (hK'.isClosed.preimage hπc).isCompact
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  convert hcl using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨C.circleProj y, hy, rfl⟩
  · rintro ⟨v, hv, hvx⟩
    have hvx' : ((v : C.toChain.finalBase 0) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) =
        (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E x) := hvx
    have hxD : x ∈ C.circleDomain :=
      C.mem_circleDomain_of_projection_mem_base_and_circleRatio (hvx' ▸ v.1.2) (hvx' ▸ v.2)
    refine ⟨⟨x, hxD⟩, ?_, rfl⟩
    have hpv : C.circleProj ⟨x, hxD⟩ = v := Subtype.ext (Subtype.ext hvx.symm)
    change C.circleProj ⟨x, hxD⟩ ∈ Kc
    rw [hpv]
    exact hv

theorem circleProj_surjective (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    Surjective C.circleProj := fun cc => by
  obtain ⟨p, hp⟩ := C.toStageChainWithPlanes.circle_onto (cc : C.toChain.finalBase 0) cc.1.2
  have hD : p ∈ C.circleDomain := C.mem_circleDomain_of_projection_mem_base_and_circleRatio (hp ▸ cc.1.2) (hp ▸ cc.2)
  exact ⟨⟨p, hD⟩, Subtype.ext (Subtype.ext hp)⟩

theorem circleProj_fibre (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (cc : C.circleBaseOpens) :
    Subtype.val '' {x : C.circleDomain | C.circleProj x = cc} =
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) ⁻¹'
        {((cc : C.toChain.finalBase 0) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact congrArg (fun v : C.circleBaseOpens => ((v : C.toChain.finalBase 0) :
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) hx
  · intro hp
    have hp' : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) =
        ((cc : C.toChain.finalBase 0) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) := hp
    have hpD : p ∈ C.circleDomain := C.mem_circleDomain_of_projection_mem_base_and_circleRatio (hp' ▸ cc.1.2) (hp' ▸ cc.2)
    exact ⟨⟨p, hpD⟩, Subtype.ext (Subtype.ext hp'), rfl⟩

theorem circleProj_connected (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (cc : C.circleBaseOpens) :
    IsConnected {x : C.circleDomain | C.circleProj x = cc} := by
  have h7 := (C.circle_row hβ hd).2.2.2.2.2.2.1
  obtain ⟨i, hi⟩ := mem_iUnion.mp cc.2
  have hcon := (h7 cc.1.1 cc.1.2 i hi.1 hi.2).2.2.2.1
  exact ⟨C.circleProj_surjective cc,
    (Topology.IsInducing.subtypeVal.isPreconnected_image).mp
      ((C.circleProj_fibre cc) ▸ hcon.isPreconnected)⟩

theorem circleProj_circle (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (cc : C.circleBaseOpens) :
    ∃ f : Circle → X, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E3) ∞ f ∧
      range f = Subtype.val '' {x : C.circleDomain | C.circleProj x = cc} := by
  have h7 := (C.circle_row hβ hd).2.2.2.2.2.2.1
  obtain ⟨i, hi⟩ := mem_iUnion.mp cc.2
  obtain ⟨f, hf, hrf⟩ := (h7 cc.1.1 cc.1.2 i hi.1 hi.2).2.2.2.2.1
  exact ⟨f, hf, hrf.trans (C.circleProj_fibre cc).symm⟩

theorem circleProj_cbase_compact (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) {M₃ : Set X}
    (hM : IsClosed M₃) (hMD : M₃ ⊆ C.circleDomain) :
    IsCompact (C.circleProj '' (Subtype.val ⁻¹' M₃)) := by
  refine IsCompact.image ?_ C.circleProj_continuous
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have h : (Subtype.val : C.circleDomain → X) '' (Subtype.val ⁻¹' M₃) = M₃ := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hp
      exact ⟨⟨p, hMD hp⟩, hp, rfl⟩
  rw [h]
  exact hM.isCompact

def circleProjC (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    C(↥C.circleDomain, ↥C.circleBaseOpens) :=
  ⟨C.circleProj, C.circleProj_continuous⟩

theorem circleProj_trivial (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain) (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) :
    let _ := A.circleChartedSpace
    ∀ cc : ↥C.circleBaseOpens, ∃ Q : TopologicalSpace.Opens ↥C.circleBaseOpens, cc ∈ Q ∧
      ∃ Ψ : Diffeomorph 𝓘(ℝ, E3) ((𝓡 2).prod (𝓡 1))
        ↥(TopologicalSpace.Opens.comap C.circleProjC Q) (↥Q × Circle) ∞,
        ∀ x, (Ψ x).1.1 = C.circleProj x.1 := by
  intro _ cc
  let _ : IsManifold 𝓘(ℝ, ℝ²) ∞ (C.toChain.finalBase 0) := A.circle_isManifold.1
  have hdim : Module.finrank ℝ E3 = Module.finrank ℝ ℝ² + 1 := by
    simp only [finrank_euclideanSpace_fin]
  have : LocallyCompactSpace C.circleDomain :=
    ChartedSpace.locallyCompactSpace E3 C.circleDomain
  have h1 : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ C.circleProj := C.circleProj_contMDiff A
  have h2 : ∀ x, Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) C.circleProj x) :=
    C.circleProj_mfderiv_surjective A hβ hd
  have h3 : ∀ y, IsConnected {x | C.circleProj x = y} := C.circleProj_connected hβ hd
  have h4 : IsProperMap C.circleProj := C.circleProj_isProper
  exact exists_circle_trivialization_of_proper_submersion C.circleProj
    h1 h4 h2 hdim h3 cc

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
