import DifferentialGeometry.Geometry.Fibration.ActualStageChainGaf07Row
import DifferentialGeometry.Geometry.Fibration.ActualStageChainGaf07Trivial
import DifferentialGeometry.Geometry.Fibration.ActualStageChainSmoothBases
import DifferentialGeometry.Topology.Ehresmann.CircleBundleTrivializationEFE
import DifferentialGeometry.Topology.Manifold.LinearChartAtlasEFE

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace SmoothStageBasesOn74

variable {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

theorem circle_contMDiff_of_val_EFE (A : SmoothStageBasesOn74 C) (F : M → C.finalBase_BAS 0)
    (hF : ContMDiff I
      𝓘(ℝ, BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)) ∞
      (fun z => (F z : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)))) :
    let _ := A.circleChartedSpace
    ContMDiff I 𝓘(ℝ, ℝ²) ∞ F :=
  contMDiff_of_val_EFE _ _ _ _ _ _ _ _ _ _ F hF

theorem circle_surjective_mfderiv_EFE (A : SmoothStageBasesOn74 C) (F : M → C.finalBase_BAS 0)
    (x : M) (j : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (hx : (F x : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)) ∈
      markedCondition_BPRE (gafCircleVector P.toLocalChartPackets j)
        (gafCircleMarker P.toLocalChartPackets j) (ρ j.1) 1)
    (hFs : let _ := A.circleChartedSpace
      ContMDiffAt I 𝓘(ℝ, ℝ²) ∞ F x)
    (hsur : Surjective (mfderiv I 𝓘(ℝ, ℝ²) (fun z =>
      ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j)
        (F z : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))) x)) :
    let _ := A.circleChartedSpace
    Surjective (mfderiv I 𝓘(ℝ, ℝ²) F x) :=
  by
    dsimp only [SmoothStageBasesOn74.circleChartedSpace] at hFs hsur ⊢
    exact surjective_mfderiv_of_chart_EFE _ _ _ _ _ _ _ _ _ _ F x j hx hFs hsur

end SmoothStageBasesOn74

namespace Gaf02ChainEJA

variable {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

def circleDomain_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) : TopologicalSpace.Opens X :=
  ⟨⋃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
    {p | p ∈ gaf07CircleY_GAFC P.toLocalChartPackets i ∧
      ‖C.toChain.gaf07CircleCoord_GAFC i p‖ < 4},
    isOpen_iUnion fun i => C.toChain.isOpen_gaf07CircleChartSource_GAFD i⟩

def circleBaseOpens_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) :
    TopologicalSpace.Opens (C.toChain.finalBase_BAS 0) :=
  ⟨Subtype.val ⁻¹' gaf07CircleRatio_G47 P.toLocalChartPackets,
    (isOpen_gaf07CircleRatio_GAFC P.toLocalChartPackets).preimage continuous_subtype_val⟩

theorem circleDomain_mem_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) {p : X}
    (hp : p ∈ C.circleDomain_EFE) :
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
        C.toChain.finalBase_BAS 0 ∧
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
        gaf07CircleRatio_G47 P.toLocalChartPackets := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  have h := (Set.ext_iff.mp (C.toGaf02ChainE.gaf07_circle_piece_preimage_GAFD C.c_two_lt i) p).mpr
    hi
  exact ⟨h.1, mem_iUnion.mpr ⟨i, h.2⟩⟩

theorem mem_circleDomain_of_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) {p : X}
    (hW : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
      C.toChain.finalBase_BAS 0)
    (hR : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
      gaf07CircleRatio_G47 P.toLocalChartPackets) : p ∈ C.circleDomain_EFE := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hR
  exact mem_iUnion.mpr ⟨i, (Set.ext_iff.mp
    (C.toGaf02ChainE.gaf07_circle_piece_preimage_GAFD C.c_two_lt i) p).mp ⟨hW, hi⟩⟩

def circleProj_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) :
    C.circleDomain_EFE → C.circleBaseOpens_EFE := fun x =>
  ⟨⟨(gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E x.1),
      (C.circleDomain_mem_EFE x.2).1⟩, (C.circleDomain_mem_EFE x.2).2⟩

theorem circleProj_val_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) (x : C.circleDomain_EFE) :
    (((C.circleProj_EFE x : C.circleBaseOpens_EFE) : C.toChain.finalBase_BAS 0) :
      BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)) =
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E x.1) :=
  rfl

theorem circleDomain_eq_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) :
    (C.circleDomain_EFE : Set X) =
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) ⁻¹'
        C.toChain.circleBase_BAS := by
  obtain ⟨⟨hB1, -⟩, -⟩ := C.gaf07_circle_row_GAFD hβ hd
  rw [hB1]
  exact Set.ext fun p =>
    ⟨fun h => C.circleDomain_mem_EFE h, fun h => C.mem_circleDomain_of_EFE h.1 h.2⟩

theorem circleBaseOpens_eq_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) :
    (C.circleBaseOpens_EFE : Set (C.toChain.finalBase_BAS 0)) =
      (Subtype.val : C.toChain.finalBase_BAS 0 →
        BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)) ⁻¹'
        C.toChain.circleBase_BAS := by
  obtain ⟨⟨hB1, -⟩, -⟩ := C.gaf07_circle_row_GAFD hβ hd
  rw [hB1]
  exact Set.ext fun w => ⟨fun h => ⟨w.2, h⟩, fun h => h.2⟩

theorem circleProjW_contMDiff_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasesOn74 C.toChain) :
    let _ := A.circleChartedSpace
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ (fun z : C.circleDomain_EFE =>
      ((C.circleProj_EFE z : C.circleBaseOpens_EFE) : C.toChain.finalBase_BAS 0)) := by
  intro _
  have hFval : ContMDiff 𝓘(ℝ, E3)
      𝓘(ℝ, BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)) ∞
      (fun z : C.circleDomain_EFE => (((C.circleProj_EFE z : C.circleBaseOpens_EFE) :
        C.toChain.finalBase_BAS 0) :
        BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))) :=
    (A.proj.final_smooth 0).comp (contMDiff_subtype_val (I := 𝓘(ℝ, E3)))
  exact A.circle_contMDiff_of_val_EFE _ hFval

theorem circleProj_contMDiff_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasesOn74 C.toChain) :
    let _ := A.circleChartedSpace
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ C.circleProj_EFE := by
  intro _
  exact (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff C.circleBaseOpens_EFE
    C.circleProj_EFE).mp (C.circleProjW_contMDiff_EFE A)

theorem circleProj_mfderiv_surjective_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasesOn74 C.toChain) (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) :
    let _ := A.circleChartedSpace
    ∀ x, Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) C.circleProj_EFE x) := by
  intro _ x
  have hFs := C.circleProjW_contMDiff_EFE A
  have hx : x.1 ∈ ⋃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      {p | p ∈ gaf07CircleY_GAFC P.toLocalChartPackets i ∧
        ‖C.toChain.gaf07CircleCoord_GAFC i p‖ < 4} := x.2
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hxY : x.1 ∈ gaf07CircleY_GAFC P.toLocalChartPackets i := hi.1
  have hsubF : Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun z : C.circleDomain_EFE =>
      ((C.circleProj_EFE z : C.circleBaseOpens_EFE) : C.toChain.finalBase_BAS 0)) x) := by
    refine A.circle_surjective_mfderiv_EFE _ x i ?_ (hFs.contMDiffAt) ?_
    · exact (C.toGaf02ChainE.final_mem_circleBase_GAFC i hxY).2
    · have h1 := C.toChain.gaf07_circle_submersion_of_mem_GAFD C.c_two_lt hβ hd i hxY
      have h2 := DifferentialGeometry.mfderiv_restrict_open (I := 𝓘(ℝ, E3)) (J := 𝓘(ℝ, ℝ²))
        (C.toChain.gaf07CircleCoord_GAFC i) C.circleDomain_EFE x
      exact h2.symm ▸ h1
  have h := DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (I := 𝓘(ℝ, E3))
    (J := 𝓘(ℝ, ℝ²)) C.circleBaseOpens_EFE C.circleProj_EFE x
  rw [← h]
  exact hsubF

theorem circleProj_continuous_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) :
    Continuous C.circleProj_EFE := by
  have hπc : Continuous (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
      (C.toChain.E p)) :=
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection.continuous.comp
      C.toChain.stage_smooth.2.2.continuous
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr
    (Topology.IsInducing.subtypeVal.continuous_iff.mpr (hπc.comp continuous_subtype_val))

theorem circleProj_isProper_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) :
    IsProperMap C.circleProj_EFE := by
  have hπc : Continuous (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
      (C.toChain.E p)) :=
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection.continuous.comp
      C.toChain.stage_smooth.2.2.continuous
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨C.circleProj_continuous_EFE, fun Kc hKc => ?_⟩
  have hK' : IsCompact ((fun v : C.circleBaseOpens_EFE => ((v : C.toChain.finalBase_BAS 0) :
      BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))) '' Kc) :=
    hKc.image (continuous_subtype_val.comp continuous_subtype_val)
  have hcl : IsCompact ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
      (C.toChain.E p)) ⁻¹' ((fun v : C.circleBaseOpens_EFE => ((v : C.toChain.finalBase_BAS 0) :
      BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))) '' Kc)) :=
    (hK'.isClosed.preimage hπc).isCompact
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  convert hcl using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨C.circleProj_EFE y, hy, rfl⟩
  · rintro ⟨v, hv, hvx⟩
    have hvx' : ((v : C.toChain.finalBase_BAS 0) :
        BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)) =
        (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E x) := hvx
    have hxD : x ∈ C.circleDomain_EFE :=
      C.mem_circleDomain_of_EFE (hvx' ▸ v.1.2) (hvx' ▸ v.2)
    refine ⟨⟨x, hxD⟩, ?_, rfl⟩
    have hpv : C.circleProj_EFE ⟨x, hxD⟩ = v := Subtype.ext (Subtype.ext hvx.symm)
    change C.circleProj_EFE ⟨x, hxD⟩ ∈ Kc
    rw [hpv]
    exact hv

theorem circleProj_surjective_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) :
    Surjective C.circleProj_EFE := fun cc => by
  obtain ⟨p, hp⟩ := C.toGaf02ChainE.gaf07_circle_onto_GAFC (cc : C.toChain.finalBase_BAS 0) cc.1.2
  have hD : p ∈ C.circleDomain_EFE := C.mem_circleDomain_of_EFE (hp ▸ cc.1.2) (hp ▸ cc.2)
  exact ⟨⟨p, hD⟩, Subtype.ext (Subtype.ext hp)⟩

theorem circleProj_fibre_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj)
    (cc : C.circleBaseOpens_EFE) :
    Subtype.val '' {x : C.circleDomain_EFE | C.circleProj_EFE x = cc} =
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) ⁻¹'
        {((cc : C.toChain.finalBase_BAS 0) :
          BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact congrArg (fun v : C.circleBaseOpens_EFE => ((v : C.toChain.finalBase_BAS 0) :
      BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))) hx
  · intro hp
    have hp' : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) =
        ((cc : C.toChain.finalBase_BAS 0) :
          BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)) := hp
    have hpD : p ∈ C.circleDomain_EFE := C.mem_circleDomain_of_EFE (hp' ▸ cc.1.2) (hp' ▸ cc.2)
    exact ⟨⟨p, hpD⟩, Subtype.ext (Subtype.ext hp'), rfl⟩

theorem circleProj_connected_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (cc : C.circleBaseOpens_EFE) :
    IsConnected {x : C.circleDomain_EFE | C.circleProj_EFE x = cc} := by
  have h7 := (C.gaf07_circle_row_GAFD hβ hd).2.2.2.2.2.2.1
  obtain ⟨i, hi⟩ := mem_iUnion.mp cc.2
  have hcon := (h7 cc.1.1 cc.1.2 i hi.1 hi.2).2.2.2.1
  exact ⟨C.circleProj_surjective_EFE cc,
    (Topology.IsInducing.subtypeVal.isPreconnected_image).mp
      ((C.circleProj_fibre_EFE cc) ▸ hcon.isPreconnected)⟩

theorem circleProj_circle_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (cc : C.circleBaseOpens_EFE) :
    ∃ f : Circle → X, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E3) ∞ f ∧
      range f = Subtype.val '' {x : C.circleDomain_EFE | C.circleProj_EFE x = cc} := by
  have h7 := (C.gaf07_circle_row_GAFD hβ hd).2.2.2.2.2.2.1
  obtain ⟨i, hi⟩ := mem_iUnion.mp cc.2
  obtain ⟨f, hf, hrf⟩ := (h7 cc.1.1 cc.1.2 i hi.1 hi.2).2.2.2.2.1
  exact ⟨f, hf, hrf.trans (C.circleProj_fibre_EFE cc).symm⟩

theorem circleProj_cbase_compact_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) {M₃ : Set X}
    (hM : IsClosed M₃) (hMD : M₃ ⊆ C.circleDomain_EFE) :
    IsCompact (C.circleProj_EFE '' (Subtype.val ⁻¹' M₃)) := by
  refine IsCompact.image ?_ C.circleProj_continuous_EFE
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have h : (Subtype.val : C.circleDomain_EFE → X) '' (Subtype.val ⁻¹' M₃) = M₃ := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hp
      exact ⟨⟨p, hMD hp⟩, hp, rfl⟩
  rw [h]
  exact hM.isCompact

def circleProjC_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) :
    C(↥C.circleDomain_EFE, ↥C.circleBaseOpens_EFE) :=
  ⟨C.circleProj_EFE, C.circleProj_continuous_EFE⟩

theorem circleProj_trivial_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasesOn74 C.toChain) (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) :
    let _ := A.circleChartedSpace
    ∀ cc : ↥C.circleBaseOpens_EFE, ∃ Q : TopologicalSpace.Opens ↥C.circleBaseOpens_EFE, cc ∈ Q ∧
      ∃ Ψ : Diffeomorph 𝓘(ℝ, E3) ((𝓡 2).prod (𝓡 1))
        ↥(TopologicalSpace.Opens.comap C.circleProjC_EFE Q) (↥Q × Circle) ∞,
        ∀ x, (Ψ x).1.1 = C.circleProj_EFE x.1 := by
  intro _ cc
  let _ : IsManifold 𝓘(ℝ, ℝ²) ∞ (C.toChain.finalBase_BAS 0) := A.circle_isManifold.1
  have hdim : Module.finrank ℝ E3 = Module.finrank ℝ ℝ² + 1 := by
    simp only [finrank_euclideanSpace_fin]
  have : LocallyCompactSpace C.circleDomain_EFE :=
    ChartedSpace.locallyCompactSpace E3 C.circleDomain_EFE
  have h1 : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ C.circleProj_EFE := C.circleProj_contMDiff_EFE A
  have h2 : ∀ x, Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) C.circleProj_EFE x) :=
    C.circleProj_mfderiv_surjective_EFE A hβ hd
  have h3 : ∀ y, IsConnected {x | C.circleProj_EFE x = y} := C.circleProj_connected_EFE hβ hd
  have h4 : IsProperMap C.circleProj_EFE := C.circleProj_isProper_EFE
  exact exists_circle_trivialization_of_proper_submersion_EFE C.circleProj_EFE
    h1 h4 h2 hdim h3 cc

end Gaf02ChainEJA

end DifferentialGeometry.Geometry.Collapse
