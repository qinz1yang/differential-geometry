module

public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleRemainderSaturation
public import DifferentialGeometry.Analysis.Calculus.Manifold.ImplicitFunction
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeFaceStructure
public import DifferentialGeometry.Topology.Ehresmann.ArcEndDescent

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

section
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

section Exit

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem edge_corner_exit
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain) (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    {x : X} (hxF : x ∈ frontier (edgeCarrier C K₃)) (hxs : x ∈ C.edgeSource)
    (hxT : C.edgeHeight ⟨x, hxs⟩ = 4 * Δ) {O : Set X} (hO : O ∈ 𝓝 x) :
    ∃ y ∈ O, y ∈ edgeCarrier C K₃ ∧ ∃ hys : y ∈ C.edgeSource,
      4 * Δ < C.edgeHeight ⟨y, hys⟩ := by
  obtain ⟨hxM, N, hN, hxN, hh, hhN, hdef, F, hF, hFne, hFeq⟩ :=
    C.edge_face_data hεr K₃ D₃ hD hKs hKF hDreg hdD hxF
  have hzero := eq_zero_of_mem_frontier_of_descended
    C.toStageChainWithPlanes.continuous_edgeBlockProj hN hhN.continuousOn hdef hxF hxM hxN
  have hreg := C.toStageChainWithPlanes.edge_regular_face_base A _ hN hhN hdef hFeq ⟨x, hxs⟩ hxN hFne
    hzero
  have hci := C.toStageChainWithPlanes.edge_corner_independence A hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1
    ⟨x, hxs⟩ hxT
  have hdesc := C.toStageChainWithPlanes.edge_descended_mfderiv A hN hhN hFeq ⟨x, hxs⟩ hxN
  let _ := A.edgeChartedSpace1
  have hbsm := hdesc.1
  have hsurj := hci (fun cc => hh (C.edgeValB cc)) (hbsm.mdifferentiableAt (by simp))
    hreg.1
  have hFsm : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) 1
      ((fun cc => hh (C.edgeValB cc)) ∘ C.edgeProj) ⟨x, hxs⟩ :=
    (hbsm.comp (⟨x, hxs⟩ : C.edgeSource)
      ((C.edgeProj_contMDiff A) (⟨x, hxs⟩ : C.edgeSource))).of_le
      (by exact_mod_cast le_top)
  have hTsm : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) 1 C.edgeHeight ⟨x, hxs⟩ :=
    ((C.toStageChainWithPlanes.contMDiff_edgeHeightGlobal.comp
      (contMDiff_subtype_val (I := 𝓘(ℝ, E3))))
        (⟨x, hxs⟩ : C.edgeSource)).of_le (by exact_mod_cast le_top)
  have hO' : Subtype.val ⁻¹' (O ∩ {z | C.toStageChainWithPlanes.edgeBlockProj z ∈ N}) ∈
      𝓝 (⟨x, hxs⟩ : C.edgeSource) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (inter_mem hO
      (C.toStageChainWithPlanes.continuous_edgeBlockProj.continuousAt.preimage_mem_nhds
        (hN.mem_nhds hxN)))
  obtain ⟨y, hyO, hy0, hyT⟩ := exists_nonneg_gt_near hFsm hTsm hsurj (le_of_eq hzero.symm) hO'
  exact ⟨y.1, hyO.1, (hdef y.1 hyO.2).mpr hy0, y.2, lt_of_eq_of_lt hxT.symm hyT⟩

end Exit

end StageChainWithAdjustmentBound

end

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

namespace StageChainWithAdjustmentBound

theorem hint_given {cadj : ℝ}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A4 : SmoothStageBasis Ĉ.toChain) (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain Ĉ.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ Ĉ.slimC3)
    (hKs : Ĉ.toChain.slimSlabImage ∪ Ĉ.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs))
      Ĉ.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set Ĉ.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set Ĉ.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' Ĉ.slimC3 : Set Ĉ.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs) ∩
          Ĉ.slimFacePoints))
    {M₂ A : Set X} (hM₂ : M₂ = Ĉ.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier)
    (hA : A = M₂ ∩ ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪
          {p | 0 < Ĉ.toChain.scale p ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
            P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
              (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) ∩
          {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
            blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) =
              ρ k.1 ∧
            ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
              4 * Δ * ρ k.1}) :
    Subtype.val '' interior (Subtype.val ⁻¹' A : Set M₂) ⊆
      ({x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily
          P.zero (Ĉ.toChain.E x)) / Ĉ.toChain.scale x < 4 * Δ} ∩
        {x | ∃ k : P.toLocalChartFamily.edge.finite_centres.toFinset,
          blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ < 4 * Δ * ρ k.1}) := by
  subst hM₂
  intro x hx
  have hx' := hx
  rw [mem_image_interior_preimage_val_iff] at hx'
  obtain ⟨hxM, O, hO, hxO, hOA⟩ := hx'
  have hxA : x ∈ A := hOA ⟨hxO, hxM⟩
  have hA' : A = Ĉ.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ∩ (({p | P.edge.smoothing p / ρ p ≤
      7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧ EuclideanSpace.proj (0 : Fin 2)
        (gafHeightVector P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
          (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) ∩
      {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
            P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) =
          ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
            P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
          4 * Δ * ρ k.1}) := by
    rw [hA, Set.inter_assoc]
  rw [hA] at hxA
  obtain ⟨⟨-, hV⟩, k, hk1, hk2⟩ := hxA
  have hT : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily
      P.zero (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ := by
    have h := hV
    rw [Ĉ.toChain.vertical_eq] at h
    exact h
  refine ⟨?_, k, hk1, hk2⟩
  by_cases hint : x ∈ interior (Ĉ.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier)
  · have h2 := hx
    rw [hA'] at h2
    have hxI := (mem_image_interior_inter_iff_of_mem_interior hint).mp h2
    refine Ĉ.toStageChainWithPlanes.height_lt_of_mem_interior hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 ?_ hxI
    rintro y ⟨hyV, j, hj1, hj2⟩
    have hyT : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily
        P.zero (Ĉ.toChain.E y)) / Ĉ.toChain.scale y ≤ 4 * Δ := by
      have h := hyV
      rw [Ĉ.toChain.vertical_eq] at h
      exact h
    exact ⟨hyT, j, lt_of_lt_of_eq
      (calc
        9 / 10 * ρ j.1 < 1 * ρ j.1 :=
          mul_lt_mul_of_pos_right (by norm_num) (hρ j.1)
        _ = ρ j.1 := one_mul _) hj1.symm,
      lt_of_lt_of_eq hj2 (congrArg (fun t => 4 * Δ * t) hj1.symm)⟩
  · rcases lt_or_eq_of_le hT with hlt | hT4
    · exact hlt
    · exfalso
      have hxF : x ∈ frontier (Ĉ.edgeCarrier K₃) := by
        rw [frontier]
        exact ⟨subset_closure hxM, hint⟩
      obtain ⟨-, h9, h4⟩ := Ĉ.toChain.stageTwo_mem_base k hk1 hk2 hV
      have hxs : x ∈ Ĉ.edgeSource :=
        Ĉ.toStageChainWithPlanes.mem_edgeSource hΔ2 ⟨k, h9, h4⟩ hT
      obtain ⟨y, hyO, hyM, hys, hyT⟩ := Ĉ.edge_corner_exit A4 hεr hΔ2 hc hϑ hε0 hε hγc hγc1
        hβc1 K₃ D₃ hD hKs hKF hDreg hdD hxF hxs hT4 (hO.mem_nhds hxO)
      have hyA := hOA ⟨hyO, hyM⟩
      rw [hA] at hyA
      obtain ⟨⟨-, hyV⟩, -⟩ := hyA
      have hTy : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily
          P.zero (Ĉ.toChain.E y)) / Ĉ.toChain.scale y ≤ 4 * Δ := by
        have h := hyV
        rw [Ĉ.toChain.vertical_eq] at h
        exact h
      exact absurd hyT (not_lt.mpr hTy)

theorem saturation_given {cadj : ℝ}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A4 : SmoothStageBasis Ĉ.toChain) (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 3 / 4) (hΔ2 : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain Ĉ.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ Ĉ.slimC3)
    (hKs : Ĉ.toChain.slimSlabImage ∪ Ĉ.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs))
      Ĉ.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set Ĉ.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set Ĉ.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' Ĉ.slimC3 : Set Ĉ.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs) ∩
          Ĉ.slimFacePoints)) :
    ∀ (Z M₁ M₂ A M₃ : Set X),
      Z = ⋃ k : P.zero.finite_centres.toFinset,
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E → M₁ = (interior Z)ᶜ →
      M₂ = M₁ \ Subtype.val '' interior (Subtype.val ⁻¹' Ĉ.slimPiece K₃.carrier :
        Set M₁) →
      A = M₂ ∩ ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪
        {p | 0 < Ĉ.toChain.scale p ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
          P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
            (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) ∩
        {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) =
            ρ k.1 ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
            4 * Δ * ρ k.1} →
      M₃ = M₂ \ Subtype.val '' interior (Subtype.val ⁻¹' A : Set M₂) →
      (∀ p ∈ M₂, (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E p) ∈
        Ĉ.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas →
        ∀ p', (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
            P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E p') =
          (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
            P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E p) → p' ∈ M₂) →
      M₃ = (fun x => (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E x)) ⁻¹'
        ((fun x => (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E x)) '' M₃) ∩
        {x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
            P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E x) ∈
          Ĉ.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas} ∧
      (fun x => (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E x)) '' M₃ ⊆
        Ĉ.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas := by
  intro Z M₁ M₂ A M₃ hZ hM₁ hM₂ hA hM₃ hsat
  have hSeq : Ĉ.slimPiece K₃.carrier =
      (interior Ĉ.zeroUnion)ᶜ ∩ Ĉ.slimMap ⁻¹' K₃.carrier :=
    (Ĉ.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg).2.1
  have hM₂c : M₂ = Ĉ.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier := by
    rw [hM₂, hM₁, hZ]
    rfl
  have hX₁ : M₃ ⊆ {x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
        P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E x) ∈
      Ĉ.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas} := by
    have hM₂₁ : M₂ ⊆ (interior Ĉ.zeroUnion)ᶜ := by
      intro x hx
      rw [hM₂, hM₁, hZ] at hx
      exact hx.1
    have hzero : ∀ x ∈ M₂, x ∉ scaledSplittingStratum.{0, 0} ρ hρ β 0 :=
      fun x hx => Ĉ.toStageChainWithPlanes.not_mem_zero_stratum_of_mem_remainder hεr (hM₂₁ hx)
    have hS : ∀ x ∈ M₂, ∀ k (hk : k ∈ P.slim.centres), dist x k < 9 * Δ * ρ k →
        10 * Δ ≤ |(P.slim.centre k hk).coord x| := by
      subst hZ hM₁ hM₂
      exact fun q hq k hk hd => Ĉ.toStageChainWithPlanes.slim_far_of_relint
        (fun w hw => hKs (Or.inl hw)) (M₁ := (interior Ĉ.zeroUnion)ᶜ)
        (fun p hp hpK => by rw [hSeq]; exact ⟨hp, hpK⟩) hq hk hd
    have hAx : M₂ ∩ ({x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
          P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero (Ĉ.toChain.E x)) /
          Ĉ.toChain.scale x < 4 * Δ} ∩
        {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) =
            ρ k.1 ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
            4 * Δ * ρ k.1}) ⊆ A := by
      rintro x ⟨hxM, hxT, hxk⟩
      rw [hA]
      exact ⟨⟨hxM, Or.inr ⟨(Ĉ.toChain.scale_pos x).2, le_of_lt hxT⟩⟩, hxk⟩
    rw [hM₃]
    exact Ĉ.remainder_subset_X₁ hσc hγ hγ1 hzero hS hAx
  have hint' := Ĉ.hint_given A4 hεr hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 K₃ D₃ hD hKs hKF
    hDreg hdD hM₂c hA
  have hint : Subtype.val '' interior (Subtype.val ⁻¹' A : Set M₂) =
      M₂ ∩ ({x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily
          P.zero (Ĉ.toChain.E x)) / Ĉ.toChain.scale x < 4 * Δ} ∩
        {x | ∃ k : P.toLocalChartFamily.edge.finite_centres.toFinset,
          blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ < 4 * Δ * ρ k.1}) := by
    refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨q, hq, rfl⟩ := hx
      exact ⟨q.2, hint' ⟨q, hq, rfl⟩⟩
    · rw [DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff]
      refine ⟨hx.1, _, Ĉ.toStageChainWithPlanes.isOpen_edgeCandidate, hx.2, ?_⟩
      rintro y ⟨hy, hyM⟩
      rw [hA]
      exact ⟨⟨hyM, Or.inr ⟨(Ĉ.toChain.scale_pos y).2, le_of_lt hy.1⟩⟩, hy.2⟩
  have hπ0 : ∀ y, (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
      P.toLocalChartAtlas.zero 0).starProjection y = y :=
    gafStageQ_zero_starProjection P.toLocalChartAtlas
  have key := remainder_fibre_saturated (fun x => (gafStageQ
      P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero 0).starProjection
      (Ĉ.toChain.E x)) (M₂ := M₂) (A := A) hint
    (X₂ := {x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily
              P.zero (Ĉ.toChain.E x)) / Ĉ.toChain.scale x < 4 * Δ} ∩
            {x | ∃ k : P.toLocalChartFamily.edge.finite_centres.toFinset,
              blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
                (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 ∧
              ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
                (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ < 4 * Δ * ρ k.1})
    (X₁ := {x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E x) ∈
            Ĉ.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas})
    (fun p p' h => by
      have hE : Ĉ.toChain.E p = Ĉ.toChain.E p' := by rwa [hπ0, hπ0] at h
      obtain ⟨-, hT, -, hk⟩ := Ĉ.toChain.fibre_constancy hE
      simp only [mem_inter_iff, mem_ofPred_eq]
      rw [hT, hk])
    (fun p hp p' h => hsat p hp.1 hp.2 p' h) (hM₃ ▸ hX₁)
  rw [hM₃]
  refine ⟨key, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hM₃ ▸ hX₁) hx

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
