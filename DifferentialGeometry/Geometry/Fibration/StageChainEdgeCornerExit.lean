import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import DifferentialGeometry.Geometry.Fibration.EdgeFaceStructure
import DifferentialGeometry.Topology.Manifold.SubmersionOpenMap

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem exists_nonneg_gt_near {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] {F T : M → ℝ} {x : M}
    (hF : ContMDiffAt I 𝓘(ℝ, ℝ) 1 F x) (hT : ContMDiffAt I 𝓘(ℝ, ℝ) 1 T x)
    (hs : Surjective (fun v : TangentSpace I x =>
      (mfderiv I 𝓘(ℝ, ℝ) F x v, mfderiv I 𝓘(ℝ, ℝ) T x v)))
    (hF0 : 0 ≤ F x) {O : Set M} (hO : O ∈ 𝓝 x) : ∃ y ∈ O, 0 ≤ F y ∧ T x < T y := by
  obtain ⟨y, hyO, hyF, hyT⟩ :=
    exists_ge_and_gt_of_surjective_mfderiv_prod (I := I) hF hT hs hO
  exact ⟨y, hyO, hF0.trans hyF, hyT⟩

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

end DifferentialGeometry.Geometry.Collapse
