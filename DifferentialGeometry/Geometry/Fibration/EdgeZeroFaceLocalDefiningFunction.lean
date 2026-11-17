module

public import DifferentialGeometry.Geometry.Fibration.EdgeFaceStructure
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeZeroFaceExplicit
public import DifferentialGeometry.Topology.Attachment.ClosedCellConnected

@[expose] public section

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

namespace StageChainWithPlanes

variable {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

theorem descended_mfderiv_ne_zero (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain)
    {N : Set (BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))} (hN : IsOpen N)
    {hh : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) → ℝ}
    (hhN : ContDiffOn ℝ ∞ hh N) {F : X → ℝ}
    (hFeq : ∀ y, F y = hh (Ĉ.edgeBlockProj y)) (w : Ĉ.edgeSource)
    (hwN : Ĉ.edgeBlockProj w.1 ∈ N) (hFne : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F w.1 ≠ 0) :
    let _ := A.edgeChartedSpace1
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (Ĉ.edgeValB cc)) (Ĉ.edgeProj w) ≠ 0 := by
  intro _
  obtain ⟨-, hFcomp⟩ := Ĉ.edge_descended_mfderiv A hN hhN hFeq w hwN
  intro h0
  apply hFne
  rw [hFcomp, h0, ContinuousLinearMap.zero_comp]
  rfl

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

section ZeroEndpoint

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem edge_zero_face_local_smooth_defining_function
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ : SmoothCompactOneDomain C.slimBs)
    {c₀ : C.edgeBaseOpens} (k : P.zero.finite_centres.toFinset)
    (hk : ∀ x : C.edgeSource, C.edgeProj x = c₀ → C.edgeHeight x ≤ 4 * Δ →
      (x : X) ∈ frontier (zspDomain P.toLocalChartFamily P.zero k C.toChain.E) ∧
        C.slimMap x.1 ∉ K₃.carrier) :
    let _ := A.edgeChartedSpace1
    ∃ N : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      C.edgeValB c₀ ∈ N ∧
      ContDiffOn ℝ ∞ (zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k) N ∧
      (∀ y : X, C.edgeBlockProj y ∈ N → (y ∈ edgeCarrier C K₃ ↔
        0 ≤ zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
          (C.edgeBlockProj y))) ∧
      (∀ cc : C.edgeBaseOpens, C.edgeValB cc ∈ N → (cc ∈ edgeC2 C K₃ ↔
        0 ≤ zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
          (C.edgeValB cc))) ∧
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => zspBaseFun
        P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k (C.edgeValB cc)) c₀ ≠ 0 := by
  intro _
  have hne : ∀ cc : C.edgeBaseOpens, ∃ w : C.edgeSource, C.edgeProj w = cc ∧
      C.edgeHeight w ≤ 4 * Δ := fun cc => by
    obtain ⟨φ, hφ, hr⟩ := C.toStageChainWithPlanes.edgeProj_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc
      hγc1 hβc1 cc
    obtain ⟨-, y, hy⟩ := isPreconnected_range_closedCell hφ.isEmbedding.continuous
    rw [hr] at hy
    obtain ⟨w, ⟨hw1, hw2⟩, -⟩ := hy
    exact ⟨w, hw1, hw2⟩
  obtain ⟨w, hwc, hwT⟩ := hne c₀
  obtain ⟨hq, hK⟩ := hk w hwc hwT
  obtain ⟨N, hNo, hqN, hhN, hdef, hdF, hdFne⟩ :=
    C.toStageChainWithPlanes.edge_zero_face_descent2 hεr K₃.isCompact_carrier.isClosed k hq hK
  have hvx : C.edgeValB c₀ = C.edgeBlockProj w.1 := by
    rw [← hwc]
    exact C.toStageChainWithPlanes.edgeValB_edgeProj w
  have hcN : C.edgeValB c₀ ∈ N := by
    rw [hvx]
    exact hqN
  refine ⟨N, hNo, hcN, hhN, hdef, fun cc hcc => ?_, ?_⟩
  · constructor
    · rintro ⟨x, ⟨hxM, -⟩, rfl⟩
      have hx : C.edgeBlockProj x.1 ∈ N := by
        rw [← C.toStageChainWithPlanes.edgeValB_edgeProj x]
        exact hcc
      exact (hdef x.1 hx).1 hxM
    · intro h0
      obtain ⟨w', hw'c, hw'T⟩ := hne cc
      have hx : C.edgeBlockProj w'.1 ∈ N := by
        rw [← C.toStageChainWithPlanes.edgeValB_edgeProj w', hw'c]
        exact hcc
      have h1 : C.edgeValB (C.edgeProj w') = C.edgeBlockProj w'.1 :=
        C.toStageChainWithPlanes.edgeValB_edgeProj w'
      rw [hw'c] at h1
      have h2 : 0 ≤ zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
          (C.edgeBlockProj w'.1) := h1 ▸ h0
      exact ⟨w', ⟨(hdef w'.1 hx).2 h2, hw'T⟩, hw'c⟩
  · have hwN : C.edgeBlockProj w.1 ∈ N := hvx ▸ hcN
    rw [← hwc]
    exact C.toStageChainWithPlanes.descended_mfderiv_ne_zero A hNo hhN
      (F := C.toStageChainWithPlanes.zeroBaseComp k) (fun _ => rfl) w hwN hdFne

end ZeroEndpoint

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
