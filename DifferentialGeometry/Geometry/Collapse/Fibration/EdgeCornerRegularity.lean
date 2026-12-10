module

public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeFaceStructure
public import DifferentialGeometry.Topology.Attachment.ClosedCellConnected

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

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

theorem edge_face_package_raw (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) (hΔ2 : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) (M₂ : Set X)
    {N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))} (hN : IsOpen N)
    {hh : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) → ℝ}
    (hhN : ContDiffOn ℝ ∞ hh N)
    (hdef : ∀ y : X, Ĉ.edgeBlockProj y ∈ N → (y ∈ M₂ ↔ 0 ≤ hh (Ĉ.edgeBlockProj y)))
    (hne : ∀ cc : Ĉ.edgeBaseOpens, ∃ w : Ĉ.edgeSource, Ĉ.edgeProj w = cc ∧
      Ĉ.edgeHeight w ≤ 4 * Δ)
    (x₁ : Ĉ.edgeSource) (hx₁N : Ĉ.edgeBlockProj x₁.1 ∈ N) :
    let _ := A.edgeChartedSpace1
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (Ĉ.edgeValB cc)) (Ĉ.edgeProj x₁) ≠ 0 →
    (Ĉ.edgeProj '' {x : Ĉ.edgeSource | (x : X) ∈ M₂ ∧ Ĉ.edgeHeight x ≤ 4 * Δ} ∩
        (Ĉ.edgeValB ⁻¹' N) =
      {cc | cc ∈ Ĉ.edgeValB ⁻¹' N ∧ 0 ≤ hh (Ĉ.edgeValB cc)}) ∧
    ∀ x : Ĉ.edgeSource, Ĉ.edgeProj x = Ĉ.edgeProj x₁ →
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => hh (Ĉ.edgeBlockProj y)) x.1 ≠ 0 ∧
      (Ĉ.edgeHeight x = 4 * Δ →
        Function.Surjective (fun v : TangentSpace 𝓘(ℝ, E3) (x : X) =>
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
            ((fun cc => hh (Ĉ.edgeValB cc)) ∘ Ĉ.edgeProj) x v,
            mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) Ĉ.edgeHeight x v))) := by
  intro _ hdb
  refine ⟨?_, fun x hx => ?_⟩
  · ext cc
    constructor
    · rintro ⟨⟨w, ⟨hwM, -⟩, rfl⟩, hcc⟩
      exact ⟨hcc, (hdef w.1 hcc).mp hwM⟩
    · rintro ⟨hcc, hnn⟩
      obtain ⟨w, hw1, hw2⟩ := hne cc
      have h1 : Ĉ.edgeBlockProj w.1 = Ĉ.edgeValB cc := by
        rw [← Ĉ.edgeValB_edgeProj w, hw1]
      have hwM : (w : X) ∈ M₂ := (hdef w.1 (h1 ▸ hcc)).mpr (h1 ▸ hnn)
      exact ⟨⟨w, ⟨hwM, hw2⟩, hw1⟩, hcc⟩
  · have hblk : Ĉ.edgeBlockProj x.1 = Ĉ.edgeBlockProj x₁.1 := by
      rw [← Ĉ.edgeValB_edgeProj x, ← Ĉ.edgeValB_edgeProj x₁, hx]
    have hxN : Ĉ.edgeBlockProj x.1 ∈ N := by
      rw [hblk]
      exact hx₁N
    obtain ⟨hbsm, hFcomp⟩ := Ĉ.edge_descended_mfderiv A hN hhN
      (F := fun y => hh (Ĉ.edgeBlockProj y)) (fun _ => rfl) x hxN
    have hdb' : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (Ĉ.edgeValB cc))
        (Ĉ.edgeProj x) ≠ 0 := by
      rw [hx]
      exact hdb
    refine ⟨?_, fun hT => ?_⟩
    · rw [hFcomp]
      intro hc0
      apply hdb'
      ext w
      obtain ⟨v, hv⟩ := Ĉ.edge_proj_submersion A x w
      have h1 : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (Ĉ.edgeValB cc)) (Ĉ.edgeProj x)
          (mfderiv 𝓘(ℝ, E3) (𝓡 1) Ĉ.edgeProj x v) = 0 := congrArg (fun Lm => Lm v) hc0
      rw [hv] at h1
      exact h1
    · exact Ĉ.edge_corner_independence A hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 x hT _
        (hbsm.mdifferentiableAt (by simp)) hdb'

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

section Corners

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem edge_regular_data
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hεr : εr < 1 / 2)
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
    (x₁ : C.edgeSource) (hx₁F : (x₁ : X) ∈ frontier (edgeCarrier C K₃)) :
    let _ := A.edgeChartedSpace1
    ∃ N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      C.edgeBlockProj x₁.1 ∈ N ∧
      ∃ hh : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ,
        ContDiffOn ℝ ∞ hh N ∧ hh (C.edgeBlockProj x₁.1) = 0 ∧
        (∀ y : X, C.edgeBlockProj y ∈ N →
          (y ∈ edgeCarrier C K₃ ↔ 0 ≤ hh (C.edgeBlockProj y))) ∧
        mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (C.edgeValB cc)) (C.edgeProj x₁) ≠ 0 := by
  intro _
  have hdat := C.edge_face_data hεr K₃ D₃ hD hKs hKF hDreg hdD hx₁F
  obtain ⟨N, hN, hx₁N, hh, hhN, hdef, F, hF, hFne, hFeq⟩ := hdat.2
  have hzero := eq_zero_of_mem_frontier_of_descended
    C.toStageChainWithPlanes.continuous_edgeBlockProj hN hhN.continuousOn hdef hx₁F hdat.1 hx₁N
  exact ⟨N, hN, hx₁N, hh, hhN, hzero, hdef,
    (C.toStageChainWithPlanes.edge_regular_face_base A _ hN hhN hdef hFeq x₁ hx₁N hFne hzero).1⟩

theorem edge_horizontal_face
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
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
    (hcpt : IsCompact (edgeCarrier C K₃ ∩
      Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ}))
    {c₀ : C.edgeBaseOpens} (hc₀ : c₀ ∈ frontier (edgeC2 C K₃)) :
    let _ := A.edgeChartedSpace1
    ∃ N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      C.edgeValB c₀ ∈ N ∧
      ∃ hh : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ,
        ContDiffOn ℝ ∞ hh N ∧ hh (C.edgeValB c₀) = 0 ∧
        (∀ y : X, C.edgeBlockProj y ∈ N →
          (y ∈ edgeCarrier C K₃ ↔ 0 ≤ hh (C.edgeBlockProj y))) ∧
        mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (C.edgeValB cc)) c₀ ≠ 0 ∧
        (edgeC2 C K₃) ∩ (C.edgeValB ⁻¹' N) =
          {cc | cc ∈ C.edgeValB ⁻¹' N ∧ 0 ≤ hh (C.edgeValB cc)} ∧
        ∀ x : C.edgeSource, C.edgeProj x = c₀ →
          mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => hh (C.edgeBlockProj y)) x.1 ≠ 0 ∧
          (C.edgeHeight x = 4 * Δ →
            Function.Surjective (fun v : TangentSpace 𝓘(ℝ, E3) (x : X) =>
              (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
                ((fun cc => hh (C.edgeValB cc)) ∘ C.edgeProj) x v,
                mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) C.edgeHeight x v))) := by
  intro _
  have hproj := C.edgeProj_contMDiff A
  have hdisk : ∀ cc : C.edgeBaseOpens, ∃ φ : ClosedCell 2 → X, Continuous φ ∧
      range φ = Subtype.val '' {x : C.edgeSource | C.edgeProj x = cc ∧
        C.edgeHeight x ≤ 4 * Δ} := fun cc => by
    obtain ⟨φ, hφ, hr⟩ := C.toStageChainWithPlanes.edgeProj_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc
      hγc1 hβc1 cc
    exact ⟨φ, hφ.isEmbedding.continuous, hr⟩
  have hne : ∀ cc : C.edgeBaseOpens, ∃ w : C.edgeSource, C.edgeProj w = cc ∧
      C.edgeHeight w ≤ 4 * Δ := fun cc => by
    obtain ⟨φ, hφ, hr⟩ := hdisk cc
    obtain ⟨-, y, hy⟩ := isPreconnected_range_closedCell hφ
    rw [hr] at hy
    obtain ⟨w, ⟨hw1, hw2⟩, -⟩ := hy
    exact ⟨w, hw1, hw2⟩
  obtain ⟨x₁, hx₁c, hx₁T, hx₁F⟩ := C.toStageChainWithPlanes.edgeBase_frontier_facePoint hΔ2 hdisk
    hproj.continuous hcpt hc₀
  subst hx₁c
  obtain ⟨N, hN, hx₁N, hh, hhN, hzero, hdef, hdb⟩ :=
    C.edge_regular_data A hεr K₃ D₃ hD hKs hKF hDreg hdD x₁ hx₁F
  have hpk := C.toStageChainWithPlanes.edge_face_package_raw A hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 _ hN hhN
    hdef hne x₁ hx₁N hdb
  have hvx : C.edgeValB (C.edgeProj x₁) = C.edgeBlockProj x₁.1 :=
    C.toStageChainWithPlanes.edgeValB_edgeProj x₁
  exact ⟨N, hN, hvx ▸ hx₁N, hh, hhN, hvx ▸ hzero, hdef, hdb, hpk.1, hpk.2⟩

theorem edge_disk_in_face
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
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
    (hcpt : IsCompact (edgeCarrier C K₃ ∩
      Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ}))
    {c₀ : C.edgeBaseOpens} (hc₀ : c₀ ∈ frontier (edgeC2 C K₃)) :
    let _ := A.edgeChartedSpace1
    ((∃ k : P.zero.finite_centres.toFinset, ∀ x : C.edgeSource, C.edgeProj x = c₀ →
        C.edgeHeight x ≤ 4 * Δ →
        (x : X) ∈ frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∧
          C.slimMap x.1 ∉ K₃.carrier) ∨
      (∃ y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        (∃ k : Fin D₃.m, y = D₃.arc k 0 ∨ y = D₃.arc k 1) ∧
        y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ∧
        ∀ x : C.edgeSource, C.edgeProj x = c₀ → C.edgeHeight x ≤ 4 * Δ →
          C.slimMap x.1 = y)) ∧
    ∀ x : C.edgeSource, C.edgeProj x = c₀ → C.edgeHeight x ≤ 4 * Δ →
      (x : X) ∈ frontier (edgeCarrier C K₃) := by
  intro _
  have hproj := C.edgeProj_contMDiff A
  have hdisk : ∀ cc : C.edgeBaseOpens, ∃ φ : ClosedCell 2 → X, Continuous φ ∧
      range φ = Subtype.val '' {x : C.edgeSource | C.edgeProj x = cc ∧
        C.edgeHeight x ≤ 4 * Δ} := fun cc => by
    obtain ⟨φ, hφ, hr⟩ := C.toStageChainWithPlanes.edgeProj_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc
      hγc1 hβc1 cc
    exact ⟨φ, hφ.isEmbedding.continuous, hr⟩
  obtain ⟨x₁, hx₁c, hx₁T, hx₁F⟩ := C.toStageChainWithPlanes.edgeBase_frontier_facePoint hΔ2 hdisk
    hproj.continuous hcpt hc₀
  have hblk : ∀ x : C.edgeSource, C.edgeProj x = c₀ →
      C.edgeBlockProj x.1 = C.edgeBlockProj x₁.1 := fun x hx =>
    (C.toStageChainWithPlanes.edgeValB_edgeProj x).symm.trans
      ((congrArg C.edgeValB (hx.trans hx₁c.symm)).trans
        (C.toStageChainWithPlanes.edgeValB_edgeProj x₁))
  have hsl : ∀ z : X, C.slimMap z = (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      (C.edgeBlockProj z) := fun z =>
    (gafStageQ_two_starProjection_one P.toLocalChartFamily P.zero _).symm
  have hslx : ∀ x : C.edgeSource, C.edgeProj x = c₀ →
      C.slimMap x.1 = C.slimMap x₁.1 := fun x hx =>
    (hsl x.1).trans
      ((congrArg (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (hblk x hx)).trans
        (hsl x₁.1).symm)
  have hH := C.edge_frontier_H A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD hKs
    hKF hDreg hdD hcpt
  have hfr : ∀ x : C.edgeSource, C.edgeProj x = c₀ → C.edgeHeight x ≤ 4 * Δ →
      (x : X) ∈ frontier (edgeCarrier C K₃) := fun x hx hxT =>
    (hH.symm.subset ⟨x, ⟨hxT, hx ▸ hc₀⟩, rfl⟩).1
  refine ⟨?_, hfr⟩
  rcases C.frontier_outsideSlimPieceInterior_cases hεr K₃ D₃ hD hKs hKF hDreg hdD hx₁F with
    ⟨k, hk, hK⟩ | ⟨y, hy, hyC, hxy⟩
  · left
    refine ⟨k, fun x hx hxT => ⟨?_, ?_⟩⟩
    · exact (C.toStageChainWithPlanes.edge_zero_fibre_subset hεr K₃.carrier k hk hK
        (hblk x hx)).1
    · exact fun hxK => hK ((hslx x hx) ▸ hxK)
  · right
    exact ⟨y, hy, hyC, fun x hx hxT => (hslx x hx).trans hxy⟩

theorem edge_edgeSet_frontier
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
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
    (hcpt : IsCompact (edgeCarrier C K₃ ∩
      Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ})) :
    let _ := A.edgeChartedSpace1
    frontier (edgeCarrier C K₃) ∩
        Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ} =
      ⋃ c ∈ frontier (edgeC2 C K₃),
        Subtype.val '' {x : C.edgeSource | C.edgeProj x = c ∧
          C.edgeHeight x ≤ 4 * Δ} := by
  intro _
  rw [C.edge_frontier_H A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD hKs hKF
    hDreg hdD hcpt]
  ext y
  simp only [mem_iUnion, mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hxT, hxf⟩, rfl⟩
    exact ⟨C.edgeProj x, hxf, x, ⟨rfl, hxT⟩, rfl⟩
  · rintro ⟨c, hcf, x, ⟨hxc, hxT⟩, rfl⟩
    exact ⟨x, ⟨hxT, hxc ▸ hcf⟩, rfl⟩

theorem edge_compact_domain_and_corner_properties
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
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
    (hcpt : IsCompact (edgeCarrier C K₃ ∩
      Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ})) :
    type_of% (C.edgeCompactDomain A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt) ∧
    type_of% (C.edgeBundleData A hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1) ∧
    type_of% (C.edge_frontier_H A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt) ∧
    type_of% (C.edge_vertical_V A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt) ∧
    type_of% (C.edge_edgeSet_frontier A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃
      hD hKs hKF hDreg hdD hcpt) ∧
    (∀ (c₀ : C.edgeBaseOpens) (hc₀ : c₀ ∈ frontier (edgeC2 C K₃)),
      type_of% (C.edge_disk_in_face A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃
        hD hKs hKF hDreg hdD hcpt hc₀)) ∧
    (∀ (c₀ : C.edgeBaseOpens) (hc₀ : c₀ ∈ frontier (edgeC2 C K₃)),
      type_of% (C.edge_horizontal_face A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃
        D₃ hD hKs hKF hDreg hdD hcpt hc₀)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact C.edgeCompactDomain A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt
  · exact C.edgeBundleData A hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1
  · exact C.edge_frontier_H A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt
  · exact C.edge_vertical_V A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt
  · exact C.edge_edgeSet_frontier A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃
      hD hKs hKF hDreg hdD hcpt
  · exact fun _ hc₀ => C.edge_disk_in_face A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1
      hβc1 K₃ D₃ hD hKs hKF hDreg hdD hcpt hc₀
  · exact fun _ hc₀ => C.edge_horizontal_face A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1
      hβc1 K₃ D₃ hD hKs hKF hDreg hdD hcpt hc₀

end Corners

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
