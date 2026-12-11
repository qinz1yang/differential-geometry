module

public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeRimStructure
public import DifferentialGeometry.Topology.ProperMap.Proper

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

section
noncomputable section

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

theorem exists_edge_functional (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) (cc : Ĉ.edgeBaseOpens) :
    let _ := A.edgeChartedSpace1
    ∃ ℓ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) →L[ℝ] ℝ,
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun c' => ℓ (Ĉ.edgeValB c')) cc ≠ 0 := by
  intro _
  have hA := A.edge_isManifold1
  have hinj := hA.2.2 cc.1
  have hmd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily
      L.zero => ℝ²)) (Subtype.val : Ĉ.toChain.finalBase 1 → _) cc.1 :=
    (hA.2.1.mdifferentiable (by simp)) cc.1
  have hval : mfderiv (𝓡 1) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))
      Ĉ.edgeValB cc = mfderiv (𝓡 1) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily
        L.zero => ℝ²)) (Subtype.val : Ĉ.toChain.finalBase 1 → _) cc.1 :=
    mfderiv_comp_subtype_val (I := 𝓡 1) Ĉ.edgeBaseOpens (f := Subtype.val)
      (g := Ĉ.edgeValB) (fun _ => rfl) cc hmd
  have hinj' : Function.Injective (mfderiv (𝓡 1)
      𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)) Ĉ.edgeValB cc) := by
    rw [hval]
    exact hinj
  obtain ⟨v', hv'⟩ : ∃ v : EuclideanSpace ℝ (Fin 1), v ≠ 0 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let v : TangentSpace (𝓡 1) cc := v'
  have hv : v ≠ 0 := hv'
  let w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) :=
    mfderiv (𝓡 1) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))
      Ĉ.edgeValB cc v
  have hw' : w ≠ 0 := fun h0 => hv (hinj' (h0.trans (map_zero _).symm))
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ w (norm_ne_zero_iff.mpr hw')
  refine ⟨ℓ, fun h0 => ?_⟩
  have hcomp : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun c' => ℓ (Ĉ.edgeValB c')) cc =
      ℓ.comp (mfderiv (𝓡 1) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))
        Ĉ.edgeValB cc) := by
    have h2 : mfderiv 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))
        𝓘(ℝ, ℝ) ℓ (Ĉ.edgeValB cc) = ℓ := by
      rw [mfderiv_eq_fderiv]
      exact ℓ.fderiv
    have h1 := mfderiv_comp (I := 𝓡 1) cc (ℓ.mdifferentiableAt (x := Ĉ.edgeValB cc))
      (((Ĉ.contMDiff_edgeValB A) cc).mdifferentiableAt (by simp))
    refine h1.trans ?_
    exact congrArg (fun M' : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) →L[ℝ]
      ℝ => M'.comp (mfderiv (𝓡 1)
        𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))
        Ĉ.edgeValB cc)) h2
  have h6 := hcomp.symm.trans h0
  have h5 : ℓ w = 0 := by
    have := congrArg (fun L : TangentSpace (𝓡 1) cc →L[ℝ] TangentSpace 𝓘(ℝ, ℝ)
      (ℓ (Ĉ.edgeValB cc)) => L v) h6
    exact this
  rw [hℓ] at h5
  exact hw' (norm_eq_zero.mp (by exact_mod_cast h5))

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

section RimChart

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem rim_chart
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (x₀ : C.edgeSource) (hT : C.edgeHeight x₀ = 4 * Δ)
    (hX₁ : (x₀ : X) ∈ C.circleDomain) :
    let _ := A.edgeChartedSpace1
    let _ := A.circleChartedSpace
    ∃ (ℓ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ)
      (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ × ℝ) C.circleBaseOpens (ℝ × ℝ) ∞),
      C.circleProj ⟨x₀.1, hX₁⟩ ∈ Φ.source ∧
      ∀ y : C.circleDomain, C.circleProj y ∈ Φ.source →
        (y : X) ∈ C.edgeSource ∧
        Φ (C.circleProj y) = (C.edgeHeightGlobal y.1 - 4 * Δ,
          ℓ (C.edgeBlockProj y.1)) := by
  intro _ _
  obtain ⟨ℓ, hℓ⟩ := C.toStageChainWithPlanes.exists_edge_functional A (C.edgeProj x₀)
  have hN : IsOpen (Set.univ : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero =>
    ℝ²))) := isOpen_univ
  have hhN : ContDiffOn ℝ ∞ ℓ (Set.univ : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily
    P.zero => ℝ²))) := ℓ.contDiff.contDiffOn
  have hfib := C.edge_rim_fibre_in_source hβ hd hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1
    x₀ hT hX₁
  obtain ⟨V, hxV, Tb, hb', hTb, hhb, hdes, hTc, hbc⟩ := C.circle_descent A hN hhN ⟨x₀.1, hX₁⟩
    (mem_univ _) hfib
  have hrank := C.toStageChainWithPlanes.edge_corner_rank_raw A hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 hN hhN
    x₀ (mem_univ _) hT hℓ
  obtain ⟨Φ, hΦx, hΦV, hΦ⟩ := C.base_chart A hN hhN ⟨x₀.1, hX₁⟩ (mem_univ _) V hxV Tb
    hb' hTb hhb hdes hrank
  refine ⟨ℓ, Φ, hΦx, fun y hy => ?_⟩
  obtain ⟨hysrc, -, h1, h2⟩ := hdes y (hΦV hy)
  refine ⟨hysrc, ?_⟩
  rw [hΦ _ hy]
  exact Prod.ext h1.symm h2.symm

theorem rim_local_chart
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (x₀ : C.edgeSource) (hT : C.edgeHeight x₀ = 4 * Δ)
    (hX₁ : (x₀ : X) ∈ C.circleDomain) :
    let _ := A.edgeChartedSpace1
    let _ := A.circleChartedSpace
    ∃ (ℓ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ)
      (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ × ℝ) C.circleBaseOpens (ℝ × ℝ) ∞)
      (U₀ : Set C.edgeBaseOpens), IsOpen U₀ ∧ C.edgeProj x₀ ∈ U₀ ∧
      C.circleProj ⟨x₀.1, hX₁⟩ ∈ Φ.source ∧
      ∀ y : C.edgeSource, C.edgeProj y ∈ U₀ → C.edgeHeight y = 4 * Δ →
        ∃ hy : (y : X) ∈ C.circleDomain, C.circleProj ⟨y.1, hy⟩ ∈ Φ.source ∧
          Φ (C.circleProj ⟨y.1, hy⟩) = (0, ℓ (C.edgeValB (C.edgeProj y))) := by
  intro _ _
  obtain ⟨ℓ, Φ, hΦx, hΦ⟩ := C.rim_chart A hβ hd hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1
    x₀ hT hX₁
  let O₁ : Set X := Subtype.val '' (C.circleProj ⁻¹' Φ.source)
  have hO₁ : IsOpen O₁ :=
    C.circleDomain.isOpen.isOpenMap_subtype_val _
      (Φ.open_source.preimage C.circleProj_continuous)
  have hX₁' : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E x₀.1) ∈
      C.toChain.circleBase :=
    (Set.ext_iff.mp (C.circleDomain_eq hβ hd) x₀.1).mp hX₁
  have hrim := C.rim_at_height_eq_whole_circle_fibre hβ hd hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1
    (q₀ := x₀.1) (C.toStageChainWithPlanes.edgeSource_mem x₀.2).2 hT hX₁'
  have hfibre : ∀ y : C.edgeSource, C.edgeProj y = C.edgeProj x₀ →
      C.edgeHeight y = 4 * Δ → (y : X) ∈ O₁ := by
    intro y hy1 hy2
    have hq1 : (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E y.1) =
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E x₀.1) :=
      congrArg (fun v : C.edgeBaseOpens =>
        ((v : C.toChain.finalBase 1) : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily
          P.zero => ℝ²))) hy1
    have hy0 : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E y.1) =
        (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E x₀.1) :=
      (Set.ext_iff.mp hrim y.1).mp ⟨hq1, hy2⟩
    have hyX : (y : X) ∈ C.circleDomain :=
      C.mem_circleDomain_of_projection_mem_base_and_circleRatio (hy0.symm ▸ (C.circleDomain_mem hX₁).1)
        (hy0.symm ▸ (C.circleDomain_mem hX₁).2)
    have hyproj : C.circleProj ⟨y.1, hyX⟩ = C.circleProj ⟨x₀.1, hX₁⟩ :=
      Subtype.ext (Subtype.ext hy0)
    have hsrc : C.circleProj ⟨y.1, hyX⟩ ∈ Φ.source := hyproj.symm ▸ hΦx
    exact ⟨⟨y.1, hyX⟩, hsrc, rfl⟩
  have : LocallyCompactSpace C.edgeBaseOpens :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 1)) C.edgeBaseOpens
  have hinj : Function.Injective C.edgeValB :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  obtain ⟨U₀, hU₀, hx₀U, hlocalO⟩ := exists_open_neighborhood_of_isProperOn_level
    (C.edgeSource : Set X) C.edgeProj C.edgeValB C.edgeBlockProj
    C.edgeHeightGlobal (4 * Δ) O₁ hO₁ (C.contMDiff_edgeValB A).continuous
    C.toStageChainWithPlanes.continuous_edgeBlockProj
    C.toStageChainWithPlanes.continuous_edgeHeightGlobal C.edgeValB_edgeProj hinj
    (C.toStageChainWithPlanes.edge_proper hΔ2 A) x₀ hfibre
  refine ⟨ℓ, Φ, U₀, hU₀, hx₀U, hΦx, ?_⟩
  intro y hyU hyT
  have hyO := hlocalO y hyU hyT
  obtain ⟨w, hw, hwy⟩ := hyO
  have hy : (y : X) ∈ C.circleDomain := hwy ▸ w.2
  have hyw : C.circleProj ⟨y.1, hy⟩ = C.circleProj w :=
    congrArg C.circleProj (Subtype.ext hwy.symm)
  have hsrc : C.circleProj ⟨y.1, hy⟩ ∈ Φ.source := hyw.symm ▸ hw
  refine ⟨hy, hsrc, (hΦ ⟨y.1, hy⟩ hsrc).2.trans ?_⟩
  exact Prod.ext (sub_eq_zero.mpr hyT)
    (congrArg ℓ (C.edgeValB_edgeProj y).symm)

theorem rimBase_contMDiffOn
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (S₂ : Set C.edgeBaseOpens) (rb : C.edgeBaseOpens → C.circleBaseOpens)
    (hrb : ∀ y : C.edgeSource, C.edgeProj y ∈ S₂ → C.edgeHeight y = 4 * Δ →
      ∀ hy : (y : X) ∈ C.circleDomain, C.circleProj ⟨y.1, hy⟩ = rb (C.edgeProj y))
    (hX₁ : ∀ cc ∈ S₂, ∃ y : C.edgeSource, C.edgeProj y = cc ∧
      C.edgeHeight y = 4 * Δ ∧ (y : X) ∈ C.circleDomain) :
    let _ := A.edgeChartedSpace1
    let _ := A.circleChartedSpace
    ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ²) ∞ rb S₂ := by
  intro _ _
  refine contMDiffOn_of_locally_contMDiffOn fun cc hcc => ?_
  obtain ⟨x₀, hx₀c, hx₀T, hx₀X⟩ := hX₁ cc hcc
  obtain ⟨ℓ, Φ, U₀, hU₀, hx₀U, hΦx, hlocal⟩ := C.rim_local_chart A hβ hd hΔ2 hc hϑ hε0 hε hμ
    hτ hσc hb hγc hγc1 hβc1 x₀ hx₀T hx₀X
  refine ⟨U₀, hU₀, hx₀c ▸ hx₀U, ?_⟩
  have hval := C.contMDiff_edgeValB A
  have hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun c' : C.edgeBaseOpens => ((0 : ℝ), ℓ (C.edgeValB c'))) :=
    contMDiff_const.prodMk_space (ℓ.contDiff.contMDiff.comp hval)
  have hmaps : ∀ c' ∈ S₂ ∩ U₀, ∃ y : C.edgeSource, C.edgeProj y = c' ∧
      C.edgeHeight y = 4 * Δ ∧ ∃ hy : (y : X) ∈ C.circleDomain,
        C.circleProj ⟨y.1, hy⟩ ∈ Φ.source ∧
          Φ (C.circleProj ⟨y.1, hy⟩) = (0, ℓ (C.edgeValB c')) := by
    intro c' hc'
    obtain ⟨y, hyc, hyT, -⟩ := hX₁ c' hc'.1
    obtain ⟨hy, hys, hyΦ⟩ := hlocal y (hyc ▸ hc'.2) hyT
    exact ⟨y, hyc, hyT, hy, hys, hyc ▸ hyΦ⟩
  have hrbeq : ∀ c' ∈ S₂ ∩ U₀, rb c' = Φ.symm (0, ℓ (C.edgeValB c')) ∧
      (0, ℓ (C.edgeValB c')) ∈ Φ.target := by
    intro c' hc'
    obtain ⟨y, hyc, hyT, hy, hys, hyΦ⟩ := hmaps c' hc'
    have hrbc : rb c' = C.circleProj ⟨y.1, hy⟩ := by
      rw [← hyc]
      exact (hrb y (hyc ▸ hc'.1) hyT hy).symm
    rw [hrbc]
    refine ⟨?_, ?_⟩
    · rw [← hyΦ]
      exact (Φ.left_inv hys).symm
    · rw [← hyΦ]
      exact Φ.map_source hys
  have hsymm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ²) ∞ Φ.symm Φ.target := Φ.symm.contMDiffOn
  have hcomp : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ²) ∞
      (fun c' => Φ.symm (0, ℓ (C.edgeValB c'))) (S₂ ∩ U₀) :=
    hsymm.comp hg.contMDiffOn (fun c' hc' => (hrbeq c' hc').2)
  exact hcomp.congr fun c' hc' => (hrbeq c' hc').1

end RimChart

end StageChainWithAdjustmentBound

end

end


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

namespace StageChainWithAdjustmentBound

section RimChartGen

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem rimBase_contMDiffOn_gen
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y]
    (j : Y → C.edgeBaseOpens)
    (hj : let _ := A.edgeChartedSpace1
      ContMDiff (𝓡 1) (𝓡 1) ∞ j)
    (S₂ : Set Y) (rb : Y → C.circleBaseOpens)
    (hrb : ∀ cc ∈ S₂, ∀ y : C.edgeSource, C.edgeProj y = j cc →
      C.edgeHeight y = 4 * Δ → ∀ hy : (y : X) ∈ C.circleDomain,
        C.circleProj ⟨y.1, hy⟩ = rb cc)
    (hX₁ : ∀ cc ∈ S₂, ∃ y : C.edgeSource, C.edgeProj y = j cc ∧
      C.edgeHeight y = 4 * Δ ∧ (y : X) ∈ C.circleDomain) :
    let _ := A.edgeChartedSpace1
    let _ := A.circleChartedSpace
    ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ²) ∞ rb S₂ := by
  intro _ _
  refine contMDiffOn_of_locally_contMDiffOn fun cc hcc => ?_
  obtain ⟨x₀, hx₀c, hx₀T, hx₀X⟩ := hX₁ cc hcc
  obtain ⟨ℓ, Φ, U₀, hU₀, hx₀U, hΦx, hlocal⟩ := C.rim_local_chart A hβ hd hΔ2 hc hϑ hε0 hε hμ
    hτ hσc hb hγc hγc1 hβc1 x₀ hx₀T hx₀X
  refine ⟨j ⁻¹' U₀, hU₀.preimage hj.continuous, ?_, ?_⟩
  · change j cc ∈ U₀
    rw [← hx₀c]
    exact hx₀U
  have hval := C.contMDiff_edgeValB A
  have hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun c' : Y => ((0 : ℝ), ℓ (C.edgeValB (j c')))) :=
    contMDiff_const.prodMk_space (ℓ.contDiff.contMDiff.comp (hval.comp hj))
  have hrbeq : ∀ c' ∈ S₂ ∩ j ⁻¹' U₀, rb c' = Φ.symm (0, ℓ (C.edgeValB (j c'))) ∧
      (0, ℓ (C.edgeValB (j c'))) ∈ Φ.target := by
    intro c' hc'
    obtain ⟨y, hyc, hyT, hyX⟩ := hX₁ c' hc'.1
    obtain ⟨hy, hys, hyΦ⟩ := hlocal y (hyc ▸ hc'.2) hyT
    have hrbc : rb c' = C.circleProj ⟨y.1, hy⟩ := (hrb c' hc'.1 y hyc hyT hy).symm
    have hΦy : Φ (C.circleProj ⟨y.1, hy⟩) = (0, ℓ (C.edgeValB (j c'))) := by
      rw [hyΦ, hyc]
    rw [hrbc]
    refine ⟨?_, ?_⟩
    · rw [← hΦy]
      exact (Φ.left_inv hys).symm
    · rw [← hΦy]
      exact Φ.map_source hys
  have hsymm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ²) ∞ Φ.symm Φ.target := Φ.symm.contMDiffOn
  have hcomp : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ²) ∞
      (fun c' => Φ.symm (0, ℓ (C.edgeValB (j c')))) (S₂ ∩ j ⁻¹' U₀) :=
    hsymm.comp hg.contMDiffOn (fun c' hc' => (hrbeq c' hc').2)
  exact hcomp.congr fun c' hc' => (hrbeq c' hc').1

end RimChartGen

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
