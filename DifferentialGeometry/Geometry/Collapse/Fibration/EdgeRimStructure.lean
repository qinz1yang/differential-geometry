module

public import DifferentialGeometry.Topology.Ehresmann.CornerTubeChart
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeCornerRegularity
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeRimFibre
public import DifferentialGeometry.Topology.Separation.NormalClosureSeparation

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

theorem edge_rim_point (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) (cc : Ĉ.edgeBaseOpens) :
    ∃ x : Ĉ.edgeSource, Ĉ.edgeProj x = cc ∧ Ĉ.edgeHeight x = 4 * Δ := by
  have hw : (cc : Ĉ.toChain.finalBase 1).1 ∈ Ĉ.edgeMarkedBase := ⟨cc.1.2, cc.2⟩
  obtain ⟨φ, -, -, hbd⟩ := Ĉ.edgeBase_fibre_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1
    hβc1 hw
  let y := (φ ∘ cellBoundaryInclusion 2) ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by simp⟩
  have hx : y ∈ range (φ ∘ cellBoundaryInclusion 2) := mem_range_self _
  rw [hbd] at hx
  obtain ⟨h1, h2⟩ := hx
  have hys : y ∈ Ĉ.edgeSource := Ĉ.mem_edgeSource hΔ2 (h1 ▸ cc.2) h2.le
  refine ⟨⟨_, hys⟩, Subtype.ext (Subtype.ext h1), h2⟩

theorem edge_corner_rank_raw (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) (hΔ2 : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    {N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))} (hN : IsOpen N)
    {hh : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) → ℝ}
    (hhN : ContDiffOn ℝ ∞ hh N) (x : Ĉ.edgeSource) (hxN : Ĉ.edgeBlockProj x.1 ∈ N)
    (hT : Ĉ.edgeHeight x = 4 * Δ) :
    let _ := A.edgeChartedSpace1
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (Ĉ.edgeValB cc)) (Ĉ.edgeProj x) ≠ 0 →
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ)
      (fun y : X => (Ĉ.edgeHeightGlobal y - 4 * Δ, hh (Ĉ.edgeBlockProj y))) x.1) := by
  intro _ hdb
  obtain ⟨hbsm, -⟩ := Ĉ.edge_descended_mfderiv A hN hhN
    (F := fun y => hh (Ĉ.edgeBlockProj y)) (fun _ => rfl) x hxN
  have hpair := Ĉ.edge_corner_independence A hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 x hT _
    (hbsm.mdifferentiableAt (by simp)) hdb
  have hTg := Ĉ.contMDiff_edgeHeightGlobal
  have hF : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y => hh (Ĉ.edgeBlockProj y)) x.1 :=
    ((hhN.contDiffAt (hN.mem_nhds hxN)).contMDiffAt).comp x.1
      ((Ĉ.contMDiff_edgeBlockProj A) x.1)
  have hT' : ∀ w, mvfderiv 𝓘(ℝ, E3) Ĉ.edgeHeight x w =
      mvfderiv 𝓘(ℝ, E3) Ĉ.edgeHeightGlobal x.1 w := fun w => by
    have h1 : mvfderiv 𝓘(ℝ, E3) Ĉ.edgeHeight x =
        mvfderiv 𝓘(ℝ, E3) Ĉ.edgeHeightGlobal x.1 :=
      mvfderiv_comp_subtype_val Ĉ.edgeSource (fun _ => rfl) x
        (hTg.contMDiffAt.mdifferentiableAt (by simp))
    rw [h1]
    rfl
  have hF' : ∀ w, mvfderiv 𝓘(ℝ, E3) ((fun cc => hh (Ĉ.edgeValB cc)) ∘ Ĉ.edgeProj) x w =
      mvfderiv 𝓘(ℝ, E3) (fun y => hh (Ĉ.edgeBlockProj y)) x.1 w := fun w => by
    have h1 : mvfderiv 𝓘(ℝ, E3) (fun z : Ĉ.edgeSource => hh (Ĉ.edgeBlockProj z.1)) x =
        mvfderiv 𝓘(ℝ, E3) (fun y => hh (Ĉ.edgeBlockProj y)) x.1 :=
      mvfderiv_comp_subtype_val Ĉ.edgeSource (fun _ => rfl) x
        (hF.mdifferentiableAt (by simp))
    rw [← h1]
    rfl
  refine DifferentialGeometry.Topology.Manifold.MFDeriv.surjective_mfderiv_prodMk_of_mvfderiv
    (hTg.contMDiffAt.sub contMDiffAt_const) hF (fun y => ?_)
  obtain ⟨v, hv⟩ := hpair (y.2, y.1)
  refine ⟨v, ?_, ?_⟩
  · have hsub : mvfderiv (I := 𝓘(ℝ, E3)) (fun y : X => Ĉ.edgeHeightGlobal y - 4 * Δ) x.1 v =
        mvfderiv (I := 𝓘(ℝ, E3)) Ĉ.edgeHeightGlobal x.1 v :=
      congrArg (fun L : TangentSpace 𝓘(ℝ, E3) x.1 →L[ℝ] ℝ => L v)
        (DifferentialGeometry.Topology.Manifold.MFDeriv.mfderiv_sub_const (I := 𝓘(ℝ, E3))
          (f := Ĉ.edgeHeightGlobal) (x := x.1) (4 * Δ))
    rw [hsub]
    exact (hT' v).symm.trans (congrArg Prod.snd hv)
  · exact (hF' v).symm.trans (congrArg Prod.fst hv)

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

section Rim

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem circle_fibre_saturation
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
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
    (x y : C.circleDomain) (hxy : C.circleProj y = C.circleProj x)
    (hx : (x : X) ∈ edgeCarrier C K₃) : (y : X) ∈ edgeCarrier C K₃ := by
  by_contra hy
  have hFc : IsPreconnected (Subtype.val '' {z : C.circleDomain |
      C.circleProj z = C.circleProj x}) :=
    ((C.circleProj_connected hβ hd (C.circleProj x)).isPreconnected).image _
      continuous_subtype_val.continuousOn
  obtain ⟨x', ⟨z, hz, rfl⟩, hx'fr⟩ := inter_frontier_nonempty_of_isPreconnected hFc
    ⟨x, ⟨x, rfl, rfl⟩, hx⟩ ⟨y, ⟨y, hxy, rfl⟩, hy⟩
  have hπ0 : ∀ w, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection w = w :=
    gafStageQ_zero_starProjection P.toLocalChartAtlas
  have hE : C.toChain.E y.1 = C.toChain.E z.1 := by
    have h1 : C.circleProj y = C.circleProj z := hxy.trans hz.symm
    have h2 := congrArg (fun v : C.circleBaseOpens => ((v : C.toChain.finalBase 0) :
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) h1
    change (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E y.1) =
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E z.1) at h2
    rwa [hπ0, hπ0] at h2
  have hyz : (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E y.1) =
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E z.1) := by
    rw [hE]
  have hSD : C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier :=
    (C.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg).1
  rcases C.frontier_outsideSlimPieceInterior_cases hεr K₃ D₃ hD hKs hKF hDreg hdD hx'fr with
    ⟨k, hk, hK⟩ | ⟨y₀, hy₀, hyC, hxy₀⟩
  · exact hy (C.toStageChainWithPlanes.edge_zero_fibre_subset hεr K₃.carrier k hk hK hyz).2
  · exact hy ((C.edge_slim_face_descent hεr K₃ D₃ hSD hy₀ hyC hxy₀).1 y.1 hyz)

theorem circle_descent
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    {N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))} (hN : IsOpen N)
    {hh : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ}
    (hhN : ContDiffOn ℝ ∞ hh N) (x₀ : C.circleDomain)
    (hx₀N : C.edgeBlockProj x₀.1 ∈ N)
    (hfib : ∀ y : C.circleDomain, C.circleProj y = C.circleProj x₀ →
      (y : X) ∈ C.edgeSource) :
    let _ := A.circleChartedSpace
    ∃ V : TopologicalSpace.Opens C.circleBaseOpens, C.circleProj x₀ ∈ V ∧
      ∃ Tb hb : C.circleBaseOpens → ℝ,
        ContMDiffOn 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) ∞ Tb V ∧ ContMDiffOn 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) ∞ hb V ∧
        (∀ y : C.circleDomain, C.circleProj y ∈ V →
          (y : X) ∈ C.edgeSource ∧ C.edgeBlockProj y.1 ∈ N ∧
          C.edgeHeightGlobal y.1 - 4 * Δ = Tb (C.circleProj y) ∧
          hh (C.edgeBlockProj y.1) = hb (C.circleProj y)) ∧
        Tb (C.circleProj x₀) = C.edgeHeightGlobal x₀.1 - 4 * Δ ∧
        hb (C.circleProj x₀) = hh (C.edgeBlockProj x₀.1) := by
  intro _
  have hπ0 : ∀ w, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection w = w :=
    gafStageQ_zero_starProjection P.toLocalChartAtlas
  let valB1 : C.circleBaseOpens →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
    fun cc => ((cc : C.toChain.finalBase 0) :
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
  have hval : ContMDiff 𝓘(ℝ, ℝ²)
      𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ valB1 :=
    (A.circle_isManifold.2.1).comp (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ²)))
  have hvc : ∀ y : C.circleDomain, valB1 (C.circleProj y) = C.toChain.E y.1 := fun y =>
    (hπ0 _)
  let sc := gafScaleMarker P.toLocalChartFamily P.zero
  let Q2 := (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
  let O : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
    {w | sc w ≠ 0} ∩ Q2 ⁻¹' N
  have hOo : IsOpen O :=
    (isOpen_ne_fun sc.continuous continuous_const).inter (hN.preimage Q2.continuous)
  have hV₀ : IsOpen (valB1 ⁻¹' O) := hOo.preimage hval.continuous
  have hx₀O : valB1 (C.circleProj x₀) ∈ O := by
    rw [hvc]
    exact ⟨(C.toChain.scale_pos x₀.1).2.ne', hx₀N⟩
  have hfc : IsClosedMap C.circleProj := C.circleProj_isProper.isClosedMap
  have hN' : IsOpen {y : C.circleDomain | (y : X) ∈ C.edgeSource} :=
    C.edgeSource.isOpen.preimage continuous_subtype_val
  obtain ⟨U, hU, hxU, hUV, hUN⟩ := exists_open_tube_subset hfc hN' (c₀ :=
    C.circleProj x₀) (fun y hy => hfib y hy) hV₀ hx₀O
  have hTsm : ContDiffOn ℝ ∞ (fun w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero =>
      ℝ²) => EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero w) /
        sc w) {w | sc w ≠ 0} :=
    ((((EuclideanSpace.proj (0 : Fin 2)).comp
      (gafHeightVector P.toLocalChartFamily P.zero)).contDiff).contDiffOn).div
      sc.contDiff.contDiffOn (fun w hw => hw)
  refine ⟨⟨U, hU⟩, hxU, fun cc => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector P.toLocalChartFamily P.zero (valB1 cc)) / sc (valB1 cc) - 4 * Δ,
    fun cc => hh (Q2 (valB1 cc)), ?_, ?_, ?_, ?_, ?_⟩
  · refine ((hTsm.sub contDiffOn_const).contMDiffOn.comp hval.contMDiffOn ?_)
    intro cc hcc
    exact (hUV hcc).1
  · refine ((hhN.comp (s := Q2 ⁻¹' N) Q2.contDiff.contDiffOn (fun w hw => hw)).contMDiffOn.comp
      hval.contMDiffOn ?_)
    intro cc hcc
    exact (hUV hcc).2
  · intro y hy
    have hyO : valB1 (C.circleProj y) ∈ O := hUV hy
    rw [hvc] at hyO
    refine ⟨hUN hy, hyO.2, ?_, ?_⟩
    · beta_reduce
      rw [hvc]
      rfl
    · beta_reduce
      rw [hvc]
      rfl
  · beta_reduce
    rw [hvc]
    rfl
  · beta_reduce
    rw [hvc]
    rfl

theorem edge_rim_fibre_in_source
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (q₀ : C.edgeSource) (hT : C.edgeHeight q₀ = 4 * Δ)
    (hX₁ : (q₀ : X) ∈ C.circleDomain) :
    ∀ y : C.circleDomain, C.circleProj y = C.circleProj ⟨q₀.1, hX₁⟩ →
      (y : X) ∈ C.edgeSource := by
  intro y hy
  have hX₁' : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E q₀.1) ∈
      C.toChain.circleBase := by
    have h := C.circleDomain_eq hβ hd
    have hq : (q₀ : X) ∈ (C.circleDomain : Set X) := hX₁
    rw [h] at hq
    exact hq
  have hfib := C.rim_at_height_eq_whole_circle_fibre hβ hd hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1
    (q₀ := q₀.1) (C.toStageChainWithPlanes.edgeSource_mem q₀.2).2 hT hX₁'
  have hyF : (y : X) ∈ {x | (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
        (C.toChain.E x) = (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (C.toChain.E q₀.1) ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
          P.toLocalChartFamily P.zero (C.toChain.E x)) / C.toChain.scale x = 4 * Δ} := by
    rw [hfib]
    exact congrArg (fun v : C.circleBaseOpens => ((v : C.toChain.finalBase 0) :
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) hy
  have hR : (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E y.1) ∈
      edgeRatio P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections := by
    rw [hyF.1]
    exact (C.toStageChainWithPlanes.edgeSource_mem q₀.2).2
  exact C.toStageChainWithPlanes.mem_edgeSource hΔ2 hR hyF.2.le

theorem corner_data
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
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
    {c₀ : C.edgeBaseOpens} (hc₀ : c₀ ∈ frontier (edgeC2 C K₃))
    (q₀ : C.edgeSource) (hq₀c : C.edgeProj q₀ = c₀) (hT : C.edgeHeight q₀ = 4 * Δ)
    (hX₁ : (q₀ : X) ∈ C.circleDomain) :
    let _ := A.edgeChartedSpace1
    let _ := A.circleChartedSpace
    ∃ N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      C.edgeBlockProj q₀.1 ∈ N ∧
      ∃ hh : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ,
        ContDiffOn ℝ ∞ hh N ∧ hh (C.edgeBlockProj q₀.1) = 0 ∧
        (∀ y : X, C.edgeBlockProj y ∈ N →
          (y ∈ edgeCarrier C K₃ ↔ 0 ≤ hh (C.edgeBlockProj y))) ∧
        mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (C.edgeValB cc)) c₀ ≠ 0 ∧
        Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ)
          (fun y : X => (C.edgeHeightGlobal y - 4 * Δ, hh (C.edgeBlockProj y))) q₀.1) ∧
        ∃ V : TopologicalSpace.Opens C.circleBaseOpens,
          C.circleProj ⟨q₀.1, hX₁⟩ ∈ V ∧
          ∃ Tb hb : C.circleBaseOpens → ℝ,
            ContMDiffOn 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) ∞ Tb V ∧ ContMDiffOn 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) ∞ hb V ∧
            (∀ y : C.circleDomain, C.circleProj y ∈ V →
              (y : X) ∈ C.edgeSource ∧ C.edgeBlockProj y.1 ∈ N ∧
              C.edgeHeightGlobal y.1 - 4 * Δ = Tb (C.circleProj y) ∧
              hh (C.edgeBlockProj y.1) = hb (C.circleProj y)) ∧
            Tb (C.circleProj ⟨q₀.1, hX₁⟩) = 0 ∧ hb (C.circleProj ⟨q₀.1, hX₁⟩) = 0 := by
  intro _ _
  have hH := C.edge_frontier_H A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD hKs
    hKF hDreg hdD hcpt
  have hfr : (q₀ : X) ∈ frontier (edgeCarrier C K₃) := by
    have hmem : (q₀ : X) ∈ Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ ∧
        C.edgeProj x ∈ frontier (edgeC2 C K₃)} := ⟨q₀, ⟨hT.le, hq₀c ▸ hc₀⟩, rfl⟩
    exact (Eq.mpr (congrArg (fun s : Set X => (q₀ : X) ∈ s) hH) hmem).1
  obtain ⟨N, hN, hq₀N, hh, hhN, hzero, hdef, hdb⟩ :=
    C.edge_regular_data A hεr K₃ D₃ hD hKs hKF hDreg hdD q₀ hfr
  have hfib := C.edge_rim_fibre_in_source hβ hd hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1
    q₀ hT hX₁
  obtain ⟨V, hxV, Tb, hb', hTb, hhb, hdes, hTc, hbc⟩ := C.circle_descent A hN hhN ⟨q₀.1, hX₁⟩
    hq₀N hfib
  exact ⟨N, hN, hq₀N, hh, hhN, hzero, hdef, hq₀c ▸ hdb,
    C.toStageChainWithPlanes.edge_corner_rank_raw A hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 hN hhN q₀ hq₀N hT hdb,
    V, hxV, Tb, hb', hTb, hhb, hdes, hTc.trans (sub_eq_zero.mpr hT), hbc.trans hzero⟩

theorem base_chart
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    {N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))} (hN : IsOpen N)
    {hh : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ}
    (hhN : ContDiffOn ℝ ∞ hh N) (x₀ : C.circleDomain)
    (hx₀N : C.edgeBlockProj x₀.1 ∈ N)
    (V : TopologicalSpace.Opens C.circleBaseOpens) (hxV : C.circleProj x₀ ∈ V)
    (Tb hb : C.circleBaseOpens → ℝ)
    (hTb : let _ := A.circleChartedSpace
      ContMDiffOn 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) ∞ Tb V)
    (hhb : let _ := A.circleChartedSpace
      ContMDiffOn 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) ∞ hb V)
    (hdes : ∀ y : C.circleDomain, C.circleProj y ∈ V →
      (y : X) ∈ C.edgeSource ∧ C.edgeBlockProj y.1 ∈ N ∧
      C.edgeHeightGlobal y.1 - 4 * Δ = Tb (C.circleProj y) ∧
      hh (C.edgeBlockProj y.1) = hb (C.circleProj y))
    (hrank : Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ)
      (fun y : X => (C.edgeHeightGlobal y - 4 * Δ, hh (C.edgeBlockProj y))) x₀.1)) :
    let _ := A.circleChartedSpace
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ × ℝ) C.circleBaseOpens (ℝ × ℝ) ∞,
      C.circleProj x₀ ∈ Φ.source ∧ Φ.source ⊆ V ∧ ∀ c ∈ Φ.source, Φ c = (Tb c, hb c) := by
  intro _
  have : IsManifold 𝓘(ℝ, ℝ²) ∞ (C.toChain.finalBase 0) := A.circle_isManifold.1
  have hf := C.circleProj_contMDiff A
  have hTg := C.contMDiff_edgeHeightGlobal
  have hF : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y => hh (C.edgeBlockProj y)) x₀.1 :=
    ((hhN.contDiffAt (hN.mem_nhds hx₀N)).contMDiffAt).comp x₀.1
      ((C.contMDiff_edgeBlockProj A) x₀.1)
  have hpair : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ)
      (fun y : X => (C.edgeHeightGlobal y - 4 * Δ, hh (C.edgeBlockProj y))) x₀.1 :=
    ((hTg.contMDiffAt.sub contMDiffAt_const).prodMk_space hF).mdifferentiableAt (by simp)
  have hrank' : Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ)
      (fun z : C.circleDomain => (C.edgeHeightGlobal z.1 - 4 * Δ,
        hh (C.edgeBlockProj z.1))) x₀) := by
    have h1 := mfderiv_comp_subtype_val C.circleDomain (I := 𝓘(ℝ, E3))
      (f := fun y : X => (C.edgeHeightGlobal y - 4 * Δ, hh (C.edgeBlockProj y)))
      (g := fun z : C.circleDomain => (C.edgeHeightGlobal z.1 - 4 * Δ,
        hh (C.edgeBlockProj z.1))) (fun _ => rfl) x₀ hpair
    rw [h1]
    exact hrank
  have hev : (fun z : C.circleDomain => (C.edgeHeightGlobal z.1 - 4 * Δ,
      hh (C.edgeBlockProj z.1))) =ᶠ[nhds x₀] fun z => (Tb (C.circleProj z),
        hb (C.circleProj z)) := by
    filter_upwards [(V.isOpen.preimage hf.continuous).mem_nhds hxV] with z hz
    obtain ⟨-, -, h1, h2⟩ := hdes z hz
    exact Prod.ext h1 h2
  exact exists_rankTwo_descended_chart (I := 𝓘(ℝ, E3)) (IB := 𝓘(ℝ, ℝ²))
    (by simp) ((hf x₀).mdifferentiableAt (by simp)) hxV hTb hhb hev hrank'

theorem edge_rim_and_corner_properties
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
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
    type_of% (C.circle_fibre_saturation hβ hd hεr K₃ D₃ hD hKs hKF hDreg hdD) ∧
    (∀ cc : C.edgeBaseOpens, type_of% (C.toStageChainWithPlanes.edge_rim_point hΔ2 hc hϑ hε0 hε hμ
      hτ hσc hb hγc hγc1 hβc1 cc)) ∧
    (∀ (c₀ : C.edgeBaseOpens) (hc₀ : c₀ ∈ frontier (edgeC2 C K₃)) (q₀ : C.edgeSource)
      (hq₀c : C.edgeProj q₀ = c₀) (hT : C.edgeHeight q₀ = 4 * Δ)
      (hX₁ : (q₀ : X) ∈ C.circleDomain),
      type_of% (C.corner_data A hβ hd hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃
        hD hKs hKF hDreg hdD hcpt hc₀ q₀ hq₀c hT hX₁)) :=
  ⟨C.circle_fibre_saturation hβ hd hεr K₃ D₃ hD hKs hKF hDreg hdD,
    fun cc => C.toStageChainWithPlanes.edge_rim_point hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 cc,
    fun _ hc₀ q₀ hq₀c hT hX₁ => C.corner_data A hβ hd hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc
      hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg hdD hcpt hc₀ q₀ hq₀c hT hX₁⟩

end Rim

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
