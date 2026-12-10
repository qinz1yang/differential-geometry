module

public import DifferentialGeometry.Analysis.InnerProductSpace.AdjustmentFactorization
public import DifferentialGeometry.Geometry.Collapse.Fibration.MarkerTubeExactness

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis.Calculus.Cutoff
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a}

open Classical in
theorem marker_stageQ (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) {st : Fin 3} {t : GlobalBlockIndex L Z}
    (ht : t ∈ gafStageTags L Z st) (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) :
    blockMarkerCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) t ((gafStageQ L Z st).starProjection y) =
      blockMarkerCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) t y := by
  rw [gafStageQ_starProjection, blockMarkerCLM_apply, blockMarkerCLM_apply, DifferentialGeometry.Geometry.Metric.blockRestrict_apply]
  simp [ht]

namespace StageChain

theorem first_plateau {vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (A : FirstStagePlanes P (Γ 0) (S 0) (eg 0)) (x₀ : X) (hsel : C.sel 0 = A.rsel x₀)
    (hplane : C.plane 0 = A.plane) (hSΞ : S 0 ≤ Ξ 0 / 10000)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (200 * ρ i.1))
    (hη : ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 6) :
    (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1)
        (gafCircleVector P.toLocalChartAtlas) (gafCircleMarker P.toLocalChartAtlas))
            (cgpGlobalMap P.toLocalChartFamily P.zero p) = 1 ∧
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈
        ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
            p) (S 0 * ρ (C.sel 0 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
                P.toLocalChartFamily P.zero 0) p))) ∧
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) (C.g₁ p) = ρ i.1 ∧
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) (C.E p) = ρ i.1 := by
  have hψ : (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1)
        (gafCircleVector P.toLocalChartAtlas) (gafCircleMarker P.toLocalChartAtlas))
            (cgpGlobalMap P.toLocalChartFamily P.zero p) = 1 := (C.cutoff_bindings).1.2.2.1 p ⟨i,
                hpi, hη⟩
  have hxb' : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (cgpGlobalMap
      P.toLocalChartFamily P.zero p) ∈
      ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) p)
          (S 0 * ρ (C.sel 0 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
              P.toLocalChartFamily P.zero 0) p))) := by
    rw [gafStageQ_starProjection_globalMap]
    exact mem_ball_self (mul_pos ((C.numbers).1 0).2.1 (hρ _))
  have h7 : ‖cgpCircleCoord P.toLocalChartFamily i.1 ((Set.Finite.mem_toFinset _).mp i.2) p‖ ≤ 7 :=
      by
    have h6 : ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ ≤ 7 :=
      hη.le.trans (by norm_num)
    exact h6
  have hslot := (C.marker_eq_on_tube_circle A x₀ hsel hplane hSΞ i hpi h7).2
  have hv := hslot _ hxb'
  have hJQ : ∀ y, blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) ((gafStageQ P.toLocalChartFamily P.zero
            0).starProjection y) = blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero
                => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) y :=
    marker_stageQ P.toLocalChartFamily P.zero (Finset.mem_univ _)
  have h1 : blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) (C.g₁ p) = ρ i.1 :=
    adjustmentMap_apply_eq (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection ((C.slot 0).map y)) _ _ hJQ
      (by rw [hJQ]; exact hv) (Or.inl hψ)
  refine ⟨hψ, hxb', h1, ?_⟩
  have hk : C.E p (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) =
      C.g₁ p (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) :=
    (C.keeps_earlier_family_blocks p).2.2.1 i
  rw [blockMarkerCLM_apply, hk, ← blockMarkerCLM_apply]
  exact h1

theorem edge_plateau {vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (A : EdgeStagePlanes P (Γ 1) (S 1) (eg 1)) (x₀ : X) (hsel : C.sel 1 = A.rsel x₀)
    (hplane : C.plane 1 = A.plane) (hSΞ : S 1 ≤ Ξ 1 / 10000)
    (i : P.toLocalChartFamily.edge.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (100 * Δ * ρ i.1)) (hη : |P.edge.coord i.1 p| < 6 * Δ)
    (ht : cgpHeight P.toLocalChartFamily p < 6 * Δ) :
    (gafStageTwoCutoff P.toLocalChartFamily P.zero) (C.g₁ p) = 1 ∧
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p) ∈
        ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
            p) (S 1 * ρ (C.sel 1 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
                P.toLocalChartFamily P.zero 1) p))) ∧
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) (C.g₂ p) = ρ i.1 ∧
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) (C.E p) = ρ i.1 := by
  let tag : GlobalBlockIndex P.toLocalChartFamily P.zero :=
    cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))
  let v : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ :=
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) tag
  let proj : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
    (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
  let psi : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ :=
    gafStageTwoCutoff P.toLocalChartFamily P.zero
  let g1p : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) := C.g₁ p
  let x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
    cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) p
  let r : ℝ := S 1 * ρ (C.sel 1 x)
  have hpsi : psi g1p = 1 := by
    dsimp only [psi, g1p]
    exact (C.cutoff_bindings).2.1.2.2.1 p ⟨i, hpi, hη, ht⟩
  have hsupp : g1p ∈ tsupport psi := by
    dsimp only [psi, g1p] at hpsi ⊢
    exact subset_tsupport _ (by rw [Function.mem_support, hpsi]; exact one_ne_zero)
  obtain ⟨-, hxb⟩ := (C.stage_input_mem_tube p).2.1 hsupp
  have hxb' : proj g1p ∈ ball x r := by
    dsimp only [proj, g1p, x, r]
    simpa only [gafStageQ_starProjection_globalMap P.toLocalChartFamily P.zero 1 p] using hxb
  dsimp only [proj, g1p, x, r] at hxb'
  have hv : v ((C.slot 1).map (proj g1p)) = ρ i.1 := by
    dsimp only [v, tag, proj, g1p]
    exact (C.edge (P := P) (Kj := Kj) (Ξ := Ξ) (Γ := Γ) (S := S) (eg := eg)
        (c := c) (cw := cw) A x₀ hsel hplane hSΞ i hpi
        (by linarith only [hη, abs_nonneg (P.edge.coord i.1 p)])
        (by linarith only [hη, ht, abs_nonneg (P.edge.coord i.1 p)])).2 _ hxb'
  have hJQx : v (proj g1p) = v g1p := by
    dsimp only [v, tag, proj, g1p]
    exact marker_stageQ P.toLocalChartFamily P.zero
      (st := 1) (t := cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i)))
      (edge_marker_mem_cgpEdgeProjectionTags P.toLocalChartFamily P.zero i) (C.g₁ p)
  have hJQy : v (proj ((C.slot 1).map (proj g1p))) = v ((C.slot 1).map (proj g1p)) := by
    dsimp only [v, tag, proj, g1p]
    exact marker_stageQ P.toLocalChartFamily P.zero
      (st := 1) (t := cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i)))
      (edge_marker_mem_cgpEdgeProjectionTags P.toLocalChartFamily P.zero i)
      ((C.slot 1).map ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p)))
  have h1 : v (C.g₂ p) = ρ i.1 := by
    change v (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => proj ((C.slot 1).map y)) psi g1p) = ρ i.1
    dsimp only [v, tag, proj, g1p, psi] at hJQx hJQy hv hpsi ⊢
    rw [adjustmentMap_apply, map_add, map_smul, map_sub]
    rw [hpsi, one_smul]
    rw [hJQx, hJQy, hv]
    abel
  dsimp only [v, tag] at h1
  dsimp only [psi, g1p] at hpsi
  refine ⟨hpsi, hxb', ?_, ?_⟩
  · exact h1
  · have hk : C.E p (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) =
        C.g₂ p (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) :=
      (C.keeps_earlier_family_blocks p).2.2.2 i
    rw [blockMarkerCLM_apply, hk, ← blockMarkerCLM_apply]
    exact h1

theorem slim_plateau {vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (A : SlimStagePlanes P (Γ 2) (S 2) (eg 2)) (x₀ : X) (hsel : C.sel 2 = A.rsel x₀)
    (hplane : C.plane 2 = A.plane) (hSΞ : S 2 ≤ Ξ 2 / 10000)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (1000000 * Δ * ρ i.1))
    (hη : |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 6 * (10 ^ 5 * Δ)) :
    (gafStageThreeCutoff P.toLocalChartFamily P.zero) (C.g₂ p) = 1 ∧
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.g₂ p) ∈
        ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
            p) (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
                P.toLocalChartFamily P.zero 2) p))) ∧
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) (C.E p) = ρ i.1 := by
  have hψ : (gafStageThreeCutoff P.toLocalChartFamily P.zero) (C.g₂ p) = 1 :=
      (C.cutoff_bindings).2.2.2.2.1 p ⟨i, hpi, hη⟩
  have hsupp : (C.g₂ p) ∈ tsupport (gafStageThreeCutoff P.toLocalChartFamily P.zero) :=
    subset_tsupport _ (by rw [Function.mem_support, hψ]; exact one_ne_zero)
  obtain ⟨-, hxb⟩ := (C.stage_input_mem_tube p).2.2 hsupp
  have hxb' : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.g₂ p) ∈
      ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) p)
          (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
              P.toLocalChartFamily P.zero 2) p))) := by
    rw [← gafStageQ_starProjection_globalMap]
    exact hxb
  have hslot := (C.slim A x₀ hsel hplane hSΞ i (by convert hpi using 2; norm_num)
      (by linarith only [hη, abs_nonneg ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord
          p)])).2
  have hv := hslot _ hxb'
  have hJQ : ∀ y, blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) ((gafStageQ P.toLocalChartFamily
            P.zero 2).starProjection y) = blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
                P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) y :=
    marker_stageQ P.toLocalChartFamily P.zero (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i)
  have h1 : blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) (C.E p) = ρ i.1 :=
    adjustmentMap_apply_eq (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection ((C.slot 2).map y)) _ _ hJQ
      (by rw [hJQ]; exact hv) (Or.inl hψ)
  refine ⟨hψ, hxb', h1⟩

end StageChain

theorem family_plateau {vs ζ Λz : ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (x₀ : X)
    (A₀ : FirstStagePlanes P.toLocalChartFamilyWithZeroCurvatureAndEdgeSections (Γ 0) (S 0) (eg 0))
    (A₁ : EdgeStagePlanes P.toLocalChartFamilyWithZeroCurvatureAndEdgeSections (Γ 1) (S 1) (eg 1))
    (A₂ : SlimStagePlanes P.toLocalChartFamilyWithZeroCurvatureAndEdgeSections (Γ 2) (S 2) (eg 2))
    (hsel : ∀ j, C.sel j = ![A₀.rsel x₀, A₁.rsel x₀, A₂.rsel x₀] j)
    (hplane : ∀ j, C.plane j = ![A₀.plane, A₁.plane, A₂.plane] j)
    (hSΞ : ∀ j, S j ≤ Ξ j / 10000) (p : X) :
    (∀ i : P.toLocalChartFamily.circle.finite_centres.toFinset, p ∈ ball i.1 (200 * ρ i.1) →
      ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 6 →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) (C.E p) = ρ
          i.1) ∧
    (∀ i : P.toLocalChartFamily.edge.finite_centres.toFinset, p ∈ ball i.1 (100 * Δ * ρ i.1) →
      |P.edge.coord i.1 p| < 6 * Δ → cgpHeight P.toLocalChartFamily p < 6 * Δ →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inl i)))
          (C.E p) = ρ i.1) ∧
    ∀ i : P.toLocalChartFamily.slim.finite_centres.toFinset, p ∈ ball i.1 (1000000 * Δ * ρ i.1) →
      |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 6 * (10 ^ 5 * Δ) →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)) (C.E
          p) = ρ i.1 :=
  ⟨fun i hpi hη => (StageChain.first_plateau (P := P.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) C A₀ x₀
      (hsel 0) (hplane 0) (hSΞ 0) i hpi hη).2.2.2,
    fun i hpi hη ht => (StageChain.edge_plateau (P := P.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) C A₁ x₀
      (hsel 1) (hplane 1) (hSΞ 1) i hpi hη ht).2.2.2,
    fun i hpi hη => (StageChain.slim_plateau (P := P.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) C A₂ x₀
      (hsel 2) (hplane 2) (hSΞ 2) i hpi hη).2.2⟩

end DifferentialGeometry.Geometry.Collapse
