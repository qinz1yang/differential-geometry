module

public import DifferentialGeometry.Geometry.Fibration.StageChainBasesApplications
public import DifferentialGeometry.Topology.Manifold.LinearChartSubmanifold

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem isOpen_norm_lt_on_R74 {A B : Type*} [TopologicalSpace A]
    [NormedAddCommGroup B] (s : Set A) (f : A → B) (r : ℝ)
    (hs : IsOpen s) (hf : ContinuousOn f s) : IsOpen {p | p ∈ s ∧ ‖f p‖ < r} := by
  convert hf.isOpen_inter_preimage hs (isOpen_ball (x := (0 : B)) (ε := r)) using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_ball_zero_iff]

private theorem isOpen_abs_lt_on_R74 {A : Type*} [TopologicalSpace A]
    (s : Set A) (f : A → ℝ) (r : ℝ) (hs : IsOpen s) (hf : ContinuousOn f s) :
    IsOpen {p | p ∈ s ∧ |f p| < r} := by
  convert hf.isOpen_inter_preimage hs (isOpen_Ioo (a := -r) (b := r)) using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo, abs_lt]

private theorem isOpen_abs_lt_height_on_R74 {A : Type*} [TopologicalSpace A]
    (s : Set A) (f h : A → ℝ) (r t : ℝ) (hs : IsOpen s)
    (hf : ContinuousOn f s) (hh : Continuous h) :
    IsOpen {p | p ∈ s ∧ |f p| < r ∧ h p < t} := by
  have ho := (isOpen_abs_lt_on_R74 s f r hs hf).inter ((isOpen_Iio (a := t)).preimage hh)
  convert ho using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio]
  exact and_assoc.symm

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem isOpen_gafStageDomain5 (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b'
    s' ε γc βc Lmax τ γ δ εr e T V) (st : Fin 3) : IsOpen (gafStageDomain5 P st) := by
  fin_cases st
  · change IsOpen {p | ∃ j : P.toLocalChartFamily.circle.finite_centres.toFinset,
        p ∈ ball j.1 (200 * ρ j.1) ∧ ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 5}
    rw [ofPred_exists]
    refine isOpen_iUnion fun j => ?_
    exact isOpen_norm_lt_on_R74 _ _ _ isOpen_ball
      (cgpCircleCoord_contMDiffOn P.toLocalChartFamily
        ((Set.Finite.mem_toFinset _).mp j.2)).continuousOn
  · change IsOpen {p | ∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 5 * Δ ∧ cgpHeight P.toLocalChartFamily p < 5 * Δ}
    rw [ofPred_exists]
    refine isOpen_iUnion fun j => ?_
    exact isOpen_abs_lt_height_on_R74 _ _ _ _ _ isOpen_ball
      (P.edge.contMDiffOn_coord ((Set.Finite.mem_toFinset _).mp j.2)).continuousOn
      (continuous_cgpHeight P.toLocalChartFamily)
  · change IsOpen {p | ∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 5 * (10 ^ 5 * Δ)}
    rw [ofPred_exists]
    refine isOpen_iUnion fun j => ?_
    apply isOpen_abs_lt_on_R74 _ _ _ isOpen_ball
    have hf := (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).contMDiffOn_coord.continuousOn
    have hr : (10 : ℝ) ^ 6 = 1000000 := by norm_num
    rw [hr] at hf
    exact hf

structure SmoothStageChartSpec
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (circleChart : P.toLocalChartFamily.circle.finite_centres.toFinset → ℝ² →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (edgeChart : P.edge.finite_centres.toFinset → ℝ →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (slimChart : P.slim.finite_centres.toFinset → ℝ →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) : Prop where
  circle_smooth : ∀ j, ContDiffOn ℝ ∞ (C.laterTransport 0 ∘ circleChart j) (ball 0 (11 / 2 * 1))
  circle_param : ∀ j, ∀ b ∈ ball (0 : ℝ²) (11 / 2 * 1),
    C.laterTransport 0 (circleChart j b) ∈ C.finalBase 0 ∩ markedCondition
      (gafCircleVector P.toLocalChartAtlas j) (gafCircleMarker P.toLocalChartAtlas j)
      (ρ j.1) 1 ∧
    ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) (C.laterTransport 0 (circleChart j b)) = b
  circle_coord : ∀ j, ∀ y ∈ C.finalBase 0 ∩ markedCondition
      (gafCircleVector P.toLocalChartAtlas j) (gafCircleMarker P.toLocalChartAtlas j)
      (ρ j.1) 1,
    ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) y ∈ ball (0 : ℝ²) (11 / 2 * 1) ∧
      C.laterTransport 0 (circleChart j (((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) y)) = y
  circle_cover : C.finalBase 0 ⊆ ⋃ j, markedCondition
    (gafCircleVector P.toLocalChartAtlas j) (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1
  edge_smooth : ∀ j, ContDiffOn ℝ ∞ (C.laterTransport 1 ∘ edgeChart j) (ball 0 (11 / 2 * Δ))
  edge_param : ∀ j, ∀ b ∈ ball (0 : ℝ) (11 / 2 * Δ),
    C.laterTransport 1 (edgeChart j b) ∈ C.finalBase 1 ∩ markedCondition
      (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
      (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∧
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
      (C.laterTransport 1 (edgeChart j b)) = b
  edge_coord : ∀ j, ∀ y ∈ C.finalBase 1 ∩ markedCondition
      (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
      (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ,
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) y ∈
      ball (0 : ℝ) (11 / 2 * Δ) ∧
    C.laterTransport 1 (edgeChart j (((ρ j.1)⁻¹ • axisCoordCLM.comp
      (gafEdgeVector P.toLocalChartFamily P.zero j)) y)) = y
  edge_cover : C.finalBase 1 ⊆ ⋃ j, markedCondition
    (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
    (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ
  slim_smooth : ∀ j, ContDiffOn ℝ ∞ (C.laterTransport 2 ∘ slimChart j) (ball 0 (11 / 2 * (10 ^ 5 * Δ)))
  slim_param : ∀ j, ∀ b ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)),
    C.laterTransport 2 (slimChart j b) ∈ C.finalBase 2 ∩ markedCondition
      (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (C.laterTransport 2 (slimChart j b)) = b
  slim_coord : ∀ j, ∀ y ∈ C.finalBase 2 ∩ markedCondition
      (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ),
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) y ∈
      ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
    C.laterTransport 2 (slimChart j (((ρ j.1)⁻¹ • axisCoordCLM.comp
      (gafSlimVector P.toLocalChartFamily P.zero j)) y)) = y
  slim_cover : C.finalBase 2 ⊆ ⋃ j, markedCondition
    (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
    (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ)
  circle_patch : ∀ j, ∀ w ∈ C.circlePatch j,
    ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) w ∈ ball (0 : ℝ²) (11 / 2 * 1) ∧
      circleChart j (((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) w) = w
  edge_patch : ∀ j, ∀ w ∈ C.edgePatch j,
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) w ∈
      ball (0 : ℝ) (11 / 2 * Δ) ∧
    edgeChart j (((ρ j.1)⁻¹ • axisCoordCLM.comp
      (gafEdgeVector P.toLocalChartFamily P.zero j)) w) = w
  slim_patch : ∀ j, ∀ w ∈ C.slimPatch j,
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) w ∈
      ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
    slimChart j (((ρ j.1)⁻¹ • axisCoordCLM.comp
      (gafSlimVector P.toLocalChartFamily P.zero j)) w) = w

structure SmoothStageLaterSpec
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) : Prop where
  later_injOn : ∀ st, InjOn (C.laterTransport st) (C.markedBase st)
  later_smooth : ∀ st, ∀ w ∈ C.markedBase st, ContDiffAt ℝ ∞ (C.laterTransport st) w
  later_last : C.laterTransport 2 = id
  projection_eq_laterTransport_stageMap : ∀ st p, (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) =
    C.laterTransport st (C.stageMap st p)

structure SmoothStageProjectionSpec
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) : Prop where
  domain_open : ∀ st, IsOpen (gafStageDomain5 P.toLocalChartAtlas st)
  contMDiff_stageProjection : ∀ st, ContMDiff 𝓘(ℝ, E3)
    𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
    (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p))
  mapsTo_base : ∀ st, MapsTo (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection
    (C.E p)) (gafStageDomain5 P.toLocalChartAtlas st) (C.finalBase st)
  circle_submersion : ∀ j {p : X}, p ∈ ball j.1 (200 * ρ j.1) →
    ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 5 →
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) ∈
        C.finalBase 0 ∩ markedCondition (gafCircleVector P.toLocalChartAtlas j)
          (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1 ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun q =>
        ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
          ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E q))) p)
  edge_submersion : ∀ j {p : X}, p ∈ ball j.1 (100 * Δ * ρ j.1) →
    |P.edge.coord j.1 p| < 5 * Δ → cgpHeight P.toLocalChartFamily p < 5 * Δ →
    (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E p) ∈
        C.finalBase 1 ∩ markedCondition
          (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E q))) p)
  slim_submersion : ∀ j {p : X}, p ∈ ball j.1 (1000000 * Δ * ρ j.1) →
    |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 5 * (10 ^ 5 * Δ) →
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈
        C.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E q))) p)

structure SmoothStageFibreSpec
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) : Prop where
  fibre_whole : ∀ st {w₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)},
    w₀ ∈ C.markedBase st →
    {p | C.stageMap st p ∈ C.markedBase st ∧
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) = C.laterTransport st w₀} =
      C.stageMap st ⁻¹' {w₀}
  fibre_rf : ∀ st {w₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)},
    w₀ ∈ C.markedBase st →
    {p | p ∈ C.carrier st ∧
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) = C.laterTransport st w₀} =
      {p | p ∈ C.carrier st ∧ C.stageMap st p = w₀}
  circle_empty : P.toLocalChartFamily.circle.centres = ∅ →
    C.finalBase 0 = ∅ ∧ C.markedBase 0 = ∅ ∧
      gafStageDomain5 P.toLocalChartAtlas 0 = ∅
  edge_empty : P.edge.centres = ∅ →
    C.finalBase 1 = ∅ ∧ C.markedBase 1 = ∅ ∧
      gafStageDomain5 P.toLocalChartAtlas 1 = ∅
  slim_empty : P.slim.centres = ∅ →
    C.finalBase 2 = ∅ ∧ C.markedBase 2 = ∅ ∧
      gafStageDomain5 P.toLocalChartAtlas 2 = ∅

structure SmoothStageBasis
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) : Type where
  circleChart : P.toLocalChartFamily.circle.finite_centres.toFinset → ℝ² →
    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
  edgeChart : P.edge.finite_centres.toFinset → ℝ →
    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
  slimChart : P.slim.finite_centres.toFinset → ℝ →
    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
  charts : SmoothStageChartSpec C circleChart edgeChart slimChart
  later : SmoothStageLaterSpec C
  proj : SmoothStageProjectionSpec C
  fibres : SmoothStageFibreSpec C

namespace StageBases

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw} {R : RoughStratumCharts C}

theorem fibre_whole (B : StageBases C R) (st : Fin 3)
    {w₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw₀ : w₀ ∈ C.markedBase st) :
    {p | C.stageMap st p ∈ C.markedBase st ∧
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) = C.laterTransport st w₀} =
      C.stageMap st ⁻¹' {w₀} := by
  ext p
  constructor
  · rintro ⟨hp, he⟩
    rw [B.later.projection_eq_laterTransport st p] at he
    exact B.later.later_injOn st hp hw₀ he
  · intro h
    have h' : C.stageMap st p = w₀ := h
    refine ⟨h' ▸ hw₀, ?_⟩
    rw [B.later.projection_eq_laterTransport st p, h']

end StageBases

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem circle_empty (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (h : P.toLocalChartFamily.circle.centres = ∅) :
    C.finalBase 0 = ∅ ∧ C.markedBase 0 = ∅ ∧
      gafStageDomain5 P.toLocalChartAtlas 0 = ∅ := by
  have hno : ∀ j : P.toLocalChartFamily.circle.finite_centres.toFinset, False := fun j =>
    Set.eq_empty_iff_forall_notMem.mp h _ ((Set.Finite.mem_toFinset _).mp j.2)
  have hV : C.markedBase 0 = ∅ := iUnion_eq_empty.mpr fun j => (hno j).elim
  refine ⟨?_, hV, eq_empty_iff_forall_notMem.mpr fun p hp => ?_⟩
  · change C.laterTransport 0 '' C.markedBase 0 = ∅
    rw [hV, image_empty]
  · obtain ⟨j, -⟩ := hp
    exact hno j

theorem edge_empty (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (h : P.edge.centres = ∅) :
    C.finalBase 1 = ∅ ∧ C.markedBase 1 = ∅ ∧
      gafStageDomain5 P.toLocalChartAtlas 1 = ∅ := by
  have hno : ∀ j : P.edge.finite_centres.toFinset, False := fun j =>
    Set.eq_empty_iff_forall_notMem.mp h _ ((Set.Finite.mem_toFinset _).mp j.2)
  have hV : C.markedBase 1 = ∅ := iUnion_eq_empty.mpr fun j => (hno j).elim
  refine ⟨?_, hV, eq_empty_iff_forall_notMem.mpr fun p hp => ?_⟩
  · change C.laterTransport 1 '' C.markedBase 1 = ∅
    rw [hV, image_empty]
  · obtain ⟨j, -⟩ := hp
    exact hno j

theorem slim_empty (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (h : P.slim.centres = ∅) :
    C.finalBase 2 = ∅ ∧ C.markedBase 2 = ∅ ∧
      gafStageDomain5 P.toLocalChartAtlas 2 = ∅ := by
  have hno : ∀ j : P.slim.finite_centres.toFinset, False := fun j =>
    Set.eq_empty_iff_forall_notMem.mp h _ ((Set.Finite.mem_toFinset _).mp j.2)
  have hV : C.markedBase 2 = ∅ := iUnion_eq_empty.mpr fun j => (hno j).elim
  refine ⟨?_, hV, eq_empty_iff_forall_notMem.mpr fun p hp => ?_⟩
  · change C.laterTransport 2 '' C.markedBase 2 = ∅
    rw [hV, image_empty]
  · obtain ⟨j, -⟩ := hp
    exact hno j

end StageChain

namespace StageBases

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw} {R : RoughStratumCharts C}

def toSmoothStageBasis (B : StageBases C R) : SmoothStageBasis C where
  circleChart := B.circle.chart
  edgeChart := B.edge.chart
  slimChart := B.slim.chart
  charts :=
    { circle_smooth := fun j => (B.circle.spec.base_chart j).1
      circle_param := fun j => (B.circle.spec.base_chart j).2.1
      circle_coord := fun j => (B.circle.spec.base_chart j).2.2
      circle_cover := B.circle.spec.cover
      edge_smooth := fun j => (B.edge.spec.base_chart j).1
      edge_param := fun j => (B.edge.spec.base_chart j).2.1
      edge_coord := fun j => (B.edge.spec.base_chart j).2.2
      edge_cover := B.edge.spec.cover
      slim_smooth := fun j => (B.slim.spec.base_chart j).1
      slim_param := fun j => (B.slim.spec.base_chart j).2.1
      slim_coord := fun j => (B.slim.spec.base_chart j).2.2
      slim_cover := B.slim.spec.cover
      circle_patch := fun j _ hw =>
        ⟨(B.circle.spec.patch j).1.mapsTo hw, (B.circle.spec.patch j).2.2.1.1 hw⟩
      edge_patch := fun j _ hw =>
        ⟨(B.edge.spec.patch j).1.mapsTo hw, (B.edge.spec.patch j).2.2.1.1 hw⟩
      slim_patch := fun j _ hw =>
        ⟨(B.slim.spec.patch j).1.mapsTo hw, (B.slim.spec.patch j).2.2.1.1 hw⟩ }
  later :=
    { later_injOn := B.later.later_injOn
      later_smooth := B.later.later_contDiffAt
      later_last := B.later.later_last
      projection_eq_laterTransport_stageMap := B.later.projection_eq_laterTransport }
  proj :=
    { domain_open := isOpen_gafStageDomain5 P.toLocalChartAtlas
      contMDiff_stageProjection := B.later.contMDiff_projection
      mapsTo_base := B.later.mapsTo_base
      circle_submersion := fun j _ hp hη => B.circle.spec.submersion j hp hη
      edge_submersion := fun j _ hp hη ht => B.edge.spec.submersion j hp hη ht
      slim_submersion := fun j _ hp hη => B.slim.spec.submersion j hp hη }
  fibres :=
    { fibre_whole := fun st _ hw₀ => B.fibre_whole st hw₀
      fibre_rf := fun st _ hw₀ => B.later.rf st hw₀
      circle_empty := C.circle_empty
      edge_empty := C.edge_empty
      slim_empty := C.slim_empty }

end StageBases

namespace SmoothStageBasis

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw}

@[reducible]
def circleChartedSpace (A : SmoothStageBasis C) : ChartedSpace ℝ² (C.finalBase 0) :=
  have circleChartedSpace_of_chartData_R74 :
      ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (ι : Type)
        (u : ι → H →L[ℝ] ℝ²) (v : ι → H →L[ℝ] ℝ) (w : ι → ℝ) (chart : ι → ℝ² → H)
        (Θ : H → H) (W : Set H) (ℓ r : ℝ)
        (hφs : ∀ j, ContDiffOn ℝ ∞ (Θ ∘ chart j) (ball 0 r))
        (hφ : ∀ j, ∀ b ∈ ball (0 : ℝ²) r,
          Θ (chart j b) ∈ W ∩ markedCondition (u j) (v j) (w j) ℓ ∧
            ((w j)⁻¹ • u j) (Θ (chart j b)) = b)
        (hκ : ∀ j, ∀ y ∈ W ∩ markedCondition (u j) (v j) (w j) ℓ,
          ((w j)⁻¹ • u j) y ∈ ball (0 : ℝ²) r ∧
            Θ (chart j (((w j)⁻¹ • u j) y)) = y)
        (hcov : W ⊆ ⋃ j, markedCondition (u j) (v j) (w j) ℓ),
        ChartedSpace ℝ² W := by
    intro H _ _ ι u v w chart Θ W ℓ r hφs hφ hκ hcov
    exact continuousLinearChartedSpace W (fun j => (w j)⁻¹ • u j) (fun j => Θ ∘ chart j)
      (fun j => markedCondition (u j) (v j) (w j) ℓ) r
      (fun _ => isOpen_markedCondition _ _ _ _) hφs hφ hκ hcov
  circleChartedSpace_of_chartData_R74
    (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (↥(P.toLocalChartAtlas.circle.finite_centres.toFinset))
    (gafCircleVector P.toLocalChartAtlas) (gafCircleMarker P.toLocalChartAtlas)
    (fun (j : P.toLocalChartAtlas.circle.finite_centres.toFinset) => ρ j.1)
    A.circleChart (C.laterTransport 0) (C.finalBase 0) 1 (11 / 2 * 1)
    A.charts.circle_smooth A.charts.circle_param A.charts.circle_coord A.charts.circle_cover

@[reducible]
def edgeChartedSpace (A : SmoothStageBasis C) : ChartedSpace ℝ (C.finalBase 1) :=
  continuousLinearChartedSpace (C.finalBase 1)
    (fun j => (ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
    (fun j => C.laterTransport 1 ∘ A.edgeChart j)
    (fun j => markedCondition
      (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
      (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ) (11 / 2 * Δ)
    (fun _ => isOpen_markedCondition _ _ _ _) A.charts.edge_smooth A.charts.edge_param
    A.charts.edge_coord A.charts.edge_cover

@[reducible]
def slimChartedSpace (A : SmoothStageBasis C) : ChartedSpace ℝ (C.finalBase 2) :=
  continuousLinearChartedSpace (C.finalBase 2)
    (fun j => (ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
    (fun j => C.laterTransport 2 ∘ A.slimChart j)
    (fun j => markedCondition
      (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ)) (11 / 2 * (10 ^ 5 * Δ))
    (fun _ => isOpen_markedCondition _ _ _ _) A.charts.slim_smooth A.charts.slim_param
    A.charts.slim_coord A.charts.slim_cover

theorem circle_isManifold (A : SmoothStageBasis C) :
    let _ := A.circleChartedSpace
    IsManifold 𝓘(ℝ, ℝ²) ∞ (C.finalBase 0) ∧
      ContMDiff 𝓘(ℝ, ℝ²) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
        (Subtype.val : C.finalBase 0 → _) ∧
      ∀ y, Injective (mfderiv 𝓘(ℝ, ℝ²)
        𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
        (Subtype.val : C.finalBase 0 → _) y) :=
  have row1_surface_of_chartData_R74 :
      ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (ι : Type)
        (u : ι → H →L[ℝ] ℝ²) (v : ι → H →L[ℝ] ℝ) (w : ι → ℝ) (chart : ι → ℝ² → H)
        (Θ : H → H) (W : Set H) (ℓ r : ℝ)
        (hφs : ∀ j, ContDiffOn ℝ ∞ (Θ ∘ chart j) (ball 0 r))
        (hφ : ∀ j, ∀ b ∈ ball (0 : ℝ²) r,
          Θ (chart j b) ∈ W ∩ markedCondition (u j) (v j) (w j) ℓ ∧
            ((w j)⁻¹ • u j) (Θ (chart j b)) = b)
        (hκ : ∀ j, ∀ y ∈ W ∩ markedCondition (u j) (v j) (w j) ℓ,
          ((w j)⁻¹ • u j) y ∈ ball (0 : ℝ²) r ∧
            Θ (chart j (((w j)⁻¹ • u j) y)) = y)
        (hcov : W ⊆ ⋃ j, markedCondition (u j) (v j) (w j) ℓ),
        let _ := continuousLinearChartedSpace W (fun j => (w j)⁻¹ • u j) (fun j => Θ ∘ chart j)
          (fun j => markedCondition (u j) (v j) (w j) ℓ) r
          (fun _ => isOpen_markedCondition _ _ _ _) hφs hφ hκ hcov
        IsManifold 𝓘(ℝ, ℝ²) ∞ W ∧
          ContMDiff 𝓘(ℝ, ℝ²) 𝓘(ℝ, H) ∞ (Subtype.val : W → H) ∧
          ∀ y, Injective (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, H) (Subtype.val : W → H) y) := by
    intro H _ _ ι u v w chart Θ W ℓ r hφs hφ hκ hcov
    exact ⟨continuousLinearIsManifold W (fun j => (w j)⁻¹ • u j) (fun j => Θ ∘ chart j)
        (fun j => markedCondition (u j) (v j) (w j) ℓ) r
        (fun _ => isOpen_markedCondition _ _ _ _) hφs hφ hκ hcov,
      contMDiff_subtypeVal_of_continuousLinearChart W (fun j => (w j)⁻¹ • u j) (fun j => Θ ∘ chart j)
        (fun j => markedCondition (u j) (v j) (w j) ℓ) r
        (fun _ => isOpen_markedCondition _ _ _ _) hφs hφ hκ hcov,
      fun y => mfderiv_subtypeVal_injective_of_continuousLinearChart W (fun j => (w j)⁻¹ • u j)
        (fun j => Θ ∘ chart j) (fun j => markedCondition (u j) (v j) (w j) ℓ) r
        (fun _ => isOpen_markedCondition _ _ _ _) hφs hφ hκ hcov y⟩
  have hrow1 := row1_surface_of_chartData_R74
    (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (↥(P.toLocalChartAtlas.circle.finite_centres.toFinset))
    (gafCircleVector P.toLocalChartAtlas) (gafCircleMarker P.toLocalChartAtlas)
    (fun (j : P.toLocalChartAtlas.circle.finite_centres.toFinset) => ρ j.1)
    A.circleChart (C.laterTransport 0) (C.finalBase 0) 1 (11 / 2 * 1)
    A.charts.circle_smooth A.charts.circle_param A.charts.circle_coord A.charts.circle_cover
  hrow1

theorem edge_isManifold (A : SmoothStageBasis C) :
    let _ := A.edgeChartedSpace
    IsManifold 𝓘(ℝ, ℝ) ∞ (C.finalBase 1) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
        (Subtype.val : C.finalBase 1 → _) ∧
      ∀ y, Injective (mfderiv 𝓘(ℝ, ℝ)
        𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
        (Subtype.val : C.finalBase 1 → _) y) :=
  have edge_row1_curve_of_chartData_R74 :
      ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (ι : Type)
        (u : ι → H →L[ℝ] ℝ) (v : ι → H →L[ℝ] ℝ) (w : ι → ℝ) (chart : ι → ℝ → H)
        (Θ : H → H) (W : Set H) (ℓ r : ℝ)
        (hφs : ∀ j, ContDiffOn ℝ ∞ (Θ ∘ chart j) (ball 0 r))
        (hφ : ∀ j, ∀ b ∈ ball (0 : ℝ) r,
          Θ (chart j b) ∈ W ∩ markedCondition (u j) (v j) (w j) ℓ ∧
            ((w j)⁻¹ • u j) (Θ (chart j b)) = b)
        (hκ : ∀ j, ∀ y ∈ W ∩ markedCondition (u j) (v j) (w j) ℓ,
          ((w j)⁻¹ • u j) y ∈ ball (0 : ℝ) r ∧
            Θ (chart j (((w j)⁻¹ • u j) y)) = y)
        (hcov : W ⊆ ⋃ j, markedCondition (u j) (v j) (w j) ℓ),
        let _ := continuousLinearChartedSpace W (fun j => (w j)⁻¹ • u j) (fun j => Θ ∘ chart j)
          (fun j => markedCondition (u j) (v j) (w j) ℓ) r
          (fun _ => isOpen_markedCondition _ _ _ _) hφs hφ hκ hcov
        IsManifold 𝓘(ℝ, ℝ) ∞ W ∧
          ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : W → H) ∧
          ∀ y, Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, H) (Subtype.val : W → H) y) := by
    intro H _ _ ι u v w chart Θ W ℓ r hφs hφ hκ hcov
    exact ⟨continuousLinearIsManifold W (fun j => (w j)⁻¹ • u j) (fun j => Θ ∘ chart j)
        (fun j => markedCondition (u j) (v j) (w j) ℓ) r
        (fun _ => isOpen_markedCondition _ _ _ _) hφs hφ hκ hcov,
      contMDiff_subtypeVal_of_continuousLinearChart W (fun j => (w j)⁻¹ • u j) (fun j => Θ ∘ chart j)
        (fun j => markedCondition (u j) (v j) (w j) ℓ) r
        (fun _ => isOpen_markedCondition _ _ _ _) hφs hφ hκ hcov,
      fun y => mfderiv_subtypeVal_injective_of_continuousLinearChart W (fun j => (w j)⁻¹ • u j)
        (fun j => Θ ∘ chart j) (fun j => markedCondition (u j) (v j) (w j) ℓ) r
        (fun _ => isOpen_markedCondition _ _ _ _) hφs hφ hκ hcov y⟩
  have hrow1 := edge_row1_curve_of_chartData_R74
    (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (↥(P.edge.finite_centres.toFinset))
    (fun j => axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
    (fun j => gafEdgeMarker P.toLocalChartFamily P.zero j)
    (fun (j : P.edge.finite_centres.toFinset) => ρ j.1)
    A.edgeChart (C.laterTransport 1) (C.finalBase 1) Δ (11 / 2 * Δ)
    A.charts.edge_smooth A.charts.edge_param A.charts.edge_coord A.charts.edge_cover
  hrow1

theorem slim_isManifold (A : SmoothStageBasis C) :
    let _ := A.slimChartedSpace
    IsManifold 𝓘(ℝ, ℝ) ∞ (C.finalBase 2) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
        (Subtype.val : C.finalBase 2 → _) ∧
      ∀ y, Injective (mfderiv 𝓘(ℝ, ℝ)
        𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
        (Subtype.val : C.finalBase 2 → _) y) :=
  let κ : P.slim.finite_centres.toFinset →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ :=
    fun j => (ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)
  let φ : P.slim.finite_centres.toFinset →
      ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
    fun j => C.laterTransport 2 ∘ A.slimChart j
  let O : P.slim.finite_centres.toFinset → Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
    fun j => markedCondition
      (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ)
  let hO : ∀ j, IsOpen (O j) := fun _ => isOpen_markedCondition _ _ _ _
  have hφs := A.charts.slim_smooth
  have hφ := A.charts.slim_param
  have hκ := A.charts.slim_coord
  have hcov := A.charts.slim_cover
  ⟨continuousLinearIsManifold (C.finalBase 2) κ φ O (11 / 2 * (10 ^ 5 * Δ)) hO hφs hφ hκ hcov,
    contMDiff_subtypeVal_of_continuousLinearChart (C.finalBase 2) κ φ O (11 / 2 * (10 ^ 5 * Δ)) hO hφs hφ hκ hcov,
    fun y => mfderiv_subtypeVal_injective_of_continuousLinearChart (C.finalBase 2) κ φ O (11 / 2 * (10 ^ 5 * Δ))
      hO hφs hφ hκ hcov y⟩

theorem circle_later_embedding (A : SmoothStageBasis C)
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset) {w : BlockSpace
      (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)} (hw : w ∈ C.circlePatch j) :
    C.laterTransport 0 w = (C.laterTransport 0 ∘ A.circleChart j)
        (((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) w) ∧
      C.laterTransport 0 w ∈ C.finalBase 0 ∩ markedCondition
        (gafCircleVector P.toLocalChartAtlas j) (gafCircleMarker P.toLocalChartAtlas j)
        (ρ j.1) 1 ∧
      A.circleChart j (((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
        (C.laterTransport 0 w)) = w := by
  obtain ⟨hb, hcw⟩ := A.charts.circle_patch j w hw
  have hpar := A.charts.circle_param j _ hb
  rw [hcw] at hpar
  refine ⟨by rw [Function.comp_apply, hcw], hpar.1, ?_⟩
  rw [hpar.2, hcw]

end SmoothStageBasis

attribute [local instance] dihedralTinyMetricSpace

theorem smoothStageBases_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithPlanes (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw),
      Nonempty (SmoothStageBasis C.toChain) := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨B⟩, -⟩ := exists_dihedralTiny_stage_bases Kj
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨B.toSmoothStageBasis⟩⟩

end DifferentialGeometry.Geometry.Collapse
