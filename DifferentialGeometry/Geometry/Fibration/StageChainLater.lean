module

public import DifferentialGeometry.Geometry.Fibration.StageChainPatches
public import DifferentialGeometry.Geometry.Metric.UniformCutoffConsumer

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem contDiffAt_adjust_of_tube {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : Submodule ℝ H) [Q.HasOrthogonalProjection] (a : H → H)
    (ψ : H → ℝ) {z : H} (hψ : ContDiffAt ℝ ∞ ψ z)
    (ha : z ∈ tsupport ψ → ContDiffAt ℝ ∞ a (Q.starProjection z)) :
    ContDiffAt ℝ ∞ (adjustmentMap Q (fun y => Q.starProjection (a y)) ψ) z := by
  by_cases hz : z ∈ tsupport ψ
  · have hπ : ContDiffAt ℝ ∞ (fun y => Q.starProjection y) z :=
      Q.starProjection.contDiff.contDiffAt
    have hπa : ContDiffAt ℝ ∞ (fun y => Q.starProjection (a (Q.starProjection y))) z :=
      Q.starProjection.contDiff.contDiffAt.comp z ((ha hz).comp z hπ)
    exact contDiffAt_id.add (hψ.smul (hπa.sub hπ))
  · exact contDiffAt_id.congr_of_eventuallyEq (adjustmentMap_eventuallyEq_id Q _ hz)

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

section Tags

variable (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
  T V)

theorem starProjection_apply_of_mem_tags {st : Fin 3} {t : GlobalBlockIndex P.toLocalChartFamily P.zero}
    (ht : t ∈ gafStageTags P.toLocalChartFamily P.zero st)
    (z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection z t = z t := by
  classical
  rw [gafStageQ_starProjection]
  simp only [blockRestrict_apply, ht, ↓reduceIte]

theorem apply_eq_zero_of_mem_stageQ {st : Fin 3} {t : GlobalBlockIndex P.toLocalChartFamily P.zero}
    (ht : t ∉ gafStageTags P.toLocalChartFamily P.zero st)
    {q : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hq : q ∈ gafStageQ P.toLocalChartFamily P.zero st) : q t = 0 := by
  classical
  have h := Submodule.starProjection_eq_self_iff.mpr hq
  rw [gafStageQ_starProjection] at h
  rw [← h]
  simp only [blockRestrict_apply, ht, ↓reduceIte]

theorem gafStageQ_two_le_one :
    gafStageQ P.toLocalChartFamily P.zero 2 ≤ gafStageQ P.toLocalChartFamily P.zero 1 := by
  classical
  intro q hq
  rw [← Submodule.starProjection_eq_self_iff]
  refine PiLp.ext fun t => ?_
  by_cases ht : t ∈ gafStageTags P.toLocalChartFamily P.zero 1
  · exact starProjection_apply_of_mem_tags P ht q
  · have ht3 : t ∉ gafStageTags P.toLocalChartFamily P.zero 2 := by
      intro h3
      apply ht
      change t ∈ cgpEdgeProjectionTags P.toLocalChartFamily P.zero
      change t ∈ cgpSlimProjectionTags P.toLocalChartFamily P.zero at h3
      rw [cgpSlimProjectionTags, Finset.mem_filter] at h3
      rw [cgpEdgeProjectionTags, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases t with t | t | t | t | t <;> simp_all [cgpInEdgeProjectionTags, cgpInSlimProjectionTags]
    rw [apply_eq_zero_of_mem_stageQ P ht3 hq]
    rw [gafStageQ_starProjection]
    simp only [blockRestrict_apply, ht, ↓reduceIte]

theorem gafStageThreeCutoff_starProjection
    (z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
    gafStageThreeCutoff P.toLocalChartFamily P.zero
        ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection z) =
      gafStageThreeCutoff P.toLocalChartFamily P.zero z := by
  have hslim : ∀ j : P.toLocalChartFamily.slim.finite_centres.toFinset,
      (.inr (.inl j) : GlobalBlockIndex P.toLocalChartFamily P.zero) ∈
        gafStageTags P.toLocalChartFamily P.zero 1 := fun j =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have h : gafStageThreeCutoff P.toLocalChartFamily P.zero ∘
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection =
      gafStageThreeCutoff P.toLocalChartFamily P.zero :=
    cfsUniformAxisCutoff_comp_of_factor edgeTransition (10 ^ 5 * Δ)
    (fun j : P.toLocalChartFamily.slim.finite_centres.toFinset => ρ j.1)
    (gafSlimVector P.toLocalChartFamily P.zero) (gafSlimMarker P.toLocalChartFamily P.zero)
    (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
    (fun j z => by
      rw [gafSlimVector, blockVectorCLM_apply, blockVectorCLM_apply,
        starProjection_apply_of_mem_tags P (hslim j)])
    (fun j z => by
      rw [gafSlimMarker, blockMarkerCLM_apply, blockMarkerCLM_apply,
        starProjection_apply_of_mem_tags P (hslim j)])
  exact congrFun h z

end Tags

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

def Ψ₃₂ (C : StageChain P Kj Ξ Γ S eg c cw) :
    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection ((C.slot 2).map y))
    (gafStageThreeCutoff P.toLocalChartFamily P.zero ∘
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection)

theorem Ψ₃₂_eq_Ψ₃ (C : StageChain P Kj Ξ Γ S eg c cw) : C.Ψ₃₂ = C.Ψ₃ := by
  have h : gafStageThreeCutoff P.toLocalChartFamily P.zero ∘
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection =
      gafStageThreeCutoff P.toLocalChartFamily P.zero :=
    funext fun z => gafStageThreeCutoff_starProjection P z
  rw [Ψ₃₂, h]
  rfl

theorem third_stage_factors_through (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ z, gafStageThreeCutoff P.toLocalChartFamily P.zero
        ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection z) =
      gafStageThreeCutoff P.toLocalChartFamily P.zero z) ∧
    ∀ p, (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E p) =
      C.Ψ₃₂ (C.stageMap 1 p) := by
  refine ⟨gafStageThreeCutoff_starProjection P, fun p => ?_⟩
  rw [C.Ψ₃₂_eq_Ψ₃]
  exact stage_two_factor (gafStageQ P.toLocalChartFamily P.zero 1)
    (gafStageQ P.toLocalChartFamily P.zero 2) (gafStageQ_two_le_one P)
    (fun z => Submodule.starProjection_apply_mem _ _) (gafStageThreeCutoff_starProjection P)
    C.g₂ p

def laterTransport (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) :
    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  ![C.Ψ₃ ∘ C.Ψ₂, C.Ψ₃₂, id] st

theorem factor (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) (p : X) :
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) =
      C.laterTransport st (C.stageMap st p) := by
  fin_cases st
  · change (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) =
      C.Ψ₃ (C.Ψ₂ ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.g₁ p)))
    rw [gafStageQ_zero_starProjection, gafStageQ_zero_starProjection]
    rfl
  · exact C.third_stage_factors_through.2 p
  · rfl

theorem theta_retains_circle (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
    gafCircleVector P j (C.laterTransport 0 w) = gafCircleVector P j w ∧
      gafCircleMarker P j (C.laterTransport 0 w) = gafCircleMarker P j w := by
  have hnot : (.inl j : GlobalBlockIndex P.toLocalChartFamily P.zero) ∉
      gafStageTags P.toLocalChartFamily P.zero 1 := by
    intro h
    change (.inl j : GlobalBlockIndex P.toLocalChartFamily P.zero) ∈ cgpEdgeProjectionTags P.toLocalChartFamily P.zero at h
    rw [cgpEdgeProjectionTags, Finset.mem_filter] at h
    exact absurd h.2 (by simp [cgpInEdgeProjectionTags])
  have hb : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (bb : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] F),
      (∀ y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        y (.inl j) = 0 → bb y = 0) →
      bb (C.laterTransport 0 w) = bb w := by
    intro F _ _ bb hbb
    exact theta_one_retains_block (gafStageQ P.toLocalChartFamily P.zero 1)
      (gafStageQ P.toLocalChartFamily P.zero 2) (gafStageQ_two_le_one P)
      (fun z => Submodule.starProjection_apply_mem _ _)
      (fun z => Submodule.starProjection_apply_mem _ _) _ _ bb
      (fun q hq => hbb q (apply_eq_zero_of_mem_stageQ P hnot hq)) w
  refine ⟨hb (gafCircleVector P j) fun y hy => ?_, hb (gafCircleMarker P j) fun y hy => ?_⟩
  · rw [gafCircleVector, blockVectorCLM_apply, hy]
    rfl
  · rw [gafCircleMarker, blockMarkerCLM_apply, hy]
    rfl

theorem theta_retains_edge (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
    gafEdgeVector P.toLocalChartFamily P.zero j (C.laterTransport 1 w) =
        gafEdgeVector P.toLocalChartFamily P.zero j w ∧
      gafEdgeMarker P.toLocalChartFamily P.zero j (C.laterTransport 1 w) =
        gafEdgeMarker P.toLocalChartFamily P.zero j w := by
  have hnot : (.inr (.inr (.inl j)) : GlobalBlockIndex P.toLocalChartFamily P.zero) ∉
      gafStageTags P.toLocalChartFamily P.zero 2 := by
    intro h
    change (.inr (.inr (.inl j)) : GlobalBlockIndex P.toLocalChartFamily P.zero) ∈
      cgpSlimProjectionTags P.toLocalChartFamily P.zero at h
    rw [cgpSlimProjectionTags, Finset.mem_filter] at h
    exact absurd h.2 (by simp [cgpInSlimProjectionTags])
  have hb : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (bb : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] F),
      (∀ y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        y (.inr (.inr (.inl j))) = 0 → bb y = 0) →
      bb (C.laterTransport 1 w) = bb w := by
    intro F _ _ bb hbb
    change bb (C.Ψ₃₂ w) = bb w
    exact adjustmentMap_retains_block (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun z => Submodule.starProjection_apply_mem _ _) _ bb
      (fun q hq => hbb q (apply_eq_zero_of_mem_stageQ P hnot hq)) w
  refine ⟨hb (gafEdgeVector P.toLocalChartFamily P.zero j) fun y hy => ?_,
    hb (gafEdgeMarker P.toLocalChartFamily P.zero j) fun y hy => ?_⟩
  · rw [gafEdgeVector, blockVectorCLM_apply, hy]
    rfl
  · rw [gafEdgeMarker, blockMarkerCLM_apply, hy]
    rfl

theorem slot_contDiffAt (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3)
    {x y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hx : x ∈ gafCloud P.toLocalChartFamily P.zero st) (hy : y ∈ ball x (S st * ρ (C.sel st x))) :
    ContDiffAt ℝ ∞ (C.slot st).map y := by
  have hopen : IsOpen (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st,
      ball x (S st * ρ (C.sel st x))) := isOpen_biUnion fun _ _ => isOpen_ball
  have hmem : y ∈ ⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st, ball x (S st * ρ (C.sel st x)) :=
    mem_iUnion₂.mpr ⟨x, hx, hy⟩
  exact ((C.slot st).smooth y hmem).contDiffAt (hopen.mem_nhds hmem)

theorem contDiffAt_Ψ₂ (C : StageChain P Kj Ξ Γ S eg c cw) (p : X) :
    ContDiffAt ℝ ∞ C.Ψ₂ (C.g₁ p) := by
  have cb := C.cutoff_bindings
  have hscale : 0 < gafScaleMarker P.toLocalChartFamily P.zero (C.g₁ p) := by
    have h := (cb.2.1.2.2.2.2 p 1 (by norm_num)).1
    simpa using h
  have hopen : IsOpen {z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) |
      0 < gafScaleMarker P.toLocalChartFamily P.zero z} :=
    isOpen_lt continuous_const (gafScaleMarker P.toLocalChartFamily P.zero).continuous
  have hψ : ContDiffAt ℝ ∞ (gafStageTwoCutoff P.toLocalChartFamily P.zero) (C.g₁ p) :=
    (cb.2.1.1 _ hscale).contDiffAt (hopen.mem_nhds hscale)
  refine contDiffAt_adjust_of_tube _ _ _ hψ fun hz => ?_
  obtain ⟨hx, hy⟩ := (C.stage_input_mem_tube p).2.1 hz
  exact C.slot_contDiffAt 1 hx hy

theorem contDiffAt_Ψ₃ (C : StageChain P Kj Ξ Γ S eg c cw) (p : X) :
    ContDiffAt ℝ ∞ C.Ψ₃ (C.g₂ p) := by
  have cb := C.cutoff_bindings
  refine contDiffAt_adjust_of_tube _ _ _ cb.2.2.1.contDiffAt fun hz => ?_
  obtain ⟨hx, hy⟩ := (C.stage_input_mem_tube p).2.2 hz
  exact C.slot_contDiffAt 2 hx hy

theorem contDiffAt_theta (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) (p : X) :
    ContDiffAt ℝ ∞ (C.laterTransport st) (C.stageMap st p) := by
  fin_cases st
  · change ContDiffAt ℝ ∞ (C.Ψ₃ ∘ C.Ψ₂)
      ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.g₁ p))
    rw [gafStageQ_zero_starProjection]
    exact (C.contDiffAt_Ψ₃ p).comp (C.g₁ p) (C.contDiffAt_Ψ₂ p)
  · change ContDiffAt ℝ ∞ C.Ψ₃₂
      ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₂ p))
    rw [C.Ψ₃₂_eq_Ψ₃]
    exact contDiffAt_adjustmentMap_starProjection (gafStageQ P.toLocalChartFamily P.zero 1)
      (gafStageQ P.toLocalChartFamily P.zero 2) (gafStageQ_two_le_one P) _
      (gafStageThreeCutoff_starProjection P) (C.contDiffAt_Ψ₃ p)
  · exact contDiffAt_id

def markedBase (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) :
    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  ![⋃ j, C.circlePatch j, ⋃ j, C.edgePatch j, ⋃ j, C.slimPatch j] st

def finalBase (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) :
    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  C.laterTransport st '' C.markedBase st

theorem finalBase_inter_circle (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    C.finalBase 0 ∩ markedCondition (gafCircleVector P j) (gafCircleMarker P j) (ρ j.1) 1 =
      C.laterTransport 0 '' C.circlePatch j := by
  change C.laterTransport 0 '' (⋃ k, markedPatch (C.slot 0).zeroSet
      (gafCircleVector P k) (gafCircleMarker P k) (ρ k.1) 1) ∩
      markedCondition (gafCircleVector P j) (gafCircleMarker P j) (ρ j.1) 1 =
    C.laterTransport 0 '' markedPatch (C.slot 0).zeroSet
      (gafCircleVector P j) (gafCircleMarker P j) (ρ j.1) 1
  exact theta_image_inter_marked (C.slot 0).zeroSet (gafCircleVector P) (gafCircleMarker P)
    (fun k => ρ k.1) (fun _ => 1) (C.laterTransport 0)
    (fun k w _ => C.theta_retains_circle k w) j

theorem finalBase_inter_edge (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) :
    C.finalBase 1 ∩ markedCondition (axisCoordCLM.comp (gafEdgeVector
        P.toLocalChartFamily P.zero j)) (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ =
      C.laterTransport 1 '' C.edgePatch j := by
  change C.laterTransport 1 '' (⋃ k, markedPatch (C.slot 1).zeroSet
      (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero k))
      (gafEdgeMarker P.toLocalChartFamily P.zero k) (ρ k.1) Δ) ∩
      markedCondition (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ =
    C.laterTransport 1 '' markedPatch (C.slot 1).zeroSet
      (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
      (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ
  exact theta_image_inter_marked (C.slot 1).zeroSet
    (fun k => axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero k))
    (gafEdgeMarker P.toLocalChartFamily P.zero) (fun k => ρ k.1) (fun _ => Δ) (C.laterTransport 1)
    (fun k w _ => ⟨by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        (C.theta_retains_edge k w).1], (C.theta_retains_edge k w).2⟩) j

end StageChain

end DifferentialGeometry.Geometry.Collapse
