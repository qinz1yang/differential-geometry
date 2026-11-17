module

public import DifferentialGeometry.Geometry.Fibration.UniformCutoffEstimates
public import DifferentialGeometry.Geometry.Fibration.StageChainLater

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

namespace StageChain

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem stage_neighborhood (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3)
    (ψ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ)
    (f : X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    {O : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))} (hO : IsOpen O)
    (hfO : ∀ p, f p ∈ O) (hψ : ContDiffOn ℝ ∞ ψ O)
    (hloc : ∀ p, f p ∈ tsupport ψ →
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st ∧
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (f p) ∈
          ball ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p))
            (S st * ρ (C.sel st ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
              (cgpGlobalMap P.toLocalChartFamily P.zero p))))) :
    ∃ W : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen W ∧
      range f ⊆ W ∧ W ⊆ O ∧
      ContDiffOn ℝ ∞ (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero st)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero st).starProjection ((C.slot st).map y))
        ψ) W := by
  classical
  have hh : ContDiffOn ℝ ∞ (fun z => (gafStageQ P.toLocalChartFamily P.zero st).starProjection
      ((C.slot st).map ((gafStageQ P.toLocalChartFamily P.zero st).starProjection z)) -
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection z)
      (O ∩ cfsProjectedTube (gafStageQ P.toLocalChartFamily P.zero st).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero)
        {p | (gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st}
        (fun p => S st * ρ (C.sel st ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero p))))) := by
    intro z hz
    obtain ⟨p, hpA, hpz⟩ := hz.2
    have hmap : ContDiffAt ℝ ∞ (C.slot st).map
        ((gafStageQ P.toLocalChartFamily P.zero st).starProjection z) :=
      C.slot_contDiffAt st hpA hpz
    have hπ : ContDiffAt ℝ ∞
        (fun y => (gafStageQ P.toLocalChartFamily P.zero st).starProjection y) z :=
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection.contDiff.contDiffAt
    exact (((gafStageQ P.toLocalChartFamily P.zero st).starProjection.contDiff.contDiffAt.comp z
      (hmap.comp z hπ)).sub hπ).contDiffWithinAt
  obtain ⟨W, hW, hKW, hWO, -, hsmooth, hzero, -⟩ :=
    closedSupport_neighborhood (gafStageQ P.toLocalChartFamily P.zero st).starProjection
      (cgpGlobalMap P.toLocalChartFamily P.zero) f _ _ hO hfO hψ (fun p hp => hloc p hp) hh
  refine ⟨W, hW, hKW, hWO, hsmooth.congr fun z hz => ?_⟩
  unfold Set.piecewise
  split_ifs with hzt
  · rfl
  · rw [adjustmentMap_apply, hzero z hz hzt, zero_smul, add_zero, id]

theorem prior (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ q, ‖C.g₁ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q ∧
      ‖C.g₁ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 3 * S 1 / 10 * ρ q) ∧
    (∀ q, ‖C.g₂ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q ∧
      ‖C.g₂ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 3 * S 2 / 10 * ρ q) ∧
    (∀ (j : P.edge.finite_centres.toFinset) p, P.edge.cutoff j.1 p = 0 →
      |gafEdgeMarker P.toLocalChartFamily P.zero j (C.g₁ p)| ≤ ρ j.1 / 32) ∧
    ∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p = 0 →
      |gafSlimMarker P.toLocalChartFamily P.zero j (C.g₂ p)| ≤ ρ j.1 / 32 := by
  obtain ⟨-, -, -, -, hc₀κ, hc₀s, -, -, -, hc₁κ, hc₁s, -, -, -⟩ := C.numbers
  have k4 := C.stage_error_lt.1
  have k5 := C.stage_error_lt.2.1
  obtain ⟨-, -, hZM₁, hZM₂⟩ := C.prior_contract
  exact ⟨fun q => ⟨(k4 q).le.trans (mul_le_mul_of_nonneg_right hc₀κ (hρ q).le),
      (k4 q).le.trans (mul_le_mul_of_nonneg_right hc₀s (hρ q).le)⟩,
    fun q => ⟨(k5 q).le.trans (mul_le_mul_of_nonneg_right hc₁κ (hρ q).le),
      (k5 q).le.trans (mul_le_mul_of_nonneg_right hc₁s (hρ q).le)⟩, hZM₁, hZM₂⟩

theorem tube (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ p, C.g₁ p ∈ tsupport (gafStageTwoCutoff P.toLocalChartFamily P.zero) →
      (∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 7 * Δ ∧ cgpHeight P.toLocalChartFamily p < 7 * Δ) ∧
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero 1 ∧
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p) ∈ ball ((gafStageQ
          P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero
            p))
        (S 1 * ρ (C.sel 1 ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p))))) ∧
    ∀ p, C.g₂ p ∈ tsupport (gafStageThreeCutoff P.toLocalChartFamily P.zero) →
      (∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
          7 * (10 ^ 5 * Δ)) ∧
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero 2 ∧
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.g₂ p) ∈ ball ((gafStageQ
          P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero
            p))
        (S 2 * ρ (C.sel 2 ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p)))) := by
  have e4 := C.cutoff_bindings.2.1.2.2.2.1
  have s4 := C.cutoff_bindings.2.2.2.2.2.1
  exact ⟨fun p hp => ⟨e4 p hp, (C.stage_input_mem_tube p).2.1 hp⟩,
    fun p hp => ⟨s4 p hp, (C.stage_input_mem_tube p).2.2 hp⟩⟩

theorem smooth (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∃ W : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen W ∧
      range C.g₁ ⊆ W ∧ W ⊆ {z | 0 < gafScaleMarker P.toLocalChartFamily P.zero z} ∧
      ContDiffOn ℝ ∞ C.Ψ₂ W) ∧
    (∃ W : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen W ∧
      range C.g₂ ⊆ W ∧ ContDiffOn ℝ ∞ C.Ψ₃ W) ∧
    ∀ z, (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.Ψ₃ z) =
      C.Ψ₃ ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection z) := by
  have e1 := C.cutoff_bindings.2.1.1
  have e5 := C.cutoff_bindings.2.1.2.2.2.2
  have s1 := C.cutoff_bindings.2.2.1
  have hopen : IsOpen {z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) |
      0 < gafScaleMarker P.toLocalChartFamily P.zero z} :=
    isOpen_lt continuous_const (gafScaleMarker P.toLocalChartFamily P.zero).continuous
  have hscale : ∀ p, C.g₁ p ∈ {z | 0 < gafScaleMarker P.toLocalChartFamily P.zero z} := by
    intro p
    have h := (e5 p 1 (by norm_num)).1
    simpa using h
  obtain ⟨W₂, hW₂, hK₂, hWO₂, hs₂⟩ := C.stage_neighborhood 1 _ C.g₁ hopen hscale e1
    fun p hp => (C.stage_input_mem_tube p).2.1 hp
  obtain ⟨W₃, hW₃, hK₃, -, hs₃⟩ := C.stage_neighborhood 2 _ C.g₂ isOpen_univ
    (fun _ => mem_univ _) s1.contDiffOn fun p hp => (C.stage_input_mem_tube p).2.2 hp
  refine ⟨⟨W₂, hW₂, hK₂, hWO₂, hs₂⟩, ⟨W₃, hW₃, hK₃, hs₃⟩, fun z => ?_⟩
  have h := starProjection_adjustmentMap_of_le
    (Q := gafStageQ P.toLocalChartFamily P.zero 2)
    (P := fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection ((C.slot 2).map y))
    (gafStageQ_two_le_one P)
    (fun z => Submodule.starProjection_apply_mem _ _)
    (gafStageThreeCutoff P.toLocalChartFamily P.zero) z
  have hfun : gafStageThreeCutoff P.toLocalChartFamily P.zero =
      gafStageThreeCutoff P.toLocalChartFamily P.zero ∘
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection :=
    funext fun z => (gafStageThreeCutoff_starProjection P z).symm
  rw [← hfun] at h
  exact h

theorem uniform_cutoff_bounds (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ q, ‖C.g₁ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q ∧
      ‖C.g₁ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 3 * S 1 / 10 * ρ q) ∧
    (∀ q, ‖C.g₂ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q ∧
      ‖C.g₂ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 3 * S 2 / 10 * ρ q) ∧
    (∀ (j : P.edge.finite_centres.toFinset) p, P.edge.cutoff j.1 p = 0 →
      |gafEdgeMarker P.toLocalChartFamily P.zero j (C.g₁ p)| ≤ ρ j.1 / 32) ∧
    (∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p = 0 →
      |gafSlimMarker P.toLocalChartFamily P.zero j (C.g₂ p)| ≤ ρ j.1 / 32) ∧
    (∀ p, (∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 6 * Δ ∧ cgpHeight P.toLocalChartFamily p < 6 * Δ) →
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) (C.g₁ p) = 1) ∧
    (∀ p, (∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) →
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) (C.g₂ p) = 1) ∧
    (∀ p, C.g₁ p ∈ tsupport (gafStageTwoCutoff P.toLocalChartFamily P.zero) →
      (∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 7 * Δ ∧ cgpHeight P.toLocalChartFamily p < 7 * Δ) ∧
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero 1 ∧
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p) ∈ ball ((gafStageQ
          P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero
            p))
        (S 1 * ρ (C.sel 1 ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p))))) ∧
    (∀ p, C.g₂ p ∈ tsupport (gafStageThreeCutoff P.toLocalChartFamily P.zero) →
      (∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
          7 * (10 ^ 5 * Δ)) ∧
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero 2 ∧
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.g₂ p) ∈ ball ((gafStageQ
          P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero
            p))
        (S 2 * ρ (C.sel 2 ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p))))) ∧
    (∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (gafStageTwoCutoff P.toLocalChartFamily P.zero) ((1 - t) • cgpGlobalMap
          P.toLocalChartFamily P.zero p + t • C.g₁ p)‖ ≤ gafCutoffConstant / ρ p ∧
      ‖fderiv ℝ (gafStageThreeCutoff P.toLocalChartFamily P.zero) ((1 - t) • cgpGlobalMap
          P.toLocalChartFamily P.zero p + t • C.g₂ p)‖ ≤ gafCutoffConstant / ρ p) ∧
    (∃ W : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen W ∧
      range C.g₁ ⊆ W ∧ W ⊆ {z | 0 < gafScaleMarker P.toLocalChartFamily P.zero z} ∧
      ContDiffOn ℝ ∞ C.Ψ₂ W) ∧
    (∃ W : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen W ∧
      range C.g₂ ⊆ W ∧ ContDiffOn ℝ ∞ C.Ψ₃ W) ∧
    (∀ z, (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.Ψ₃ z) =
      C.Ψ₃ ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection z)) ∧
    ((5 / 3 * Ξ 1 * S 1 + (1 + Ξ 1) * c 0) * gafCutoffConstant * (gafDerivativeBound + c 0) +
        Ξ 1 * (gafDerivativeBound + c 0) + eg 1 + 2 * c 0) < c 1 ∧
    ((5 / 3 * Ξ 2 * S 2 + (1 + Ξ 2) * c 1) * gafCutoffConstant * (gafDerivativeBound + c 1) +
        Ξ 2 * (gafDerivativeBound + c 1) + eg 2 + 2 * c 1) < c 2 ∧
    gafCutoffConstant = 10 ^ 4 * ((gafMultiplicity : ℝ) + 1) ^ 2 * cgpProfileBound ^ 4 := by
  obtain ⟨-, -, -, -, -, -, -, -, hd₂, -, -, -, -, hd₃⟩ := C.numbers
  have a := C.prior
  have t := C.tube
  have sm := C.smooth
  have e3 := C.cutoff_bindings.2.1.2.2.1
  have e5 := C.cutoff_bindings.2.1.2.2.2.2
  have s3 := C.cutoff_bindings.2.2.2.2.1
  have s5 := C.cutoff_bindings.2.2.2.2.2.2
  exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, e3, s3, t.1, t.2, fun p t ht => ⟨(e5 p t ht).2, s5 p t ht⟩,
    sm.1, sm.2.1, sm.2.2, hd₂, hd₃, rfl⟩

end StageChain

end DifferentialGeometry.Geometry.Collapse
