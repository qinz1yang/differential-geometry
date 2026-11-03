module

public import Mathlib.Topology.UrysohnsLemma
public import DifferentialGeometry.Geometry.Fibration.StageChain
public import DifferentialGeometry.Geometry.Metric.CloudGateTubeRow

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

theorem gate {M H : Type*} [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup H] (F : M → H) (hF : Continuous F) (A : Set M)
    (hA : IsOpen A) (T : Set H) (hT : IsClosed T) (hloc : ∀ p, F p ∈ T → p ∈ A) :
    ∃ G : H → ℝ, Continuous G ∧ T ⊆ {z | (1 / 2 : ℝ) ≤ G z} ∧ ∀ p ∉ A, G (F p) = 0 := by
  have hK : IsClosed (F '' Aᶜ) := (hA.isClosed_compl.isCompact.image hF).isClosed
  have hd : Disjoint (F '' Aᶜ) T := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hpT
    exact hp (hloc p hpT)
  obtain ⟨G, hG0, hG1, -⟩ := exists_continuous_zero_one_of_isClosed hK hT hd
  refine ⟨G, G.continuous, fun z hz => ?_, fun p hp => hG0 ⟨p, hp, rfl⟩⟩
  have h1 : G z = 1 := hG1 hz
  exact (by rw [h1]; norm_num : (1 / 2 : ℝ) ≤ G z)

namespace StageChain

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem continuous_globalMap (C : StageChain P Kj Ξ Γ S eg c cw) :
    Continuous (cgpGlobalMap P.toLocalChartFamily P.zero) := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, -, he, -⟩ := C.std
  have hΔ0 : 0 < Δ := by linarith
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith
  exact (rowE P.toLocalChartFamilyE P.zero hΛ hΔ0 hμ hτ hΔΛ (by linarith)).continuous

open Classical in
def projectionSelector (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) (p : X) : X :=
  if (gafStageQ P.toLocalChartFamily P.zero st).starProjection
      (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st
  then C.sel st ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
    (cgpGlobalMap P.toLocalChartFamily P.zero p)) else p

theorem projectionSelector_preserves_projection (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) (p : X) :
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero (C.projectionSelector st p)) =
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero p) := by
  classical
  unfold projectionSelector
  split_ifs with h
  · rw [gafStageQ_starProjection_globalMap]
    exact C.hsel st _ h
  · rfl

open Classical in
theorem cutoff_gate_stability (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3)
    (ψ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ)
    {O : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))} (hO : IsOpen O)
    (hFO : ∀ p, cgpGlobalMap P.toLocalChartFamily P.zero p ∈ O) (hψ : ContDiffOn ℝ ∞ ψ O)
    (A : Set X) (hA : IsOpen A)
    (hAS : ∀ p ∈ A, (gafStageQ P.toLocalChartFamily P.zero st).starProjection
      (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st)
    (hloc0 : ∀ p, cgpGlobalMap P.toLocalChartFamily P.zero p ∈ tsupport ψ → p ∈ A) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 3 * S st / 10 ∧
      ∀ f : X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        (∀ p, ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ κ * ρ p) →
      (∀ p, f p ∈ O) ∧
      (∀ p, f p ∈ closure (_root_.Function.support ψ ∩ O) → p ∈ A ∧
        ‖(gafStageQ P.toLocalChartFamily P.zero st).starProjection (f p) -
            (gafStageQ P.toLocalChartFamily P.zero st).starProjection
              (cgpGlobalMap P.toLocalChartFamily P.zero p)‖ ≤
          S st * ρ (C.projectionSelector st p) / 2 ∧
        ball ((gafStageQ P.toLocalChartFamily P.zero st).starProjection (f p))
            (S st * ρ (C.projectionSelector st p) / 2) ⊆
          ball ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p)) (S st * ρ (C.projectionSelector st p))) ∧
      range f ∩ (closure (_root_.Function.support ψ ∩ O) ∩ O) ⊆
        cfsProjectedTube (gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero) A (fun p => S st * ρ (C.projectionSelector st p)) ∧
      ∀ k : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        ContDiffOn ℝ ∞ k (O ∩ cfsProjectedTube
          (gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero) A (fun p => S st * ρ (C.projectionSelector st p))) →
        ∃ W : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen W ∧
          range f ⊆ W ∧ W ⊆ O ∧
          closure (_root_.Function.support ψ ∩ W) ∩ W ⊆
            cfsProjectedTube (gafStageQ P.toLocalChartFamily P.zero st).starProjection
              (cgpGlobalMap P.toLocalChartFamily P.zero) A
              (fun p => S st * ρ (C.projectionSelector st p)) ∧
          ContDiffOn ℝ ∞ ((cfsProjectedTube
              (gafStageQ P.toLocalChartFamily P.zero st).starProjection
              (cgpGlobalMap P.toLocalChartFamily P.zero) A
              (fun p => S st * ρ (C.projectionSelector st p))).piecewise
            (fun z => z + ψ z • k z) id) W ∧
          (∀ z ∈ W, z ∉ cfsProjectedTube (gafStageQ P.toLocalChartFamily P.zero st).starProjection
              (cgpGlobalMap P.toLocalChartFamily P.zero) A
              (fun p => S st * ρ (C.projectionSelector st p)) → ψ z = 0) := by
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -, -, -, -, -, -⟩ := C.std
  obtain ⟨hnum, -⟩ := C.numbers
  obtain ⟨-, hsg, -, -⟩ := hnum st
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith
  have hF := C.continuous_globalMap
  have hρc : Continuous ρ := P.lipschitz_scale.continuous
  obtain ⟨G, hG, hgate, hout⟩ := gate (cgpGlobalMap P.toLocalChartFamily P.zero) hF A
    hA (closure (_root_.Function.support ψ ∩ O)) isClosed_closure
    (fun p hp => hloc0 p (closure_mono inter_subset_left hp))
  exact cutoff_gate_tube O hO (cgpGlobalMap P.toLocalChartFamily P.zero) hFO hF ρ hρc hρ A hA G ψ
    hG.continuousOn hψ (fun z hz => hgate hz.1) hout
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection
    (Submodule.starProjection_norm_le _)
    (fun a z => blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) z)
    (fun a => ρ (cgpMarkerCentre P.toLocalChartFamily a)) (fun _ => hρ _)
    (fun a p hp => gafStage_support P.toLocalChartFamily P.zero hΔ hΛ hsmall st a p hp)
    (fun p hp => gafStage_fullS P hΔ hΛ hLΛ st p (hAS p hp)) (C.projectionSelector st)
    (C.projectionSelector_preserves_projection st) hsg

end StageChain

end DifferentialGeometry.Geometry.Collapse
