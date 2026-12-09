module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Metric.CloudGateTubeRow
public import DifferentialGeometry.Topology.PartitionOfUnity

@[expose] public section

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

section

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
  obtain ⟨G, hG, hgate, hout⟩ := DifferentialGeometry.Topology.exists_continuous_gate (cgpGlobalMap P.toLocalChartFamily P.zero) hF A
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

end

section Cores

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

def circleCore : Set X :=
  {p | ∃ j : L.circle.finite_centres.toFinset, p ∈ ball j.1 (200 * ρ j.1) ∧
    ‖cgpCoord L Z (.inl j) p‖ < 7}

def edgeCore : Set X :=
  {p | ∃ j : L.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
    |L.edge.coord j.1 p| < 7 * Δ ∧ cgpHeight L p < 7 * Δ}

def slimCore : Set X :=
  {p | ∃ j : L.slim.finite_centres.toFinset, p ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) ∧
    |(L.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 7 * (10 ^ 5 * Δ)}

theorem isOpen_circleCore : IsOpen (circleCore L Z) := by
  have h : circleCore L Z = ⋃ j : L.circle.finite_centres.toFinset,
      ball j.1 (200 * ρ j.1) ∩ (cgpCoord L Z (.inl j)) ⁻¹' {y | ‖y‖ < 7} := by
    ext p
    simp [circleCore, mem_iUnion]
  rw [h]
  refine isOpen_iUnion fun j => ?_
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hc : ContinuousOn (cgpCoord L Z (.inl j)) (ball j.1 (200 * ρ j.1)) :=
    (cgpCircleCoord_contMDiffOn L hj).continuousOn
  exact hc.isOpen_inter_preimage isOpen_ball (isOpen_lt continuous_norm continuous_const)

theorem isOpen_edgeCore : IsOpen (edgeCore L) := by
  have h : edgeCore L = ⋃ j : L.edge.finite_centres.toFinset,
      (ball j.1 (100 * Δ * ρ j.1) ∩ (L.edge.coord j.1) ⁻¹' {y | |y| < 7 * Δ}) ∩
        (cgpHeight L) ⁻¹' {y | y < 7 * Δ} := by
    ext p
    simp [edgeCore, mem_iUnion, and_assoc]
  rw [h]
  refine isOpen_iUnion fun j => ?_
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hc : ContinuousOn (L.edge.coord j.1) (ball j.1 (100 * Δ * ρ j.1)) :=
    (L.edge.contMDiffOn_coord hj).continuousOn
  exact (hc.isOpen_inter_preimage isOpen_ball (isOpen_lt continuous_abs continuous_const)).inter
    ((isOpen_lt continuous_id continuous_const).preimage (continuous_cgpHeight L))

theorem isOpen_slimCore : IsOpen (slimCore L) := by
  have h : slimCore L = ⋃ j : L.slim.finite_centres.toFinset,
      ball j.1 (10 ^ 6 * Δ * ρ j.1) ∩
        ((L.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord) ⁻¹'
          {y | |y| < 7 * (10 ^ 5 * Δ)} := by
    ext p
    simp [slimCore, mem_iUnion]
  rw [h]
  refine isOpen_iUnion fun j => ?_
  have hc := (L.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).contMDiffOn_coord.continuousOn
  exact hc.isOpen_inter_preimage isOpen_ball (isOpen_lt continuous_abs continuous_const)

end Cores

namespace StageChain

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem markerLocalitySourceCutoff_maps_near_circleCore (C : StageChain P Kj Ξ Γ S eg c cw) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 3 * S 0 / 10 ∧
      ∀ f : X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        (∀ p, ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ κ * ρ p) →
      ∀ p, f p ∈ tsupport (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1)
          (gafCircleVector P) (gafCircleMarker P)) →
        p ∈ circleCore P.toLocalChartFamily P.zero ∧
        (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (f p) ∈
          ball ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p)) (S 0 * ρ (C.projectionSelector 0 p)) := by
  have hnumbers : (∀ j, 0 < Ξ j ∧ 0 < S j ∧ 128 * (Ξ j)⁻¹ * S j ≤ 1 / 5 ∧ 0 ≤ eg j) ∧
    5 / 3 * Ξ 0 * S 0 < c 0 ∧ c 0 ≤ 1 / 512 ∧
    (5 / 3 * Ξ 0 * S 0 * gafCutoffConstant * gafDerivativeBound +
        Ξ 0 * gafDerivativeBound + eg 0) < c 0 ∧
    c 0 ≤ 4 * gafKappa / 5 ∧ c 0 ≤ 3 * S 1 / 10 ∧
    (c 0 + (5 / 3 * Ξ 1 * S 1 + (1 + Ξ 1) * c 0)) < c 1 ∧ c 1 ≤ 1 / 512 ∧
    ((5 / 3 * Ξ 1 * S 1 + (1 + Ξ 1) * c 0) * gafCutoffConstant * (gafDerivativeBound + c 0) +
        Ξ 1 * (gafDerivativeBound + c 0) + eg 1 + 2 * c 0) < c 1 ∧
    c 1 ≤ 4 * gafKappa / 5 ∧ c 1 ≤ 3 * S 2 / 10 ∧
    (c 1 + (5 / 3 * Ξ 2 * S 2 + (1 + Ξ 2) * c 1)) < c 2 ∧ c 2 ≤ 1 / 512 ∧
    ((5 / 3 * Ξ 2 * S 2 + (1 + Ξ 2) * c 1) * gafCutoffConstant * (gafDerivativeBound + c 1) +
        Ξ 2 * (gafDerivativeBound + c 1) + eg 2 + 2 * c 1) < c 2 :=
    C.casesOn (fun _ _ conditions _ => conditions.numbers)
  have cb := C.cutoff_bindings.1
  obtain ⟨κ, hκ, hκS, hrow⟩ := C.cutoff_gate_stability 0 _ isOpen_univ (fun _ => mem_univ _)
    cb.1.contDiffOn _ (isOpen_circleCore P.toLocalChartFamily P.zero)
    (fun p hp => gafStage_core_zero P.toLocalChartFamily P.zero p hp)
    (fun p hp => by
      obtain ⟨j, hj, hη⟩ := cb.2.2.2.1 p hp
      exact ⟨j, hj, by linarith⟩)
  refine ⟨κ, hκ, hκS, fun f hf p hp => ?_⟩
  obtain ⟨-, hloc, -, -⟩ := hrow f hf
  have hp' : f p ∈ closure (_root_.Function.support (markerLocalitySourceCutoff edgeTransition
      (fun j => ρ j.1) (gafCircleVector P) (gafCircleMarker P)) ∩ univ) := by
    rw [inter_univ]
    exact hp
  obtain ⟨hA, hd, -⟩ := hloc p hp'
  have hr : 0 < S 0 * ρ (C.projectionSelector 0 p) := mul_pos (hnumbers.1 0).2.1 (hρ _)
  refine ⟨hA, ?_⟩
  rw [mem_ball, dist_eq_norm]
  linarith

theorem stageTwoCutoff_maps_near_edgeCore (C : StageChain P Kj Ξ Γ S eg c cw) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 3 * S 1 / 10 ∧
      ∀ f : X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        (∀ p, ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ κ * ρ p) →
      (∀ p, 0 < gafScaleMarker P.toLocalChartFamily P.zero (f p)) ∧
      ∀ p, f p ∈ closure (_root_.Function.support (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∩
          {z | 0 < gafScaleMarker P.toLocalChartFamily P.zero z}) →
        p ∈ edgeCore P.toLocalChartFamily ∧
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (f p) ∈
          ball ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p)) (S 1 * ρ (C.projectionSelector 1 p)) := by
  have hstd : 0 ≤ Λ ∧ 1 ≤ Δ ∧ μ ≤ 1 / 100 ∧ τ ≤ 1 / 100 ∧ 1000000 * Δ * Λ < 1 / 100000 ∧
    4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax ∧ e < 1 / 40 ∧ 1600 * (1000000 * Δ) ≤ T ∧
    0 ≤ σs ∧ σs ≤ 1 / 100 ∧ σc ∈ Icc (0 : ℝ) 1 ∧ γc ∈ Icc (0 : ℝ) 1 ∧ εr ∈ Icc (0 : ℝ) 1 :=
    C.casesOn (fun _ _ conditions _ => conditions.std)
  have hnumbers : (∀ j, 0 < Ξ j ∧ 0 < S j ∧ 128 * (Ξ j)⁻¹ * S j ≤ 1 / 5 ∧ 0 ≤ eg j) ∧
    5 / 3 * Ξ 0 * S 0 < c 0 ∧ c 0 ≤ 1 / 512 ∧
    (5 / 3 * Ξ 0 * S 0 * gafCutoffConstant * gafDerivativeBound +
        Ξ 0 * gafDerivativeBound + eg 0) < c 0 ∧
    c 0 ≤ 4 * gafKappa / 5 ∧ c 0 ≤ 3 * S 1 / 10 ∧
    (c 0 + (5 / 3 * Ξ 1 * S 1 + (1 + Ξ 1) * c 0)) < c 1 ∧ c 1 ≤ 1 / 512 ∧
    ((5 / 3 * Ξ 1 * S 1 + (1 + Ξ 1) * c 0) * gafCutoffConstant * (gafDerivativeBound + c 0) +
        Ξ 1 * (gafDerivativeBound + c 0) + eg 1 + 2 * c 0) < c 1 ∧
    c 1 ≤ 4 * gafKappa / 5 ∧ c 1 ≤ 3 * S 2 / 10 ∧
    (c 1 + (5 / 3 * Ξ 2 * S 2 + (1 + Ξ 2) * c 1)) < c 2 ∧ c 2 ≤ 1 / 512 ∧
    ((5 / 3 * Ξ 2 * S 2 + (1 + Ξ 2) * c 1) * gafCutoffConstant * (gafDerivativeBound + c 1) +
        Ξ 2 * (gafDerivativeBound + c 1) + eg 2 + 2 * c 1) < c 2 :=
    C.casesOn (fun _ _ conditions _ => conditions.numbers)
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, hLmax, he, hT, hσs, hσs1, -⟩ := hstd
  have hopen : IsOpen {z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) |
      0 < gafScaleMarker P.toLocalChartFamily P.zero z} :=
    isOpen_lt continuous_const (gafScaleMarker P.toLocalChartFamily P.zero).continuous
  have hF0 := stageTwo_cutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1
    (cgpGlobalMap P.toLocalChartFamily P.zero)
    (fun p => by
      rw [sub_self, norm_zero]
      exact mul_nonneg (by have := gafKappa_pos; positivity) (hρ p).le)
    (fun j p h0 => by
      rw [(gafEdge_block P.toLocalChartFamily P.zero j p).2, h0, mul_zero, abs_zero]
      exact div_nonneg (hρ _).le (by norm_num))
  obtain ⟨κ, hκ, hκS, hrow⟩ := C.cutoff_gate_stability 1 _ hopen
    (fun p => by
      change 0 < gafScaleMarker P.toLocalChartFamily P.zero _
      rw [gafScaleMarker_globalMap]
      exact hρ p)
    hF0.1 _ (isOpen_edgeCore P.toLocalChartFamily)
    (fun p hp => by
      obtain ⟨j, hj, hη, ht⟩ := hp
      exact gafStage_core_one P.toLocalChartFamily P.zero p
        ⟨j, hj, by rw [norm_planeAxis]; exact hη, ht⟩)
    (fun p hp => hF0.2.2.2.1 p hp)
  refine ⟨κ, hκ, hκS, fun f hf => ?_⟩
  obtain ⟨hfO, hloc, -, -⟩ := hrow f hf
  refine ⟨hfO, fun p hp => ?_⟩
  obtain ⟨hA, hd, -⟩ := hloc p hp
  have hr : 0 < S 1 * ρ (C.projectionSelector 1 p) := mul_pos (hnumbers.1 1).2.1 (hρ _)
  refine ⟨hA, ?_⟩
  rw [mem_ball, dist_eq_norm]
  linarith

theorem stageThreeCutoff_maps_near_slimCore (C : StageChain P Kj Ξ Γ S eg c cw) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 3 * S 2 / 10 ∧
      ∀ f : X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        (∀ p, ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ κ * ρ p) →
      ∀ p, f p ∈ tsupport (gafStageThreeCutoff P.toLocalChartFamily P.zero) →
        p ∈ slimCore P.toLocalChartFamily ∧
        (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (f p) ∈
          ball ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p)) (S 2 * ρ (C.projectionSelector 2 p)) := by
  have hstd : 0 ≤ Λ ∧ 1 ≤ Δ ∧ μ ≤ 1 / 100 ∧ τ ≤ 1 / 100 ∧ 1000000 * Δ * Λ < 1 / 100000 ∧
    4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax ∧ e < 1 / 40 ∧ 1600 * (1000000 * Δ) ≤ T ∧
    0 ≤ σs ∧ σs ≤ 1 / 100 ∧ σc ∈ Icc (0 : ℝ) 1 ∧ γc ∈ Icc (0 : ℝ) 1 ∧ εr ∈ Icc (0 : ℝ) 1 :=
    C.casesOn (fun _ _ conditions _ => conditions.std)
  have hnumbers : (∀ j, 0 < Ξ j ∧ 0 < S j ∧ 128 * (Ξ j)⁻¹ * S j ≤ 1 / 5 ∧ 0 ≤ eg j) ∧
    5 / 3 * Ξ 0 * S 0 < c 0 ∧ c 0 ≤ 1 / 512 ∧
    (5 / 3 * Ξ 0 * S 0 * gafCutoffConstant * gafDerivativeBound +
        Ξ 0 * gafDerivativeBound + eg 0) < c 0 ∧
    c 0 ≤ 4 * gafKappa / 5 ∧ c 0 ≤ 3 * S 1 / 10 ∧
    (c 0 + (5 / 3 * Ξ 1 * S 1 + (1 + Ξ 1) * c 0)) < c 1 ∧ c 1 ≤ 1 / 512 ∧
    ((5 / 3 * Ξ 1 * S 1 + (1 + Ξ 1) * c 0) * gafCutoffConstant * (gafDerivativeBound + c 0) +
        Ξ 1 * (gafDerivativeBound + c 0) + eg 1 + 2 * c 0) < c 1 ∧
    c 1 ≤ 4 * gafKappa / 5 ∧ c 1 ≤ 3 * S 2 / 10 ∧
    (c 1 + (5 / 3 * Ξ 2 * S 2 + (1 + Ξ 2) * c 1)) < c 2 ∧ c 2 ≤ 1 / 512 ∧
    ((5 / 3 * Ξ 2 * S 2 + (1 + Ξ 2) * c 1) * gafCutoffConstant * (gafDerivativeBound + c 1) +
        Ξ 2 * (gafDerivativeBound + c 1) + eg 2 + 2 * c 1) < c 2 :=
    C.casesOn (fun _ _ conditions _ => conditions.numbers)
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, hLmax, he, hT, hσs, hσs1, -⟩ := hstd
  have hF0 := stageThree_cutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1
    (cgpGlobalMap P.toLocalChartFamily P.zero)
    (fun p => by
      rw [sub_self, norm_zero]
      exact mul_nonneg (by have := gafKappa_pos; positivity) (hρ p).le)
    (fun j p h0 => by
      rw [(gafSlim_block P.toLocalChartFamily P.zero j p).2, h0, mul_zero, abs_zero]
      exact div_nonneg (hρ _).le (by norm_num))
  have h6 : (10 : ℝ) ^ 6 = 1000000 := by norm_num
  obtain ⟨κ, hκ, hκS, hrow⟩ := C.cutoff_gate_stability 2 _ isOpen_univ (fun _ => mem_univ _)
    hF0.1.contDiffOn _ (isOpen_slimCore P.toLocalChartFamily)
    (fun p hp => by
      obtain ⟨j, hj, hη⟩ := hp
      rw [h6] at hj
      exact gafStage_core_two P.toLocalChartFamily P.zero p
        ⟨j, hj, by rw [norm_planeAxis]; exact hη⟩)
    (fun p hp => by
      obtain ⟨j, hj, hη⟩ := hF0.2.2.2.1 p hp
      refine ⟨j, ?_, hη⟩
      rw [h6]
      exact hj)
  refine ⟨κ, hκ, hκS, fun f hf p hp => ?_⟩
  obtain ⟨-, hloc, -, -⟩ := hrow f hf
  have hp' : f p ∈ closure (_root_.Function.support (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∩ univ) := by
    rw [inter_univ]
    exact hp
  obtain ⟨hA, hd, -⟩ := hloc p hp'
  have hr : 0 < S 2 * ρ (C.projectionSelector 2 p) := mul_pos (hnumbers.1 2).2.1 (hρ _)
  refine ⟨hA, ?_⟩
  rw [mem_ball, dist_eq_norm]
  linarith

end StageChain

end DifferentialGeometry.Geometry.Collapse
