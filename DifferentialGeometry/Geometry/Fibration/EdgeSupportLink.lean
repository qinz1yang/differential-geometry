module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyEdgeApplications
public import DifferentialGeometry.Geometry.Fibration.GlobalBlockMap

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Link

variable {X : Type u} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}
  {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ} {σc μ b s b' s' ε γc βc : ℝ}

theorem EdgeFamily.centre_mem_closure_weak
    (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) {j : X} (hj : j ∈ F.centres) :
    j ∈ closure {y : X | @isEdgePoint.{u, 0} X (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y)))
      y Δ b' s'} := by
  have hc := F.chart_center j hj
  let C := F.chart j hj
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hc' : C.center = j := hc
  have h := C.center_mem
  rw [hc'] at h
  exact h

theorem edge_support_of_link
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΛ : 0 ≤ Λ)
    {j : X} (hj : j ∈ L.edge.centres) {τ : ℝ} (hΔ : 0 < Δ) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hμ : μ ≤ 1 / 10) (Q : X → WithLp 2 (ℝ × ℝ))
    (hQ0 : Q j = 0) (hQnn : ∀ x, 0 ≤ (Q x).snd)
    (hQdist : ∀ x y, (ρ j)⁻¹ * dist x j < 200 * Δ → (ρ j)⁻¹ * dist y j < 200 * Δ →
      |dist (Q x) (Q y) - (ρ j)⁻¹ * dist x y| ≤ τ * Δ)
    (hQlow : ∀ z ∈ closure {y : X | @isEdgePoint.{u, 0} X
        (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ b' s'},
      (ρ j)⁻¹ * dist z j < 120 * Δ → (Q z).snd < Δ / 10)
    (hlink : ∀ x, (ρ j)⁻¹ * dist x j < 100 * Δ → |L.edge.coord j x - (Q x).fst| ≤ Δ / 100) :
    tsupport (L.edge.cutoff j) ⊆ closedBall j (14 * Δ * ρ j) ∧
      closedBall j (14 * Δ * ρ j) ⊆ ball j (20 * Δ * ρ j) ∧
      tsupport (L.edge.cutoff j) ⊆ ball j (100 * Δ * ρ j) := by
  have hrj := hρ j
  have hpE := L.edge.centre_mem_closure_weak hj
  have hpt : ∀ x, L.edge.cutoff j x ≠ 0 → dist x j ≤ 14 * Δ * ρ j := by
    intro x hx
    obtain ⟨-, hball, hcoord, hheight⟩ := L.edge.mem_of_cutoff_ne_zero hΔ hx
    have hrx := hρ x
    have hdxj : dist x j < 100 * Δ * ρ j := by
      rw [inv_mul_lt_iff₀ hrj] at hball
      linarith
    have hρx : ρ x ≤ 101 / 100 * ρ j := by
      have hlip := L.lipschitz_scale.dist_le_mul x j
      rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at hlip
      have h1 : Λ * dist x j ≤ Λ * (100 * Δ * ρ j) := mul_le_mul_of_nonneg_left hdxj.le hΛ
      have h2 : Λ * (100 * Δ * ρ j) ≤ 1 / 100 * ρ j := by nlinarith
      linarith [(abs_le.mp hlip).2]
    have hval := L.edge.smoothing_value j hj x
    have hFx : L.edge.smoothing x < 9 * Δ * ρ x := by
      rwa [div_lt_iff₀ hrx] at hheight
    have hinf : infDist x (closure {y : X | @isEdgePoint.{u, 0} X
        (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ b' s'}) < 46 * Δ / 5 * ρ j := by
      have h9 : 9 * Δ * ρ x ≤ 9 * Δ * (101 / 100 * ρ j) :=
        mul_le_mul_of_nonneg_left hρx (by positivity)
      have hμ' : μ * (Δ * ρ j) ≤ 1 / 10 * (Δ * ρ j) :=
        mul_le_mul_of_nonneg_right hμ (by positivity)
      have := mul_pos hΔ hrj
      linarith [(abs_lt.mp hval).1]
    obtain ⟨z, hz, hxz⟩ := (infDist_lt_iff ⟨j, hpE⟩).mp hinf
    have hk := @edge_support_kernel X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))).toPseudoMetricSpace
      Q (L.edge.coord j) (closure {y : X | @isEdgePoint.{u, 0} X
        (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ b' s'}) j Δ (τ * Δ) hΔ
      (by nlinarith) hQ0 hQnn (fun x hx y hy => hQdist x y hx hy)
      (fun z hz => hQlow z hz.1 hz.2) (fun x hx => hlink x hx) x hball hcoord
      ⟨z, hz, (show (ρ j)⁻¹ * dist x z < 46 * Δ / 5 by
        rw [inv_mul_lt_iff₀ hrj]; linarith)⟩
    have hk' : (ρ j)⁻¹ * dist x j < 14 * Δ := hk
    rw [inv_mul_lt_iff₀ hrj] at hk'
    linarith
  have hS : tsupport (L.edge.cutoff j) ⊆ closedBall j (14 * Δ * ρ j) :=
    closure_minimal (fun x hx => mem_closedBall.mpr (hpt x hx)) isClosed_closedBall
  have hpos := mul_pos hΔ hrj
  have hB : closedBall j (14 * Δ * ρ j) ⊆ ball j (20 * Δ * ρ j) :=
    closedBall_subset_ball (by nlinarith)
  refine ⟨hS, hB, hS.trans (hB.trans (_root_.Metric.ball_subset_ball (by nlinarith)))⟩

end Link

section FamilyE

variable {X : Type u} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}
  {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ} {σc μ b s b' s' ε γc βc Lmax τ : ℝ}

theorem edge_cutoff_tsupport_subset_balls
    (L : LocalChartFamilyE X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) {j : X} (hj : j ∈ L.edge.centres) :
    tsupport (L.edge.cutoff j) ⊆ closedBall j (14 * Δ * ρ j) ∧
      closedBall j (14 * Δ * ρ j) ⊆ ball j (20 * Δ * ρ j) ∧
      tsupport (L.edge.cutoff j) ⊆ ball j (100 * Δ * ρ j) := by
  obtain ⟨Q, h0, hnn, hdist, hlow, hlink⟩ := L.exists_edge_link hΔ hμ (by linarith) hj
  exact edge_support_of_link L.toLocalChartFamily hΛ hj hΔ hτ hΔΛ (by linarith) Q h0 hnn
    hdist hlow hlink

theorem edge_margin_rowE
    (L : LocalChartFamilyE X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) :
    ∀ j ∈ L.edge.centres, tsupport (L.edge.cutoff j) ⊆ ball j (100 * Δ * ρ j) := fun _ hj =>
  (edge_cutoff_tsupport_subset_balls L hΛ hΔ hμ hτ hΔΛ hj).2.2

theorem edge_rowE
    (L : LocalChartFamilyE X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) {j : X} (hj : j ∈ L.edge.centres) {p : X} {R : ℝ}
    (hR : 0 < R) (hbudget : Λ * max R (14 * Δ) ≤ 1 / 4) (hgap : 4 * R < 100 * Δ - 14 * Δ)
    (hmeet : (tsupport (L.edge.cutoff j) ∩ ball p (R * ρ p)).Nonempty) :
    ρ j / ρ p ∈ Icc (1 / 2) 2 ∧ dist j p ≤ (R + 2 * (14 * Δ)) * ρ p ∧
      ball p (R * ρ p) ⊆ ball j ((14 * Δ + 4 * R) * ρ j) ∧
      ball j ((14 * Δ + 4 * R) * ρ j) ⊆ ball j (100 * Δ * ρ j) ∧
      ∀ x ∈ ball p (R * ρ p), (ball j (100 * Δ * ρ j))ᶜ.Nonempty →
        (100 * Δ - 14 * Δ - 4 * R) * ρ j ≤ infDist x (ball j (100 * Δ * ρ j))ᶜ := by
  have hS := (edge_cutoff_tsupport_subset_balls L hΛ hΔ hμ hτ hΔΛ hj).1
  have hS' : tsupport (L.edge.cutoff j) ⊆ closedBall j ((14 * Δ) * ρ j) := by
    rw [show (14 * Δ) * ρ j = 14 * Δ * ρ j by ring]
    exact hS
  exact DifferentialGeometry.Geometry.Fibration.support_scale_buffer_of_lipschitz
    L.lipschitz_scale (hρ p) (hρ j) hR (by linarith) (by rwa [Real.coe_toNNReal _ hΛ]) hgap hS'
    (by rw [show 100 * Δ * ρ j = (100 * Δ) * ρ j by ring]) hmeet

end FamilyE

section CGP01E

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

theorem rowE
    (L : LocalChartFamilyE X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ)
    (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (he : e ≤ 1 / 8) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily Z => ℝ²)) ∞
      (cgpGlobalMap L.toLocalChartFamily Z) :=
  contMDiff_cgpGlobalMap L.toLocalChartFamily Z hΔ he (edge_margin_rowE L hΛ hΔ hμ hτ hΔΛ)

end CGP01E

end DifferentialGeometry.Geometry.Collapse
