module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.OfSupplyAgreement

@[expose] public section

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F}

namespace BoundarySupplyCore

theorem rho_le_of_dist_lt (hΛ : 0 ≤ Λ) {C : ℝ} (hΛC : Λ * C ≤ 1 / 2)
    {q a : W.pieceInterior ⊤}
    (h : letI := inducedMetricSpace M.metric
      dist q a < C * Bscale.rho a) :
    Bscale.rho q ≤ 3 / 2 * Bscale.rho a := by
  let _ := inducedMetricSpace M.metric
  have hlip := Bscale.lipschitz q.val a.val
  have hd : riemannianEDistOf g q.val a.val ≤ ENNReal.ofReal (dist q a) := by
    have h1 := riemannianEDistOf_val_le_completion W g M.metric M.inner_le q a
    rwa [inducedMetricSpace_hmetric M.metric q a] at h1
  have h1 : ENNReal.ofReal |Bscale.rho q - Bscale.rho a| ≤
      ENNReal.ofReal (Λ * (C * Bscale.rho a)) := by
    refine hlip.trans ?_
    rw [ENNReal.ofReal_mul hΛ]
    gcongr
    exact hd.trans (ENNReal.ofReal_le_ofReal h.le)
  have hCpos : 0 ≤ C * Bscale.rho a := le_trans dist_nonneg h.le
  have h2 : |Bscale.rho q - Bscale.rho a| ≤ Λ * (C * Bscale.rho a) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have h3 : Λ * (C * Bscale.rho a) ≤ Bscale.rho a / 2 := by
    have := Bscale.rho_pos a
    nlinarith
  have h4 := (abs_le.mp h2).2
  linarith

theorem rho_lt_of_mem_tsupport_block {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    {i : Fin P.cusp.count} {x : W.Carrier}
    (hx : x ∈ tsupport (P.toBoundaryCollar.block i)) : Bscale.rho x < rd := by
  obtain ⟨q, -, hqx, -, hq90⟩ :=
    P.toBoundaryCollar.exists_of_mem_tsupport_block hx
  have hε := P.toBoundaryCollar.tolerance_le_one
  have h96 : q.2.val 0 ≤ 96 := by linarith
  have h := hcusp rd hrd hprem i q h96
  rw [← hqx]
  exact h

end BoundarySupplyCore

theorem baseConstant_le_augmentedConstant (hΔ : 0 < Δ) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) :
    2010000 + 2000000 * Δ ≤ 2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹ := by
  have h1 := inv_pos.mpr hβ1
  have h2 := inv_pos.mpr hb
  have := hΔ.le
  nlinarith

namespace BoundarySupply

theorem abs_sub_proj_le_norm (U : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    |U - (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) v| ≤
      ‖EuclideanSpace.single 0 U - v‖ := by
  have h := PiLp.norm_apply_le (EuclideanSpace.single 0 U - v) 0
  rw [Real.norm_eq_abs] at h
  convert h using 2
  simp

theorem riemannianEDistOf_le_ofReal_dist (q a : W.pieceInterior ⊤) :
    riemannianEDistOf g q.val a.val ≤
      ENNReal.ofReal (letI := inducedMetricSpace M.metric; dist q a) := by
  let _ := inducedMetricSpace M.metric
  have h1 := riemannianEDistOf_val_le_completion W g M.metric M.inner_le q a
  rwa [inducedMetricSpace_hmetric M.metric q a] at h1

end BoundarySupply

namespace BoundaryStageChain

theorem budgets {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
    {bcut bder κ : ℝ} (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) :
    0 ≤ c 0 ∧ c 0 ≤ 1 / 512 ∧ 0 ≤ c 1 ∧ c 1 ≤ 1 / 512 ∧ 0 ≤ c 2 ∧ c 2 ≤ 1 / 512 ∧
      c 0 ≤ 3 * Sg 1 / 10 ∧ c 1 ≤ 3 * Sg 2 / 10 := by
  have hN := C.numbers
  have hv0 : 5 / 3 * Ξ 0 * Sg 0 < c 0 := hN.2.1
  have hc0p : 0 ≤ c 0 := by
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5 / 3) (hN.1 0).1) (hN.1 0).2.1
    linarith
  have hc1p : 0 ≤ c 1 := by
    have h := hN.2.2.2.2.2.2.1
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5 / 3) (hN.1 1).1) (hN.1 1).2.1
    nlinarith [mul_nonneg (hN.1 1).1.le hc0p]
  have hc2p : 0 ≤ c 2 := by
    have h := hN.2.2.2.2.2.2.2.2.2.2.2.1
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5 / 3) (hN.1 2).1) (hN.1 2).2.1
    nlinarith [mul_nonneg (hN.1 2).1.le hc1p]
  exact ⟨hc0p, hN.2.2.1, hc1p, hN.2.2.2.2.2.2.2.1, hc2p, hN.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hN.2.2.2.2.2.1, hN.2.2.2.2.2.2.2.2.2.2.1⟩

theorem c_two_pos {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
    {bcut bder κ : ℝ} (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) : 0 < c 2 := by
  obtain ⟨hj, h0, -, -, -, -, h1, -, -, -, -, h2, -, -⟩ := C.numbers
  obtain ⟨hΞ0, hS0, -⟩ := hj 0
  obtain ⟨hΞ1, hS1, -⟩ := hj 1
  obtain ⟨hΞ2, hS2, -⟩ := hj 2
  have hc0 : 0 < c 0 := lt_of_le_of_lt (by positivity) h0
  have hc1 : 0 < c 1 := by nlinarith
  nlinarith

end BoundaryStageChain

namespace BoundarySupplyCore

def zeroIndex : Type :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  {z : W.pieceInterior ⊤ // z ∈ F.zero.centres}

def edgeSmoothing : W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  F.edgeB.smoothing

end BoundarySupplyCore

namespace BoundaryStageChain

theorem c_pos_mono {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
    {bcut bder κ : ℝ} (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) :
    0 < c 0 ∧ c 0 ≤ c 1 ∧ c 1 ≤ c 2 := by
  obtain ⟨hj, h0, -, -, -, -, h1, -, -, -, -, h2, -, -⟩ := C.numbers
  obtain ⟨hΞ0, hS0, -⟩ := hj 0
  obtain ⟨hΞ1, hS1, -⟩ := hj 1
  obtain ⟨hΞ2, hS2, -⟩ := hj 2
  have hc0 : 0 < c 0 := by
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5 / 3) hΞ0) hS0
    linarith only [this, h0]
  have hc01 : c 0 ≤ c 1 := by
    have h3 := mul_nonneg hΞ1.le hc0.le
    have h4 := (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5 / 3) hΞ1) hS1).le
    linarith only [h1, h3, h4, hc0]
  have hc12 : c 1 ≤ c 2 := by
    have h3 := mul_nonneg hΞ2.le (hc0.trans_le hc01).le
    have h4 := (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5 / 3) hΞ2) hS2).le
    linarith only [h2, h3, h4, hc0, hc01]
  exact ⟨hc0, hc01, hc12⟩

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
