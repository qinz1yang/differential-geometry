import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightCircleBinding
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightEdgeBinding
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSlimDifferential
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPacketsBFApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPacketsBFRProducerT3Idx

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem eventually_ratio_succ_le (δ₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, boundaryCounterexampleRatio δ₀ (n + 1) ≤ c := by
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ((hnR.eventually_ge_atTop 1).and (hnR.eventually_ge_atTop (1 / (16 * c)))).mono
    fun n hn => ?_
  have hn1 : 1 ≤ n := by exact_mod_cast hn.1
  exact (boundaryCounterexampleRatio_succ_le δ₀ hn1).trans <|
    boundaryCounterexampleRatio_le_of δ₀ hc hn1 (one_le_sixteen_mul_of_ge hc hn.2)

theorem eventually_ratio_sq_lt {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 1000 * boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 < c := by
  have hd0 : 0 < min 1 (c / 2000) := lt_min one_pos (by positivity)
  refine (eventually_ratio_succ_le δ₀ hd0).mono fun n hn => ?_
  have hd1 : min 1 (c / 2000) ≤ 1 := min_le_left _ _
  have hdc : min 1 (c / 2000) ≤ c / 2000 := min_le_right _ _
  have hr0 : 0 ≤ boundaryCounterexampleRatio δ₀ (n + 1) :=
    (boundaryCounterexampleRatio_pos hδ₀ (Nat.le_add_left 1 n)).le
  have h2 : boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 ≤ min 1 (c / 2000) * (c / 2000) := by
    rw [sq]
    exact mul_le_mul hn (hn.trans hdc) hr0 hd0.le
  have h3 : min 1 (c / 2000) * (c / 2000) ≤ c / 2000 := by
    have := mul_le_mul_of_nonneg_right hd1 (by positivity : (0 : ℝ) ≤ c / 2000)
    linarith
  linarith

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

section ClauseConsumers

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}

theorem abs_mvfderiv_le_of_slim_clause {β₁ Δ σs : ℝ} {K : ℕ} {j : X}
    (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) (hσs : 0 ≤ σs) (hΔ : 0 ≤ Δ) {U : X → ℝ}
    {a θ : ℝ} (ha : a = 1 ∨ a = -1) {x : X} (hx : dist x j < 950000 * Δ * ρ j)
    (hdiff : ∃ θ' < θ, ∀ u : TangentSpace 𝓘(ℝ, E3) x,
      |mvfderiv 𝓘(ℝ, E3) U x u - a * mvfderiv 𝓘(ℝ, E3) c.coord x u| ≤
        θ' * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).inner
          x u u))
    (u : TangentSpace 𝓘(ℝ, E3) x) :
    |mvfderiv 𝓘(ℝ, E3) U x u| ≤ (1 + σs + θ) *
      Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).inner x u u) := by
  obtain ⟨-, hlipc, hdiffc, -⟩ := c.split_test hσs
  have hρj := hρ j
  have hxb : x ∈ ball j (10 ^ 6 * Δ * ρ j) := by
    rw [mem_ball]
    have h1 : 950000 * Δ * ρ j ≤ 10 ^ 6 * Δ * ρ j := by nlinarith only [hΔ, hρj]
    linarith only [hx, h1]
  have ha1 : |a| = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hh : ∀ v : TangentSpace 𝓘(ℝ, E3) x, |a * mvfderiv 𝓘(ℝ, E3) c.coord x v| ≤ (1 + σs) *
      Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρj) 2) g).inner x v v) := by
    intro v
    have h := norm_mvfderiv_le_of_lipschitz_rescale g hmetric isOpen_ball hxb
      (hdiffc x (mem_ball.mp hxb)) (L := 1 + σs) (by linarith only [hσs]) hρj
      (fun y' _ z' _ => by rw [Real.norm_eq_abs]; exact hlipc y' z') v
    rw [Real.norm_eq_abs] at h
    rw [abs_mul, ha1, one_mul]
    exact h
  exact abs_le_of_differential_clause _ _ _ (fun v => Real.sqrt_nonneg _) hdiff hh u

theorem abs_mvfderiv_le_of_edge_clause {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ}
    {U₁ U₂ : Set X} (E : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) {j : X}
    (hj : j ∈ E.centres) (hσc : 0 ≤ σc) (hΔ : 0 ≤ Δ) {U : X → ℝ} {a θ : ℝ}
    (ha : a = 1 ∨ a = -1) {x : X} (hx : dist x j < 20 * Δ * ρ j)
    (hdiff : ∃ θ' < θ, ∀ u : TangentSpace 𝓘(ℝ, E3) x,
      |mvfderiv 𝓘(ℝ, E3) U x u - a * mvfderiv 𝓘(ℝ, E3) (E.coord_BCG1 j hj) x u| ≤
        θ' * Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).inner
          x u u))
    (u : TangentSpace 𝓘(ℝ, E3) x) :
    |mvfderiv 𝓘(ℝ, E3) U x u| ≤ (1 + σc + θ) *
      Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).inner x u u) := by
  obtain ⟨Y, mY, q, f, -, -, hlipc, hdiffc, -⟩ := E.exists_split_test hj hσc
  have hρj := hρ j
  have hxb : x ∈ ball j (100 * Δ * ρ j) := by
    rw [mem_ball]
    have h1 : 20 * Δ * ρ j ≤ 100 * Δ * ρ j := by nlinarith only [hΔ, hρj]
    linarith only [hx, h1]
  have ha1 : |a| = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hh : ∀ v : TangentSpace 𝓘(ℝ, E3) x, |a * mvfderiv 𝓘(ℝ, E3) (E.coord_BCG1 j hj) x v| ≤
      (1 + σc) *
        Real.sqrt ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρj) 2) g).inner x v v) := by
    intro v
    have h := norm_mvfderiv_le_of_lipschitz_rescale g hmetric isOpen_ball hxb
      (hdiffc x (mem_ball.mp hxb)) (L := 1 + σc) (by linarith only [hσc]) hρj
      (fun y' _ z' _ => by rw [Real.norm_eq_abs]; exact hlipc y' z') v
    rw [Real.norm_eq_abs] at h
    rw [abs_mul, ha1, one_mul]
    exact h
  exact abs_le_of_differential_clause _ _ _ (fun v => Real.sqrt_nonneg _) hdiff hh u

end ClauseConsumers

end DifferentialGeometry.Geometry.Collapse
