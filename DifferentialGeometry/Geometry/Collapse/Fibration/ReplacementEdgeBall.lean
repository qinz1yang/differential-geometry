module

public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeGraphBlocks

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}

theorem EdgeFamily.coord_self (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc)
    {j : X} (hj : j ∈ F.centres) : F.coord j j = 0 := by
  have hc := F.chart_center j hj
  unfold EdgeFamily.coord
  rw [dite_eq_left hj]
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
  have h0 := C.coord_center
  rw [hc'] at h0
  exact h0

theorem edge_ball_bounds
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (hΔ : 0 < Δ) (hσc : σc ≤ 1 / 2) (hμ : μ ≤ 1 / 100) (hΛ : 0 ≤ Λ)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) {j : X} (hj : j ∈ L.edge.centres) {x : X}
    (hx : dist x j < 2 * Δ * ρ j) :
    |L.edge.coord j x| < 31 / 10 * Δ ∧ cgpHeight L x < 31 / 10 * Δ ∧ L.edge.cutoff j x = 1 := by
  have hrj := hρ j
  have hrx := hρ x
  have hD : 0 < Δ * ρ j := mul_pos hΔ hrj
  have hlip := L.edge.coord_lipschitz_max hj x j
  rw [L.edge.coord_self hj, sub_zero] at hlip
  have hmax : max (1 + σc) 0 ≤ 3 / 2 := max_le (by linarith only [hσc]) (by norm_num)
  have hcoord : |L.edge.coord j x| < 31 / 10 * Δ := by
    have h1 : max (1 + σc) 0 / ρ j * dist x j ≤ 3 / 2 / ρ j * dist x j :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmax hrj.le) dist_nonneg
    have h2 : 3 / 2 / ρ j * dist x j < 3 / 2 / ρ j * (2 * Δ * ρ j) :=
      mul_lt_mul_of_pos_left hx (by positivity)
    have h3 : 3 / 2 / ρ j * (2 * Δ * ρ j) = 3 * Δ := by
      field_simp [hrj.ne']
    linarith only [hlip, h1, h2, h3, hΔ]
  have hρx : 99 / 100 * ρ j ≤ ρ x := by
    have h1 := L.lipschitz_scale.dist_le_mul x j
    rw [Real.dist_eq, Real.coe_toNNReal _ hΛ] at h1
    have h2 : Λ * dist x j ≤ Λ * (2 * Δ * ρ j) := mul_le_mul_of_nonneg_left hx.le hΛ
    have h3 : Λ * (2 * Δ * ρ j) ≤ 1 / 5000 * ρ j := by
      have h4 : Δ * Λ ≤ 1 / 10000 := by linarith only [hΔΛ]
      have h5 := mul_le_mul_of_nonneg_right h4 hrj.le
      nlinarith only [h5]
    have h1' : -(Λ * dist x j) ≤ ρ x - ρ j := (abs_le.mp h1).1
    linarith only [h1', h2, h3, hrj]
  have hA := L.edge.centre_mem_closure_weak hj
  have hsm : L.edge.smoothing x < dist x j + μ * (Δ * ρ j) := by
    have h1 := (abs_lt.mp (L.edge.smoothing_value j hj x)).2
    have h2 := infDist_le_dist_of_mem hA (x := x)
    linarith only [h1, h2]
  have hheight : cgpHeight L x < 31 / 10 * Δ := by
    unfold cgpHeight
    rw [div_lt_iff₀ hrx]
    have h1 : μ * (Δ * ρ j) ≤ 1 / 100 * (Δ * ρ j) := mul_le_mul_of_nonneg_right hμ hD.le
    have h2 : 31 / 10 * Δ * (99 / 100 * ρ j) ≤ 31 / 10 * Δ * ρ x :=
      mul_le_mul_of_nonneg_left hρx (by positivity)
    nlinarith only [hsm, hx, h1, h2, hD]
  refine ⟨hcoord, hheight, ?_⟩
  have hx100 : x ∈ ball j (100 * Δ * ρ j) := by
    rw [mem_ball]
    linarith only [hx, hD]
  exact L.edge.cutoff_eq_one_of_le hΔ hj hx100 (by linarith only [hcoord, hΔ])
    (by
      unfold cgpHeight at hheight
      rw [div_le_iff₀ hrx]
      rw [div_lt_iff₀ hrx] at hheight
      have hle0 : 31 / 10 * Δ ≤ 8 * Δ := by linarith only [hΔ]
      have hle : 31 / 10 * Δ * ρ x ≤ 8 * Δ * ρ x :=
        mul_le_mul_of_nonneg_right hle0 hrx.le
      linarith only [hheight, hle])

theorem nonslim_edge_ball
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (hΔ : 0 < Δ) (hσc : σc ≤ 1 / 2) (hμ : μ ≤ 1 / 100) (hΛ : 0 ≤ Λ)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) {x : X} (hx : x ∈ scaledSplittingStratum.{0, 0} ρ hρ β 1)
    (hns : ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) _ x (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)))) :
    ∃ j ∈ L.edge.centres, dist x j < 2 * Δ * ρ j ∧ |L.edge.coord j x| < 31 / 10 * Δ ∧
      cgpHeight L x < 31 / 10 * Δ ∧ L.edge.cutoff j x = 1 := by
  obtain ⟨j, hj, hd⟩ := L.edge.covers_nonslim x hx hns
  exact ⟨j, hj, hd, edge_ball_bounds L hΔ hσc hμ hΛ hΔΛ hj hd⟩

theorem edge_alternative
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (hΔ : 0 < Δ) (hσc : σc ≤ 1 / 2) (hμ : μ ≤ 1 / 100) (hΛ : 0 ≤ Λ)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (x : X) :
    x ∈ scaledSplittingStratum.{0, 0} ρ hρ β 0 ∨
      (∃ j ∈ L.circle.centres, x ∈ ball j (2 * ρ j)) ∨
      (∃ j ∈ L.slim.centres, x ∈ ball j (2 * (Δ * ρ j))) ∨
      ∃ j ∈ L.edge.centres, dist x j < 2 * Δ * ρ j ∧ |L.edge.coord j x| < 31 / 10 * Δ ∧
        cgpHeight L x < 31 / 10 * Δ ∧ L.edge.cutoff j x = 1 := by
  rcases L.exhaustion x with h | h | h | ⟨j, hj, hd⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hj, hd, edge_ball_bounds L hΔ hσc hμ hΛ hΔΛ hj hd⟩))

end DifferentialGeometry.Geometry.Collapse
