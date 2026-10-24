import DifferentialGeometry.Geometry.Fibration.StageOneCutoff

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem one_sub_two_mul_le_cfsRamp_of_one_sub_le {d s : ℝ} (hd : 0 ≤ d) (hs : 1 - d ≤ s) :
    1 - 2 * cgpProfileBound * d ≤ cfsRamp lc87EdgeTransition (1 / 2) 1 s := by
  have hP := cgpProfileBound_spec.1
  by_cases hs1 : 1 ≤ s
  · rw [cfsRamp_eq_one (fun y hy => lc87EdgeTransition_eq_one hy) (by norm_num) hs1]
    nlinarith
  · have h := abs_cfsRamp_sub_le lc87EdgeTransition_contDiff abs_deriv_lc87EdgeTransition_le_cgp
      (by norm_num : (1 / 2 : ℝ) < 1) s 1
    rw [cfsRamp_eq_one (fun y hy => lc87EdgeTransition_eq_one hy) (by norm_num) le_rfl] at h
    have habs : |s - 1| = 1 - s := by
      rw [abs_of_neg (by linarith)]
      ring
    rw [habs] at h
    have h2 : cgpProfileBound / (1 - 1 / 2) * (1 - s) ≤ 2 * cgpProfileBound * d := by
      have : cgpProfileBound / (1 - 1 / 2) = 2 * cgpProfileBound := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 := (abs_le.mp h).1
    linarith

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}

theorem le_cgpEdgeSum (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (hΔ : 0 < Δ) (i : L.edge.finite_centres.toFinset) (p : X) :
    L.edge.cutoff i.1 p ≤ cgpEdgeSum L p := by
  unfold cgpEdgeSum
  exact Finset.single_le_sum (f := fun j : L.edge.finite_centres.toFinset => L.edge.cutoff j.1 p)
    (fun j _ => (cgpEdgeCutoff_mem_Icc L hΔ j.1 p).1) (Finset.mem_univ i)

theorem edgeMarker_lower_bound_of_cutoff (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (hΔ : 0 < Δ) (i : L.edge.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball i.1 (100 * Δ * ρ i.1)) (hη : |L.edge.coord i.1 p| < 8 * Δ) {d : ℝ}
    (hd : 0 ≤ d) (hdP : 2 * cgpProfileBound * d < 1) (hζ : 1 - d < L.edge.cutoff i.1 p) :
    cgpHeight L p < 9 * Δ ∧
      1 - 2 * cgpProfileBound * d ≤ cfsRamp lc87EdgeTransition (1 / 2) 1 (cgpEdgeSum L p) ∧
      1 - (1 + 2 * cgpProfileBound) * d <
        (1 - cfsRamp lc87EdgeTransition 8 9 (cgpHeight L p / Δ)) *
          cfsRamp lc87EdgeTransition (1 / 2) 1 (cgpEdgeSum L p) ∧
      (3 / 10 * Δ ≤ cgpHeight L p → cgpEdgeMarker L p =
        (1 - cfsRamp lc87EdgeTransition 8 9 (cgpHeight L p / Δ)) *
          cfsRamp lc87EdgeTransition (1 / 2) 1 (cgpEdgeSum L p)) := by
  have hP := cgpProfileBound_spec.1
  have hi := (Set.Finite.mem_toFinset _).mp i.2
  have hid := edge_identity L hi hp hη hΔ
  rw [hid] at hζ
  set G := 1 - cfsRamp lc87EdgeTransition 8 9 (cgpHeight L p / Δ) with hG
  set Z₀ := cfsRamp lc87EdgeTransition (1 / 2) 1 (cgpEdgeSum L p) with hZ
  have hsum : 1 - d ≤ cgpEdgeSum L p := by
    have h := le_cgpEdgeSum L hΔ i p
    rw [hid] at h
    linarith
  have hZ₀ : 1 - 2 * cgpProfileBound * d ≤ Z₀ := one_sub_two_mul_le_cfsRamp_of_one_sub_le hd hsum
  have hd1 : d < 1 / 2 := by nlinarith
  have ht : cgpHeight L p < 9 * Δ := by
    by_contra hcon
    have h9 : 9 ≤ cgpHeight L p / Δ := by
      rw [le_div_iff₀ hΔ]
      linarith
    have h1 : cfsRamp lc87EdgeTransition 8 9 (cgpHeight L p / Δ) = 1 :=
      cfsRamp_eq_one (fun y hy => lc87EdgeTransition_eq_one hy) (by norm_num) h9
    rw [hG, h1] at hζ
    linarith
  refine ⟨ht, hZ₀, ?_, fun h3 => ?_⟩
  · have hZpos : 0 < Z₀ := by linarith
    calc 1 - (1 + 2 * cgpProfileBound) * d ≤ (1 - d) * (1 - 2 * cgpProfileBound * d) := by
          nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * cgpProfileBound) hd) hd]
      _ ≤ (1 - d) * Z₀ := mul_le_mul_of_nonneg_left hZ₀ (by linarith)
      _ < G * Z₀ := mul_lt_mul_of_pos_right hζ hZpos
  · have hu : 3 / 10 ≤ cgpHeight L p / Δ := by
      rw [le_div_iff₀ hΔ]
      linarith
    rw [cgpEdgeMarker, cgpEdgeH_eq_of_le hu]

end DifferentialGeometry.Geometry.Collapse
