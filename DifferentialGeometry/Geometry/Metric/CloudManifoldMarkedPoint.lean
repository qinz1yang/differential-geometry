module

public import DifferentialGeometry.Geometry.Metric.CloudManifold
public import DifferentialGeometry.Analysis.InnerProductSpace.AffineMarkerSpectralSection

public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.MetricGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem exists_selected_mem_ball {k K : ℕ} {ε cw : ℝ} {S T : Set H} {r : H → ℝ}
    {P : H → Submodule ℝ H} (O : CloudManifold k K ε cw S T r P) {w : H} (hw : w ∈ O.zeroSet) :
    ∃ y ∈ O.I, w ∈ ball y (20 * ε⁻¹ * r y) := by
  obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.mp hw.1
  exact ⟨y, hy, hwy⟩

theorem marker_eq_zero_of_contributors {k K : ℕ} {ε cw : ℝ} {S T : Set H} {r : H → ℝ}
    {P : H → Submodule ℝ H} (O : CloudManifold k K ε cw S T r P) (v : H →L[ℝ] ℝ) {w : H}
    (hw : w ∈ O.zeroSet)
    (h : ∀ i ∈ O.I, w ∈ ball i (80 * ε⁻¹ * r i) →
      v i = 0 ∧ P i ≤ LinearMap.ker (v : H →ₗ[ℝ] ℝ)) :
    v w = 0 := by
  set Kv : Submodule ℝ H := (LinearMap.ker (v : H →ₗ[ℝ] ℝ))ᗮ with hKv
  have hKperp : Kvᗮ = LinearMap.ker (v : H →ₗ[ℝ] ℝ) := by
    rw [hKv, Submodule.orthogonal_orthogonal]
  have hcontrib : ∀ i ∈ O.hI.toFinset, (∃ z ∈ ({w} : Set H), cloudWeight ε r O.hI i z ≠ 0) →
      v i = 0 ∧ P i ≤ LinearMap.ker (v : H →ₗ[ℝ] ℝ) := by
    rintro i hi ⟨z, hz, hne⟩
    rw [mem_singleton_iff] at hz
    subst hz
    have hiI := O.hI.mem_toFinset.mp hi
    exact h i hiI (mem_ball_of_cloudWeight_ne_zero O.eps_pos O.hI (O.radius_pos_I i hiI) hne)
  have hloc := Submodule.affine_marker_weighted_normal_spectral_section O.hI.toFinset {w}
    (cloudWeight ε r O.hI)
    (fun y hy => by
      rw [mem_singleton_iff] at hy
      rw [hy]
      exact sum_cloudWeight_eq_one O.eps_pos O.hI O.radius_pos_I hw.1) P (fun i => i) Kv 0
    (fun i hi hex => by
      rw [Submodule.starProjection_apply_eq_zero_iff, hKperp]
      exact (hcontrib i hi hex).1)
    (fun i hi hex => by
      rw [hKperp]
      exact (hcontrib i hi hex).2) w (mem_singleton w)
  have h0 : Kv.starProjection (cloudSpectralSection ε r P O.hI w) = Kv.starProjection w - 0 := hloc
  rw [hw.2, map_zero, sub_zero] at h0
  have hmem : w ∈ Kvᗮ := (Submodule.starProjection_apply_eq_zero_iff Kv).mp h0.symm
  rw [hKperp] at hmem
  exact hmem

theorem marker_eq_zero_on_zeroSet {k K : ℕ} {ε cw : ℝ} {S T : Set H} {r : H → ℝ}
    {P : H → Submodule ℝ H} (O : CloudManifold k K ε cw S T r P) (v : H →L[ℝ] ℝ)
    (hST : S ⊆ T)
    (hmcb : ∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * ε⁻¹ * max (r y) (r x) → r y ≤ 5 / 3 * r x)
    {τ : ℝ} (hvanish : ∀ i ∈ S, τ < r i → v i = 0 ∧ P i ≤ LinearMap.ker (v : H →ₗ[ℝ] ℝ))
    {y : H} (hy : y ∈ O.I) (hry : 5 / 3 * τ < r y) {w : H} (hw : w ∈ O.zeroSet)
    (hwy : w ∈ ball y (20 * ε⁻¹ * r y)) : v w = 0 := by
  refine marker_eq_zero_of_contributors O v hw fun i hi hwi => hvanish i (O.I_subset hi) ?_
  have hε := O.eps_pos
  have hri := O.radius_pos_I i hi
  have hryp := O.radius_pos_I y hy
  have hdist : dist y i ≤ 128 * ε⁻¹ * max (r y) (r i) := by
    have h1 : dist y i ≤ dist w y + dist w i := by
      have := dist_triangle y w i
      rw [dist_comm y w] at this
      exact this
    have h2 : dist w y < 20 * ε⁻¹ * r y := hwy
    have h3 : dist w i < 80 * ε⁻¹ * r i := hwi
    have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
    have h4 : 20 * ε⁻¹ * r y ≤ 20 * ε⁻¹ * max (r y) (r i) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h5 : 80 * ε⁻¹ * r i ≤ 80 * ε⁻¹ * max (r y) (r i) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have h6 : 0 ≤ ε⁻¹ * max (r y) (r i) := mul_nonneg hεi.le (hri.le.trans (le_max_right _ _))
    nlinarith
  have hcmp := hmcb i (hST (O.I_subset hi)) y (hST (O.I_subset hy)) hdist
  linarith

theorem marker_vector_of_close_block_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R ℓ ζ d vw : ℝ} {η uw : E} (hR : 0 < R) (hℓ : 1 ≤ ℓ)
    (hu : ‖(R * ζ) • η - uw‖ ≤ d) (hv : |R * ζ - vw| ≤ d) (hd : d < R / 1000)
    (hvw : 9 / 10 * R < vw) (huw : ‖uw‖ < 11 / 2 * ℓ * R) :
    899 / 1000 < ζ ∧ ‖η‖ < 31 / 5 * ℓ := by
  have hRζ : 899 / 1000 * R < R * ζ := by
    have := (abs_le.mp hv).1
    linarith
  have hζ : 899 / 1000 < ζ := by nlinarith
  refine ⟨hζ, ?_⟩
  have hRζ0 : 0 < R * ζ := by nlinarith
  have hprod : ‖η‖ * (R * ζ) < 11 / 2 * ℓ * R + R / 1000 := by
    have h1 : ‖(R * ζ) • η‖ ≤ ‖uw‖ + d := by
      have := norm_sub_norm_le ((R * ζ) • η) uw
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRζ0] at h1
    linarith
  by_contra hcon
  have hge : 31 / 5 * ℓ ≤ ‖η‖ := le_of_not_gt hcon
  have h2 : 31 / 5 * ℓ * (899 / 1000 * R) ≤ ‖η‖ * (R * ζ) :=
    mul_le_mul hge hRζ.le (by positivity) (norm_nonneg η)
  nlinarith

end DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.MetricGeometry

theorem _root_.DifferentialGeometry.MetricGeometry.CloudSmoothing.linearMap_eq_zero_on_ball {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k K : ℕ} {ε cw : ℝ} {S T : Set H}
    {r : H → ℝ} {P : H → Submodule ℝ H} (O : CloudManifold k K ε cw S T r P)
    (J : H →L[ℝ] F) (hST : S ⊆ T)
    (hmcb : ∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * ε⁻¹ * max (r y) (r x) → r y ≤ 5 / 3 * r x)
    {τ : ℝ} (hvanish : ∀ i ∈ S, τ < r i → J i = 0 ∧ P i ≤ LinearMap.ker (J : H →ₗ[ℝ] F))
    {y : H} (hy : y ∈ O.I) (hry : 5 / 3 * τ < r y) {w : H} (hw : w ∈ O.zeroSet)
    (hwy : w ∈ Metric.ball y (20 * ε⁻¹ * r y)) : J w = 0 := by
  let v : H →L[ℝ] ℝ := (innerSL ℝ (J w)).comp J
  have h := DifferentialGeometry.MetricGeometry.marker_eq_zero_on_zeroSet O v hST hmcb (τ := τ)
    (fun i hi hri => by
      obtain ⟨h0, hP⟩ := hvanish i hi hri
      refine ⟨by simp [v, h0], fun z hz => ?_⟩
      have hJz : J z = 0 := hP hz
      simp [v, hJz]) hy hry hw hwy
  simp only [v, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
  exact inner_self_eq_zero.mp h

end DifferentialGeometry.MetricGeometry
