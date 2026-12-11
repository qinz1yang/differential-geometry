module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Module
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.L2Product

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Rank

theorem exists_images_of_vertices_with_sources {X : Type*} [MetricSpace X] {W Y : Type*}
    [MetricSpace W] [MetricSpace Y] {n : ℕ} {p : X} {q : Y} {β εm : ℝ} (hβ : β ≤ 3 / 20)
    (f : Approximation.KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), q)) β)
    (π : X → W)
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |dist x y - dist (π x) (π y)| ≤ εm)
    {ι : Type*} (v : ι → EuclideanSpace ℝ (Fin n)) (hv : ∀ i, ‖v i‖ ≤ 5) :
    ∃ z : ι → W, (∀ i, ∃ x ∈ Metric.ball p 6, z i = π x) ∧
      (∀ i j, |dist (z i) (z j) - ‖v i - v j‖| < 5 * β + εm) ∧
      (∀ i, dist (z i) (π p) < ‖v i‖ + 3 * β + εm) := by
  have hβ0 := f.error_pos
  have hinv : (3 / 20 : ℝ)⁻¹ ≤ β⁻¹ := inv_anti₀ hβ0 hβ
  norm_num at hinv
  have hdist : ∀ i j, dist (WithLp.toLp 2 (v i, q)) (WithLp.toLp 2 (v j, q)) = ‖v i - v j‖ := by
    intro i j
    exact ((WithLp.isometry_prodMk_right q).dist_eq (v i) (v j)).trans (dist_eq_norm _ _)
  have hzero : ∀ i, dist (WithLp.toLp 2 (v i, q))
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), q)) = ‖v i‖ := by
    intro i
    exact ((WithLp.isometry_prodMk_right q).dist_eq (v i) 0).trans (dist_zero_right _)
  obtain ⟨x, hx, -, hpair, hrad⟩ := f.witness_error
    (fun i => (WithLp.toLp 2 (v i, q) : WithLp 2 (EuclideanSpace ℝ (Fin n) × Y))) (fun i => by
      rw [hzero]
      linarith [hv i])
  have hxb : ∀ i, x i ∈ Metric.ball p 6 := fun i => by
    have h := hrad i
    simp only [hzero] at h
    rw [Metric.mem_ball]
    linarith [hv i]
  refine ⟨fun i => π (x i), fun i => ⟨x i, hxb i, rfl⟩, fun i j => ?_, fun i => ?_⟩
  · have h1 := hpair i j
    simp only [hdist] at h1
    have h2 := hπ (x i) (hxb i) (x j) (hxb j)
    rw [abs_lt] at h1 ⊢
    rw [abs_le] at h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := hrad i
    simp only [hzero] at h1
    have h2 := hπ (x i) (hxb i) p (Metric.mem_ball_self (by norm_num))
    rw [abs_le] at h2
    linarith [h2.1, h2.2]

section Images

variable {X : Type*} [MetricSpace X]

theorem exists_images_of_vertices {W Y : Type*} [MetricSpace W] [MetricSpace Y] {n : ℕ}
    {p : X} {q : Y} {β εm : ℝ} (hβ : β ≤ 3 / 20)
    (f : Approximation.KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), q)) β)
    (π : X → W)
    (hπ : ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |dist x y - dist (π x) (π y)| ≤ εm)
    {ι : Type*} (v : ι → EuclideanSpace ℝ (Fin n)) (hv : ∀ i, ‖v i‖ ≤ 5) :
    ∃ z : ι → W, (∀ i j, |dist (z i) (z j) - ‖v i - v j‖| < 5 * β + εm) ∧
      (∀ i, dist (z i) (π p) < ‖v i‖ + 3 * β + εm) := by
  obtain ⟨z, -, hz, hzp⟩ := exists_images_of_vertices_with_sources hβ f π hπ v hv
  exact ⟨z, hz, hzp⟩

end Images

section Frames

variable {n : ℕ}

theorem exists_orthonormal_two (hn : 2 ≤ n) :
    ∃ u₀ u₁ : EuclideanSpace ℝ (Fin n), ‖u₀‖ = 1 ∧ ‖u₁‖ = 1 ∧ inner ℝ u₀ u₁ = 0 := by
  refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, EuclideanSpace.single ⟨1, by omega⟩ 1,
    by simp, by simp, ?_⟩
  simp [EuclideanSpace.inner_single_left]

theorem exists_orthonormal_three (hn : 3 ≤ n) :
    ∃ u₀ u₁ u₂ : EuclideanSpace ℝ (Fin n), ‖u₀‖ = 1 ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧
      inner ℝ u₀ u₁ = 0 ∧ inner ℝ u₀ u₂ = 0 ∧ inner ℝ u₁ u₂ = 0 := by
  refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, EuclideanSpace.single ⟨1, by omega⟩ 1,
    EuclideanSpace.single ⟨2, by omega⟩ 1, by simp, by simp, by simp, ?_, ?_, ?_⟩ <;>
    simp [EuclideanSpace.inner_single_left]

theorem norm_sq_comb2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u₀ u₁ : V}
    (h₀ : ‖u₀‖ = 1) (h₁ : ‖u₁‖ = 1) (h₀₁ : inner ℝ u₀ u₁ = 0) (a b : ℝ) :
    ‖a • u₀ + b • u₁‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, h₀, h₁, h₀₁, real_inner_comm u₀ u₁]
  simp only [RCLike.conj_to_real]
  ring

theorem norm_sq_comb3 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u₀ u₁ u₂ : V} (h₀ : ‖u₀‖ = 1) (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1)
    (h₀₁ : inner ℝ u₀ u₁ = 0) (h₀₂ : inner ℝ u₀ u₂ = 0) (h₁₂ : inner ℝ u₁ u₂ = 0) (a b c : ℝ) :
    ‖a • u₀ + b • u₁ + c • u₂‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, h₀, h₁, h₂, h₀₁, h₀₂, h₁₂, real_inner_comm u₀ u₁,
    real_inner_comm u₀ u₂, real_inner_comm u₁ u₂]
  simp only [RCLike.conj_to_real]
  ring

theorem exists_regular_triangle_named (hn : 2 ≤ n) (r : ℝ) :
    ∃ a b c : EuclideanSpace ℝ (Fin n), ‖a‖ ^ 2 = r ^ 2 ∧ ‖b‖ ^ 2 = r ^ 2 ∧ ‖c‖ ^ 2 = r ^ 2 ∧
      ‖a - b‖ ^ 2 = 3 * r ^ 2 ∧ ‖a - c‖ ^ 2 = 3 * r ^ 2 ∧ ‖b - c‖ ^ 2 = 3 * r ^ 2 := by
  obtain ⟨u₀, u₁, h₀, h₁, h₀₁⟩ := DifferentialGeometry.Geometry.Metric.Rank.exists_orthonormal_two hn
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key := DifferentialGeometry.Geometry.Metric.Rank.norm_sq_comb2 h₀ h₁ h₀₁
  have hsub : ∀ a b a' b' : ℝ, a • u₀ + b • u₁ - (a' • u₀ + b' • u₁) =
      (a - a') • u₀ + (b - b') • u₁ := fun a b a' b' => by module
  refine ⟨r • u₀ + (0 : ℝ) • u₁, (-r / 2) • u₀ + (Real.sqrt 3 * r / 2) • u₁,
    (-r / 2) • u₀ + (-(Real.sqrt 3 * r) / 2) • u₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [key]; ring
  · rw [key]; nlinarith [hs]
  · rw [key]; nlinarith [hs]
  · rw [hsub, key]; nlinarith [hs]
  · rw [hsub, key]; nlinarith [hs]
  · rw [hsub, key]; nlinarith [hs]

theorem exists_regular_triangle (hn : 2 ≤ n) (r : ℝ) :
    ∃ v : Fin 3 → EuclideanSpace ℝ (Fin n), (∀ i, ‖v i‖ ^ 2 = r ^ 2) ∧
      ∀ i j, i ≠ j → ‖v i - v j‖ ^ 2 = 3 * r ^ 2 := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := DifferentialGeometry.Geometry.Metric.Rank.exists_regular_triangle_named hn r
  refine ⟨![a, b, c], fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · simpa using ha
    · simpa using hb
    · simpa using hc
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa using hab
    · simpa using hac
    · rw [norm_sub_rev]; simpa using hab
    · exact absurd rfl hij
    · simpa using hbc
    · rw [norm_sub_rev]; simpa using hac
    · rw [norm_sub_rev]; simpa using hbc
    · exact absurd rfl hij

theorem exists_regular_tetrahedron_named (hn : 3 ≤ n) (t : ℝ) :
    ∃ a b c d : EuclideanSpace ℝ (Fin n), ‖a‖ ^ 2 = 3 * t ^ 2 ∧ ‖b‖ ^ 2 = 3 * t ^ 2 ∧
      ‖c‖ ^ 2 = 3 * t ^ 2 ∧ ‖d‖ ^ 2 = 3 * t ^ 2 ∧ ‖a - b‖ ^ 2 = 8 * t ^ 2 ∧
      ‖a - c‖ ^ 2 = 8 * t ^ 2 ∧ ‖a - d‖ ^ 2 = 8 * t ^ 2 ∧ ‖b - c‖ ^ 2 = 8 * t ^ 2 ∧
      ‖b - d‖ ^ 2 = 8 * t ^ 2 ∧ ‖c - d‖ ^ 2 = 8 * t ^ 2 := by
  obtain ⟨u₀, u₁, u₂, h₀, h₁, h₂, h₀₁, h₀₂, h₁₂⟩ := DifferentialGeometry.Geometry.Metric.Rank.exists_orthonormal_three hn
  have key := DifferentialGeometry.Geometry.Metric.Rank.norm_sq_comb3 h₀ h₁ h₂ h₀₁ h₀₂ h₁₂
  have hsub : ∀ a b c a' b' c' : ℝ,
      a • u₀ + b • u₁ + c • u₂ - (a' • u₀ + b' • u₁ + c' • u₂) =
        (a - a') • u₀ + (b - b') • u₁ + (c - c') • u₂ := fun a b c a' b' c' => by module
  refine ⟨t • u₀ + t • u₁ + t • u₂, t • u₀ + (-t) • u₁ + (-t) • u₂,
    (-t) • u₀ + t • u₁ + (-t) • u₂, (-t) • u₀ + (-t) • u₁ + t • u₂,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (rw [key]; ring) | (rw [hsub, key]; ring)

theorem exists_regular_tetrahedron (hn : 3 ≤ n) (t : ℝ) :
    ∃ v : Fin 4 → EuclideanSpace ℝ (Fin n), (∀ i, ‖v i‖ ^ 2 = 3 * t ^ 2) ∧
      ∀ i j, i ≠ j → ‖v i - v j‖ ^ 2 = 8 * t ^ 2 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
    DifferentialGeometry.Geometry.Metric.Rank.exists_regular_tetrahedron_named hn t
  refine ⟨![a, b, c, d], fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · simpa using ha
    · simpa using hb
    · simpa using hc
    · simpa using hd
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simpa using hab | simpa using hac | simpa using had | simpa using hbc
      | simpa using hbd | simpa using hcd
      | (rw [norm_sub_rev]; simpa using hab) | (rw [norm_sub_rev]; simpa using hac)
      | (rw [norm_sub_rev]; simpa using had) | (rw [norm_sub_rev]; simpa using hbc)
      | (rw [norm_sub_rev]; simpa using hbd) | (rw [norm_sub_rev]; simpa using hcd)

end Frames

end DifferentialGeometry.Geometry.Metric.Rank
