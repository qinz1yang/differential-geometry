import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
import DifferentialGeometry.Geometry.Comparison.Volume.CompleteSupportMeetingMultiplicitySol

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open _root_.Metric

theorem ratio_mem_Icc {X : Type*} [PseudoMetricSpace X] {ρ : X → ℝ} {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {R C : ℝ}
    (hbudget : (Λ : ℝ) * max R C ≤ 1 / 4) {c p : X} {S : Set X}
    (hS : S ⊆ closedBall c (C * ρ c)) (hmeet : (S ∩ ball p (R * ρ p)).Nonempty) :
    ρ c / ρ p ∈ Icc (1 / 2 : ℝ) 2 := by
  obtain ⟨y, hyS, hyD⟩ := hmeet
  have hyc : dist y c ≤ C * ρ c := mem_closedBall.mp (hS hyS)
  have hyp : dist y p < R * ρ p := mem_ball.mp hyD
  have hd : dist c p ≤ R * ρ p + C * ρ c := by
    have := dist_triangle c y p
    rw [dist_comm c y] at this
    linarith
  have hL : |ρ c - ρ p| ≤ (Λ : ℝ) * dist c p := by
    have := hρ.dist_le_mul c p
    rwa [Real.dist_eq] at this
  have hΛ0 : (0 : ℝ) ≤ Λ := NNReal.coe_nonneg Λ
  have hΛR : (Λ : ℝ) * R ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (le_max_left R C) hΛ0).trans hbudget
  have hΛC : (Λ : ℝ) * C ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (le_max_right R C) hΛ0).trans hbudget
  have hpc := hρpos c
  have hpp := hρpos p
  have hb : (Λ : ℝ) * dist c p ≤ (Λ * R) * ρ p + (Λ * C) * ρ c := by
    have := mul_le_mul_of_nonneg_left hd hΛ0
    linarith
  have h1 : (Λ * R) * ρ p ≤ 1 / 4 * ρ p := mul_le_mul_of_nonneg_right hΛR hpp.le
  have h2 : (Λ * C) * ρ c ≤ 1 / 4 * ρ c := mul_le_mul_of_nonneg_right hΛC hpc.le
  have habs := abs_le.mp (hL.trans hb)
  constructor
  · rw [le_div_iff₀ hpp]
    linarith [habs.1]
  · rw [div_le_iff₀ hpp]
    linarith [habs.2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [SigmaCompactSpace M] [CompleteSpace M]

theorem ncard_supports_meeting_ball_le_and_scale_ratio (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {ι : Type*} (J : Finset ι) (c : ι → M) (S : ι → Set M) {ρ : M → ℝ} {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {R C a κ : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (ha : 0 < a) (hκ : 0 ≤ κ) (hbudget : (Λ : ℝ) * max R C ≤ 1 / 4)
    (hS : ∀ j ∈ J, S j ⊆ closedBall (c j) (C * ρ (c j)))
    (hdisj : (J : Set ι).PairwiseDisjoint fun j => ball (c j) (a * ρ (c j))) (p : M)
    (hRic : ∀ j ∈ J, (S j ∩ ball p (R * ρ p)).Nonempty → ricciBoundedBelowOn (I := I) g
      (ball (c j) (4 * (R + 2 * C + a) * ρ (c j)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((κ / ρ (c j)) ^ 2)))) :
    ({j | j ∈ J ∧ (S j ∩ ball p (R * ρ p)).Nonempty}.ncard : ℝ) ≤
        modelVolume (-(κ ^ 2)) (Module.finrank ℝ E) (4 * (R + 2 * C + a)) /
          modelVolume (-(κ ^ 2)) (Module.finrank ℝ E) a ∧
      ∀ j ∈ J, (S j ∩ ball p (R * ρ p)).Nonempty → ρ (c j) / ρ p ∈ Icc (1 / 2 : ℝ) 2 :=
  ⟨VolumeComparison.ncard_supports_meeting_ball_le_of_complete_ricci_bound g hEnorm J c S hρ hρpos hR hC
      ha hκ hbudget hS hdisj p hRic,
    fun j hj hmeet => ratio_mem_Icc hρ hρpos hbudget (hS j hj) hmeet⟩

theorem row_three (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hdim : Module.finrank ℝ E = 3)
    {ι : Type*} (J : Finset ι) (c : ι → M) (S : ι → Set M) {ρ : M → ℝ} {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {R C a κ : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (ha : 0 < a) (hκ : 0 ≤ κ) (hbudget : (Λ : ℝ) * max R C ≤ 1 / 4)
    (hS : ∀ j ∈ J, S j ⊆ closedBall (c j) (C * ρ (c j)))
    (hdisj : (J : Set ι).PairwiseDisjoint fun j => ball (c j) (a * ρ (c j))) (p : M)
    (hRic : ∀ j ∈ J, (S j ∩ ball p (R * ρ p)).Nonempty → ricciBoundedBelowOn (I := I) g
      (ball (c j) (4 * (R + 2 * C + a) * ρ (c j))) (-2 * κ ^ 2 * (ρ (c j))⁻¹ ^ 2)) :
    ({j | j ∈ J ∧ (S j ∩ ball p (R * ρ p)).Nonempty}.ncard : ℝ) ≤
        modelVolume (-(κ ^ 2)) 3 (4 * (R + 2 * C + a)) / modelVolume (-(κ ^ 2)) 3 a ∧
      ∀ j ∈ J, (S j ∩ ball p (R * ρ p)).Nonempty → ρ (c j) / ρ p ∈ Icc (1 / 2 : ℝ) 2 := by
  have h := ncard_supports_meeting_ball_le_and_scale_ratio g hEnorm J c S hρ hρpos hR hC ha hκ hbudget hS hdisj p (by
    intro j hj hmeet
    have hK : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((κ / ρ (c j)) ^ 2)) =
        -2 * κ ^ 2 * (ρ (c j))⁻¹ ^ 2 := by
      rw [hdim, div_eq_mul_inv]
      push_cast
      ring
    rw [hK]
    exact hRic j hj hmeet)
  rwa [hdim] at h

theorem count_of_sectional (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g)
    {ι : Type*} (J : Finset ι) (c : ι → M) (S : ι → Set M) {ρ : M → ℝ} {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {Δ C₀ Q : ℝ} (hΔ : 1 ≤ Δ) (hC₀ : 0 ≤ C₀)
    (hbudget : (Λ : ℝ) * max 10 (C₀ * Δ) ≤ 1 / 4)
    (hQH : 4 * (10 + 2 * (C₀ * Δ) + Δ / 3) ≤ Q) (hQΔ : Δ ≤ Q)
    (hS : ∀ j ∈ J, S j ⊆ closedBall (c j) (C₀ * Δ * ρ (c j)))
    (hdisj : (J : Set ι).PairwiseDisjoint fun j => ball (c j) (Δ * ρ (c j) / 3)) (p : M)
    (hsec : ∀ j ∈ J, (S j ∩ ball p (10 * ρ p)).Nonempty →
      ∀ y ∈ ball (c j) (Q * ρ (c j)), SectionalBoundedBelowAt (I := I) g y (-(Q * ρ (c j))⁻¹ ^ 2)) :
    ({j | j ∈ J ∧ (S j ∩ ball p (10 * ρ p)).Nonempty}.ncard : ℝ) ≤
      modelVolume (-(1 ^ 2)) (Module.finrank ℝ E) (4 * (10 + 2 * C₀ + 1 / 3)) /
        modelVolume (-(1 ^ 2)) (Module.finrank ℝ E) (1 / 3) := by
  refine VolumeComparison.complete_fixed_test_ball_scaled_card_le g hEnorm J c S hρ hρpos hΔ hC₀ hbudget hS
    hdisj p ?_
  intro j hj hmeet x hx v
  have hrj := hρpos (c j)
  have hΔpos : 0 < Δ := by linarith
  have hsub : ball (c j) (4 * (10 + 2 * (C₀ * Δ) + Δ / 3) * ρ (c j)) ⊆ ball (c j) (Q * ρ (c j)) :=
    _root_.Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hQH hrj.le)
  have hlow := ricci_lower_of_sectionalBoundedBelowAt g x (hsec j hj hmeet x (hsub hx)) v
  have hgv : 0 ≤ (g.inner x v v : ℝ) := by
    by_cases hv : v = 0
    · subst hv
      simp
    · exact (g.pos x v hv).le
  have hcmp : -(1 / (Δ * ρ (c j))) ^ 2 ≤ -(Q * ρ (c j))⁻¹ ^ 2 := by
    rw [one_div, neg_le_neg_iff]
    have hpos : 0 < Δ * ρ (c j) := mul_pos hΔpos hrj
    have hle : Δ * ρ (c j) ≤ Q * ρ (c j) := mul_le_mul_of_nonneg_right hQΔ hrj.le
    exact pow_le_pow_left₀ (inv_nonneg.mpr (mul_pos (hΔpos.trans_le hQΔ) hrj).le)
      (inv_anti₀ hpos hle) 2
  have hn : (0 : ℝ) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * -((1 / (Δ * ρ (c j))) ^ 2) * (g.inner x v v : ℝ)
      ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * -(Q * ρ (c j))⁻¹ ^ 2 * (g.inner x v v : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hgv
        exact mul_le_mul_of_nonneg_left hcmp hn
    _ ≤ _ := hlow

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
