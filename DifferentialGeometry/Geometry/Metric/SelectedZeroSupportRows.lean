module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import DifferentialGeometry.Geometry.Metric.RadialSupportBuffer
public import DifferentialGeometry.Topology.MetricSpace.ZeroSetSmallCoreCover

@[expose] public section

set_option autoImplicit false

open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.MetricGeometry

variable {X : Type*} [MetricSpace X]

theorem ratio_of_maximal_doubling (Z : Set X) (r ρ : X → ℝ) (hρpos : ∀ x, 0 < ρ x) {T : ℝ}
    (hT : 0 < T) (hlower : ∀ q, T * ρ q ≤ r q) {v : X} (hv : (ball v (r v) ∩ Z).Nonempty)
    (hmax : ∀ q, (ball q (r q) ∩ Z).Nonempty → ball v (r v) ⊆ ball q (r q) → r q ≤ 2 * r v)
    {q : X} (hq : dist v q ≤ 10 * r v) : T / 20 ≤ r v / ρ q := by
  have hrv : 0 < r v := (mul_pos hT (hρpos v)).trans_le (hlower v)
  have h20 := Metric.radius_le_of_maximal_doubling_ball r Z hv hrv hmax hq
  rw [le_div_iff₀ (hρpos q)]
  linarith [hlower q]

theorem of_maximal_doubling {ι : Type*} (Z : Set X) (r ρ : X → ℝ) {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {T : ℝ} (hlower : ∀ q, T * ρ q ≤ r q)
    (z : ι → X) (hZ : ∀ i, (ball (z i) (r (z i)) ∩ Z).Nonempty)
    (hmax : ∀ i q, (ball q (r q) ∩ Z).Nonempty → ball (z i) (r (z i)) ⊆ ball q (r q) →
      r q ≤ 2 * r (z i))
    (S : ι → Set X) {p : X} {L θ : ℝ} (hL : 0 < L) (hθ : θ < 1) (hΛ : L * Λ ≤ 1 / 4)
    (hT : 40 * L < T) (hTθ : 40 * L / (1 - θ) < T)
    (hsupport : ∀ i, S i ⊆ closedBall (z i) (θ * r (z i)))
    (hdisjoint : Pairwise fun i j => Disjoint (ball (z i) (r (z i))) (ball (z j) (r (z j)))) :
    {i | (S i ∩ ball p (L * ρ p)).Nonempty}.Subsingleton := by
  have hT0 : 0 < T := by linarith
  exact subsingleton_zero_supports_meeting_ball hρ hρpos z (fun i => r (z i)) S hL hθ hΛ hT hTθ
    (fun i => hlower (z i))
    (fun i _ hq => ratio_of_maximal_doubling Z r ρ hρpos hT0 hlower (hZ i) (hmax i) hq)
    hsupport hdisjoint

theorem ratio_and_shell_of_maximal_doubling (Z : Set X) (r ρ η : X → ℝ) {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {T : ℝ} (hlower : ∀ q, T * ρ q ≤ r q)
    {z : X} (hZ : (ball z (r z) ∩ Z).Nonempty)
    (hmax : ∀ q, (ball q (r q) ∩ Z).Nonempty → ball z (r z) ⊆ ball q (r q) → r q ≤ 2 * r z)
    {p : X} {L e : ℝ} (hL : 0 < L) (hΛ : L * Λ ≤ 1 / 4) (hT : 1600 * L ≤ T) (he : e < 1 / 40)
    {S : Set X} (herror : ∀ x ∈ S, |η x - dist z x / r z| < e)
    (hvalue : ∀ x ∈ S, η x ∈ Icc (1 / 5) (9 / 10)) (hmeet : (S ∩ ball p (L * ρ p)).Nonempty) :
    T / 20 ≤ r z / ρ p ∧ ∀ x ∈ ball p (L * ρ p), dist z x / r z ∈ Icc (3 / 20) (19 / 20) := by
  have hT0 : 0 < T := by linarith
  exact radial_support_test_ball_buffer hρ (hρpos p) (hρpos z) hL hΛ hT (hlower z) he
    (fun hq => ratio_of_maximal_doubling Z r ρ hρpos hT0 hlower hZ hmax hq) herror hvalue
    hmeet

theorem selected_zero_balls [CompactSpace X] (Z : Set X) (r ρ : X → ℝ) {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {T U : ℝ} (hT : 0 < T) (hTU : T ≤ U)
    (hlower : ∀ q, T * ρ q ≤ r q) (hupper : ∀ q, r q ≤ U * ρ q) :
    ∃ J : Set X, J.Finite ∧ J.PairwiseDisjoint (fun i => ball i (r i)) ∧
      (∀ i ∈ J, (ball i (r i) ∩ Z).Nonempty) ∧ Z ⊆ ⋃ i ∈ J, ball i (5 * r i) ∧
      (∀ (S : X → Set X) (p : X) (L θ : ℝ), 0 < L → θ < 1 → L * Λ ≤ 1 / 4 → 40 * L < T →
        40 * L / (1 - θ) < T → (∀ i ∈ J, S i ⊆ closedBall i (θ * r i)) →
        {i | i ∈ J ∧ (S i ∩ ball p (L * ρ p)).Nonempty}.Subsingleton) ∧
      (∀ (S : X → Set X) (η : X → X → ℝ) (p : X) (L e : ℝ), 0 < L → L * Λ ≤ 1 / 4 →
        1600 * L ≤ T → e < 1 / 40 → ∀ i ∈ J, (∀ x ∈ S i, |η i x - dist i x / r i| < e) →
        (∀ x ∈ S i, η i x ∈ Icc (1 / 5) (9 / 10)) → (S i ∩ ball p (L * ρ p)).Nonempty →
        T / 20 ≤ r i / ρ p ∧ ∀ x ∈ ball p (L * ρ p), dist i x / r i ∈ Icc (3 / 20) (19 / 20)) := by
  obtain ⟨J, hfin, hmaxJ, hdisj, -, hcover, -⟩ :=
    Metric.exists_zero_set_small_core_cover Z r ρ hρ.continuous hρpos hT hTU hlower hupper
  refine ⟨J, hfin, hdisj, fun i hi => (hmaxJ i hi).1, hcover, ?_, ?_⟩
  · intro S p L θ hL hθ hΛ hT40 hTθ hsupport
    have hsub := of_maximal_doubling Z r ρ hρ hρpos hlower (fun i : J => (i : X))
      (fun i => (hmaxJ i i.2).1) (fun i => (hmaxJ i i.2).2) (fun i => S i) (p := p) hL hθ hΛ hT40
      hTθ
      (fun i => hsupport i i.2)
      (fun i j hij => hdisj i.2 j.2 (fun h => hij (Subtype.ext h)))
    intro a ha b hb
    have := @hsub ⟨a, ha.1⟩ ha.2 ⟨b, hb.1⟩ hb.2
    exact congrArg Subtype.val this
  · intro S η p L e hL hΛ hT1600 he i hi herror hvalue hmeet
    exact ratio_and_shell_of_maximal_doubling Z r ρ (η i) hρ hρpos hlower (hmaxJ i hi).1 (hmaxJ i hi).2 hL
      hΛ hT1600 he herror hvalue hmeet

theorem contMDiffOn_of_shell {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} [ChartedSpace H X] {n : WithTop ℕ∞} {z : X} {R : ℝ}
    {f : X → 𝕜} {D : Set X} (hD : ∀ x ∈ D, dist z x / R ∈ Icc (3 / 20) (19 / 20))
    (hsmooth : ContMDiffOn I 𝓘(𝕜, 𝕜) n f {x | 1 / 10 < dist z x / R ∧ dist z x / R < 10}) :
    ContMDiffOn I 𝓘(𝕜, 𝕜) n f D := by
  refine hsmooth.mono fun x hx => ?_
  have h := hD x hx
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem radial_contMDiffOn_test_ball {X : Type*} [MetricSpace X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H X] {n : WithTop ℕ∞}
    (Z : Set X) (r ρ η : X → ℝ) {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {T : ℝ} (hlower : ∀ q, T * ρ q ≤ r q)
    {z : X} (hZ : (ball z (r z) ∩ Z).Nonempty)
    (hmax : ∀ q, (ball q (r q) ∩ Z).Nonempty → ball z (r z) ⊆ ball q (r q) → r q ≤ 2 * r z)
    {p : X} {L e : ℝ} (hL : 0 < L) (hΛ : L * Λ ≤ 1 / 4) (hT : 1600 * L ≤ T) (he : e < 1 / 40)
    {S : Set X} (herror : ∀ x ∈ S, |η x - dist z x / r z| < e)
    (hvalue : ∀ x ∈ S, η x ∈ Icc (1 / 5) (9 / 10)) (hmeet : (S ∩ ball p (L * ρ p)).Nonempty)
    (hsmooth : ContMDiffOn I 𝓘(ℝ, ℝ) n η
      {x | 1 / 10 < dist z x / r z ∧ dist z x / r z < 10}) :
    T / 20 ≤ r z / ρ p ∧ ContMDiffOn I 𝓘(ℝ, ℝ) n η (ball p (L * ρ p)) := by
  obtain ⟨hratio, hshell⟩ := ratio_and_shell_of_maximal_doubling Z r ρ η hρ hρpos hlower hZ hmax hL hΛ hT
    he herror hvalue hmeet
  exact ⟨hratio, contMDiffOn_of_shell hshell hsmooth⟩

theorem selected_points_unit_interval :
    ∃ J : Set (Icc (0 : ℝ) 1), J.Finite ∧
      ∀ p : Icc (0 : ℝ) 1,
        {i | i ∈ J ∧ ({i} ∩ ball p 1 : Set (Icc (0 : ℝ) 1)).Nonempty}.Subsingleton := by
  obtain ⟨J, hfin, -, -, -, hfc09, -⟩ := selected_zero_balls (X := Icc (0 : ℝ) 1)
    univ (fun _ => (2000 : ℝ)) (fun _ => (1 : ℝ)) (Λ := 0) (LipschitzWith.const _)
    (fun _ => one_pos) (T := 2000) (U := 2000) (by norm_num) le_rfl (fun _ => by norm_num)
    (fun _ => by norm_num)
  refine ⟨J, hfin, fun p => ?_⟩
  have h := hfc09 (fun i => {i}) p 1 (1 / 2) one_pos (by norm_num) (by simp) (by norm_num)
    (by norm_num) (fun i _ => by
      rw [singleton_subset_iff]
      exact mem_closedBall_self (by norm_num))
  simpa only [mul_one] using h

end DifferentialGeometry.MetricGeometry
