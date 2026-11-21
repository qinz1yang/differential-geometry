module

public import DifferentialGeometry.Geometry.Comparison.CanonicalGermAngle
public import DifferentialGeometry.Geometry.Comparison.GermAngle
public import DifferentialGeometry.Geometry.Comparison.ModelSide

@[expose] public section

set_option autoImplicit false

open Set Filter Topology Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_uniform_hinge_angle_limit
    {X : Type*} [MetricSpace X] {κ : ℝ} (hκ : 0 ≤ κ) {Ω : Set X}
    (hΩ : IsOpen Ω) (hcomp : fourPointComparison κ Ω) {p : X} (hp : p ∈ Ω) :
    ∃ a : ℝ, 0 < a ∧ ∀ (q : X) (R S : ℝ) (γ β : ℝ → X),
      0 < R → 0 < S → R + S < a → γ R ∈ ball p a →
      (∀ s ∈ Ioc (0 : ℝ) R, dist q (γ s) = s) →
      (∀ t ∈ Ioc (0 : ℝ) S, dist q (β t) = t) →
      (∀ s ∈ Ioc (0 : ℝ) R, ∀ t ∈ Ioc (0 : ℝ) R,
        dist (γ s) (γ t) = |s - t|) →
      (∀ s ∈ Ioc (0 : ℝ) S, ∀ t ∈ Ioc (0 : ℝ) S,
        dist (β s) (β t) = |s - t|) →
      limitingComparisonAngle κ R S γ β ∈ Icc (0 : ℝ) Real.pi ∧
      comparisonAngleNegCurvature κ R S (dist (γ R) (β S)) ≤
        limitingComparisonAngle κ R S γ β ∧
      Tendsto (fun z : ℝ × ℝ => comparisonAngleNegCurvature κ z.1 z.2
        (dist (γ z.1) (β z.2))) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
        (𝓝 (limitingComparisonAngle κ R S γ β)) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ p hp
  refine ⟨ρ / 4, by positivity, ?_⟩
  intro q R S γ β hR hS hsum hend hγrad hβrad hγmin hβmin
  have hend' : dist (γ R) p < ρ / 4 := hend
  have hqdist : dist q p < ρ / 2 := by
    have ht := dist_triangle q (γ R) p
    rw [hγrad R ⟨hR, le_rfl⟩] at ht
    linarith
  have hq : q ∈ Ω := hball (show dist q p < ρ by linarith)
  have hγmem (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) R) : γ s ∈ Ω := by
    apply hball
    change dist (γ s) p < ρ
    have ht := dist_triangle (γ s) q p
    rw [dist_comm (γ s) q, hγrad s hs] at ht
    linarith [hs.2]
  have hβmem (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) S) : β s ∈ Ω := by
    apply hball
    change dist (β s) p < ρ
    have ht := dist_triangle (β s) q p
    rw [dist_comm (β s) q, hβrad s hs] at ht
    linarith [hs.2]
  exact ⟨limitingComparisonAngle_mem_Icc γ β hR hS,
    comparisonAngleNegCurvature_le_limitingComparisonAngle γ β ⟨hR, le_rfl⟩ ⟨hS, le_rfl⟩,
    tendsto_limitingComparisonAngle_of_fourPointComparison hκ hR hS hcomp hq
      hγrad hβrad hγmin hβmin hγmem hβmem⟩

theorem exists_local_comparisonAngle_limit
    {X : Type*} [MetricSpace X] {κ R S : ℝ} (hκ : 0 ≤ κ)
    (hR : 0 < R) (hS : 0 < S) {Ω : Set X}
    (hΩ : IsOpen Ω) (hcomp : fourPointComparison κ Ω) {p : X} (hp : p ∈ Ω)
    {γ β : ℝ → X}
    (hγrad : ∀ s ∈ Ioc (0 : ℝ) R, dist p (γ s) = s)
    (hβrad : ∀ t ∈ Ioc (0 : ℝ) S, dist p (β t) = t)
    (hγmin : ∀ s ∈ Ioc (0 : ℝ) R, ∀ t ∈ Ioc (0 : ℝ) R,
      dist (γ s) (γ t) = |s - t|)
    (hβmin : ∀ s ∈ Ioc (0 : ℝ) S, ∀ t ∈ Ioc (0 : ℝ) S,
      dist (β s) (β t) = |s - t|) :
    ∃ r ∈ Ioc (0 : ℝ) (min R S),
      limitingComparisonAngle κ r r γ β ∈ Icc (0 : ℝ) Real.pi ∧
      Tendsto (fun z : ℝ × ℝ => comparisonAngleNegCurvature κ z.1 z.2
        (dist (γ z.1) (β z.2))) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
        (𝓝 (limitingComparisonAngle κ r r γ β)) := by
  obtain ⟨a, ha, hangle⟩ := exists_uniform_hinge_angle_limit hκ hΩ hcomp hp
  let r := min (min R S) (a / 4)
  have hr : 0 < r := lt_min (lt_min hR hS) (by positivity)
  have hrRS : r ≤ min R S := min_le_left _ _
  have hra : r ≤ a / 4 := min_le_right _ _
  have hsubR : Ioc (0 : ℝ) r ⊆ Ioc (0 : ℝ) R :=
    Ioc_subset_Ioc_right (hrRS.trans (min_le_left _ _))
  have hsubS : Ioc (0 : ℝ) r ⊆ Ioc (0 : ℝ) S :=
    Ioc_subset_Ioc_right (hrRS.trans (min_le_right _ _))
  have hend : γ r ∈ ball p a := by
    rw [mem_ball, dist_comm (γ r) p, hγrad r (hsubR ⟨hr, le_rfl⟩)]
    linarith
  have h := hangle p r r γ β hr hr (by linarith) hend
    (fun s hs => hγrad s (hsubR hs)) (fun t ht => hβrad t (hsubS ht))
    (fun s hs t ht => hγmin s (hsubR hs) t (hsubR ht))
    (fun s hs t ht => hβmin s (hsubS hs) t (hsubS ht))
  exact ⟨r, ⟨hr, hrRS⟩, h.1, h.2.2⟩

theorem tendsto_germComparisonAngle_of_local_fourPointComparison
    {X : Type*} [MetricSpace X] {κ R S : ℝ} (hκ : 0 ≤ κ)
    (hR : 0 < R) (hS : 0 < S) {Ω : Set X}
    (hΩ : IsOpen Ω) (hcomp : fourPointComparison κ Ω) {p : X} (hp : p ∈ Ω)
    {γ β : ℝ → X}
    (hγrad : ∀ s ∈ Ioc (0 : ℝ) R, dist p (γ s) = s)
    (hβrad : ∀ t ∈ Ioc (0 : ℝ) S, dist p (β t) = t)
    (hγmin : ∀ s ∈ Ioc (0 : ℝ) R, ∀ t ∈ Ioc (0 : ℝ) R,
      dist (γ s) (γ t) = |s - t|)
    (hβmin : ∀ s ∈ Ioc (0 : ℝ) S, ∀ t ∈ Ioc (0 : ℝ) S,
      dist (β s) (β t) = |s - t|) :
    Tendsto (fun z : ℝ × ℝ => comparisonAngleNegCurvature κ z.1 z.2
      (dist (γ z.1) (β z.2))) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (germComparisonAngle κ γ β)) := by
  obtain ⟨r, hr, hb, ht⟩ := exists_local_comparisonAngle_limit hκ hR hS hΩ hcomp hp
    hγrad hβrad hγmin hβmin
  rwa [germComparisonAngle_eq_of_tendsto ht]

theorem germComparisonAngle_sum_le_two_pi_of_local_fourPointComparison
    {X : Type*} [MetricSpace X] {ι : Type*} {κ : ℝ} (hκ : 0 ≤ κ)
    {L : ι → ℝ} (hL : ∀ i, 0 < L i) {Ω : Set X}
    (hΩ : IsOpen Ω) (hcomp : fourPointComparison κ Ω) {p : X} (hp : p ∈ Ω)
    {γ : ι → ℝ → X}
    (hrad : ∀ i, ∀ s ∈ Ioc (0 : ℝ) (L i), dist p (γ i s) = s)
    (hmin : ∀ i, ∀ s ∈ Ioc (0 : ℝ) (L i), ∀ t ∈ Ioc (0 : ℝ) (L i),
      dist (γ i s) (γ i t) = |s - t|) (i j k : ι) :
    germComparisonAngle κ (γ i) (γ j) + germComparisonAngle κ (γ j) (γ k) +
      germComparisonAngle κ (γ k) (γ i) ≤ 2 * Real.pi := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ p hp
  let l := fun i => min (L i) (ρ / 2)
  have hl (i : ι) : 0 < l i := lt_min (hL i) (by positivity)
  have hsub (i : ι) : Ioc (0 : ℝ) (l i) ⊆ Ioc (0 : ℝ) (L i) :=
    Ioc_subset_Ioc_right (min_le_left _ _)
  have hrad' (i : ι) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (l i)) :
      dist p (γ i s) = s := hrad i s (hsub i hs)
  have hmin' (i : ι) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (l i))
      (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (l i)) :
      dist (γ i s) (γ i t) = |s - t| := hmin i s (hsub i hs) t (hsub i ht)
  have hmem (i : ι) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (l i)) : γ i s ∈ Ω := by
    apply hball
    rw [mem_ball, dist_comm, hrad' i s hs]
    have hle : l i ≤ ρ / 2 := min_le_right _ _
    linarith [hs.2]
  have heq (i j : ι) : germComparisonAngle κ (γ i) (γ j) =
      limitingComparisonAngle κ (l i) (l j) (γ i) (γ j) :=
    germComparisonAngle_eq_limitingComparisonAngle hκ (hl i) (hl j) hcomp hp
      (hrad' i) (hrad' j) (hmin' i) (hmin' j) (hmem i) (hmem j)
  rw [heq i j, heq j k, heq k i]
  exact limitingComparisonAngle_sum_le_two_pi hκ hl hcomp hp hrad' hmin' hmem i j k

theorem germComparisonAngle_adjacent_sum_le_pi_of_local_fourPointComparison
    {X : Type*} [MetricSpace X] {ι : Type*} {κ : ℝ} (hκ : 0 ≤ κ)
    {L : ι → ℝ} (hL : ∀ i, 0 < L i) {Ω : Set X}
    (hΩ : IsOpen Ω) (hcomp : fourPointComparison κ Ω) {p : X} (hp : p ∈ Ω)
    {γ : ι → ℝ → X}
    (hrad : ∀ i, ∀ s ∈ Ioc (0 : ℝ) (L i), dist p (γ i s) = s)
    (hmin : ∀ i, ∀ s ∈ Ioc (0 : ℝ) (L i), ∀ t ∈ Ioc (0 : ℝ) (L i),
      dist (γ i s) (γ i t) = |s - t|) (i j k : ι)
    (hopp : ∀ s ∈ Ioc (0 : ℝ) (L k), ∀ t ∈ Ioc (0 : ℝ) (L i),
      dist (γ k s) (γ i t) = s + t) :
    germComparisonAngle κ (γ i) (γ j) + germComparisonAngle κ (γ j) (γ k) ≤ Real.pi := by
  have h := germComparisonAngle_sum_le_two_pi_of_local_fourPointComparison
    hκ hL hΩ hcomp hp hrad hmin i j k
  rw [germComparisonAngle_opposite hκ (hL k) (hL i) hopp] at h
  linarith

theorem exists_uniform_hinge_germComparisonAngle_bound
    {X : Type*} [MetricSpace X] {κ : ℝ} (hκ : 0 ≤ κ) {Ω : Set X}
    (hΩ : IsOpen Ω) (hcomp : fourPointComparison κ Ω) {p : X} (hp : p ∈ Ω) :
    ∃ a : ℝ, 0 < a ∧ ∀ (q : X) (R S : ℝ) (γ β : ℝ → X),
      0 < R → 0 < S → R + S < a → γ R ∈ ball p a →
      (∀ s ∈ Ioc (0 : ℝ) R, dist q (γ s) = s) →
      (∀ t ∈ Ioc (0 : ℝ) S, dist q (β t) = t) →
      (∀ s ∈ Ioc (0 : ℝ) R, ∀ t ∈ Ioc (0 : ℝ) R,
        dist (γ s) (γ t) = |s - t|) →
      (∀ s ∈ Ioc (0 : ℝ) S, ∀ t ∈ Ioc (0 : ℝ) S,
        dist (β s) (β t) = |s - t|) →
      comparisonAngleNegCurvature κ R S (dist (γ R) (β S)) ≤
        germComparisonAngle κ γ β := by
  obtain ⟨a, ha, h⟩ := exists_uniform_hinge_angle_limit hκ hΩ hcomp hp
  refine ⟨a, ha, ?_⟩
  intro q R S γ β hR hS hsum hend hγrad hβrad hγmin hβmin
  have ht := h q R S γ β hR hS hsum hend hγrad hβrad hγmin hβmin
  rw [germComparisonAngle_eq_of_tendsto ht.2.2]
  exact ht.2.1

def endpointHingeComparison {X : Type*} [MetricSpace X] (κ : ℝ) (p : X) (r : ℝ) : Prop :=
  ∀ (x : X) (R S : ℝ) (γ β : ℝ → X), 0 < R → 0 < S → R + S < r → γ R = p →
    (∀ s ∈ Ioc (0 : ℝ) R, dist x (γ s) = s) →
    (∀ t ∈ Ioc (0 : ℝ) S, dist x (β t) = t) →
    (∀ s ∈ Ioc (0 : ℝ) R, ∀ t ∈ Ioc (0 : ℝ) R, dist (γ s) (γ t) = |s - t|) →
    (∀ s ∈ Ioc (0 : ℝ) S, ∀ t ∈ Ioc (0 : ℝ) S, dist (β s) (β t) = |s - t|) →
    comparisonAngleNegCurvature κ R S (dist p (β S)) ≤ germComparisonAngle κ γ β

theorem endpointHingeComparison.mono {X : Type*} [MetricSpace X] {κ r s : ℝ} {p : X}
    (h : endpointHingeComparison κ p s) (hrs : r ≤ s) : endpointHingeComparison κ p r := by
  intro x R S γ β hR hS hsum hend hγrad hβrad hγmin hβmin
  exact h x R S γ β hR hS (hsum.trans_le hrs) hend hγrad hβrad hγmin hβmin

theorem exists_uniform_endpointHingeComparison
    {X : Type*} [MetricSpace X] {κ : ℝ} (hκ : 0 ≤ κ) {Ω : Set X}
    (hΩ : IsOpen Ω) (hcomp : fourPointComparison κ Ω) {p : X} (hp : p ∈ Ω) :
    ∃ a : ℝ, 0 < a ∧ ∀ q ∈ ball p a, endpointHingeComparison κ q a := by
  obtain ⟨a, ha, h⟩ := exists_uniform_hinge_germComparisonAngle_bound hκ hΩ hcomp hp
  refine ⟨a, ha, ?_⟩
  intro q hq x R S γ β hR hS hsum hend hγrad hβrad hγmin hβmin
  rw [← hend]
  exact h x R S γ β hR hS hsum (by rwa [hend]) hγrad hβrad hγmin hβmin

theorem endpointHingeComparison.modelSide_ge_dist
    {X : Type*} [MetricSpace X] {κ r R S : ℝ} (hκ : 0 ≤ κ) {p x : X}
    (h : endpointHingeComparison κ p r) {γ β : ℝ → X}
    (hR : 0 < R) (hS : 0 < S) (hsum : R + S < r) (hend : γ R = p)
    (hγrad : ∀ s ∈ Ioc (0 : ℝ) R, dist x (γ s) = s)
    (hβrad : ∀ t ∈ Ioc (0 : ℝ) S, dist x (β t) = t)
    (hγmin : ∀ s ∈ Ioc (0 : ℝ) R, ∀ t ∈ Ioc (0 : ℝ) R,
      dist (γ s) (γ t) = |s - t|)
    (hβmin : ∀ s ∈ Ioc (0 : ℝ) S, ∀ t ∈ Ioc (0 : ℝ) S,
      dist (β s) (β t) = |s - t|) :
    dist p (β S) ≤ modelSideNegCurvature κ R S (germComparisonAngle κ γ β) := by
  have ha : dist x p = R := by simpa only [hend] using hγrad R ⟨hR, le_rfl⟩
  have hb : dist x (β S) = S := hβrad S ⟨hS, le_rfl⟩
  have ht₁ := dist_triangle p x (β S)
  rw [dist_comm p x, ha, hb] at ht₁
  have ht₂ := dist_triangle x p (β S)
  rw [ha, hb] at ht₂
  have ht₃ := dist_triangle x (β S) p
  rw [ha, hb, dist_comm (β S) p] at ht₃
  have heq := modelSideNegCurvature_comparisonAngle hκ hR hS
    (abs_le.mpr ⟨by linarith, by linarith⟩) ht₁
  rw [← heq]
  exact modelSideNegCurvature_mono_angle hκ hR.le hS.le
    (comparisonAngleNegCurvature_mem_Icc _ _ _ _).1
    (germComparisonAngle_mem_Icc _ _ _).2
    (h x R S γ β hR hS hsum hend hγrad hβrad hγmin hβmin)

end DifferentialGeometry.Geometry.Comparison.Toponogov
