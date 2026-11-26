module

public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBoundScaling
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem SectionalBoundedBelowAt.of_scaleMetric {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {g : SmoothRiemannianMetric I M}
    {x : M} {K c : ℝ} (hc : 0 < c)
    (h : SectionalBoundedBelowAt (DifferentialGeometry.scaleMetric c hc g) x K) :
    SectionalBoundedBelowAt g x (K * c) := by
  have hinv : DifferentialGeometry.scaleMetric c⁻¹ (inv_pos.mpr hc)
      (DifferentialGeometry.scaleMetric c hc g) = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    simp only [scaleMetric_inner, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have h' := h.scaleMetric c⁻¹ (inv_pos.mpr hc)
  rwa [hinv, div_inv_eq_mul] at h'

theorem SectionalBoundedBelowAt.scaleMetric_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {c : ℝ} (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {x : M} {K : ℝ} :
    SectionalBoundedBelowAt (DifferentialGeometry.scaleMetric c hc g) x K ↔
      SectionalBoundedBelowAt g x (K * c) := by
  constructor
  · intro h
    exact SectionalBoundedBelowAt.of_scaleMetric hc h
  · intro h
    have h1 := h.scaleMetric c hc
    rwa [mul_div_cancel_right₀ K hc.ne'] at h1

theorem eventually_sectionalBound_of_sequential_normalized_bound
    {M : ℕ → Type*} [mM : ∀ α, MetricSpace (M α)] [∀ α, ChartedSpace H (M α)]
    [∀ α, IsManifold I ∞ (M α)]
    (g : ∀ α, SmoothRiemannianMetric I (M α)) (ρ : ∀ α, M α → ℝ) (hρ : ∀ α x, 0 < ρ α x)
    (hcurv : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∀ z : ∀ j, M (a j),
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ Hb : ℕ → ℝ, Tendsto Hb atTop atTop ∧ ∀ j,
        ∀ y ∈ @Metric.ball (M (a (k j)))
            ((mM (a (k j))).rescale (ρ (a (k j)) (z (k j)))⁻¹
              (inv_pos.mpr (hρ _ _))).toPseudoMetricSpace (z (k j)) (Hb j),
          SectionalBoundedBelowAt (scaleMetric ((ρ (a (k j)) (z (k j)))⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (hρ _ _)) 2) (g (a (k j)))) y (-((Hb j)⁻¹ ^ 2)))
    (V : ℝ) :
    ∃ α₁ : ℕ, ∀ α, α₁ < α → ∀ p : M α, ∀ s : ℝ, 0 < s → s ≤ V →
      ∀ y ∈ Metric.ball p (400 * (s * ρ α p)),
        SectionalBoundedBelowAt (g α) y (-((1 / 60) ^ 2 * (s * ρ α p)⁻¹ ^ 2)) := by
  by_contra hcon
  push Not at hcon
  have hfreq : ∃ᶠ α in atTop, ∃ p : M α, ∃ s : ℝ, 0 < s ∧ s ≤ V ∧
      ∃ y ∈ Metric.ball p (400 * (s * ρ α p)),
        ¬ SectionalBoundedBelowAt (g α) y (-((1 / 60) ^ 2 * (s * ρ α p)⁻¹ ^ 2)) := by
    rw [Filter.frequently_atTop']
    intro α₁
    obtain ⟨α, hα, hbad⟩ := hcon α₁
    exact ⟨α, hα, hbad⟩
  obtain ⟨a, ha, hbad⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose z s hs hsV y hy hny using hbad
  obtain ⟨k, -, Hb, hHb, hsec⟩ := hcurv a ha.tendsto_atTop z
  obtain ⟨j, hj⟩ := (hHb.eventually_ge_atTop (max (400 * V) (60 * V))).exists
  set c : ℝ := ρ (a (k j)) (z (k j)) with hc
  have hcpos : 0 < c := hρ _ _
  have hsj := hs (k j)
  have hsVj := hsV (k j)
  have h400 : 400 * V ≤ Hb j := (le_max_left _ _).trans hj
  have h60 : 60 * V ≤ Hb j := (le_max_right _ _).trans hj
  have hyb : y (k j) ∈ @Metric.ball (M (a (k j)))
      ((mM (a (k j))).rescale c⁻¹ (inv_pos.mpr hcpos)).toPseudoMetricSpace (z (k j)) (Hb j) := by
    have hyk := hy (k j)
    rw [Metric.mem_ball] at hyk
    change c⁻¹ * dist (y (k j)) (z (k j)) < Hb j
    have : dist (y (k j)) (z (k j)) < 400 * V * c := by nlinarith
    calc c⁻¹ * dist (y (k j)) (z (k j)) < c⁻¹ * (400 * V * c) :=
          mul_lt_mul_of_pos_left this (inv_pos.mpr hcpos)
      _ = 400 * V := by field_simp
      _ ≤ Hb j := h400
  have hb := SectionalBoundedBelowAt.of_scaleMetric _ (hsec j (y (k j)) hyb)
  apply hny (k j)
  refine hb.mono ?_
  have hHpos : 0 < Hb j := by nlinarith
  have hinv : (Hb j)⁻¹ ≤ (60 * s (k j))⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have hsq : (Hb j)⁻¹ ^ 2 ≤ (60 * s (k j))⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hHpos.le) hinv 2
  have hid : (1 / 60) ^ 2 * (s (k j) * c)⁻¹ ^ 2 = (60 * s (k j))⁻¹ ^ 2 * c⁻¹ ^ 2 := by
    rw [mul_inv, mul_inv]; ring
  rw [hid]
  have hc2 : 0 ≤ c⁻¹ ^ 2 := by positivity
  nlinarith

theorem eventually_sectionalBoundedBelowAt_original_scale
    {M : ℕ → Type*} [mM : ∀ α, MetricSpace (M α)] [∀ α, ChartedSpace H (M α)]
    [∀ α, IsManifold I ∞ (M α)]
    (g : ∀ α, SmoothRiemannianMetric I (M α)) (ρ : ∀ α, M α → ℝ) (hρ : ∀ α x, 0 < ρ α x)
    (Hs : ℕ → ℝ) (hHs : Tendsto Hs atTop atTop)
    (hbd : ∀ α (p : M α), ∀ y ∈ @Metric.ball (M α)
        ((mM α).rescale (ρ α p)⁻¹ (inv_pos.mpr (hρ α p))).toPseudoMetricSpace p (Hs α),
      SectionalBoundedBelowAt (scaleMetric ((ρ α p)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ α p)) 2)
        (g α)) y (-((Hs α)⁻¹ ^ 2)))
    (V : ℝ) :
    ∃ α₁ : ℕ, ∀ α, α₁ < α → ∀ p : M α, ∀ s : ℝ, 0 < s → s ≤ V →
      ∀ y ∈ Metric.ball p (400 * (s * ρ α p)),
        SectionalBoundedBelowAt (g α) y (-((1 / 60) ^ 2 * (s * ρ α p)⁻¹ ^ 2)) :=
  eventually_sectionalBound_of_sequential_normalized_bound g ρ hρ
    (fun a ha z => ⟨id, strictMono_id, fun j => Hs (a j), hHs.comp ha,
      fun j y hy => hbd (a j) (z j) y hy⟩) V

end DifferentialGeometry.Geometry.Riemannian
