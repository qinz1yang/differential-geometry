module

public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LipschitzSmoothing

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Comparison.Volume

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem eventually_exists_lipschitz_modifiedScale (hdim : Module.finrank ℝ E = 3)
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
    [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {α : ℕ → ℝ} (hα : Tendsto α atTop atTop)
    (hstand : ∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
      curvatureRadius (g i) p)
    {Λ w : ℝ} (hΛ : 0 < Λ) (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, LipschitzWith (Real.toNNReal (Λ / 2)) ρ ∧
      ∀ p : X i, 0 < firstVolumeScale (g i) p w ∧ firstVolumeScale (g i) p w ≤ ρ p ∧
        ρ p ≤ firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) := by
  filter_upwards [eventually_modifiedScale_envelope hdim g hmetric hα hstand hΛ hw hwc]
    with i hi
  set w' := w / (2 * (1 + 2 * Λ⁻¹) ^ 3)
  have hK : ((Real.toNNReal (Λ / 2) : ℝ≥0) : ℝ) = Λ / 2 := Real.coe_toNNReal _ (by positivity)
  have hbdd : ∀ p : X i,
      BddAbove (Set.range fun q => firstVolumeScale (g i) q w - Λ / 2 * dist p q) := by
    intro p
    refine ⟨firstVolumeScale (g i) p w', ?_⟩
    rintro _ ⟨q, rfl⟩
    have h := hi q p
    rwa [dist_comm] at h
  refine ⟨fun p => ⨆ q, (firstVolumeScale (g i) q w - Λ / 2 * dist p q), ?_, fun p => ?_⟩
  · apply LipschitzWith.of_le_add_mul
    intro x y
    have : Nonempty (X i) := ⟨x⟩
    rw [hK]
    apply ciSup_le
    intro q
    have h1 := le_ciSup (hbdd y) q
    have h2 := dist_triangle y x q
    rw [dist_comm y x] at h2
    nlinarith
  · have : Nonempty (X i) := ⟨p⟩
    refine ⟨(firstVolumeScale_spec (g i) hdim p hw hwc).1, ?_, ?_⟩
    · have h := le_ciSup (hbdd p) p
      simpa only [dist_self, mul_zero, sub_zero] using h
    · apply ciSup_le
      intro q
      have h := hi q p
      rwa [dist_comm] at h

section Sequence

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, CompactSpace (X i)]

theorem eventually_exists_smooth_modifiedScale (hdim : Module.finrank ℝ E = 3)
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {α : ℕ → ℝ} (hα : Tendsto α atTop atTop)
    (hstand : ∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
      curvatureRadius (g i) p)
    {Λ w : ℝ} (hΛ : 0 < Λ) (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧
      LipschitzWith (Real.toNNReal Λ) ρ ∧ ∀ p : X i, 0 < ρ p ∧
        firstVolumeScale (g i) p w / 2 < ρ p ∧
        ρ p < 2 * firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) := by
  filter_upwards [eventually_exists_lipschitz_modifiedScale hdim g hmetric hα hstand hΛ hw hwc]
    with i hi
  obtain ⟨f, hf, hbounds⟩ := hi
  rcases isEmpty_or_nonempty (X i) with hX | hX
  · exact ⟨f, fun p => (hX.false p).elim, fun p => (hX.false p).elim,
      fun p => (hX.false p).elim⟩
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuous.continuousOn
  have hm : 0 < f p₀ := (hbounds p₀).1.trans_le (hbounds p₀).2.1
  set η := min (f p₀ / 2) (Λ / 2) / 2 with hηdef
  have hη : 0 < η := by positivity
  have hηm : η < f p₀ / 2 := by
    have := min_le_left (f p₀ / 2) (Λ / 2)
    linarith
  have hηΛ : η < Λ / 2 := by
    have := min_le_right (f p₀ / 2) (Λ / 2)
    linarith
  obtain ⟨ρ, hsmooth, hclose, hlip⟩ :=
    Comparison.DistanceSmoothing.exists_contMDiff_lipschitz_approx (g i) (hmetric i) hf hη
  refine ⟨ρ, hsmooth, hlip.weaken ?_, fun p => ?_⟩
  · have key : Real.toNNReal (Λ / 2) + Real.toNNReal η ≤ Real.toNNReal Λ := by
      rw [← Real.toNNReal_add (by positivity) hη.le]
      exact Real.toNNReal_le_toNNReal (by linarith)
    refine le_trans (le_of_eq ?_) key
    rw [Real.toNNReal_of_nonneg hη.le]
    rfl
  · obtain ⟨hl, hlo, hup⟩ := hbounds p
    have hmin : f p₀ ≤ f p := hp₀ (mem_univ p)
    have hc := abs_lt.mp (hclose p)
    refine ⟨by linarith, by linarith, by linarith⟩

end Sequence

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
