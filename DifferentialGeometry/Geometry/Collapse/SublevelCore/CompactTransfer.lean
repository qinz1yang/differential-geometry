module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphCompactTarget
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem radial_lt_fifth_of_compact_model [CompactSpace N] [Nonempty N] [ConnectedSpace M]
    [T2Space M] (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric I M)
    (j : PartialDiffeomorph I I N M ∞) (hsrc : j.source = univ)
    (hupper : ∀ z (v : TangentSpace I z),
      g.inner (j z) (mfderiv I I (j : N → M) z v) (mfderiv I I (j : N → M) z v) ≤
        4 * h.inner z v v)
    (n : N) {D R e : ℝ} (hR : 0 < R) (hD0 : 0 ≤ D)
    (hD : ∀ x, riemannianEDistOf h n x ≤ ENNReal.ofReal D)
    {η : M → ℝ} (hη : ∀ y, |η y - (riemannianEDistOf g (j n) y).toReal / R| < e)
    (hsmall : 2 * D / R + e < 1 / 5) (y : M) : η y < 1 / 5 := by
  have htgt := DifferentialGeometry.Topology.Manifold.partialDiffeomorph_target_eq_univ_of_compactSpace j hsrc
  obtain ⟨x, -, rfl⟩ : y ∈ j.toPartialEquiv '' j.source := by
    rw [j.toPartialEquiv.image_source_eq_target, htgt]
    exact mem_univ y
  have hd := DifferentialGeometry.Geometry.Metric.Comparison.riemannianEDistOf_map_le_two_mul h g j hsrc hupper n x
  have hle : (riemannianEDistOf g (j n) (j x)).toReal ≤ 2 * D := by
    have h2 : riemannianEDistOf g (j n) (j x) ≤ ENNReal.ofReal (2 * D) := by
      calc riemannianEDistOf g (j n) (j x) ≤ 2 * riemannianEDistOf h n x := hd
        _ ≤ 2 * ENNReal.ofReal D := by gcongr; exact hD x
        _ = ENNReal.ofReal (2 * D) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  have hdiv : (riemannianEDistOf g (j n) (j x)).toReal / R ≤ 2 * D / R :=
    div_le_div_of_nonneg_right hle hR.le
  have habs := (abs_lt.mp (hη (j x))).2
  linarith

theorem exists_scale_two_mul_div_add_lt {D e R₀ : ℝ} (he : e < 1 / 5) :
    ∃ R : ℝ, R₀ < R ∧ 0 < R ∧ 2 * D / R + e < 1 / 5 := by
  set c := 1 / 5 - e with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  refine ⟨max R₀ 0 + 2 * |D| / c + 1, ?_, ?_, ?_⟩
  · have : 0 ≤ 2 * |D| / c := by positivity
    linarith [le_max_left R₀ 0]
  · have : 0 ≤ 2 * |D| / c := by positivity
    linarith [le_max_right R₀ 0]
  · set R := max R₀ 0 + 2 * |D| / c + 1 with hRdef
    have hR0 : 0 < R := by
      have : 0 ≤ 2 * |D| / c := by positivity
      linarith [le_max_right R₀ 0]
    have hgt : 2 * |D| / c < R := by linarith [le_max_right R₀ 0]
    have h1 : 2 * |D| < R * c := (div_lt_iff₀ hc0).mp hgt
    have h2 : 2 * D / R < c := by
      rw [div_lt_iff₀ hR0]
      linarith [le_abs_self D]
    linarith

end Metric

end DifferentialGeometry
