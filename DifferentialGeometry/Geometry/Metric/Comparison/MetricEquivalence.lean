module

public import DifferentialGeometry.Geometry.Metric.Comparison.CompactLowerBound
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [CompactSpace Q] [T2Space Q]

theorem lipschitz_iff_of_compact_riemannianMetric (g h : SmoothRiemannianMetric I Q)
    {X : Type*} [PseudoEMetricSpace X] (γ : X → Q) :
    (∃ L : ℝ≥0, ∀ x y,
      riemannianEDistOf g (γ x) (γ y) ≤ (L : ℝ≥0∞) * edist x y) ↔
    (∃ L : ℝ≥0, ∀ x y,
      riemannianEDistOf h (γ x) (γ y) ≤ (L : ℝ≥0∞) * edist x y) := by
  have htransfer (g h : SmoothRiemannianMetric I Q)
      (hg : ∃ L : ℝ≥0, ∀ x y,
        riemannianEDistOf g (γ x) (γ y) ≤ (L : ℝ≥0∞) * edist x y) :
      ∃ L : ℝ≥0, ∀ x y,
        riemannianEDistOf h (γ x) (γ y) ≤ (L : ℝ≥0∞) * edist x y := by
    obtain ⟨c, hc, hbound⟩ := metric_lower_bound_of_compact g h
    obtain ⟨L, hL⟩ := hg
    refine ⟨Real.toNNReal (Real.sqrt c⁻¹) * L, fun x y => ?_⟩
    calc
      riemannianEDistOf h (γ x) (γ y) ≤
          ENNReal.ofReal (Real.sqrt c⁻¹) * riemannianEDistOf g (γ x) (γ y) :=
        edistOf_le_of_quad g h (inv_pos.mpr hc)
          (fun q v => (le_inv_mul_iff₀ hc).mpr (hbound q v)) _ _
      _ ≤ ENNReal.ofReal (Real.sqrt c⁻¹) * ((L : ℝ≥0∞) * edist x y) :=
        mul_le_mul' le_rfl (hL x y)
      _ = ((Real.toNNReal (Real.sqrt c⁻¹) * L : ℝ≥0) : ℝ≥0∞) * edist x y := by
        simp only [ENNReal.coe_mul, ENNReal.ofReal, mul_assoc]
  exact ⟨htransfer g h, htransfer h g⟩

omit [FiniteDimensional ℝ E] [CompactSpace Q] [T2Space Q] in
theorem lipschitz_of_quadratic_le (g h : SmoothRiemannianMetric I Q) {c : ℝ}
    (hc : 0 < c) (hmetric : ∀ q v, h.inner q v v ≤ c * g.inner q v v)
    {X : Type*} [PseudoEMetricSpace X] (γ : X → Q)
    (hγ : ∃ L : ℝ≥0, ∀ x y,
      riemannianEDistOf g (γ x) (γ y) ≤ (L : ℝ≥0∞) * edist x y) :
    ∃ L : ℝ≥0, ∀ x y,
      riemannianEDistOf h (γ x) (γ y) ≤ (L : ℝ≥0∞) * edist x y := by
  obtain ⟨L, hL⟩ := hγ
  refine ⟨Real.toNNReal (Real.sqrt c) * L, fun x y => ?_⟩
  calc
    riemannianEDistOf h (γ x) (γ y) ≤
        ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf g (γ x) (γ y) :=
      edistOf_le_of_quad g h hc hmetric _ _
    _ ≤ ENNReal.ofReal (Real.sqrt c) * ((L : ℝ≥0∞) * edist x y) :=
      mul_le_mul' le_rfl (hL x y)
    _ = ((Real.toNNReal (Real.sqrt c) * L : ℝ≥0) : ℝ≥0∞) * edist x y := by
      simp only [ENNReal.coe_mul, ENNReal.ofReal, mul_assoc]


end DifferentialGeometry
