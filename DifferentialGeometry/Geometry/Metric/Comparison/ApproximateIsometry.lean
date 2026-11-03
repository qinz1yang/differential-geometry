module

public import DifferentialGeometry.Geometry.Metric.Comparison.Inverse

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

theorem edist_le_of_metric_bounds (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) (Phi : PartialDiffeomorph I I M N ∞) {q : M}
    {R L U r : ℝ} (hR : 0 < R) (hL : 0 < L) (hU : 0 < U) (hr : 0 < r)
    (hrR : r < R * L)
    (hcpt : IsCompact (riemannianClosedBallOf g q R))
    (hball : riemannianClosedBallOf g q R ⊆ Phi.source)
    (hlow : ∀ x ∈ riemannianClosedBallOf g q R, ∀ v : TangentSpace I x,
      L ^ 2 * g.inner x v v ≤
        h.inner (Phi x) (mfderiv I I (Phi : M → N) x v)
          (mfderiv I I (Phi : M → N) x v))
    (hup : ∀ x ∈ riemannianClosedBallOf g q R, ∀ v : TangentSpace I x,
      h.inner (Phi x) (mfderiv I I (Phi : M → N) x v)
          (mfderiv I I (Phi : M → N) x v) ≤ U ^ 2 * g.inner x v v) :
    (∀ y ∈ riemannianBallOf g q R,
      riemannianEDistOf h (Phi q) (Phi y) ≤
        ENNReal.ofReal U * riemannianEDistOf g q y) ∧
    (∀ y : N, riemannianEDistOf h (Phi q) y < ENNReal.ofReal r →
      riemannianEDistOf g q (Phi.symm y) ≤
        ENNReal.ofReal (1 / L) * riemannianEDistOf h (Phi q) y) := by
  constructor
  · intro y hy
    exact DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.edistOf_map_le_of_metric_upper_on_ball
      g h Phi q y hR hU hball hup hy
  · intro y hy
    have hlow' : ∀ x ∈ riemannianClosedBallOf g q R, ∀ v : TangentSpace I x,
        g.inner x v v ≤ (1 / L) ^ 2 *
          h.inner (Phi x) (mfderiv I I (Phi : M → N) x v)
            (mfderiv I I (Phi : M → N) x v) := by
      intro x hx v
      have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
      calc
        g.inner x v v = (L ^ 2 * g.inner x v v) / L ^ 2 := by field_simp
        _ ≤ h.inner (Phi x) (mfderiv I I (Phi : M → N) x v)
              (mfderiv I I (Phi : M → N) x v) / L ^ 2 :=
            div_le_div_of_nonneg_right (hlow x hx v) hL2.le
        _ = (1 / L) ^ 2 * h.inner (Phi x) (mfderiv I I (Phi : M → N) x v)
              (mfderiv I I (Phi : M → N) x v) := by
            rw [show (1 / L) ^ 2 = 1 / L ^ 2 by ring, div_eq_inv_mul, one_div]
    have hr' : r < R / (1 / L) := by
      rw [div_div_eq_mul_div, div_one]
      exact hrR
    exact
      DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.edistOf_symm_le_of_metric_lower_on_compact_ball
        (M := N) (N := M) (h := g) (g := h) (F := Phi) q hR (by positivity) hr hr'
        hcpt hball hlow' y hy

end DifferentialGeometry.Geometry.Metric
