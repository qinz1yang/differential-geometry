module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import DifferentialGeometry.Geometry.Metric.Distance.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open Bundle
open scoped ContDiff ENNReal

universe uE uH u

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem exists_pos_riemannianEDist_of_compact_subset_interior
    (g : SmoothRiemannianMetric I M) (K₀ K : Set M)
    (hK₀ : IsCompact K₀) (hinside : K₀ ⊆ interior K) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K₀, ∀ y ∈ frontier K,
      ENNReal.ofReal r ≤ riemannianEDistOf g x y := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : RegularSpace M := inferInstance
  let _ : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have hdis : Disjoint K₀ (frontier K) :=
    Set.disjoint_left.mpr fun x hx hy => hy.2 (hinside hx)
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist hK₀ isClosed_frontier hdis
  refine ⟨r, by exact_mod_cast hr, ?_⟩
  intro x hx y hy
  change ENNReal.ofReal (r : ℝ) ≤ edist x y
  simpa only [ENNReal.ofReal_coe_nnreal] using (hsep x hx y hy).le

end DifferentialGeometry.Geometry.Metric

end
