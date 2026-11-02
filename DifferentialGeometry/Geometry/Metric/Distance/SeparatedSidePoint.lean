import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.LocalChartDistance
import DifferentialGeometry.Topology.MetricSpace.SeparatedSide

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_mem_riemannianEDistOf_eq_of_ball_diff_subset (g : SmoothRiemannianMetric I M)
    {S V W : Set M} (hV : IsOpen V) (hW : IsOpen W) (hVW : Disjoint V W) {x : M} {a b c : ℝ}
    (hb : 0 ≤ b) (hba : b < a) (hS : ∀ z ∈ S, riemannianEDistOf g x z ≤ ENNReal.ofReal b)
    (hcover : riemannianBallOf g x c \ S ⊆ V ∪ W) {q : M} (hq : q ∈ V)
    (ha : ENNReal.ofReal a ≤ riemannianEDistOf g x q)
    (hc : riemannianEDistOf g x q < ENNReal.ofReal c) :
    ∃ q' ∈ V, riemannianEDistOf g x q' = ENNReal.ofReal a := by
  let : EDist M := ⟨fun x y => riemannianEDistOf g x y⟩
  have hself : ∀ x : M, edist x x = 0 := fun x => riemannianEDistOf_self g x
  have hcont : ∀ x : M, Continuous (fun y : M => edist x y) :=
    Riemannian.continuous_riemannianEDist g
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_edistOf_lt g hc
  have hmaps : MapsTo γ (Icc 0 1) (riemannianBallOf g x c) :=
    mapsTo_of_riemannianEDistOf_add_pathELength_lt g x _ (ENNReal.ofReal c) subset_rfl γ hγ
      (by rw [hγ0, riemannianEDistOf_self, zero_add]; exact hlen)
  have hpath : ∃ γ : ℝ → M, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = q ∧
      ∀ t ∈ Icc 0 1, edist (γ t) x < ENNReal.ofReal c := by
    refine ⟨γ, hγ.continuousOn, hγ0, hγ1, ?_⟩
    intro t ht
    have hmem : γ t ∈ riemannianBallOf g x c := hmaps ht
    change riemannianEDistOf g (γ t) x < ENNReal.ofReal c
    rwa [riemannianEDistOf_comm g (γ t) x]
  have hcover' : Metric.eball x (ENNReal.ofReal c) \ S ⊆ V ∪ W := by
    rintro z ⟨hz, hzS⟩
    refine hcover ⟨?_, hzS⟩
    change riemannianEDistOf g z x < ENNReal.ofReal c at hz
    change riemannianEDistOf g x z < ENNReal.ofReal c
    rwa [← riemannianEDistOf_comm g z x]
  exact Metric.exists_mem_eq_edist_of_ball_diff_subset hself hcont hV hW hVW hb hba hpath hS
    hcover' hq ha

end DifferentialGeometry.Geometry.Metric

end
