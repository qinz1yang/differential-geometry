import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature

open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M]
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

theorem riemannianEDistOf_antitone_of_ricci_nonnegative
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {a b : ℝ} (_hab : a ≤ b)
    (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular)
    (hRic : ∀ t ∈ Ioo a b, ∀ z : M, ∀ v : TangentSpace I z,
      0 ≤ ricciTensor (S.base.metric t) z v v)
    (x y : M) :
    AntitoneOn (fun t : ℝ => riemannianEDistOf (I := I) (S.base.metric t) x y)
      (Icc a b) := by
  intro s hs t ht hst
  rcases lt_or_eq_of_le hst with hlt | heq
  · have hslab' : Icc s t ⊆ D.carrier := by
      intro r hr
      exact hslab ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
    have hreg' : Ioo s t ⊆ D.regular := by
      intro r hr
      exact hreg ⟨hs.1.trans_lt hr.1, hr.2.trans_le ht.2⟩
    have hRic' : ∀ r ∈ Ioo s t, ∀ z : M, ∀ v : TangentSpace I z,
        0 ≤ S.ricciAt r z (vec2 (I := I) v v) := by
      intro r hr z v
      change 0 ≤ metricRicciAt (S.base.metric r) z (vec2 (I := I) v v)
      rw [metricRicciAt_apply_eq_ricciTensor]
      exact hRic r ⟨hs.1.trans_lt hr.1, hr.2.trans_le ht.2⟩ z v
    have hquad : ∀ z : M, ∀ v : TangentSpace I z,
        (S.base.metric t).inner z v v ≤ 1 * (S.base.metric s).inner z v v := by
      intro z v
      have hanti :=
        Perelman.CanonicalNeighborhood.metric_inner_antitoneOn_of_ricci_nonnegative_interior
          S hS hslab' hreg' hRic' z v
      have hz := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
      simpa only [one_mul] using hz
    have h := edistOf_le_of_quad (S.base.metric s) (S.base.metric t) zero_lt_one hquad x y
    simpa only [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul] using h
  · subst t
    exact le_rfl

end DifferentialGeometry.RicciFlow
