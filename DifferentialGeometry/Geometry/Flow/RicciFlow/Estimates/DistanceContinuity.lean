module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.Family.QuadraticBounds

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M] [CompactSpace M]

private theorem exists_abs_ricciTensor_le {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    {a b : ℝ} (hcar : Icc a b ⊆ D.carrier) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ z : M, ∀ ξ : TangentSpace I z,
      |ricciTensor (S.metric t) z ξ ξ| ≤ K * (S.metric t).inner z ξ ξ := by
  obtain ⟨K, hK, hbound⟩ := DifferentialGeometry.Geometry.Metric.Family.exists_tensor_quadratic_bound_on_compact
    S.metric (fun t y => S.ricci t y) isCompact_Icc isCompact_univ
    (hS.smoothMetric.metricTensor_cont.mono hcar) (hS.ricciCont.mono hcar)
  refine ⟨K, hK, fun t ht z ξ => ?_⟩
  have hquad : tensorQuadraticForm (S.ricci t z) ξ = ricciTensor (S.metric t) z ξ ξ := by
    simp only [tensorQuadraticForm, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
    convert metricRicciAt_apply_eq_ricciTensor (S.metric t) z ξ ξ using 2
    funext i
    fin_cases i <;> rfl
  rw [← hquad]
  exact hbound t ht z (mem_univ z) ξ

theorem edist_lt_near_right_of_regular {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    {a b : ℝ} (hab : a < b) (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (p q : M) {X : ℝ≥0∞} (hX : riemannianEDistOf (S.metric b) p q < X) :
    ∃ s₁ : ℝ, s₁ < b ∧ ∀ s ∈ Icc s₁ b, riemannianEDistOf (S.metric s) p q < X := by
  obtain ⟨K, -, hric⟩ := exists_abs_ricciTensor_le S hS hcar
  have hpde := metricPDE_Icc S hS hcar hreg
  have hd : riemannianEDistOf (S.metric b) p q ≠ ⊤ := ne_top_of_lt hX
  have hcont : Continuous fun s : ℝ => ENNReal.ofReal (Real.exp (K * |s - b|)) :=
    ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const).abs))
  have hT := ENNReal.Tendsto.mul_const (hcont.tendsto b) (Or.inr hd)
  have h1 : ENNReal.ofReal (Real.exp (K * |b - b|)) = 1 := by simp
  rw [h1, one_mul] at hT
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hT.eventually_lt_const hX)
  refine ⟨max a (b - ε / 2), max_lt hab (sub_lt_self b (half_pos hε)), fun s hs => ?_⟩
  have hsI : s ∈ Icc a b := ⟨(le_max_left _ _).trans hs.1, hs.2⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hexp := (riemannianEDistOf_exp_bounds_of_abs_ricciTensor_le (fun r => S.metric r)
    (fun r hr z v => hpde r hr z v v) hric hsI hb p q).2
  refine lt_of_le_of_lt hexp (hball ?_)
  have h2 : b - ε / 2 ≤ s := (le_max_right _ _).trans hs.1
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
  linarith only [h2, hε]

end DifferentialGeometry.RicciFlow
