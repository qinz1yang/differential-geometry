module

public import DifferentialGeometry.Analysis.Calculus.MapConvergence.FiniteOrder
public import DifferentialGeometry.Analysis.ODE.GeodesicLimits.ShortGeodesicsManifold

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Metric Bundle
open scoped Topology NNReal Manifold ContDiff

namespace DifferentialGeometry.Analysis.ODE.GeodesicLimits

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.MetricKoszul

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ContinuousDualEquiv E]

omit [FiniteDimensional ℝ E] [ContinuousDualEquiv E] in
theorem mapCPConvergenceOn_two_const_add (B₀ : E →L[ℝ] E →L[ℝ] ℝ) {c : ℕ → E →L[ℝ] E →L[ℝ] ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (K : Set E) :
    MapCPConvergenceOn K 2 (fun i (_ : E) => B₀ + c i) (fun _ => B₀) := by
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hc ε hε
  refine ⟨k₀, fun k hk r _ x _ => ?_⟩
  simp only [mapDerivNorm, add_sub_cancel_left]
  rcases r with _ | r
  · rw [norm_iteratedFDeriv_zero, ← dist_zero_right]
    exact (hk₀ k hk).le
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r), Pi.zero_apply]
    exact (le_of_eq ContinuousMultilinearMap.opNorm_zero).trans hε.le

theorem exists_short_geodesics_const_metric (B₀ : E →L[ℝ] E →L[ℝ] ℝ) (hB₀ : IsCoercive B₀)
    {c : ℕ → E →L[ℝ] E →L[ℝ] ℝ} (hc : Tendsto c atTop (𝓝 0)) {C : Set E} (hC : IsCompact C) :
    ∃ τ L : ℝ, 0 < τ ∧ 0 < L ∧ ∀ᶠ i in atTop, ∀ x ∈ C, ∀ y : E, ‖y - x‖ ≤ τ →
      ∃ γ γ' : ℝ → E, γ 0 = x ∧ γ 1 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt γ (γ' t) (Icc 0 1) t ∧
        HasDerivWithinAt γ' (-(raisedKoszulOp (B₀ + c i) (fderiv ℝ (fun _ : E => B₀ + c i) (γ t))
          (γ' t) (γ' t))) (Icc 0 1) t ∧
        (B₀ + c i) (γ' t) (γ' t) ≤ (L * ‖y - x‖) ^ 2 := by
  obtain ⟨τ, L, hτ, hL, hev⟩ := exists_short_geodesics_of_metric_C2_eventually isOpen_univ
    (b := fun i (_ : E) => B₀ + c i) (bInf := fun _ => B₀)
    (Eventually.of_forall fun _ => contDiffOn_const) contDiffOn_const (fun _ _ => hB₀)
    (fun K _ _ => mapCPConvergenceOn_two_const_add B₀ hc K) hC (subset_univ C)
  refine ⟨τ, L, hτ, hL, ?_⟩
  filter_upwards [hev] with i hi x hx y hy
  obtain ⟨γ, γ', h0, h1, hγ⟩ := hi x hx y hy
  exact ⟨γ, γ', h0, h1, fun t ht => ⟨(hγ t ht).2.1, (hγ t ht).2.2.1, (hγ t ht).2.2.2.2⟩⟩

end Chart

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ContinuousDualEquiv E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

end Manifold

section VectorSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private noncomputable local instance shortGeodManifoldDual : ContinuousDualEquiv F :=
  IsCoercive.continuousDualEquivOfFiniteDimensional

open DifferentialGeometry.Geometry.MetricSmoothing in
theorem exists_short_geodesics_vectorSpace {W : Set F} (hW : IsOpen W) {C : Set F}
    (hC : IsCompact C) (hCW : C ⊆ W) :
    ∃ τ L : ℝ, 0 < τ ∧ 0 < L ∧ ∀ᶠ (_ : ℕ) in atTop, ∀ x ∈ C, ∀ y : F, dist x y < τ →
      ∃ z : F, ∃ γ γ' : ℝ → F, γ 0 = extChartAt 𝓘(ℝ, F) z x ∧ γ 1 = extChartAt 𝓘(ℝ, F) z y ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (extChartAt 𝓘(ℝ, F) z).symm (γ t) ∈ W ∧
          HasDerivWithinAt γ (γ' t) (Icc 0 1) t ∧
          ‖γ' t‖ ≤ L * dist x y := by
  have hn : (2 : ℕ∞ω) ≤ ω := le_top
  obtain ⟨τ, L, hτ, hL, hev⟩ := exists_short_geodesics_of_contMDiffRiemannianMetric
    (riemannianMetricVectorSpace F) hn inferInstance
    (fun _ z => chartCoeff (riemannianMetricVectorSpace F) z) hW
    (fun z => Eventually.of_forall fun _ =>
      (contDiffOn_chartCoeff (riemannianMetricVectorSpace F) hn z).mono inter_subset_left)
    (fun z K _ _ => MapCPConvergenceOn.const_seq _) hC hCW
  refine ⟨τ, L, hτ, hL, ?_⟩
  filter_upwards [hev] with i hi x hx y hxy
  obtain ⟨z, γ, γ', -, -, h0, h1, hγ⟩ := hi x hx y hxy
  exact ⟨z, γ, γ', h0, h1, fun t ht =>
    ⟨(hγ t ht).2.1, (hγ t ht).2.2.1, (hγ t ht).2.2.2.2.1⟩⟩

end VectorSpace

end DifferentialGeometry.Analysis.ODE.GeodesicLimits
