module

public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothness
public import DifferentialGeometry.Geometry.Connection.LeviCivita.DifferenceCoordinates
public import DifferentialGeometry.Geometry.Connection.ChartBridge.CovariantDerivativeCoordinates
public import DifferentialGeometry.Geometry.Curvature.DifferenceFields
public import DifferentialGeometry.Geometry.Operator.CovariantTensor

public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.Geometry.Metric.Family.ChartCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M] [I.Boundaryless] in
private theorem inner_sum_right (g : SmoothRiemannianMetric I M) (x : M)
    (u : TangentSpace I x)
    (c : Fin (Module.finrank ℝ E) → ℝ) (w : Fin (Module.finrank ℝ E) → TangentSpace I x) :
    g.inner x u (∑ m, c m • w m) = ∑ m, c m * g.inner x u (w m) := by
  classical
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem rm04ChartComp (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i j k n : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₂)
        (metricCov_smooth (I := I) g₂) x
        (vec4 (I := I) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α n x)) =
      ∑ l : Fin (Module.finrank ℝ E),
        chartRiemannTensor (I := I) g₂ α i j k l (extChartAt I α x) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x n l := by
  classical
  have : CovariantDerivative.ContMDiffCovariantDerivative
      (metricCov (I := I) g₂) (∞ : WithTop ℕ∞) := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₂
  have hlevi : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g₂) (∞ : WithTop ℕ∞) := by
    exact
      (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₂)
  have hriem :
      riemannOp (cov := leviCivitaConnection (I := I) g₂) x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) =
        ∑ l : Fin (Module.finrank ℝ E),
          chartRiemannTensor (I := I) g₂ α i j k l (extChartAt I α x) •
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l x := by
    exact
      riemannOp_chartBasisVec_alpha_eq (I := I) g₂ α i j k hx
  rw [CovariantDerivative.riemannCurvature04At_apply_const,
    connectionRiemannCurvatureField_tangentConst_eq_riemannOp (metricCov (I := I) g₂)
      (metricCov_smooth (I := I) g₂) x _ _ _,
    show riemannOp (cov := metricCov (I := I) g₂) x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
        = riemannOp (cov := leviCivitaConnection (I := I) g₂) x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) from rfl,
    hriem, inner_sum_right]
  exact Finset.sum_congr rfl fun l _ => by
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem rm04ChartMap (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (K : Fin 4 → Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₂)
        (metricCov_smooth (I := I) g₂) x
        (fun a : Fin 4 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (K a) x) =
      ∑ l : Fin (Module.finrank ℝ E),
        chartRiemannTensor (I := I) g₂ α (K 2) (K 0) (K 1) l (extChartAt I α x) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x (K 3) l := by
  have hvec : (fun a : Fin 4 =>
      DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (K a) x) =
      vec4 (I := I) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (K 0) x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (K 1) x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (K 2) x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (K 3) x) := by
    funext a
    fin_cases a <;> rfl
  rw [hvec]
  exact rm04ChartComp (I := I) g₁ g₂ α (K 2) (K 0) (K 1) (K 3) hx

omit [NeZero (Module.finrank ℝ E)] in
theorem rmChartComp (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (K : Fin 4 → Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    rmDiffLowAt (I := I) g₁ g₂ x
        (fun a : Fin 4 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (K a) x) =
      ∑ l : Fin (Module.finrank ℝ E),
        (chartRiemannTensor (I := I) g₁ α (K 2) (K 0) (K 1) l (extChartAt I α x) -
            chartRiemannTensor (I := I) g₂ α (K 2) (K 0) (K 1) l (extChartAt I α x)) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x (K 3) l := by
  classical
  have hvec : (fun a : Fin 4 =>
      DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (K a) x) =
      vec4 (I := I) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (K 0) x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (K 1) x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (K 2) x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (K 3) x) := by
    funext a
    fin_cases a <;> rfl
  rw [hvec, rmDiffLowAt_apply,
    show metricRm04At (I := I) g₁ x =
        CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₁)
          (metricCov_smooth (I := I) g₁) x from rfl,
    rm04ChartComp (I := I) g₁ g₁ α (K 2) (K 0) (K 1) (K 3) hx,
    rm04ChartComp (I := I) g₁ g₂ α (K 2) (K 0) (K 1) (K 3) hx,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => (sub_mul _ _ _).symm

omit [T2Space M] in
private theorem prodOpen_nhdsWithin {S : Set M} (hS : IsOpen S) {x₀ : M} (hx₀ : x₀ ∈ S)
    (J : Set ℝ) (t : ℝ) :
    J ×ˢ S ∈ 𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M) := by
  have hset : (J ×ˢ (Set.univ : Set M)) ∩ ((fun p : ℝ × M => p.2) ⁻¹' S) = J ×ˢ S := by
    ext p
    simp [Set.mem_prod]
  have hopen : ((fun p : ℝ × M => p.2) ⁻¹' S) ∈ nhds ((t, x₀) : ℝ × M) :=
    (hS.preimage continuous_snd).mem_nhds hx₀
  have h := inter_mem_nhdsWithin (J ×ˢ (Set.univ : Set M)) (a := ((t, x₀) : ℝ × M)) hopen
  rwa [hset] at h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M] in
private theorem good_nhdsWithin (x₀ : M) (J : Set ℝ) (t : ℝ) :
    J ×ˢ chartLeviCivitaGoodSet (I := I) x₀ ∈
      𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M) :=
  prodOpen_nhdsWithin (chartLeviCivitaGoodSet_isOpen (I := I) x₀)
    (self_mem_chartLeviCivitaGoodSet (I := I) x₀) J t

omit [NeZero (Module.finrank ℝ E)] in
theorem connectionDifference_chart_jointContMDiffOn (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (x₀ : M)
    (hgram₁ : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgram₂ : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₂ p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (K : Fin 3 → Fin (Module.finrank ℝ E)) {t : ℝ} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => DifferentialGeometry.Geometry.Connection.connectionDifferenceLowAt
        (I := I) (g₁ p.1) (g₂ p.1) p.2
        (fun a : Fin 3 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
  classical
  have hG₁ := chartGramFamilySmoothWithinOn_of_contMDiffOn (I := I) g₁ x₀ hgram₁
  have hG₂ := chartGramFamilySmoothWithinOn_of_contMDiffOn (I := I) g₂ x₀ hgram₂
  have hxs : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hnhdS := prodOpen_nhdsWithin (chartAt H x₀).open_source
    (mem_chart_source H x₀) J t
  have hnhdB : J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet ∈
      𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M) :=
    prodOpen_nhdsWithin (trivializationAt E (TangentSpace I) x₀).open_baseSet
      (FiberBundle.mem_baseSet_trivializationAt' x₀) J t
  have hΦ : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ∑ m : Fin (Module.finrank ℝ E),
        (ChartBridge.Christoffel.chartChristoffel (I := I) (g₁ p.1) x₀ (K 0) (K 1) m (extChartAt I x₀ p.2) -
            ChartBridge.Christoffel.chartChristoffel (I := I) (g₂ p.1) x₀ (K 0) (K 1) m (extChartAt I x₀ p.2)) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 m (K 2))
      (J ×ˢ (Set.univ : Set M)) ((t, x₀) : ℝ × M) := by
    refine ContMDiffWithinAt.sum fun m _ => ?_
    exact
      (((chartChristoffel_comp_extChartAt_contMDiffWithinAt (I := I) g₁ x₀ hG₁ (K 0) (K 1) m ht hxs).mono_of_mem_nhdsWithin
          hnhdS).sub
        ((chartChristoffel_comp_extChartAt_contMDiffWithinAt (I := I) g₂ x₀ hG₂ (K 0) (K 1) m ht hxs).mono_of_mem_nhdsWithin
          hnhdS)).mul
      ((hgram₁ m (K 2) ((t, x₀) : ℝ × M)
        ⟨ht, FiberBundle.mem_baseSet_trivializationAt' x₀⟩).mono_of_mem_nhdsWithin hnhdB)
  have heq : (fun p : ℝ × M => DifferentialGeometry.Geometry.Connection.connectionDifferenceLowAt (I := I)
        (g₁ p.1) (g₂ p.1) p.2
        (fun a : Fin 3 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K a) p.2))
      =ᶠ[𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M)]
      fun p : ℝ × M => ∑ m : Fin (Module.finrank ℝ E),
        (ChartBridge.Christoffel.chartChristoffel (I := I) (g₁ p.1) x₀ (K 0) (K 1) m (extChartAt I x₀ p.2) -
            ChartBridge.Christoffel.chartChristoffel (I := I) (g₂ p.1) x₀ (K 0) (K 1) m (extChartAt I x₀ p.2)) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 m (K 2) := by
    filter_upwards [good_nhdsWithin (I := I) x₀ J t] with p hp
    exact connChartComp (I := I) (g₁ p.1) (g₂ p.1) x₀ K hp.2
  exact hΦ.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ⟨ht, Set.mem_univ x₀⟩)

omit [NeZero (Module.finrank ℝ E)] in
theorem riemannDifference_chart_jointContMDiffOn (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (x₀ : M)
    (hgram₁ : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgram₂ : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₂ p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (K : Fin 4 → Fin (Module.finrank ℝ E)) {t : ℝ} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => DifferentialGeometry.Geometry.Curvature.rmDiffLowAt (I := I)
        (g₁ p.1) (g₂ p.1) p.2
        (fun a : Fin 4 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
  classical
  have hG₁ := chartGramFamilySmoothWithinOn_of_contMDiffOn (I := I) g₁ x₀ hgram₁
  have hG₂ := chartGramFamilySmoothWithinOn_of_contMDiffOn (I := I) g₂ x₀ hgram₂
  have hxs : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hnhdS := prodOpen_nhdsWithin (chartAt H x₀).open_source
    (mem_chart_source H x₀) J t
  have hnhdB : J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet ∈
      𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M) :=
    prodOpen_nhdsWithin (trivializationAt E (TangentSpace I) x₀).open_baseSet
      (FiberBundle.mem_baseSet_trivializationAt' x₀) J t
  have hΦ : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ∑ l : Fin (Module.finrank ℝ E),
        (chartRiemannTensor (I := I) (g₁ p.1) x₀ (K 2) (K 0) (K 1) l (extChartAt I x₀ p.2) -
            chartRiemannTensor (I := I) (g₂ p.1) x₀ (K 2) (K 0) (K 1) l
              (extChartAt I x₀ p.2)) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 (K 3) l)
      (J ×ˢ (Set.univ : Set M)) ((t, x₀) : ℝ × M) := by
    refine ContMDiffWithinAt.sum fun l _ => ?_
    exact
      (((chartRiemannTensor_comp_extChartAt_contMDiffWithinAt (I := I) g₁ x₀ hG₁ (K 2) (K 0) (K 1) l ht hxs).mono_of_mem_nhdsWithin
          hnhdS).sub
        ((chartRiemannTensor_comp_extChartAt_contMDiffWithinAt (I := I) g₂ x₀ hG₂ (K 2) (K 0) (K 1) l ht hxs).mono_of_mem_nhdsWithin
          hnhdS)).mul
      ((hgram₁ (K 3) l ((t, x₀) : ℝ × M)
        ⟨ht, FiberBundle.mem_baseSet_trivializationAt' x₀⟩).mono_of_mem_nhdsWithin hnhdB)
  have heq : (fun p : ℝ × M => DifferentialGeometry.Geometry.Curvature.rmDiffLowAt (I := I)
        (g₁ p.1) (g₂ p.1) p.2
        (fun a : Fin 4 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K a) p.2))
      =ᶠ[𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M)]
      fun p : ℝ × M => ∑ l : Fin (Module.finrank ℝ E),
        (chartRiemannTensor (I := I) (g₁ p.1) x₀ (K 2) (K 0) (K 1) l (extChartAt I x₀ p.2) -
            chartRiemannTensor (I := I) (g₂ p.1) x₀ (K 2) (K 0) (K 1) l
              (extChartAt I x₀ p.2)) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 (K 3) l := by
    filter_upwards [good_nhdsWithin (I := I) x₀ J t] with p hp
    exact rmChartComp (I := I) (g₁ p.1) (g₂ p.1) x₀ K hp.2
  exact hΦ.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ⟨ht, Set.mem_univ x₀⟩)

omit [NeZero (Module.finrank ℝ E)] in
theorem nablaRic_chart_jointContMDiffOn (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (x₀ : M)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (K : Fin 3 → Fin (Module.finrank ℝ E)) {t : ℝ} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (g p.1)
          (CovariantDerivative.ricciSection (I := I)
            (metricCov (I := I) (g p.1)) (metricCov_smooth (I := I) (g p.1))) p.2
          (fun a : Fin 3 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
  classical
  have hG := chartGramFamilySmoothWithinOn_of_contMDiffOn (I := I) g x₀ hgram
  have hxs : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hnhdS := prodOpen_nhdsWithin (chartAt H x₀).open_source
    (mem_chart_source H x₀) J t
  have hΦ : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) (K 0)
            (chartRicciTensor (I := I) (g p.1) x₀ (K 1) (K 2))
            (extChartAt I x₀ p.2) -
          ∑ m : Fin (Module.finrank ℝ E),
            ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) x₀ (K 0) (K 1) m
                (extChartAt I x₀ p.2) *
              chartRicciTensor (I := I) (g p.1) x₀ m (K 2)
                (extChartAt I x₀ p.2) -
          ∑ m : Fin (Module.finrank ℝ E),
            ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) x₀ (K 0) (K 2) m
                (extChartAt I x₀ p.2) *
              chartRicciTensor (I := I) (g p.1) x₀ (K 1) m
                (extChartAt I x₀ p.2))
      (J ×ˢ (Set.univ : Set M)) ((t, x₀) : ℝ × M) := by
    refine
      ((partial_chartRicciTensor_comp_extChartAt_contMDiffWithinAt (I := I) g x₀ hG (K 0) (K 1) (K 2) ht hxs).mono_of_mem_nhdsWithin
        hnhdS).sub ?_ |>.sub ?_
    · refine ContMDiffWithinAt.sum fun m _ => ?_
      exact
        ((chartChristoffel_comp_extChartAt_contMDiffWithinAt (I := I) g x₀ hG (K 0) (K 1) m ht hxs).mono_of_mem_nhdsWithin
          hnhdS).mul
        ((chartRicciTensor_comp_extChartAt_contMDiffWithinAt (I := I) g x₀ hG m (K 2) ht hxs).mono_of_mem_nhdsWithin
          hnhdS)
    · refine ContMDiffWithinAt.sum fun m _ => ?_
      exact
        ((chartChristoffel_comp_extChartAt_contMDiffWithinAt (I := I) g x₀ hG (K 0) (K 2) m ht hxs).mono_of_mem_nhdsWithin
          hnhdS).mul
        ((chartRicciTensor_comp_extChartAt_contMDiffWithinAt (I := I) g x₀ hG (K 1) m ht hxs).mono_of_mem_nhdsWithin
          hnhdS)
  have heq :
      (fun p : ℝ × M =>
        DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (g p.1)
          (CovariantDerivative.ricciSection (I := I)
            (metricCov (I := I) (g p.1)) (metricCov_smooth (I := I) (g p.1))) p.2
          (fun a : Fin 3 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K a) p.2)) =ᶠ[
        𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M)]
      fun p : ℝ × M =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) (K 0)
            (chartRicciTensor (I := I) (g p.1) x₀ (K 1) (K 2))
            (extChartAt I x₀ p.2) -
          ∑ m : Fin (Module.finrank ℝ E),
            ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) x₀ (K 0) (K 1) m
                (extChartAt I x₀ p.2) *
              chartRicciTensor (I := I) (g p.1) x₀ m (K 2)
                (extChartAt I x₀ p.2) -
          ∑ m : Fin (Module.finrank ℝ E),
            ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) x₀ (K 0) (K 2) m
                (extChartAt I x₀ p.2) *
              chartRicciTensor (I := I) (g p.1) x₀ (K 1) m
                (extChartAt I x₀ p.2) := by
    filter_upwards [good_nhdsWithin (I := I) x₀ J t] with p hp
    exact nablaRicChartComp (I := I) (g p.1)
      (CovariantDerivative.ricciSection (I := I)
        (metricCov (I := I) (g p.1)) (metricCov_smooth (I := I) (g p.1)))
      (fun y => by
        rw [CovariantDerivative.ricciSection_apply]
        rfl)
      x₀ K hp.2
  exact hΦ.congr_of_eventuallyEq heq
    (heq.self_of_nhdsWithin ⟨ht, Set.mem_univ x₀⟩)

omit [NeZero (Module.finrank ℝ E)] in
theorem riemann04_chart_jointContMDiffOn (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (x₀ : M)
    (hgram₁ : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgram₂ : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₂ p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (K : Fin 4 → Fin (Module.finrank ℝ E)) {t : ℝ} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        CovariantDerivative.riemannCurvature04At (I := I) (g₁ p.1) (metricCov (I := I) (g₂ p.1))
          (metricCov_smooth (I := I) (g₂ p.1)) p.2
          (fun a : Fin 4 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
  classical
  have hG₂ := chartGramFamilySmoothWithinOn_of_contMDiffOn (I := I) g₂ x₀ hgram₂
  have hxs : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hnhdS := prodOpen_nhdsWithin (chartAt H x₀).open_source
    (mem_chart_source H x₀) J t
  have hnhdB : J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet ∈
      𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M) :=
    prodOpen_nhdsWithin (trivializationAt E (TangentSpace I) x₀).open_baseSet
      (FiberBundle.mem_baseSet_trivializationAt' x₀) J t
  have hΦ : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ∑ l : Fin (Module.finrank ℝ E),
        chartRiemannTensor (I := I) (g₂ p.1) x₀ (K 2) (K 0) (K 1) l (extChartAt I x₀ p.2) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 (K 3) l)
      (J ×ˢ (Set.univ : Set M)) ((t, x₀) : ℝ × M) := by
    refine ContMDiffWithinAt.sum fun l _ => ?_
    exact ((chartRiemannTensor_comp_extChartAt_contMDiffWithinAt (I := I) g₂ x₀ hG₂ (K 2) (K 0) (K 1) l ht hxs).mono_of_mem_nhdsWithin
        hnhdS).mul
      ((hgram₁ (K 3) l ((t, x₀) : ℝ × M)
        ⟨ht, FiberBundle.mem_baseSet_trivializationAt' x₀⟩).mono_of_mem_nhdsWithin hnhdB)
  have heq : (fun p : ℝ × M =>
        CovariantDerivative.riemannCurvature04At (I := I) (g₁ p.1) (metricCov (I := I) (g₂ p.1))
          (metricCov_smooth (I := I) (g₂ p.1)) p.2
          (fun a : Fin 4 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K a) p.2))
      =ᶠ[𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M)]
      fun p : ℝ × M => ∑ l : Fin (Module.finrank ℝ E),
        chartRiemannTensor (I := I) (g₂ p.1) x₀ (K 2) (K 0) (K 1) l (extChartAt I x₀ p.2) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 (K 3) l := by
    filter_upwards [good_nhdsWithin (I := I) x₀ J t] with p hp
    exact rm04ChartMap (I := I) (g₁ p.1) (g₂ p.1) x₀ K hp.2
  exact hΦ.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ⟨ht, Set.mem_univ x₀⟩)

end DifferentialGeometry.Geometry.Metric.Family.ChartCurvature
