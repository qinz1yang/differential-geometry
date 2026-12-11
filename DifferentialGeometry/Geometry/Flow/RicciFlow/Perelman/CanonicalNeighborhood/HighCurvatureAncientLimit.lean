module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.FixedDomain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureSequenceEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalCommonExtraction

public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M]

private theorem exists_highCurvatureFlowSequence_local_pullbacks
    {T theta A : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (P : Convergence.MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0))
    (hcanonical : ∀ i, P.convergence.metrics.domain i =
      CanonicalMetricCompactness.canonicalSourceData P.maps i)
    (U : TopologicalSpace.Opens P.limit.M) (hU : IsCompact (closure (U : Set P.limit.M)))
    (hA : 0 < A) :
    ∃ N : ℕ, ∃ F : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U),
      (∀ i, IsSolutionOn (F i) (Analysis.TimeInterval.RealTimeInterval.closed (-(A + 1)) 0 (by linarith))) ∧
      (∀ i, (U : Set P.limit.M) ⊆ (P.maps.partialDiffeomorph (i + N)).source) ∧
      (∀ i s (y : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
        ((F i).metric s).inner y v w =
          (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
            (P.subseq (i + N))).S.metric s).inner
            (P.maps.partialDiffeomorph (i + N) y)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) y v)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) y w)) ∧
      DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun i => (F i).metric 0)
        (P.limit.metric.restrictOpen U) (P.limit.metric.restrictOpen U) ∧
      ∀ i m s, s ∈ Icc (-(A + 1)) 0 → ∀ y : U,
        CurvatureOperator.Derivatives.curvDerivNorm m ((F i).metric s) y ≤ shiLocalUniformBound 3 m 16 4 * 16 := by
  let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
  have hwindow := high_curvature_interval_eventually_contains_closed_window
    S x t htpos hpos htheta htlower hscalar (A + 1)
  have hjets := highCurvatureFlowSequence_curvDerivNorm_eventually_le_on_closed_window
    hT S hS x t htmem htpos hpos hmax htheta htlower hscalar (A + 1)
  obtain ⟨Ns, hs⟩ := P.maps.source_subset hU
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((P.strictMono.tendsto_atTop.eventually (hwindow.and hjets)).and
      (eventually_ge_atTop Ns))
  have hsource (i : ℕ) : (U : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N)).source :=
    subset_closure.trans (hs (i + N) (hN (i + N) (by omega)).2)
  let D := Analysis.TimeInterval.RealTimeInterval.closed (-(A + 1)) 0 (by linarith : -(A + 1) ≤ 0)
  have hpull (i : ℕ) : ∃ F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U),
      IsSolutionOn F D ∧ ∀ s (y : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
        (F.metric s).inner y v w =
          ((X.term (P.subseq (i + N))).S.metric s).inner
            (P.maps.partialDiffeomorph (i + N) y)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) y v)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) y w) := by
    obtain ⟨S', hS', hmetric⟩ := Compactness.Solutions.exists_local_solution_of_partialDiffeomorph
      (X.term (P.subseq (i + N))).S (X.term (P.subseq (i + N))).isSolution
      (P.maps.partialDiffeomorph (i + N)) U (hsource i)
    exact ⟨S', isSolutionOn_timeRestrict hS'
      (hN (i + N) (by omega)).1.1.1
        (hN (i + N) (by omega)).1.1.2, hmetric⟩
  choose F hF hmetric using hpull
  refine ⟨N, F, hF, hsource, hmetric, ?_, ?_⟩
  · exact Convergence.metricCInfConvergenceOnCompacts_of_pointed_pullback
      P.maps P.convergence.metrics hcanonical U N hsource
      (fun i => (F i).metric 0) (fun i => hmetric i 0)
  · intro i m s hsi y
    have he := @CurvatureOperator.Derivatives.curvDerivNorm_eq_of_partialDiffeomorph_restriction ThreeSpace ThreeSpace
      P.limit.M (X.term (P.subseq (i + N))).M _ _ _ _ DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
      P.limit.topology P.limit.charted P.limit.smooth P.limit.t2
      (X.term (P.subseq (i + N))).topology (X.term (P.subseq (i + N))).charted
      (X.term (P.subseq (i + N))).smooth (X.term (P.subseq (i + N))).t2
      (P.maps.partialDiffeomorph (i + N)) U (hsource i) ((F i).metric s)
      ((X.term (P.subseq (i + N))).S.metric s) (hmetric i s) m y
    exact he.trans_le ((hN (i + N) (by omega)).1.2 m s hsi _)

theorem exists_highCurvatureFlowSequence_compatible_local_backward_flows
    {T theta : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (P : Convergence.MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0))
    (hcanonical : ∀ i, P.convergence.metrics.domain i =
      CanonicalMetricCompactness.canonicalSourceData P.maps i)
    (U : ℕ → TopologicalSpace.Opens P.limit.M)
    (hpU : ∀ n, P.limit.basepoint ∈ U n)
    (hU : ∀ n, IsCompact (closure (U n : Set P.limit.M)))
    (A : ℕ → ℝ) (hA : ∀ n, 0 < A n) :
    ∃ N : ℕ → ℕ,
      ∃ F : ∀ n, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n),
        (∀ n i, IsSolutionOn (F n i) (Analysis.TimeInterval.RealTimeInterval.closed (-(A n + 1)) 0 (by have := hA n; linarith))) ∧
        (∀ n i, (U n : Set P.limit.M) ⊆ (P.maps.partialDiffeomorph (i + N n)).source) ∧
        (∀ n i s (y : U n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
          ((F n i).metric s).inner y v w =
            (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
              (P.subseq (i + N n))).S.metric s).inner
              (P.maps.partialDiffeomorph (i + N n) y)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y v)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y w)) ∧
        ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ g : ∀ n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n),
          (∀ n, g n 0 = P.limit.metric.restrictOpen (U n)) ∧
          (∀ n, IsSolutionOn ({ metric := g n } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n)) (Analysis.TimeInterval.RealTimeInterval.closed (-A n) 0 (by have := hA n; linarith))) ∧
          (∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
            ∃ j : ℕ, ∀ i ≥ j, ∀ s ∈ Icc (-A n) 0,
              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((F n (rho i - N n)).metric s)
                (g n s) (P.limit.metric.restrictOpen (U n)) < epsilon) ∧
          ∀ n m, ∀ W : TopologicalSpace.Opens P.limit.M,
            (hWn : W ≤ U n) → (hWm : W ≤ U m) →
            ∀ s, s ∈ Icc (-A n) 0 → s ∈ Icc (-A m) 0 →
              (g n s).restrictOpenOfSubset hWn = (g m s).restrictOpenOfSubset hWm := by
  let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
  let _ (n : ℕ) : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n).isOpen)
  have hlocal (n : ℕ) := exists_highCurvatureFlowSequence_local_pullbacks
    hT S hS x t htmem htpos hpos hmax htheta htlower hscalar P hcanonical (U n) (hU n) (hA n)
  choose N F hF hsource hmetric hterminal hjets using hlocal
  have hslab (n : ℕ) : Icc (-A n) 0 ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed (-(A n + 1)) 0 (by have := hA n; linarith)).carrier := by
    intro s hs
    exact ⟨by linarith [hs.1], hs.2⟩
  have hreg (n : ℕ) : Ico (-A n) 0 ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed (-(A n + 1)) 0 (by have := hA n; linarith)).regular := by
    intro s hs
    exact ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩ :=
    exists_common_solution_subsequence_on_terminal_maps_of_terminal_convergence X P U hpU
      (fun n => Analysis.TimeInterval.RealTimeInterval.closed (-(A n + 1)) 0 (by have := hA n; linarith))
      F hF (fun n => P.limit.metric.restrictOpen (U n))
      (fun n => -A n) (fun _ => 0) (fun n => neg_neg_of_pos (hA n))
      hslab hreg hterminal (by
        intro n K _hK q
        refine ⟨shiLocalUniformBound 3 q 16 4 * 16,
          mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) (by norm_num), ?_⟩
        exact Eventually.of_forall fun i s hs y _ =>
          hjets n i q s ⟨by linarith [hs.1], hs.2⟩ y)
      N hsource (fun n i s y v w _ _ => hmetric n i s y v w)
  exact ⟨N, F, hF, hsource, hmetric, rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩

theorem exists_highCurvatureFlowSequence_ancient_metric_limit
    {T theta : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (P : Convergence.MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0))
    (hcanonical : ∀ i, P.convergence.metrics.domain i =
      CanonicalMetricCompactness.canonicalSourceData P.maps i)
    (hcompact : ∀ n, IsCompact (closure (P.maps.source n))) :
    let U := Convergence.metricSourceOpenSubset P.maps
    ∃ N : ℕ → ℕ,
      ∃ F : ∀ n, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n),
        (∀ n i, IsSolutionOn (F n i) (Analysis.TimeInterval.RealTimeInterval.closed (-(((n + 1 : ℕ) : ℝ) + 1)) 0 (by have := Nat.cast_nonneg (α := ℝ) (n + 1); linarith))) ∧
        (∀ n i, (U n : Set P.limit.M) ⊆ (P.maps.partialDiffeomorph (i + N n)).source) ∧
        (∀ n i s (y : U n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
          ((F n i).metric s).inner y v w =
            (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
              (P.subseq (i + N n))).S.metric s).inner
              (P.maps.partialDiffeomorph (i + N n) y)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y v)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y w)) ∧
        ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.limit.M,
          G 0 = P.limit.metric ∧
          IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.limit.M)) (Analysis.TimeInterval.RealTimeInterval.infiniteClosed 0 0 le_rfl) ∧
          ∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
            ∃ j : ℕ, ∀ i ≥ j, ∀ s ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((F n (rho i - N n)).metric s)
                ((G s).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) < epsilon := by
  let U := Convergence.metricSourceOpenSubset P.maps
  have hcover : ∀ y : P.limit.M, ∃ n, y ∈ U n := by
    intro y
    obtain ⟨n, hn⟩ := P.maps.source_exhausts.subset {y} isCompact_singleton
    exact ⟨n, hn n le_rfl (mem_singleton y)⟩
  have hmono : Monotone U := P.maps.source_exhausts.monotone
  obtain ⟨N, F, hF, hsource, hmetric, rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩ :=
    exists_highCurvatureFlowSequence_compatible_local_backward_flows
      hT S hS x t htmem htpos hpos hmax htheta htlower hscalar P hcanonical U
      (fun n => P.maps.base_mem n) hcompact (fun n => ((n + 1 : ℕ) : ℝ))
      (fun n => Nat.cast_pos.mpr (Nat.succ_pos n))
  obtain ⟨G, hGsol, hG⟩ := exists_ancient_solution_of_compatible_open_cover
    U hmono hcover g hgsol (fun n m s hn hm =>
      hoverlap n m (U n ⊓ U m) inf_le_left inf_le_right s hn hm)
  refine ⟨N, F, hF, hsource, hmetric, rho, hrho, G, ?_, hGsol, ?_⟩
  · apply SmoothRiemannianMetric.ext_inner
    intro y v w
    obtain ⟨n, hyn⟩ := hcover y
    have heq := (hG n 0 ⟨neg_nonpos.mpr (Nat.cast_nonneg _), le_rfl⟩).trans (hg0 n)
    exact congrArg (fun k : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n) => k.inner ⟨y, hyn⟩ v w) heq
  · intro n K hK p epsilon hepsilon
    obtain ⟨j, hj⟩ := hconv n K hK p epsilon hepsilon
    refine ⟨j, fun i hi s hs => ?_⟩
    rw [hG n s hs]
    exact hj i hi s hs

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
