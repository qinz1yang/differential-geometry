module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactTimeComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureLocalBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureSequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimInstance

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle Topology.Manifold.ThreeSpaceModel M)]

theorem exists_highCurvatureFlowSequence_local_pullback_solutions
    {T A : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (o : TangentOrientationSection M) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (P : MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0))
    (hcanonical : ∀ i, P.convergence.metrics.domain i =
      CanonicalMetricCompactness.canonicalSourceData P.maps i)
    (hconn : ConnectedSpace P.limit.M)
    (U : TopologicalSpace.Opens P.limit.M) (hU : IsCompact (closure (U : Set P.limit.M)))
    (hA : 0 < A) :
    ∃ N : ℕ, ∃ F : ℕ → SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := U)
        (RealTimeInterval.closed (-A) 0 (by linarith)),
      (∀ i, IsSolutionOn (F i)) ∧
      (∀ i, (U : Set P.limit.M) ⊆ (P.maps.partialDiffeomorph (i + N)).source) ∧
      (∀ i s (y : U) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel y),
        ((F i).base.metric s).inner y v w =
          (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
            (P.subseq (i + N))).S.base.metric s).inner
            (P.maps.partialDiffeomorph (i + N) y)
            (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) y v)
            (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) y w)) ∧
      MetricCInfConvergenceOnCompacts (fun i => (F i).base.metric 0)
        (P.limit.metric.restrictOpen U) (P.limit.metric.restrictOpen U) ∧
      ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ i m s, s ∈ Icc (-A) 0 → ∀ y : U,
        curvDerivNorm m ((F i).base.metric s) y ≤ C m := by
  let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
  let _ : ConnectedSpace P.limit.M := hconn
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen Topology.Manifold.ThreeSpaceModel U.isOpen)
  have href : ∀ i, (P.convergence.metrics.domain i).referenceMetric =
      (P.convergence.metrics.domain i).limitMetric := by
    intro i
    rw [hcanonical i]
    rfl
  obtain ⟨R, hR, himage⟩ := P.maps.exists_eventually_image_compact_subset_ball
    P.convergence.metrics href P.limit_complete hU
  obtain ⟨C, hC, hbounds⟩ := exists_high_curvature_rescaled_curvature_derivative_bounds.{u}
  obtain ⟨Q0, hQ0, hbound⟩ := hbounds M T hT S hS o R A hR hA.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((P.strictMono.tendsto_atTop.eventually (hscalar.eventually_ge_atTop Q0)).and himage)
  have hsource (i : ℕ) : (U : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N)).source :=
    subset_closure.trans (hN (i + N) (by omega)).2.1
  have hleft (i : ℕ) : -(t (P.subseq (i + N)) *
      S.scalar (t (P.subseq (i + N))) (x (P.subseq (i + N)))) ≤ -A := by
    have ht := (hbound (x (P.subseq (i + N))) (t (P.subseq (i + N)))
      (htmem _) (hN (i + N) (by omega)).1).1 (-A) ⟨le_rfl, by linarith⟩
    have hlo : -t (P.subseq (i + N)) ≤ -A /
        S.scalar (t (P.subseq (i + N))) (x (P.subseq (i + N))) := by
      have := ht.1
      dsimp only [parabolicTime] at this
      linarith
    simpa only [neg_mul] using (le_div_iff₀ (hpos _)).mp hlo
  let D := RealTimeInterval.closed (-A) 0 (by linarith : -A ≤ 0)
  have hpull (i : ℕ) : ∃ F : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := U) D,
      IsSolutionOn F ∧ ∀ s (y : U) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel y),
        (F.base.metric s).inner y v w =
          ((X.term (P.subseq (i + N))).S.base.metric s).inner
            (P.maps.partialDiffeomorph (i + N) y)
            (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) y v)
            (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) y w) := by
    obtain ⟨S', hS', hmetric⟩ := KappaSolutions.exists_local_solution_of_partialDiffeomorph
      (X.term (P.subseq (i + N))).S (X.term (P.subseq (i + N))).isSolution
      (P.maps.partialDiffeomorph (i + N)) U (hsource i)
    exact ⟨S'.timeRestrict D, isSolutionOn_timeRestrict hS'
      (Icc_subset_Icc (hleft i) le_rfl) (Ioo_subset_Ioo (hleft i) le_rfl), hmetric⟩
  choose F hF hmetric using hpull
  refine ⟨N, F, hF, hsource, hmetric, ?_, C R, fun m => (hC R m).le, ?_⟩
  · exact metricCInfConvergenceOnCompacts_of_pointed_pullback
      P.maps P.convergence.metrics hcanonical U N hsource
      (fun i => (F i).base.metric 0) (fun i => hmetric i 0)
  · intro i m s hsi y
    have he := @curvDerivNorm_eq_of_partialDiffeomorph_restriction ThreeSpace ThreeSpace
      P.limit.M (X.term (P.subseq (i + N))).M _ _ _ _ Topology.Manifold.ThreeSpaceModel
      P.limit.topology P.limit.charted P.limit.smooth P.limit.t2
      (X.term (P.subseq (i + N))).topology (X.term (P.subseq (i + N))).charted
      (X.term (P.subseq (i + N))).smooth (X.term (P.subseq (i + N))).t2
      (P.maps.partialDiffeomorph (i + N)) U (hsource i) ((F i).base.metric s)
      ((X.term (P.subseq (i + N))).S.base.metric s) (hmetric i s) m y
    apply he.trans_le
    exact (hbound (x (P.subseq (i + N))) (t (P.subseq (i + N)))
      (htmem _) (hN (i + N) (by omega)).1).2 0 ⟨by linarith, le_rfl⟩ s hsi _
      ((hN (i + N) (by omega)).2.2 ⟨y, subset_closure y.property, rfl⟩) m

theorem exists_highCurvatureFlowSequence_compatible_local_backward_flows_of_closed_oriented
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (o : TangentOrientationSection M) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (P : MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0))
    (hcanonical : ∀ i, P.convergence.metrics.domain i =
      CanonicalMetricCompactness.canonicalSourceData P.maps i)
    (hconn : ConnectedSpace P.limit.M)
    (U : ℕ → TopologicalSpace.Opens P.limit.M)
    (hpU : ∀ n, P.limit.basepoint ∈ U n)
    (hU : ∀ n, IsCompact (closure (U n : Set P.limit.M)))
    (A : ℕ → ℝ) (hA : ∀ n, 0 < A n) :
    ∃ N : ℕ → ℕ,
      ∃ F : ∀ n, ℕ → SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := U n)
          (RealTimeInterval.closed (-(A n + 1)) 0 (by have := hA n; linarith)),
        (∀ n i, IsSolutionOn (F n i)) ∧
        (∀ n i, (U n : Set P.limit.M) ⊆ (P.maps.partialDiffeomorph (i + N n)).source) ∧
        (∀ n i s (y : U n) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel y),
          ((F n i).base.metric s).inner y v w =
            (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
              (P.subseq (i + N n))).S.base.metric s).inner
              (P.maps.partialDiffeomorph (i + N n) y)
              (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y v)
              (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y w)) ∧
        ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ g : ∀ n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (U n),
          (∀ n, g n 0 = P.limit.metric.restrictOpen (U n)) ∧
          (∀ n, IsSolutionOn ({ base.metric := g n } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := U n)
            (RealTimeInterval.closed (-A n) 0 (by have := hA n; linarith)))) ∧
          (∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
            ∃ j : ℕ, ∀ i ≥ j, ∀ s ∈ Icc (-A n) 0,
              metricDerivNormSupOn K p ((F n (rho i - N n)).base.metric s)
                (g n s) (P.limit.metric.restrictOpen (U n)) < epsilon) ∧
          ∀ n m, ∀ W : TopologicalSpace.Opens P.limit.M,
            (hWn : W ≤ U n) → (hWm : W ≤ U m) →
            ∀ s, s ∈ Icc (-A n) 0 → s ∈ Icc (-A m) 0 →
              (g n s).restrictOpenOfSubset hWn = (g m s).restrictOpenOfSubset hWm := by
  let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
  let _ (n : ℕ) : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen Topology.Manifold.ThreeSpaceModel (U n).isOpen)
  have hlocal (n : ℕ) := exists_highCurvatureFlowSequence_local_pullback_solutions
    hT S hS o x t htmem htpos hpos hscalar P hcanonical hconn (U n) (hU n)
      (by have := hA n; linarith : 0 < A n + 1)
  choose N F hF hsource hmetric hterminal C hC hjets using hlocal
  have hslab (n : ℕ) : Icc (-A n) 0 ⊆
      (RealTimeInterval.closed (-(A n + 1)) 0 (by have := hA n; linarith)).carrier := by
    intro s hs
    exact ⟨by linarith [hs.1], hs.2⟩
  have hreg (n : ℕ) : Ico (-A n) 0 ⊆
      (RealTimeInterval.closed (-(A n + 1)) 0 (by have := hA n; linarith)).regular := by
    intro s hs
    exact ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩ :=
    exists_common_solution_subsequence_on_terminal_maps_of_terminal_convergence X P U hpU
      (fun n => RealTimeInterval.closed (-(A n + 1)) 0 (by have := hA n; linarith))
      F hF (fun n => P.limit.metric.restrictOpen (U n))
      (fun n => -A n) (fun _ => 0) (fun n => neg_neg_of_pos (hA n))
      hslab hreg hterminal (by
        intro n K _hK q
        refine ⟨C n q, hC n q, ?_⟩
        exact Eventually.of_forall fun i s hs y _ =>
          hjets n i q s ⟨by linarith [hs.1], hs.2⟩ y)
      N hsource (fun n i s y v w _ _ => hmetric n i s y v w)
  exact ⟨N, F, hF, hsource, hmetric, rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩

theorem exists_highCurvatureFlowSequence_ancient_metric_limit_of_closed_oriented
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (o : TangentOrientationSection M) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (P : MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0))
    (hcanonical : ∀ i, P.convergence.metrics.domain i =
      CanonicalMetricCompactness.canonicalSourceData P.maps i)
    (hconn : ConnectedSpace P.limit.M)
    (hcompact : ∀ n, IsCompact (closure (P.maps.source n))) :
    let U := metricSourceOpenSubset P.maps
    ∃ N : ℕ → ℕ,
      ∃ F : ∀ n, ℕ → SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := U n)
          (RealTimeInterval.closed (-(((n + 1 : ℕ) : ℝ) + 1)) 0 (by
            have := Nat.cast_nonneg (α := ℝ) (n + 1); linarith)),
        (∀ n i, IsSolutionOn (F n i)) ∧
        (∀ n i, (U n : Set P.limit.M) ⊆ (P.maps.partialDiffeomorph (i + N n)).source) ∧
        (∀ n i s (y : U n) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel y),
          ((F n i).base.metric s).inner y v w =
            (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
              (P.subseq (i + N n))).S.base.metric s).inner
              (P.maps.partialDiffeomorph (i + N n) y)
              (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y v)
              (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y w)) ∧
        ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.limit.M,
          G 0 = P.limit.metric ∧
          IsSolutionOn ({ base.metric := G } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.limit.M)
            (RealTimeInterval.infiniteClosed 0 0 le_rfl)) ∧
          ∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
            ∃ j : ℕ, ∀ i ≥ j, ∀ s ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
              metricDerivNormSupOn K p ((F n (rho i - N n)).base.metric s)
                ((G s).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) < epsilon := by
  let U := metricSourceOpenSubset P.maps
  have hcover : ∀ y : P.limit.M, ∃ n, y ∈ U n := by
    intro y
    obtain ⟨n, hn⟩ := P.maps.source_exhausts.subset {y} isCompact_singleton
    exact ⟨n, hn n le_rfl (mem_singleton y)⟩
  have hmono : Monotone U := P.maps.source_exhausts.monotone
  obtain ⟨N, F, hF, hsource, hmetric, rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩ :=
    exists_highCurvatureFlowSequence_compatible_local_backward_flows_of_closed_oriented
      hT S hS o x t htmem htpos hpos hscalar P hcanonical hconn U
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
    exact congrArg (fun k : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (U n) => k.inner ⟨y, hyn⟩ v w) heq
  · intro n K hK p epsilon hepsilon
    obtain ⟨j, hj⟩ := hconv n K hK p epsilon hepsilon
    refine ⟨j, fun i hi s hs => ?_⟩
    rw [hG n s hs]
    exact hj i hi s hs

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

section x_descaf_design_111_05

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Tensor0SBundle
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
theorem scalarAtBase_one_and_notFlat_of_blowupLimit {D : RealTimeInterval}
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D) (o : TangentOrientationSection M)
    {kappa : ℝ} {x : ℕ → M} {t : ℕ → ℝ} (L : BlowupLimit S o kappa x t) :
    L.model.S.scalar 0 L.model.basepoint = 1 ∧ PointedFlowNotFlat (I := Topology.Manifold.ThreeSpaceModel) L.model :=
  ⟨L.normalized, L.ancient.notFlat⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem not_nonempty_blowupLimit_of_scalar_eq_zero {D : RealTimeInterval}
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D) (o : TangentOrientationSection M)
    (kappa : ℝ) (x : ℕ → M) (t : ℕ → ℝ)
    (hscalar : ∀ (s : ℝ) (y : M), S.scalar s y = 0) :
    ¬ Nonempty (BlowupLimit S o kappa x t) := by
  rintro ⟨L⟩
  have hpos := L.scale_pos 0
  rw [hscalar] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

theorem not_nonempty_blowupLimit_euclideanConstant {D : RealTimeInterval}
    (o : TangentOrientationSection ThreeSpace) (kappa : ℝ) (x : ℕ → ThreeSpace)
    (t : ℕ → ℝ) :
    ¬ Nonempty (BlowupLimit (M := ThreeSpace)
      (SolutionOn.const (euclideanMetric (E := ThreeSpace)) D) o kappa x t) := by
  refine not_nonempty_blowupLimit_of_scalar_eq_zero _ o kappa x t ?_
  intro s y
  simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionOn.const_metric] using
    metricScalarAt_eq_zero_of_ricciTensor_eq_zero (euclideanMetric (E := ThreeSpace)) y
      (fun v w => DifferentialGeometry.Geometry.euclideanMetric_ricciTensor y v w)

theorem not_isAncientKappaSolution_euclideanFlatFlow (kappa : ℝ) :
    ¬ IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa KappaSolutions.euclideanFlatFlow :=
  fun hK => KappaSolutions.euclideanFlatFlow_not_notFlat hK.notFlat

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem highCurvatureFlowSequence_ancient_limit_mixed_convergence
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (P : MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0))
    (N : ℕ → ℕ)
    (F : ∀ n, ℕ → SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := metricSourceOpenSubset P.maps n)
      (RealTimeInterval.closed (-(((n + 1 : ℕ) : ℝ) + 1)) 0 (by
        have := Nat.cast_nonneg (α := ℝ) (n + 1); linarith)))
    (hF : ∀ n i, IsSolutionOn (F n i))
    (hsource : ∀ n i, (metricSourceOpenSubset P.maps n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n i s (y : metricSourceOpenSubset P.maps n) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel y),
      ((F n i).base.metric s).inner y v w =
        (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
          (P.subseq (i + N n))).S.base.metric s).inner
          (P.maps.partialDiffeomorph (i + N n) y)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y v)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y w))
    (rho : ℕ → ℕ) (hrho : StrictMono rho)
    (G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.limit.M)
    (hG : IsSolutionOn ({ base.metric := G } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.limit.M)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl)))
    (hconv : ∀ n, ∀ K : Set (metricSourceOpenSubset P.maps n), IsCompact K →
      ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
        ∀ s ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p ((F n (rho i - N n)).base.metric s)
            ((G s).restrictOpen (metricSourceOpenSubset P.maps n))
            (P.limit.metric.restrictOpen (metricSourceOpenSubset P.maps n)) < epsilon) :
    ∀ K : Set P.limit.M, IsCompact K → ∀ A : ℝ, 0 < A →
      ∀ order : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ i in atTop,
        K ⊆ (P.maps.partialDiffeomorph (rho i)).source ∧
        Nonempty (Geometry.Metric.Comparison.MetricComparisonOn G
          (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
            (P.subseq (rho i))).S.base.metric)
          (P.maps.partialDiffeomorph (rho i)) K (Icc (-A) 0) order epsilon) := by
  intro K hK A hA order epsilon hepsilon
  let U := metricSourceOpenSubset P.maps
  obtain ⟨nk, hnk⟩ := P.maps.source_exhausts.subset K hK
  obtain ⟨nt, hnt⟩ := exists_nat_ge A
  let n := max nk nt
  have hKn : K ⊆ U n := hnk n (le_max_left _ _)
  have hnpos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hntn : (nt : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have htimes : Icc (-A) 0 ⊆ Icc (-((n + 1 : ℕ) : ℝ)) 0 := by
    intro s hs
    have hAn : A ≤ ((n + 1 : ℕ) : ℝ) :=
      hnt.trans (hntn.trans (Nat.cast_le.mpr (Nat.le_succ n)))
    exact ⟨(neg_le_neg hAn).trans hs.1, hs.2⟩
  let D := RealTimeInterval.closed (-(((n + 1 : ℕ) : ℝ) + 1)) 0
    (neg_nonpos.mpr (add_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)) zero_le_one))
  let L : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.limit.M)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl) := { base.metric := G }
  let L' := L.timeRestrict D
  have hL' : IsSolutionOn L' := isSolutionOn_timeRestrict hG
    (fun _ hs => hs.2) (fun _ hs => hs.2)
  have hcompare := eventually_metricComparisonOn_of_local_flow_convergence
    (U n) (fun i => F n (rho i - N n)) (fun i => hF n (rho i - N n)) L' hL'
    (neg_lt_neg (lt_add_one ((n + 1 : ℕ) : ℝ)))
    (neg_neg_of_pos hnpos) rfl Subset.rfl (P.limit.metric.restrictOpen (U n))
    (hconv n)
    (fun i => ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
      (P.subseq (rho i - N n + N n))).S.base.metric)
    (fun i => P.maps.partialDiffeomorph (rho i - N n + N n))
    (fun i => hmetric n (rho i - N n)) (uniqueDiffOn_Icc (neg_neg_of_pos hA)) htimes
    hK hKn order hepsilon
  filter_upwards [hcompare, eventually_ge_atTop (N n)] with i hi hiN
  have heq : rho i - N n + N n = rho i := Nat.sub_add_cancel (hiN.trans (hrho.id_le i))
  have hsrc := hsource n (rho i - N n)
  rw [heq] at hi hsrc
  exact ⟨hKn.trans hsrc, hi⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Integral.Measure
universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle Topology.Manifold.ThreeSpaceModel M)]

theorem highCurvatureFlowSequence_hasInjRadiusAt_eventually_on_closed_ball
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (o : TangentOrientationSection M) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ᶠ i in atTop,
      ∀ y ∈ riemannianClosedBallOf
        (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).S.base.metric 0)
        (x i) R,
        HasInjRadiusAt
          (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).atTime 0)
          y rho := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  obtain ⟨kappa, hkappa, hbelow⟩ :=
    spatial_no_local_collapsing (I := Topology.Manifold.ThreeSpaceModel) hT S hS hdim (rho := 1) one_pos
  obtain ⟨iota, hiota, hinj⟩ := Geometry.Riemannian.local_metric_injectivity (I := Topology.Manifold.ThreeSpaceModel) hkappa
  obtain ⟨C, hC, hbounds⟩ := exists_high_curvature_rescaled_curvature_bounds.{u}
  obtain ⟨Q0, hQ0, hbound⟩ := hbounds M T hT S hS o (R + 1) 0 (by linarith) le_rfl
  let r : ℝ := (C (R + 1) + 1)⁻¹
  have hr : 0 < r := inv_pos.mpr (by linarith [hC (R + 1)])
  have hr1 : r ≤ 1 := (inv_le_one₀ (by linarith [hC (R + 1)])).mpr (by linarith [hC (R + 1)])
  have hrc : r * C (R + 1) ≤ 1 := by
    calc
      _ ≤ r * (C (R + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ = 1 := inv_mul_cancel₀ (by linarith [hC (R + 1)])
  have hscaled : r ^ 4 * C (R + 1) ≤ 1 := by
    calc
      _ = r ^ 3 * (r * C (R + 1)) := by ring
      _ ≤ 1 ^ 3 * 1 := mul_le_mul (pow_le_pow_left₀ hr.le hr1 3) hrc
        (mul_nonneg hr.le (hC (R + 1)).le) (by norm_num)
      _ = 1 := by norm_num
  refine ⟨iota * r, mul_pos hiota hr, ?_⟩
  filter_upwards [hscalar.eventually_ge_atTop Q0, hscalar.eventually_ge_atTop 1] with i hQi hQone
  intro y hy
  let F := (highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i
  let P := parabolicSolution S (t i) (S.scalar (t i) (x i)) (hpos i) (htmem i)
  have hzero : (0 : ℝ) ∈ (parabolicInterval (RealTimeInterval.closedOpen 0 T hT)
      (t i) (S.scalar (t i) (x i)) (htmem i)).carrier := by
    simpa only [parabolicInterval, RealTimeInterval.closedOpen, Set.mem_ofPred_eq,
      parabolicTime_zero] using htmem i
  let B : FlowMetricBall P ⟨0, hzero⟩ := ⟨y, r, hr⟩
  have hcurv : ∀ z ∈ riemannianBallOf (F.S.base.metric 0) y r,
      r ^ 4 * Tensor0SBundle.normSq0S (F.S.base.metric 0) z 4
        (metricRm04At (F.S.base.metric 0) z) ≤ 1 := by
    intro z hz
    have hz' : z ∈ riemannianClosedBallOf (F.S.base.metric 0) (x i) (R + 1) := by
      calc
        _ ≤ riemannianEDistOf (F.S.base.metric 0) (x i) y +
            riemannianEDistOf (F.S.base.metric 0) y z := riemannianEDistOf_triangle _ _ _ _
        _ ≤ ENNReal.ofReal R + ENNReal.ofReal 1 :=
          add_le_add hy (hz.le.trans (ENNReal.ofReal_le_ofReal hr1))
        _ = ENNReal.ofReal (R + 1) := (ENNReal.ofReal_add hR zero_le_one).symm
    have h := (hbound (x i) (t i) (htmem i) hQi).2
      0 (by norm_num) 0 (by norm_num) z hz'
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hr.le 4)).trans hscaled
  have hcontrol : B.IsSpatiallyRmControlled := hcurv
  have hnoncollapse := parabolic_spatial_noncollapse S (t i)
    (S.scalar (t i) (x i)) (hpos i) (htmem i) kappa 1 hbelow
  have hscale : B.radius ≤ Real.sqrt (S.scalar (t i) (x i)) * 1 := by
    have hsqrt : 1 ≤ Real.sqrt (S.scalar (t i) (x i)) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hQone
    exact hr1.trans (by simpa only [mul_one] using hsqrt)
  have hvol := (hnoncollapse.2 ⟨0, hzero⟩ B hscale hcontrol).2
  have hvol' : ENNReal.ofReal (kappa * r ^ Module.finrank ℝ ThreeSpace) ≤
      riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel F.M (F.S.base.metric 0)
        (riemannianBallOf (F.S.base.metric 0) y r) := by
    rw [ENNReal.ofReal_mul hkappa.le, ENNReal.ofReal_pow hr.le]
    exact hvol
  let : CompactSpace F.M := ‹CompactSpace M›
  exact hasInjRadiusAt_of_expMap_injOn (F.atTime 0) y (mul_pos hiota hr)
    (hinj F.M (F.S.base.metric 0) (RiemannianMetricComplete.of_compact _) y r hr hcurv hvol')

theorem exists_highCurvatureFlowSequence_metric_limit
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (o : TangentOrientationSection M) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop) :
    ∃ P : MetricCompactLimit
        ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0),
      (∀ k, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData P.maps k) ∧
      ConnectedSpace P.limit.M ∧
      (∀ n, IsCompact (closure (P.maps.source n))) ∧
      (∀ n, IsConnected (P.maps.source n)) ∧
      ∀ n, closure (P.maps.source n) ⊆ P.maps.source (n + 1) := by
  let X := (highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0
  have hcomplete : SeqMetricComplete X := by
    refine ⟨fun i => ?_⟩
    let _ : CompactSpace (X.obj i).M := ‹CompactSpace M›
    exact (RiemannianMetricComplete.of_compact (X.obj i).metric).complete
  obtain ⟨C, hC, hbounds⟩ := exists_high_curvature_rescaled_curvature_derivative_bounds.{u}
  have hjets : ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in atTop, HasLocalCurvDerivBound (X.obj i) (X.obj i).basepoint R p C := by
    intro R hR p
    obtain ⟨Q0, hQ0, hbound⟩ := hbounds M T hT S hS o R 0 hR le_rfl
    refine ⟨C R p, (hC R p).le, ?_⟩
    filter_upwards [hscalar.eventually_ge_atTop Q0] with i hi
    intro y hy
    exact (hbound (x i) (t i) (htmem i) hi).2 0 (by norm_num) 0 (by norm_num) y hy p
  obtain ⟨P, hcanonical, _, hgeometry⟩ :=
    exists_canonical_metric_compact_limit_with_source_geometry_of_local_curvature_injectivity
      X hcomplete (fun _ => ‹ConnectedSpace M›) hjets (fun r hr =>
        highCurvatureFlowSequence_hasInjRadiusAt_eventually_on_closed_ball
          hT S hS o x t htmem htpos hpos hscalar hr.le)
  exact ⟨P, hcanonical, hgeometry⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end x_descaf_design_111_05
