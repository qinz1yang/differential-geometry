module

public import DifferentialGeometry.Geometry.Neck.LocalMetricComparison
public import DifferentialGeometry.Geometry.Metric.TensorInner.ClosedBallTensorNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessTransport
public import DifferentialGeometry.Analysis.Real.SqrtBounds
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Metric.TensorInner.MetricDifference
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic

public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology ENNReal


namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Analysis.Real

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

section OpenComparison

variable {N M : Type u}
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.openPullback_metricDerivNorm
    {h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞} {K : Set N} {times : Set ℝ}
    {order : ℕ} {eps : ℝ} (P : DifferentialGeometry.Geometry.Neck.MetricComparisonOn h g F K times order eps)
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ F.source)
    (hUK : (U : Set N) ⊆ K) (s : ℝ) (a : ℕ) (y : U) :
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a (openPullbackMetric F U hU (g s))
        ((h s).restrictOpen U) ((h s).restrictOpen U) y =
      tensor02CovDerivNormWith (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a (P.jet 0 s) (h s) (h s) (y : N) := by
  exact P.metricDerivNorm_of_local_metric U hUK s (openPullbackMetric F U hU (g s))
    (openPullbackMetric_inner F U hU (g s)) a y

end OpenComparison

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N] [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N)]

variable {h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}
  {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
  {F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞} {K : Set N} {J : Set ℝ}
  {order : ℕ} {eps : ℝ}

omit [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N)] [SigmaCompactSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.metricUniformEquivalentOn
    (C : DifferentialGeometry.Geometry.Neck.MetricComparisonOn h g F K J order eps)
    (heps : 0 ≤ eps) (heps1 : eps < 1) {s : ℝ} (hs : s ∈ J) :
    MetricUniformEquivalentOn (Subtype.val ⁻¹' K : Set (sourceOpen F))
      (witnessModelMetric F h s) (witnessPullbackMetric F g s) (witnessLambda eps) := by
  refine ⟨one_le_witnessLambda heps heps1, ?_⟩
  intro y hy v
  obtain ⟨hlow, hhigh⟩ := C.equivalence s hs (y : N) hy v
  have hpb : (witnessPullbackMetric F g s).inner y v v =
      C.pullback s (y : N) (fun _ => v) := by
    rw [witnessPullbackMetric, openPullbackMetric_inner]
    exact (C.pullback_eq s (y : N) hy (fun _ => v)).symm
  have href : (witnessModelMetric F h s).inner y v v = (h s).inner (y : N) v v := rfl
  constructor
  · simpa only [hpb, href, witnessLambda, inv_inv] using hlow
  · rw [hpb, href]
    exact hhigh.trans (mul_le_mul_of_nonneg_right (one_add_le_witnessLambda heps heps1)
      (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (h s) (y : N) v))

theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.metricCovDerivOrderBoundOn
    (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N) (hg₀ : RiemannianMetricComplete g₀)
    (p : N) {R : ℝ} (hR : 0 < R)
    (C : DifferentialGeometry.Geometry.Neck.MetricComparisonOn h g F (riemannianClosedBallOf g₀ p R) J order eps)
    {s : ℝ} (hs : s ∈ J) {a : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ order) :
    MetricCovDerivOrderBoundOn
      (Subtype.val ⁻¹' riemannianClosedBallOf g₀ p R : Set (sourceOpen F)) a
      (witnessPullbackMetric F g s) (witnessModelMetric F h s) eps := by
  let V := sourceOpen F
  let A := metricTensorField (witnessPullbackMetric F g s)
  let B := restrictOpen0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 2 (V := V) (C.pullback s)
  let O : Set V := Subtype.val ⁻¹' riemannianBallOf g₀ p R
  have hO : IsOpen O :=
    (isOpen_lt (continuous_riemannianEDist g₀ p) continuous_const).preimage continuous_subtype_val
  have hclosure : closure O = (Subtype.val ⁻¹' riemannianClosedBallOf g₀ p R : Set V) := by
    calc
      closure O = (Subtype.val : V → N) ⁻¹' closure (riemannianBallOf g₀ p R) := by
        exact (IsOpenMap.preimage_closure_eq_closure_preimage (f := (Subtype.val : V → N))
          V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap continuous_subtype_val _).symm
      _ = _ := congrArg (fun A : Set N => (Subtype.val : V → N) ⁻¹' A)
        (Geometry.Metric.closure_riemannianBallOf g₀ hg₀ p hR)
  have hAB : ∀ y ∈ O, A y = B y := by
    intro y hy
    have hyK : (y : N) ∈ riemannianClosedBallOf g₀ p R := by
      change riemannianEDistOf g₀ p (y : N) ≤ ENNReal.ofReal R
      exact hy.le
    apply DifferentialGeometry.Geometry.TensorField.tensor0SSpace_ext 2 y
    intro v
    change metricTensorField (witnessPullbackMetric F g s) y v = C.pullback s (y : N) v
    rw [metricTensorField_apply, witnessPullbackMetric, openPullbackMetric_inner]
    exact (C.pullback_eq s (y : N) hyK v).symm
  intro y hy
  have hyclosure : y ∈ closure O := by rw [hclosure]; exact hy
  have hnorm := Geometry.Metric.tensor02CovDerivNormWith_eq_on_closure
    (witnessModelMetric F h s) (witnessModelMetric F h s) A B hO hAB a hyclosure
  have hactual : metricCovDerivNorm a (witnessPullbackMetric F g s) (witnessModelMetric F h s) y =
      tensor02CovDerivNormWith a A (witnessModelMetric F h s) (witnessModelMetric F h s) y := by
    simp only [metricCovDerivNorm, tensor02CovDerivNormWith, A,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field]
  have hrestrict : tensor02CovDerivNormWith a B (witnessModelMetric F h s)
      (witnessModelMetric F h s) y =
      tensor02CovDerivNormWith a (C.pullback s) (h s) (h s) (y : N) :=
    Geometry.Metric.Convergence.tensor02CovDerivNormWith_restrictOpen0S V (h s) (h s) (C.pullback s) a y
  have hfield : tensor02CovDeriv (C.pullback s) (h s) a = tensor02CovDeriv (C.jet 0 s) (h s) a := by
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 1 := ⟨a - 1, by omega⟩
    rw [DifferentialGeometry.Geometry.Neck.MetricComparisonOn.jet_zero_eq C, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02CovDeriv_sub_metricTensorField]
  have hjetnorm : tensor02CovDerivNormWith a (C.pullback s) (h s) (h s) (y : N) =
      tensor02CovDerivNormWith a (C.jet 0 s) (h s) (h s) (y : N) := by
    unfold tensor02CovDerivNormWith
    rw [hfield]
  rw [hactual, hnorm, hrestrict, hjetnorm]
  exact C.close a 0 (by simpa only [mul_zero, add_zero] using ha) s hs (y : N) hy

theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.riemannOp_sub_norm_le
    (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N) (hg₀ : RiemannianMetricComplete g₀)
    (p : N) {R : ℝ} (hR : 0 < R)
    (C : DifferentialGeometry.Geometry.Neck.MetricComparisonOn h g F (riemannianClosedBallOf g₀ p R) J order eps)
    (heps : 0 ≤ eps) (heps1 : eps < 1) (horder : 2 ≤ order)
    {s : ℝ} (hs : s ∈ J) {y : sourceOpen F}
    (hy : (y : N) ∈ riemannianClosedBallOf g₀ p R) (v w u : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
    Real.sqrt ((witnessModelMetric F h s).inner y
      (riemannOp (cov := leviCivitaConnection (witnessPullbackMetric F g s)) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (witnessPullbackMetric F g s)) y v w u -
        riemannOp (cov := leviCivitaConnection (witnessModelMetric F h s)) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (witnessModelMetric F h s)) y v w u)
      (riemannOp (cov := leviCivitaConnection (witnessPullbackMetric F g s)) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (witnessPullbackMetric F g s)) y v w u -
        riemannOp (cov := leviCivitaConnection (witnessModelMetric F h s)) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (witnessModelMetric F h s)) y v w u)) ≤
      witnessRiemannC eps * Real.sqrt ((witnessModelMetric F h s).inner y v v) *
        Real.sqrt ((witnessModelMetric F h s).inner y w w) *
        Real.sqrt ((witnessModelMetric F h s).inner y u u) := by
  have hEq := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.metricUniformEquivalentOn C heps heps1 hs
  have hJet1 := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.metricCovDerivOrderBoundOn g₀ hg₀ p hR C hs (a := 1) le_rfl (by omega)
  have hJet2 := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.metricCovDerivOrderBoundOn g₀ hg₀ p hR C hs (a := 2) (by omega) horder
  have hh := Bounds.riemannDiff_gJet_le (witnessModelMetric F h s) (witnessPullbackMetric F g s)
    hEq hJet1 hJet2 hy v w u
  exact sqrt_le_mul_sqrt_of_le_sq_mul (witnessRiemannC_nonneg heps heps1)
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg _ _ _) (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg _ _ _) (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg _ _ _) hh

theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.riemannOp_norm_le
    (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N) (hg₀ : RiemannianMetricComplete g₀)
    (p : N) {R : ℝ} (hR : 0 < R)
    (C : DifferentialGeometry.Geometry.Neck.MetricComparisonOn h g F (riemannianClosedBallOf g₀ p R) J order eps)
    (heps : 0 ≤ eps) (heps1 : eps < 1) (horder : 2 ≤ order)
    {s : ℝ} (hs : s ∈ J) {y : sourceOpen F}
    (hy : (y : N) ∈ riemannianClosedBallOf g₀ p R)
    {Kb : ℝ} (hKb0 : 0 ≤ Kb)
    (hKb : ∀ a b c : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      (witnessModelMetric F h s).inner y
        (riemannOp (cov := leviCivitaConnection (witnessModelMetric F h s)) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (witnessModelMetric F h s)) y a b c)
        (riemannOp (cov := leviCivitaConnection (witnessModelMetric F h s)) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (witnessModelMetric F h s)) y a b c) ≤
        Kb * (witnessModelMetric F h s).inner y a a *
          (witnessModelMetric F h s).inner y b b * (witnessModelMetric F h s).inner y c c)
    (v w u : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
    Real.sqrt ((witnessPullbackMetric F g s).inner y
      (riemannOp (cov := leviCivitaConnection (witnessPullbackMetric F g s)) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (witnessPullbackMetric F g s)) y v w u)
      (riemannOp (cov := leviCivitaConnection (witnessPullbackMetric F g s)) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (witnessPullbackMetric F g s)) y v w u)) ≤
      witnessLambda eps ^ 2 * (witnessRiemannC eps + Real.sqrt Kb) *
        Real.sqrt ((witnessPullbackMetric F g s).inner y v v) *
        Real.sqrt ((witnessPullbackMetric F g s).inner y w w) *
        Real.sqrt ((witnessPullbackMetric F g s).inner y u u) := by
  let href := witnessModelMetric F h s
  let pb := witnessPullbackMetric F g s
  let L := witnessLambda eps
  have hEq := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.metricUniformEquivalentOn C heps heps1 hs
  have hL1 : 1 ≤ L := hEq.1
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hL0 : 0 ≤ L := hLpos.le
  have hA (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
      Real.sqrt (pb.inner y v v) ≤ Real.sqrt L * Real.sqrt (href.inner y v v) := by
    calc Real.sqrt (pb.inner y v v) ≤ Real.sqrt (L * href.inner y v v) :=
        Real.sqrt_le_sqrt (hEq.2 y hy v).2
      _ = _ := Real.sqrt_mul hL0 _
  have hB (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
      Real.sqrt (href.inner y v v) ≤ Real.sqrt L * Real.sqrt (pb.inner y v v) := by
    have hlow := (hEq.2 y hy v).1
    have hup : href.inner y v v ≤ L * pb.inner y v v := by
      have hmul := mul_le_mul_of_nonneg_left hlow hL0
      rw [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at hmul
      exact hmul
    exact (Real.sqrt_le_sqrt hup).trans_eq (Real.sqrt_mul hL0 _)
  let Rv := riemannOp (cov := leviCivitaConnection pb) (hcov := leviCivitaConnection_contMDiffCovariantDerivative pb) y v w u
  let Rh := riemannOp (cov := leviCivitaConnection href) (hcov := leviCivitaConnection_contMDiffCovariantDerivative href) y v w u
  have htri : Real.sqrt (href.inner y Rv Rv) ≤
      Real.sqrt (href.inner y (Rv - Rh) (Rv - Rh)) + Real.sqrt (href.inner y Rh Rh) := by
    have hh := DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_add_le href y (Rv - Rh) Rh
    rwa [sub_add_cancel] at hh
  have hDb := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.riemannOp_sub_norm_le g₀ hg₀ p hR C heps heps1 horder hs hy v w u
  have hRhb : Real.sqrt (href.inner y Rh Rh) ≤
      Real.sqrt Kb * Real.sqrt (href.inner y v v) * Real.sqrt (href.inner y w w) *
        Real.sqrt (href.inner y u u) := by
    apply sqrt_le_mul_sqrt_of_le_sq_mul (Real.sqrt_nonneg Kb)
      (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg _ _ _) (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg _ _ _) (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg _ _ _)
    rw [Real.sq_sqrt hKb0]
    exact hKb v w u
  have hsum : Real.sqrt (href.inner y Rv Rv) ≤
      (witnessRiemannC eps + Real.sqrt Kb) *
        (Real.sqrt (href.inner y v v) * Real.sqrt (href.inner y w w) *
          Real.sqrt (href.inner y u u)) := by
    calc Real.sqrt (href.inner y Rv Rv) ≤
        Real.sqrt (href.inner y (Rv - Rh) (Rv - Rh)) + Real.sqrt (href.inner y Rh Rh) := htri
      _ ≤ witnessRiemannC eps * Real.sqrt (href.inner y v v) * Real.sqrt (href.inner y w w) *
          Real.sqrt (href.inner y u u) +
          Real.sqrt Kb * Real.sqrt (href.inner y v v) * Real.sqrt (href.inner y w w) *
          Real.sqrt (href.inner y u u) := add_le_add hDb hRhb
      _ = _ := by ring
  have hC0 : 0 ≤ witnessRiemannC eps + Real.sqrt Kb :=
    add_nonneg (witnessRiemannC_nonneg heps heps1) (Real.sqrt_nonneg Kb)
  have hr4 : Real.sqrt L ^ 4 = L ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hL0]
  calc Real.sqrt (pb.inner y Rv Rv) ≤ Real.sqrt L * Real.sqrt (href.inner y Rv Rv) := hA Rv
    _ ≤ Real.sqrt L * ((witnessRiemannC eps + Real.sqrt Kb) *
        (Real.sqrt (href.inner y v v) * Real.sqrt (href.inner y w w) *
          Real.sqrt (href.inner y u u))) := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg L)
    _ ≤ Real.sqrt L * ((witnessRiemannC eps + Real.sqrt Kb) *
        ((Real.sqrt L * Real.sqrt (pb.inner y v v)) *
          (Real.sqrt L * Real.sqrt (pb.inner y w w)) *
          (Real.sqrt L * Real.sqrt (pb.inner y u u)))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg L)
      apply mul_le_mul_of_nonneg_left _ hC0
      exact mul_le_mul
        (mul_le_mul (hB v) (hB w) (Real.sqrt_nonneg _) (by positivity)) (hB u)
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [← hr4]; ring

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
