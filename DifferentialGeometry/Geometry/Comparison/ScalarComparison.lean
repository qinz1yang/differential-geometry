module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.TensorField.Evaluation
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower
public import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
public import DifferentialGeometry.Geometry.Curvature.RicciRestriction
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Curvature.SectionalPerturbation
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic
public import DifferentialGeometry.Geometry.Neck.LocalMetricComparison
public import DifferentialGeometry.Geometry.Neck.NeckCurvatureNorm
public import DifferentialGeometry.Geometry.Curvature.Metric.MetricRicciDifference
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.BoundedGeometry
public import DifferentialGeometry.Geometry.Curvature.Bounds.Supremum
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Curvature
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.OpenTensorJets
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Geometry.Metric.CompleteMetricExists
public import DifferentialGeometry.Geometry.Metric.Convergence.MetricComparisonTower
public import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalNorm
public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion


@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

omit [T2Space M] [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.jet_eq_of_genuine_towers
    {h : ℝ → SmoothRiemannianMetric I N} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {F : N → M} {U : Set N} {J : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : Neck.MetricComparisonOn h g F U J order eps) (hJ : UniqueDiffOn ℝ J)
    (A B : ℕ → ℝ → TensorField.Coordinates.Field.Tensor0SField (I := I) (M := N) (n := ∞) 2)
    (hA : ∀ q s, s ∈ J → ∀ y ∈ U,
      HasDerivWithinAt (fun r => A q r y) (A (q + 1) s y) J s)
    (hB : ∀ q s, s ∈ J → ∀ y ∈ U,
      HasDerivWithinAt (fun r => B q r y) (B (q + 1) s y) J s)
    (hzero : ∀ s ∈ J, ∀ y ∈ U, ∀ v : Fin 2 → TangentSpace I y,
      C.pullback s y v - (h s).inner y (v 0) (v 1) = A 0 s y v - B 0 s y v) :
    ∀ q s, s ∈ J → ∀ y ∈ U, C.jet q s y = A q s y - B q s y := by
  intro q s hs y hy
  ext v
  apply DifferentialGeometry.Analysis.derivWithin_tower_eq_of_hasDerivWithinAt hJ
    (fun j r => C.jet j r y v) (fun j r => A j r y v - B j r y v)
    (fun j r hr => C.jet_succ j r hr y hy v) ?_ ?_ q s hs
  · intro j r hr
    exact ((tensor0SEvalCLM (I := I) (M := N) (x := y) v).hasFDerivAt.comp_hasDerivWithinAt
      r (hA j r hr y hy)).sub
      ((tensor0SEvalCLM (I := I) (M := N) (x := y) v).hasFDerivAt.comp_hasDerivWithinAt
        r (hB j r hr y hy))
  · intro r hr
    exact (C.jet_zero r y v).trans (hzero r hr y hy v)

end DifferentialGeometry.Geometry.Comparison


namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {M N : Type u}
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance comparisonCurvatureSourceC1 : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
private theorem pullbackMetricOn_rm04
    (F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) (U : TopologicalSpace.Opens N)
    (hU : (U : Set N) ⊆ F.source) (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (y : U) (a b c d : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
    metricRm04StandardAt (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g) y a b c d =
      metricRm04StandardAt g (F (y : N)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (y : N) a)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (y : N) b) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (y : N) c)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (y : N) d) := by
  rw [show DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g =
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        (g.restrictOpen (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          (⟨(F : N → M) '' (U : Set N), image_opens_isOpen F hU⟩ :
            TopologicalSpace.Opens M))
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo F hU) from rfl,
    metricRm04Standard_pullback, metricRm04StandardAt_restrictOpen]
  simp only [DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo]
  rw [mfderiv_subtype_val (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (⟨F '' (U : Set N), image_opens_isOpen F hU⟩ : TopologicalSpace.Opens M)]
  rfl

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.secLower_image
    {h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞} {A : Set N} {times : Set ℝ}
    {order : ℕ} {eps c K : ℝ} (P : Neck.MetricComparisonOn h g F A times order eps)
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ F.source)
    (hUA : (U : Set N) ⊆ A) {s : ℝ} (hs : s ∈ times)
    (heps : eps ≤ 1 / 2) (horder : 2 ≤ order) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hsec : SecLower (h s) c U)
    (hrm : ∀ y ∈ (U : Set N), normSq0S (h s) y 4 (metricRm04At (h s) y) ≤ K ^ 2) :
    SecLower (g s) (c - 4 * eps * (c + 360 + K)) (F '' (U : Set N)) := by
  rintro _ ⟨y, hy, rfl⟩ v w
  let yU : U := ⟨y, hy⟩
  let G := (h s).restrictOpen U
  let gp := DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)
  have hsmall : ∀ a : ℕ, a ≤ 2 → DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a gp G G yU ≤ eps := by
    intro a ha
    rw [P.metricDerivNorm_of_local_metric U hUA s (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)) (fun z v w => DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner F U hU (g s) z v w)]
    exact P.close a 0 (by omega) s hs y (hUA hy)
  have hsecG : ∀ a b : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel yU,
      c * (G.inner yU a a * G.inner yU b b - G.inner yU a b ^ 2) ≤
        metricRm04StandardAt G yU a b b a := by
    intro a b
    dsimp only [G]
    rw [metricRm04StandardAt_restrictOpen]
    simp only [mfderiv_subtype_val_apply]
    exact hsec y hy a b
  have hRmG : ∀ a b d : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel yU,
      Real.sqrt (G.inner yU (riemannOp (cov := leviCivitaConnection G) (hcov := leviCivitaConnection_contMDiffCovariantDerivative G) yU a b d)
        (riemannOp (cov := leviCivitaConnection G) (hcov := leviCivitaConnection_contMDiffCovariantDerivative G) yU a b d)) ≤ K * Real.sqrt (G.inner yU a a) *
        Real.sqrt (G.inner yU b b) * Real.sqrt (G.inner yU d d) := by
    intro a b d
    have hn : normSq0S G yU 4 (metricRm04At G yU) ≤ K ^ 2 := by
      simpa only [G, DifferentialGeometry.Geometry.Neck.rmNormSq_restrictOpen] using hrm y hy
    have hh := riemannOp_normSq_le_of_rmNormSq_le G yU hn a b d
    have heq : K ^ 2 * G.inner yU a a * G.inner yU b b * G.inner yU d d =
        (K * Real.sqrt (G.inner yU a a) * Real.sqrt (G.inner yU b b) *
          Real.sqrt (G.inner yU d d)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg G yU a),
        Real.sq_sqrt (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg G yU b), Real.sq_sqrt (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg G yU d)]
    rw [heq] at hh
    exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (by positivity))
  let D := (F.isLocalDiffeomorphAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (hU hy)).mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨a, ha⟩ := D.surjective v
  obtain ⟨b, hb⟩ := D.surjective w
  have ha' : mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y a = v := ha
  have hb' : mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y b = w := hb
  let aU : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel yU := a
  let bU : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel yU := b
  have haU : mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (yU : N) aU = v := ha'
  have hbU : mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (yU : N) bU = w := hb'
  have hh := metricRm04_lower_bound_of_small_metric_derivatives gp G yU heps hc hK
    hsmall hsecG hRmG aU bU
  dsimp only [gp] at hh
  rw [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner F U hU (g s) yU aU aU,
    DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner F U hU (g s) yU bU bU,
    DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner F U hU (g s) yU aU bU,
    pullbackMetricOn_rm04 F U hU (g s) yU aU bU bU aU] at hh
  rw [haU, hbU] at hh
  exact hh

end DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Comparison

open _root_.Bundle Filter Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open scoped _root_.Manifold ContDiff

universe u

section OpenComparison

variable {N M : Type u}
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace N] in
private theorem slabPullbackMetricOn_ricci
    (F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ F.source)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (y : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
    ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g) y v w =
      ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g (F (y : N))
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (y : N) v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (y : N) w) := by
  let V : TopologicalSpace.Opens M := ⟨F '' (U : Set N), image_opens_isOpen F hU⟩
  let : SigmaCompactSpace V :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel V.isOpen)
  let Φ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo F hU
  have slabPullbackMetricOn_ricci_pullback :=
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricciTensor_pullback (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g.restrictOpen V) Φ y v w
  have slabPullbackMetricOn_ricci_restrict :=
    RicciRestriction.ricciTensor_restrictOpen (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g V (Φ y)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y w)
  have slabPullbackMetricOn_ricci_subtype_v :=
    mfderiv_subtype_val_apply V (Φ y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y v)
  have slabPullbackMetricOn_ricci_subtype_w :=
    mfderiv_subtype_val_apply V (Φ y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y w)
  have slabPullbackMetricOn_ricci_mfderiv_v :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo F hU y v
  have slabPullbackMetricOn_ricci_mfderiv_w :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo F hU y w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn]
  calc
    ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        (g.restrictOpen V) Φ) y v w
        = ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g.restrictOpen V) (Φ y)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y w) :=
          slabPullbackMetricOn_ricci_pullback
    _ = ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g ((Φ y : V) : M)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Subtype.val : V → M) (Φ y : V)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y v))
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Subtype.val : V → M) (Φ y : V)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y w)) :=
          slabPullbackMetricOn_ricci_restrict
    _ = ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g ((Φ y : V) : M)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y w) := by
          rw [slabPullbackMetricOn_ricci_subtype_v,
            slabPullbackMetricOn_ricci_subtype_w]
    _ = ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g ((Φ y : V) : M)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (y : N) v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (y : N) w) := by
          rw [slabPullbackMetricOn_ricci_mfderiv_v,
            slabPullbackMetricOn_ricci_mfderiv_w]
    _ = ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g (F (y : N))
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (y : N) v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (y : N) w) := rfl

theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.ricciQuadratic_sub_le
    {h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞} {K : Set N} {times : Set ℝ}
    {order : ℕ} {eps : ℝ} (P : Neck.MetricComparisonOn h g F K times order eps)
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ F.source)
    (hUK : (U : Set N) ⊆ K) (horder : 2 ≤ order)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hsmall : (Module.finrank ℝ ThreeSpace : ℝ) * eps ≤ 1 / 2)
    {s : ℝ} (hs : s ∈ times) (y : U) (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
    |ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g s) (F (y : N))
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (y : N) v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (y : N) v) -
      ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (h s) (y : N) v v| ≤
      (Module.finrank ℝ ThreeSpace : ℝ) * (432 * eps) * (h s).inner (y : N) v v := by
  let : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
  have hjet (a : ℕ) (ha : a ≤ 2) :
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s))
        ((h s).restrictOpen U) ((h s).restrictOpen U) y ≤ eps := by
    rw [P.metricDerivNorm_of_local_metric U hUK s (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)) (fun z v w => DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner F U hU (g s) z v w)]
    exact P.close a 0 (by omega) s hs (y : N) (hUK y.2)
  have hb := DifferentialGeometry.Geometry.Curvature.abs_ricciTensor_sub_le_of_metric_jets
    ((h s).restrictOpen U) (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)) y heps heps1 hsmall hjet v
  have hp := slabPullbackMetricOn_ricci F U hU (g s) y v v
  have hr := DifferentialGeometry.Geometry.Curvature.RicciRestriction.ricciTensor_restrictOpen (h s) U y v v
  erw [mfderiv_subtype_val_apply] at hr
  have herror := congrArg₂ (fun r q : ℝ => |r - q|) hp hr
  exact (le_of_eq herror.symm).trans hb

end OpenComparison

end DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Topology.Homotopy.LoopModel
open Set

section ScalarArithmetic

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]

private theorem nine_inv_riemannDiffC_le (eps : ℝ) (heps0 : 0 ≤ eps) (heps : eps ≤ 1 / 4) :
    9 * (1 - eps)⁻¹ * DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC (1 - eps)⁻¹ eps eps ≤ 228 * eps := by
  have hpos : 0 < 1 - eps := by linarith
  let L : ℝ := (1 - eps)⁻¹
  have hL1 : 1 ≤ L := by
    rw [show L = (1 - eps)⁻¹ from rfl, le_inv_comm₀ zero_lt_one hpos, inv_one]
    linarith
  have hL0 : 0 ≤ L := le_trans zero_le_one hL1
  have hLle : L ≤ 4 / 3 := by
    rw [show L = (1 - eps)⁻¹ from rfl, inv_le_comm₀ hpos (by norm_num)]
    linarith
  have h4 : L ^ 4 ≤ (4 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ hL0 hLle 4
  have h5 : L ^ 5 ≤ (4 / 3 : ℝ) ^ 5 := pow_le_pow_left₀ hL0 hLle 5
  have h6 : L ^ 6 ≤ (4 / 3 : ℝ) ^ 6 := pow_le_pow_left₀ hL0 hLle 6
  have h7 : L ^ 7 ≤ (4 / 3 : ℝ) ^ 7 := pow_le_pow_left₀ hL0 hLle 7
  have hsq : eps ^ 2 ≤ eps / 4 := by nlinarith
  have h1 : L ^ 5 * eps ≤ (4 / 3 : ℝ) ^ 5 * eps :=
    mul_le_mul_of_nonneg_right h5 heps0
  have h2 : L ^ 6 * eps ^ 2 ≤ (4 / 3 : ℝ) ^ 6 * (eps / 4) := by
    exact mul_le_mul h6 hsq (sq_nonneg _) (by positivity)
  have h3 : L ^ 7 * eps ^ 2 ≤ (4 / 3 : ℝ) ^ 7 * (eps / 4) := by
    exact mul_le_mul h7 hsq (sq_nonneg _) (by positivity)
  have h4' : L ^ 4 * eps ≤ (4 / 3 : ℝ) ^ 4 * eps :=
    mul_le_mul_of_nonneg_right h4 heps0
  rw [show (1 - eps)⁻¹ = L from rfl]
  unfold DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC
  nlinarith [h1, h2, h3, h4', heps0, hL0]

private theorem scalar_bound_arith (eps Kb : ℝ) (heps0 : 0 ≤ eps) (heps : eps ≤ 1 / 4)
    (hKb0 : 0 ≤ Kb) :
    9 * (1 - eps)⁻¹ * DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC (1 - eps)⁻¹ eps eps +
      3 * ((1 - eps)⁻¹ - 1) * Kb ≤ 243 * (eps + eps * Kb) := by
  have hpos : 0 < 1 - eps := by linarith
  let L : ℝ := (1 - eps)⁻¹
  have hL1 : 1 ≤ L := by
    rw [show L = (1 - eps)⁻¹ from rfl, le_inv_comm₀ zero_lt_one hpos, inv_one]
    linarith
  have hL0 : 0 ≤ L := le_trans zero_le_one hL1
  have hLle : L ≤ 4 / 3 := by
    rw [show L = (1 - eps)⁻¹ from rfl, inv_le_comm₀ hpos (by norm_num)]
    linarith
  have hR : 9 * L * DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC L eps eps ≤ 228 * eps := by
    simpa only [L] using nine_inv_riemannDiffC_le eps heps0 heps
  have hmul : L * (1 - eps) = 1 := by
    rw [show L = (1 - eps)⁻¹ from rfl, inv_mul_cancel₀ (ne_of_gt hpos)]
  have hLm1 : L - 1 ≤ 4 * eps / 3 := by
    have heq : L - 1 = eps * L := by nlinarith
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hLle heps0]
  have hKbterm : 3 * (L - 1) * Kb ≤ 4 * eps * Kb := by
    have h : 3 * (L - 1) ≤ 4 * eps := by nlinarith
    exact mul_le_mul_of_nonneg_right h hKb0
  rw [show (1 - eps)⁻¹ = L from rfl]
  nlinarith [hR, hKbterm, heps0, hKb0]


omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
private theorem metricComparisonOn_scalar_sub_le_ricci
    {h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞}
    {A : Set N} {times : Set ℝ} {order : ℕ} {eps Kb : ℝ}
    (C : Neck.MetricComparisonOn h g (F : N → M) A times order eps)
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ F.source)
    (hUA : (U : Set N) ⊆ A) {s : ℝ} (hs : s ∈ times)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1 / 4) (horder : 2 ≤ order)
    (hKb0 : 0 ≤ Kb)
    {y : N} (hy : y ∈ U)
    (hRic : ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      |ricciTensor (h s) y v w| ≤
        Kb * Real.sqrt ((h s).inner y v v) * Real.sqrt ((h s).inner y w w)) :
    |metricScalarAt (g s) (F y) - metricScalarAt (h s) y| ≤ 243 * (eps + eps * Kb) := by
  let G := (h s).restrictOpen U
  let gp := DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)
  let yU : U := ⟨y, hy⟩
  have hpos : 0 < 1 - eps := by linarith
  have hlam1 : 1 ≤ (1 - eps)⁻¹ := by
    rw [le_inv_comm₀ zero_lt_one hpos, inv_one]
    linarith
  have hlam2 : 1 + eps ≤ (1 - eps)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hpos]
    nlinarith [sq_nonneg eps]
  have hEq : MetricUniformEquivalentOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U) (K := (Set.univ : Set U)) G gp ((1 - eps)⁻¹) := by
    refine ⟨hlam1, ?_⟩
    intro z _ v
    have hh := C.equivalence s hs (z : N) (hUA z.2) v
    rw [C.pullback_eq s (z : N) (hUA z.2) (fun _ => v)] at hh
    change ((1 - eps)⁻¹)⁻¹ * G.inner z v v ≤ gp.inner z v v ∧
      gp.inner z v v ≤ (1 - eps)⁻¹ * G.inner z v v
    dsimp only [G, gp]
    rw [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner, SmoothRiemannianMetric.restrictOpen_inner]
    constructor
    · simpa only [inv_inv] using hh.1
    · exact hh.2.trans (mul_le_mul_of_nonneg_right hlam2
        (Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (h s) (z : N) v))
  have hJet (a : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ 2) :
      MetricCovDerivOrderBoundOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U) (K := (Set.univ : Set U)) a gp G eps := by
    intro z _hz
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 1 := ⟨a - 1, by omega⟩
    have hh := Convergence.CovariantDerivative.covNorm_le_add (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U) (b + 1) gp G G z
    rw [Convergence.CovariantDerivative.covNorm_self_succ, zero_add] at hh
    refine hh.trans ?_
    rw [C.metricDerivNorm_of_local_metric U hUA s gp
      (fun z v w => DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner F U hU (g s) z v w) (b + 1) z]
    exact C.close (b + 1) 0 (by omega) s hs (z : N) (hUA z.2)
  have hRicU (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel yU) :
      |ricciTensor G yU v w| ≤ Kb * Real.sqrt (G.inner yU v v) * Real.sqrt (G.inner yU w w) := by
    dsimp only [G]
    rw [DifferentialGeometry.Geometry.Curvature.RicciRestriction.ricciTensor_restrictOpen,
      SmoothRiemannianMetric.restrictOpen_inner, SmoothRiemannianMetric.restrictOpen_inner]
    simp only [mfderiv_subtype_val_apply]
    exact hRic v w
  have hmain := Convergence.Curvature.abs_metricScalarAt_sub_le_of_jetBounds (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M' := U)
    (K := (Set.univ : Set U)) G gp hEq (hJet 1 le_rfl (by norm_num))
    (hJet 2 (by norm_num) le_rfl) (mem_univ yU) hRicU
  rw [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.metricScalarAt_pullbackMetricOn F U hU (g s) yU,
    DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen (h s) U yU] at hmain
  have hdim : (Module.finrank ℝ ThreeSpace : ℝ) = 3 := by
    rw [show Module.finrank ℝ ThreeSpace = 3 from finrank_euclideanSpace_fin]
    norm_num
  rw [hdim] at hmain
  exact hmain.trans (by
    have h := scalar_bound_arith eps Kb heps heps1 hKb0
    norm_num at h ⊢
    exact h)


end ScalarArithmetic

section RowThree

universe u

variable {P N : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P] [T2Space P] [SigmaCompactSpace P]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace N] [SigmaCompactSpace P] in
theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.abs_metricScalarAt_sub_le_of_rm_bound
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P} {g' : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}
    {F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P N ∞} {U : TopologicalSpace.Opens P} {order : ℕ}
    {delta K : ℝ} (C : Neck.MetricComparisonOn (fun _ => g) (fun _ => g') (F : P → N) U {0} order delta)
    (hU : (U : Set P) ⊆ F.source) (hdelta0 : 0 ≤ delta) (hdelta : delta ≤ 1 / 4)
    (horder : 2 ≤ order) {y : P} (hy : y ∈ U)
    (hK : Real.sqrt (normSq0S g y 4 (metricRm04At g y)) ≤ K) :
    |metricScalarAt g' (F y) - metricScalarAt g y| ≤ 243 * (delta + delta * (3 * K)) := by
  have hK0 : 0 ≤ K := (Real.sqrt_nonneg _).trans hK
  have hB : normSq0S g y 4 (metricRm04At g y) ≤ K ^ 2 := by
    have h0 := normSq0S_nonneg g y 4 (metricRm04At g y)
    have h1 := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg (normSq0S g y 4 (metricRm04At g y))]
  have hop : ∀ a b c : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      Real.sqrt (g.inner y (riemannOp (cov := leviCivitaConnection g)
          (hcov := leviCivitaConnection_contMDiffCovariantDerivative g) y a b c)
          (riemannOp (cov := leviCivitaConnection g)
            (hcov := leviCivitaConnection_contMDiffCovariantDerivative g) y a b c)) ≤
        K * Real.sqrt (g.inner y a a) * Real.sqrt (g.inner y b b) *
          Real.sqrt (g.inner y c c) := by
    intro a b c
    have hh := riemannOp_normSq_le_of_rmNormSq_le g y hB a b c
    refine (Real.sqrt_le_sqrt hh).trans (le_of_eq ?_)
    rw [Real.sqrt_mul' _ (Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg g y c),
      Real.sqrt_mul' _ (Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg g y b),
      Real.sqrt_mul' _ (Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg g y a),
      Real.sqrt_sq hK0]
  have hdim : (Module.finrank ℝ ThreeSpace : ℝ) = 3 := by
    rw [show Module.finrank ℝ ThreeSpace = 3 from finrank_euclideanSpace_fin]
    norm_num
  have hRic : ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y, |ricciTensor g y v w| ≤
      (3 * K) * Real.sqrt (g.inner y v v) * Real.sqrt (g.inner y w w) := by
    intro v w
    have h := Convergence.Curvature.abs_ricciTensor_le_of_riemannOp_le g hop v w
    rwa [hdim] at h
  exact metricComparisonOn_scalar_sub_le_ricci (C := C) U hU subset_rfl (s := 0)
    (mem_singleton 0) hdelta0 hdelta horder (by positivity) hy hRic


end RowThree

section RowOne

universe u

variable {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P] [T2Space P] [SigmaCompactSpace P]

omit [SigmaCompactSpace P] in
theorem exists_tolerance_abs_metricScalarAt_sub_lt
    (h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P) (s : ℝ) (y : P) {eta : ℝ} (heta : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace ThreeSpace N]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]
        {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}
        {F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P N ∞}
        {A : Set P} {times : Set ℝ} {order : ℕ},
        Neck.MetricComparisonOn h g (F : P → N) A times order delta →
        ∀ U : TopologicalSpace.Opens P, (U : Set P) ⊆ F.source → (U : Set P) ⊆ A →
        s ∈ times → 2 ≤ order → y ∈ U →
        |metricScalarAt (g s) (F y) - metricScalarAt (h s) y| < eta := by
  let B := normSq0S (h s) y 4 (metricRm04At (h s) y)
  let Kb : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) * Real.sqrt B
  have hKb0 : 0 ≤ Kb := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  let delta : ℝ := min (1 / 4) (eta / (2 * (243 * (1 + Kb))))
  have hdelta0 : 0 < delta := by
    dsimp only [delta]
    exact lt_min (by norm_num) (div_pos heta (by positivity))
  refine ⟨delta, hdelta0, ?_⟩
  intro N _ _ _ _ _ g F A times order C U hU hUA hs horder hy
  have hdelta0' : 0 ≤ delta := hdelta0.le
  have hdelta : delta ≤ 1 / 4 := min_le_left _ _
  have hsmall : 243 * (delta + delta * Kb) < eta := by
    have hden : 0 < 2 * (243 * (1 + Kb)) := by positivity
    have hle : delta ≤ eta / (2 * (243 * (1 + Kb))) := min_le_right _ _
    have hmul : delta * (2 * (243 * (1 + Kb))) ≤ eta := (le_div_iff₀ hden).mp hle
    nlinarith [hKb0, hdelta0']
  have hop : ∀ a b c : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      Real.sqrt ((h s).inner y
        (riemannOp (cov := leviCivitaConnection (h s))
          (hcov := leviCivitaConnection_contMDiffCovariantDerivative (h s)) y a b c)
        (riemannOp (cov := leviCivitaConnection (h s))
          (hcov := leviCivitaConnection_contMDiffCovariantDerivative (h s)) y a b c)) ≤
        Real.sqrt B * Real.sqrt ((h s).inner y a a) *
          Real.sqrt ((h s).inner y b b) * Real.sqrt ((h s).inner y c c) := by
    intro a b c
    have hh := riemannOp_normSq_le_of_rmNormSq_le (h s) y (le_refl B) a b c
    refine (Real.sqrt_le_sqrt hh).trans (le_of_eq ?_)
    rw [Real.sqrt_mul' _ (Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (h s) y c),
      Real.sqrt_mul' _ (Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (h s) y b),
      Real.sqrt_mul' _ (Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (h s) y a)]
  have hRic : ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      |ricciTensor (h s) y v w| ≤
        Kb * Real.sqrt ((h s).inner y v v) * Real.sqrt ((h s).inner y w w) := by
    intro v w
    exact Convergence.Curvature.abs_ricciTensor_le_of_riemannOp_le (h s) hop v w
  exact (metricComparisonOn_scalar_sub_le_ricci (C := C) U hU hUA hs hdelta0' hdelta horder
    hKb0 hy hRic).trans_lt hsmall


end RowOne

end DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Topology.Homotopy.LoopModel
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold I 1 M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [IsManifold I 1 N]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [IsManifold I 1 M] in
private theorem scalar_inner_self_nonneg (g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) : 0 ≤ g.inner x v v := by
  rcases eq_or_ne v 0 with hv | hv
  · rw [hv]
    simp
  · exact le_of_lt (g.pos x v hv)

private theorem scalar_sqrt_le_mul_sqrt_of_le_sq_mul {A F a b c : ℝ} (hF : 0 ≤ F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hA : A ≤ F ^ 2 * a * b * c) :
    Real.sqrt A ≤ F * Real.sqrt a * Real.sqrt b * Real.sqrt c := by
  have hprod : F ^ 2 * a * b * c = (F * Real.sqrt a * Real.sqrt b * Real.sqrt c) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc]
  calc Real.sqrt A ≤ Real.sqrt ((F * Real.sqrt a * Real.sqrt b * Real.sqrt c) ^ 2) := by
        rw [← hprod]
        exact Real.sqrt_le_sqrt hA
    _ = F * Real.sqrt a * Real.sqrt b * Real.sqrt c := Real.sqrt_sq (by positivity)

private theorem scalar_sqrt_scale_triple_le
    {L C D A B T v w u v' w' u' : ℝ}
    (hL : 0 ≤ L) (hCD : 0 ≤ C + D)
    (hT : T ≤ A + B) (hA : A ≤ C * v * w * u) (hB : B ≤ D * v * w * u)
    (hv : v ≤ Real.sqrt L * v') (hw : w ≤ Real.sqrt L * w')
    (hu : u ≤ Real.sqrt L * u')
    (hw0 : 0 ≤ w) (hu0 : 0 ≤ u) (hv'0 : 0 ≤ v') (hw'0 : 0 ≤ w') :
    Real.sqrt L * T ≤ L ^ 2 * (C + D) * v' * w' * u' := by
  have hsum : T ≤ (C + D) * (v * w * u) := by
    calc T ≤ A + B := hT
      _ ≤ C * v * w * u + D * v * w * u := add_le_add hA hB
      _ = (C + D) * (v * w * u) := by ring
  have hprod : v * w * u ≤
      (Real.sqrt L * v') * (Real.sqrt L * w') * (Real.sqrt L * u') :=
    mul_le_mul (mul_le_mul hv hw hw0 (by positivity)) hu hu0 (by positivity)
  have hr4 : Real.sqrt L ^ 4 = L ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hL]
  calc Real.sqrt L * T ≤ Real.sqrt L * ((C + D) * (v * w * u)) :=
        mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg L)
    _ ≤ Real.sqrt L * ((C + D) *
        ((Real.sqrt L * v') * (Real.sqrt L * w') * (Real.sqrt L * u'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hCD)
          (Real.sqrt_nonneg L)
    _ = L ^ 2 * (C + D) * v' * w' * u' := by
        rw [← hr4]
        ring


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [IsManifold I 1 M] [SigmaCompactSpace N] [IsManifold I 1 N] in
private theorem scalar_pullback_riemannOp_norm_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (F : PartialDiffeomorph I I N M (∞ : WithTop ℕ∞))
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ F.source) (y : U)
    {Λ Λ' Λ'' K : ℝ}
    [T2Space U] [IsManifold I 1 U] [BoundarylessManifold I N]
    (hEq : MetricUniformEquivalentOn (I := I) (M := U) ({y} : Set U)
      (h.restrictOpen (I := I) U)
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g) Λ)
    (hJ1 : MetricCovDerivOrderBoundOn (I := I) (M := U) ({y} : Set U) 1
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g) (h.restrictOpen (I := I) U) Λ')
    (hJ2 : MetricCovDerivOrderBoundOn (I := I) (M := U) ({y} : Set U) 2
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g) (h.restrictOpen (I := I) U) Λ'')
    (hmodel : normSq0S (I := I) (h.restrictOpen (I := I) U) y 4
        (metricRm04At (I := I) (h.restrictOpen (I := I) U) y) ≤ K ^ 2)
    (v w u : TangentSpace I y) :
    Real.sqrt ((DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g).inner y
        (riemannOp (cov := leviCivitaConnection (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g)) y v w u)
        (riemannOp (cov := leviCivitaConnection (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g)) y v w u)) ≤
      Λ ^ 2 * (DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ Λ' Λ'' + Real.sqrt (K ^ 2)) *
        Real.sqrt ((DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g).inner y v v) *
        Real.sqrt ((DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g).inner y w w) *
        Real.sqrt ((DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g).inner y u u) := by
  set hM := h.restrictOpen (I := I) U with hMdef
  set pb := DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g with hpbdef
  have hΛ'0 : 0 ≤ Λ' := le_trans (Real.sqrt_nonneg _) (hJ1 y (by simp))
  have hΛ''0 : 0 ≤ Λ'' := le_trans (Real.sqrt_nonneg _) (hJ2 y (by simp))
  have hL1 : (1 : ℝ) ≤ Λ := hEq.1
  have hLpos : (0 : ℝ) < Λ := lt_of_lt_of_le zero_lt_one hL1
  have hL0 : (0 : ℝ) ≤ Λ := le_of_lt hLpos
  have hA : ∀ t : TangentSpace I y,
      Real.sqrt (pb.inner y t t) ≤ Real.sqrt Λ * Real.sqrt (hM.inner y t t) := by
    intro t
    calc Real.sqrt (pb.inner y t t) ≤ Real.sqrt (Λ * hM.inner y t t) :=
          Real.sqrt_le_sqrt (hEq.2 y (by simp) t).2
      _ = Real.sqrt Λ * Real.sqrt (hM.inner y t t) := Real.sqrt_mul hL0 _
  have hB : ∀ t : TangentSpace I y,
      Real.sqrt (hM.inner y t t) ≤ Real.sqrt Λ * Real.sqrt (pb.inner y t t) := by
    intro t
    have hlow := (hEq.2 y (by simp) t).1
    have hup : hM.inner y t t ≤ Λ * pb.inner y t t := by
      have hmul := mul_le_mul_of_nonneg_left hlow hL0
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hLpos), one_mul] at hmul
      exact hmul
    calc Real.sqrt (hM.inner y t t) ≤ Real.sqrt (Λ * pb.inner y t t) := Real.sqrt_le_sqrt hup
      _ = Real.sqrt Λ * Real.sqrt (pb.inner y t t) := Real.sqrt_mul hL0 _
  set R := riemannOp (cov := leviCivitaConnection (I := I) pb) y v w u with hRdef
  set Rh := riemannOp (cov := leviCivitaConnection (I := I) hM) y v w u with hRhdef
  have htri : Real.sqrt (hM.inner y R R) ≤
      Real.sqrt (hM.inner y (R - Rh) (R - Rh)) + Real.sqrt (hM.inner y Rh Rh) := by
    have hs := DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_add_le (I := I) hM y (R - Rh) Rh
    rwa [sub_add_cancel] at hs
  have hDb := DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiff_gJet_le (I := I) (M := U)
    (g₂ := hM) (g₁ := pb) hEq hJ1 hJ2 (by simp) v w u
  have hDb' : Real.sqrt (hM.inner y (R - Rh) (R - Rh)) ≤
      DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ Λ' Λ'' * Real.sqrt (hM.inner y v v) *
        Real.sqrt (hM.inner y w w) * Real.sqrt (hM.inner y u u) := by
    refine scalar_sqrt_le_mul_sqrt_of_le_sq_mul ?_ (scalar_inner_self_nonneg (I := I) hM y _)
      (scalar_inner_self_nonneg (I := I) hM y _) (scalar_inner_self_nonneg (I := I) hM y _) hDb
    unfold DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC
    positivity
  have hRhb : Real.sqrt (hM.inner y Rh Rh) ≤
      Real.sqrt (K ^ 2) * Real.sqrt (hM.inner y v v) * Real.sqrt (hM.inner y w w) *
        Real.sqrt (hM.inner y u u) := by
    refine le_trans (DifferentialGeometry.Geometry.Curvature.sqrt_inner_riemannOp_le
      (I := I) (M := U) hM y v w u) ?_
    have hroot : Real.sqrt (normSq0S (I := I) hM y 4
        (metricRm04At (I := I) hM y)) ≤ Real.sqrt (K ^ 2) :=
      Real.sqrt_le_sqrt hmodel
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hCsum0 : 0 ≤ DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ Λ' Λ'' + Real.sqrt (K ^ 2) := by
    have hC0 : 0 ≤ DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ Λ' Λ'' := by
      unfold DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC
      positivity
    exact add_nonneg hC0 (Real.sqrt_nonneg _)
  exact (hA R).trans (scalar_sqrt_scale_triple_le hL0 hCsum0 htri hDb' hRhb
    (hB v) (hB w) (hB u) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))




section JetZero

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]
  {h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}
  {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
  {F : N → M} {K : Set N} {J : Set ℝ} {order : ℕ} {eps : ℝ}

omit [T2Space M] [SigmaCompactSpace M] [SigmaCompactSpace N] in
private theorem scalar_metricComparisonOn_jet_zero_eq
    (C : Neck.MetricComparisonOn h g F K J order eps) (s : ℝ) :
    C.jet 0 s = C.pullback s - MetricCompatibility.Tensor.metricTensorField (h s) := by
  refine DFunLike.ext _ _ (fun y => ?_)
  have hy : (C.pullback s - MetricCompatibility.Tensor.metricTensorField (h s)) y =
      C.pullback s y - MetricCompatibility.Tensor.metricTensorField (h s) y := by
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [hy]
  exact TensorField.tensor0SSpace_ext 2 y (fun v => by
    rw [C.jet_zero, TensorField.Tensor0SSpace.sub_apply, MetricCompatibility.Tensor.metricTensorField_apply])

omit [SigmaCompactSpace N] in
private theorem scalar_tensor02CovDeriv_succ_sub_metricTensorField
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N)
    (A : TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := N) (n := ∞) 2) (a : ℕ) :
    tensor02CovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (A - MetricCompatibility.Tensor.metricTensorField g) g (a + 1) =
      tensor02CovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) A g (a + 1) := by
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_sub, ← DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDeriv_self_succ, sub_zero]

end JetZero

end DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Topology.Homotopy.LoopModel
open Set

section RowTwo

universe u

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.rmNormSq_image_le_of_rmNormSq_le
    (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N) (hcomplete : RiemannianMetricComplete g₀)
    (p : N) {R : ℝ} (hR : 0 < R)
    {h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞} {times : Set ℝ} {order : ℕ} {eps K : ℝ}
    (C : Neck.MetricComparisonOn h g (F : N → M) (riemannianClosedBallOf g₀ p R) times order eps)
    (heps : 0 ≤ eps) (heps10 : eps ≤ 1 / 10) (hepsK : 40 * eps ≤ K) (horder : 2 ≤ order)
    {s : ℝ} (hs : s ∈ times) {y : N} (hysrc : y ∈ F.source)
    (hy : y ∈ riemannianClosedBallOf g₀ p R)
    (hrm : normSq0S (h s) y 4 (metricRm04At (h s) y) ≤ K ^ 2) :
    normSq0S (g s) (F y) 4 (metricRm04At (g s) (F y)) ≤ 324 * K ^ 2 := by
  let U : TopologicalSpace.Opens N := ⟨F.source, F.open_source⟩
  have hU : (U : Set N) ⊆ F.source := subset_rfl
  have hyU : y ∈ U := hysrc
  let yU : U := ⟨y, hyU⟩
  let hM := (h s).restrictOpen U
  let pb := DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)
  have hpos : 0 < 1 - eps := by linarith
  have hΛ1 : 1 ≤ (1 - eps)⁻¹ := by
    rw [le_inv_comm₀ zero_lt_one hpos, inv_one]
    linarith
  have hΛ10 : (1 - eps)⁻¹ ≤ 10 / 9 := by
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  have hlam2 : 1 + eps ≤ (1 - eps)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hpos]
    nlinarith [sq_nonneg eps]
  have hEq : MetricUniformEquivalentOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U) ({yU} : Set U) hM pb ((1 - eps)⁻¹) := by
    refine ⟨hΛ1, ?_⟩
    intro z hz v
    rw [Set.mem_singleton_iff] at hz
    subst z
    have hh := C.equivalence s hs y hy v
    rw [C.pullback_eq s y hy (fun _ => v)] at hh
    change ((1 - eps)⁻¹)⁻¹ * hM.inner yU v v ≤ pb.inner yU v v ∧
      pb.inner yU v v ≤ (1 - eps)⁻¹ * hM.inner yU v v
    dsimp only [hM, pb]
    rw [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner, SmoothRiemannianMetric.restrictOpen_inner]
    constructor
    · simpa only [inv_inv] using hh.1
    · exact hh.2.trans (mul_le_mul_of_nonneg_right hlam2
        (Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (h s) y v))
  have hcov : ∀ a : ℕ, 1 ≤ a → a ≤ order →
      metricCovDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a pb hM yU ≤ eps := by
    intro a ha1 ha
    let O : Set U := Subtype.val ⁻¹' riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g₀ p R
    have hO : IsOpen O := (DifferentialGeometry.Geometry.Metric.isOpen_riemannianBallOf g₀ p R).preimage continuous_subtype_val
    have hclosure : closure O =
        (Subtype.val ⁻¹' riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g₀ p R : Set U) := by
      calc
        closure O = (Subtype.val : U → N) ⁻¹'
            closure (riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g₀ p R) :=
          (IsOpenMap.preimage_closure_eq_closure_preimage (f := (Subtype.val : U → N))
            U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap continuous_subtype_val _).symm
        _ = _ := congrArg (fun S : Set N => (Subtype.val : U → N) ⁻¹' S)
          (DifferentialGeometry.Geometry.Metric.closure_riemannianBallOf g₀ hcomplete p hR)
    have hAB : ∀ z ∈ O,
        MetricCompatibility.Tensor.metricTensorField pb z = restrictOpen0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 2 (V := U) (C.pullback s) z := by
      intro z hz
      have hzK : (z : N) ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g₀ p R := by
        change riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g₀ p (z : N) ≤ ENNReal.ofReal R
        exact hz.le
      apply TensorField.tensor0SSpace_ext 2 z
      intro v
      change MetricCompatibility.Tensor.metricTensorField pb z v = C.pullback s (z : N) v
      rw [MetricCompatibility.Tensor.metricTensorField_apply, DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner]
      exact (C.pullback_eq s (z : N) hzK v).symm
    have hyclosure : yU ∈ closure O := by
      rw [hclosure]
      exact hy
    have hnorm := tensor02CovDerivNormWith_eq_on_closure hM hM (MetricCompatibility.Tensor.metricTensorField pb)
      (restrictOpen0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 2 (V := U) (C.pullback s)) hO hAB a hyclosure
    have hactual : metricCovDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a pb hM yU =
        tensor02CovDerivNormWith a (MetricCompatibility.Tensor.metricTensorField pb) hM hM yU := by
      simp only [metricCovDerivNorm, tensor02CovDerivNormWith,
        Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField, Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field]
    have hrestrict : tensor02CovDerivNormWith a
        (restrictOpen0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 2 (V := U) (C.pullback s))
        hM hM yU = tensor02CovDerivNormWith a (C.pullback s) (h s) (h s) (y : N) :=
      DifferentialGeometry.Geometry.Metric.Convergence.tensor02CovDerivNormWith_restrictOpen0S
        U (h s) (h s) (C.pullback s) a yU
    have hfield : tensor02CovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (C.pullback s) (h s) a =
        tensor02CovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (C.jet 0 s) (h s) a := by
      obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 1 := ⟨a - 1, by omega⟩
      rw [DifferentialGeometry.Geometry.Comparison.scalar_metricComparisonOn_jet_zero_eq C s,
        DifferentialGeometry.Geometry.Comparison.scalar_tensor02CovDeriv_succ_sub_metricTensorField]
    have hjetnorm : tensor02CovDerivNormWith a (C.pullback s) (h s) (h s) (y : N) =
        tensor02CovDerivNormWith a (C.jet 0 s) (h s) (h s) (y : N) := by
      unfold tensor02CovDerivNormWith
      rw [hfield]
    rw [hactual, hnorm, hrestrict, hjetnorm]
    exact C.close a 0 (by simpa only [mul_zero, add_zero] using ha) s hs y hy
  have hJ1 : MetricCovDerivOrderBoundOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U) ({yU} : Set U) 1 pb hM eps := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hcov 1 le_rfl (by omega)
  have hJ2 : MetricCovDerivOrderBoundOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U) ({yU} : Set U) 2 pb hM eps := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hcov 2 (by norm_num) (by omega)
  have hmodel : normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U) hM yU 4
      (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U) hM yU) ≤ K ^ 2 := by
    dsimp only [hM]
    rw [DifferentialGeometry.Geometry.Neck.rmNormSq_restrictOpen]
    exact hrm
  let Λ : ℝ := (1 - eps)⁻¹
  let Cst : ℝ := Λ ^ 2 *
    (DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ eps eps + Real.sqrt (K ^ 2))
  have hRiem : ∀ v w u : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel yU,
      Real.sqrt (pb.inner yU
        (riemannOp (cov := leviCivitaConnection (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) pb)
          (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) pb) yU v w u)
        (riemannOp (cov := leviCivitaConnection (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) pb)
          (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) pb) yU v w u)) ≤
        Cst * Real.sqrt (pb.inner yU v v) * Real.sqrt (pb.inner yU w w) *
          Real.sqrt (pb.inner yU u u) := by
    intro v w u
    exact DifferentialGeometry.Geometry.Comparison.scalar_pullback_riemannOp_norm_le
      (M := M) (N := N) (g s) (h s) F U hU yU hEq hJ1 hJ2 hmodel v w u
  have hK0 : 0 ≤ K := le_trans (by positivity : (0 : ℝ) ≤ 40 * eps) hepsK
  have hCst0 : 0 ≤ Cst := by
    refine mul_nonneg (sq_nonneg _) ?_
    have hC : 0 ≤ DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ eps eps := by
      unfold DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC
      positivity
    exact add_nonneg hC (Real.sqrt_nonneg _)
  have hΛ2 : Λ ^ 2 ≤ (10 / 9 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hΛ10 2
  have hCdiff : DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ eps eps ≤ 20 * eps := by
    have hΛ0 : 0 ≤ Λ := le_trans zero_le_one hΛ1
    have h4 : Λ ^ 4 ≤ (10 / 9 : ℝ) ^ 4 := pow_le_pow_left₀ hΛ0 hΛ10 4
    have h5 : Λ ^ 5 ≤ (10 / 9 : ℝ) ^ 5 := pow_le_pow_left₀ hΛ0 hΛ10 5
    have h6 : Λ ^ 6 ≤ (10 / 9 : ℝ) ^ 6 := pow_le_pow_left₀ hΛ0 hΛ10 6
    have hsq : eps ^ 2 ≤ eps / 10 := by nlinarith
    have h1 : Λ ^ 4 * eps ≤ (10 / 9 : ℝ) ^ 4 * eps := mul_le_mul_of_nonneg_right h4 heps
    have h2 : Λ ^ 5 * eps ^ 2 ≤ (10 / 9 : ℝ) ^ 5 * (eps / 10) := by
      exact mul_le_mul h5 hsq (sq_nonneg _) (by positivity)
    have h3 : Λ ^ 6 * eps ^ 2 ≤ (10 / 9 : ℝ) ^ 6 * (eps / 10) := by
      exact mul_le_mul h6 hsq (sq_nonneg _) (by positivity)
    unfold DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC
    nlinarith [h1, h2, h3]
  have hsqrtK : Real.sqrt (K ^ 2) = K := Real.sqrt_sq hK0
  have hCst2K : Cst ≤ 2 * K := by
    dsimp only [Cst]
    rw [hsqrtK]
    have hsum : DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ eps eps + K ≤ 3 / 2 * K := by
      nlinarith [hCdiff, hepsK]
    have hsum0 : 0 ≤ DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ eps eps + K := by
      have hC : 0 ≤ DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ eps eps := by
        unfold DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC
        positivity
      linarith
    have hmul := mul_le_mul hΛ2 hsum hsum0 (by positivity)
    nlinarith
  have hpb := normSq0S_metricRm04At_le_of_riemannOp_norm_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U)
    pb yU hCst0 (by simpa only [Cst] using hRiem)
  have hdim : (Module.finrank ℝ ThreeSpace : ℝ) = 3 := by
    rw [show Module.finrank ℝ ThreeSpace = 3 from finrank_euclideanSpace_fin]
    norm_num
  rw [hdim] at hpb
  have hsq : Cst ^ 2 ≤ (2 * K) ^ 2 := pow_le_pow_left₀ hCst0 hCst2K 2
  have hpb324 : normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U) pb yU 4
      (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U) pb yU) ≤ 324 * K ^ 2 := by
    nlinarith [hpb, hsq]
  have hloc : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun x : U => F (x : N)) := by
    intro x
    exact IsLocalDiffeomorphAt.comp DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
      (isLocalDiffeomorph_subtype_val U x) (F.isLocalDiffeomorphAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (hU x.2))
  have heq : pb = localPullMetric (g s) (fun x : U => F (x : N)) hloc := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner, DifferentialGeometry.localPullMetric_inner]
    have hcomp := mfderiv_comp_apply x
      ((F.isLocalDiffeomorphAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (hU x.2)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_subtype_val U x).mdifferentiableAt (by simp))
    simp only [mfderiv_subtype_val_apply] at hcomp
    exact congrArg₂ (fun v w => (g s).inner (F (x : N)) v w) (hcomp v).symm (hcomp w).symm
  rw [heq, DifferentialGeometry.Geometry.Curvature.normSq0S_metricRm04At_localPullMetric] at hpb324
  exact hpb324


end RowTwo

section RowFour

universe u

variable {P N : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P] [T2Space P] [SigmaCompactSpace P]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.rmNormSq_image_le_of_mem_opens
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P} {g' : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}
    {F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P N ∞} {U : TopologicalSpace.Opens P} {order : ℕ}
    {delta K : ℝ} (C : Neck.MetricComparisonOn (fun _ => g) (fun _ => g') (F : P → N) U {0} order delta)
    (hU : (U : Set P) ⊆ F.source) (hdelta0 : 0 ≤ delta) (hdelta : delta ≤ 1 / 10)
    (hK : 40 * delta ≤ K) (horder : 2 ≤ order) {y : P} (hy : y ∈ U)
    (hrm : normSq0S g y 4 (metricRm04At g y) ≤ K ^ 2) :
    normSq0S g' (F y) 4 (metricRm04At g' (F y)) ≤ 324 * K ^ 2 := by
  obtain ⟨g₀, -, hcomplete, -, -, -, -⟩ :=
    DifferentialGeometry.exists_riemannianMetricComplete_eqOn_of_isCompact g (isCompact_singleton (x := y))
  obtain ⟨R, hR, -, hball⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      g₀ y (U.isOpen.mem_nhds hy)
  have hyball : y ∈ riemannianClosedBallOf g₀ y R := by
    change riemannianEDistOf g₀ y y ≤ ENNReal.ofReal R
    rw [DifferentialGeometry.riemannianEDistOf_self]
    exact zero_le
  have C' := Neck.MetricComparisonOn.mono C hball le_rfl le_rfl
  exact C'.rmNormSq_image_le_of_rmNormSq_le g₀ hcomplete y hR hdelta0 hdelta hK horder
    (mem_singleton 0) (hU hy) hyball hrm


end RowFour

end DifferentialGeometry.Geometry.Comparison
