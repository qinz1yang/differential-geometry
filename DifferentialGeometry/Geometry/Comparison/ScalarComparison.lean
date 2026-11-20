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

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.Comparison

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

omit [T2Space M] [SigmaCompactSpace M] in
theorem MetricComparisonOn.jet_eq_of_genuine_towers
    {h : ℝ → SmoothRiemannianMetric I N} {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M}
    {F : N → M} {U : Set N} {J : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U J order eps) (hJ : UniqueDiffOn ℝ J)
    (A B : ℕ → ℝ → Tensor0SField (I := I) (M := N) (n := ∞) 2)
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

end DifferentialGeometry.Geometry.Metric.Comparison

open DifferentialGeometry.Geometry.Metric.Comparison

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {M N : Type u}
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance comparisonCurvatureSourceC1 : IsManifold Topology.Manifold.ThreeSpaceModel 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
private theorem pullbackMetricOn_rm04
    (F : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel N M ∞) (U : TopologicalSpace.Opens N)
    (hU : (U : Set N) ⊆ F.source) (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M)
    (y : U) (a b c d : TangentSpace Topology.Manifold.ThreeSpaceModel y) :
    metricRm04StandardAt (PartialDiffeomorph.pullbackMetricOn F U hU g) y a b c d =
      metricRm04StandardAt g (F (y : N)) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F (y : N) a)
        (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F (y : N) b) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F (y : N) c)
        (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F (y : N) d) := by
  rw [show PartialDiffeomorph.pullbackMetricOn F U hU g =
      Diffeomorph.pullbackMetric (I := Topology.Manifold.ThreeSpaceModel)
        (g.restrictOpen (I := Topology.Manifold.ThreeSpaceModel)
          (⟨(F : N → M) '' (U : Set N), image_opens_isOpen F hU⟩ :
            TopologicalSpace.Opens M))
        (PartialDiffeomorph.toOpensDiffeo F hU) from rfl,
    metricRm04Standard_pullback, metricRm04StandardAt_restrictOpen]
  simp only [PartialDiffeomorph.mfderiv_toOpensDiffeo]
  rw [mfderiv_subtype_val (I := Topology.Manifold.ThreeSpaceModel)
    (⟨F '' (U : Set N), image_opens_isOpen F hU⟩ : TopologicalSpace.Opens M)]
  rfl

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.Comparison.MetricComparisonOn.secLower_image
    {h : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel N} {g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M}
    {F : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel N M ∞} {A : Set N} {times : Set ℝ}
    {order : ℕ} {eps c K : ℝ} (P : MetricComparisonOn h g F A times order eps)
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ F.source)
    (hUA : (U : Set N) ⊆ A) {s : ℝ} (hs : s ∈ times)
    (heps : eps ≤ 1 / 2) (horder : 2 ≤ order) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hsec : SecLower (h s) c U)
    (hrm : ∀ y ∈ (U : Set N), normSq0S (h s) y 4 (metricRm04At (h s) y) ≤ K ^ 2) :
    SecLower (g s) (c - 4 * eps * (c + 360 + K)) (F '' (U : Set N)) := by
  rintro _ ⟨y, hy, rfl⟩ v w
  let yU : U := ⟨y, hy⟩
  let G := (h s).restrictOpen U
  let gp := PartialDiffeomorph.pullbackMetricOn F U hU (g s)
  have hsmall : ∀ a : ℕ, a ≤ 2 → metricDerivNorm a gp G G yU ≤ eps := by
    intro a ha
    rw [P.metricDerivNorm_of_local_metric U hUA s (PartialDiffeomorph.pullbackMetricOn F U hU (g s)) (fun z v w => PartialDiffeomorph.pullbackMetricOn_inner F U hU (g s) z v w)]
    exact P.close a 0 (by omega) s hs y (hUA hy)
  have hsecG : ∀ a b : TangentSpace Topology.Manifold.ThreeSpaceModel yU,
      c * (G.inner yU a a * G.inner yU b b - G.inner yU a b ^ 2) ≤
        metricRm04StandardAt G yU a b b a := by
    intro a b
    dsimp only [G]
    rw [metricRm04StandardAt_restrictOpen]
    simp only [mfderiv_subtype_val_apply]
    exact hsec y hy a b
  have hRmG : ∀ a b d : TangentSpace Topology.Manifold.ThreeSpaceModel yU,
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
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (DifferentialGeometry.CheegerGromovCompactness.HasCurvDerivBound.inner_self_nonneg G yU a),
        Real.sq_sqrt (DifferentialGeometry.CheegerGromovCompactness.HasCurvDerivBound.inner_self_nonneg G yU b), Real.sq_sqrt (DifferentialGeometry.CheegerGromovCompactness.HasCurvDerivBound.inner_self_nonneg G yU d)]
    rw [heq] at hh
    exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (by positivity))
  let D := (F.isLocalDiffeomorphAt Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (hU hy)).mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨a, ha⟩ := D.surjective v
  obtain ⟨b, hb⟩ := D.surjective w
  have ha' : mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F y a = v := ha
  have hb' : mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F y b = w := hb
  let aU : TangentSpace Topology.Manifold.ThreeSpaceModel yU := a
  let bU : TangentSpace Topology.Manifold.ThreeSpaceModel yU := b
  have haU : mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F (yU : N) aU = v := ha'
  have hbU : mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F (yU : N) bU = w := hb'
  have hh := metricRm04_lower_bound_of_small_metric_derivatives gp G yU heps hc hK
    hsmall hsecG hRmG aU bU
  dsimp only [gp] at hh
  rw [PartialDiffeomorph.pullbackMetricOn_inner F U hU (g s) yU aU aU,
    PartialDiffeomorph.pullbackMetricOn_inner F U hU (g s) yU bU bU,
    PartialDiffeomorph.pullbackMetricOn_inner F U hU (g s) yU aU bU,
    pullbackMetricOn_rm04 F U hU (g s) yU aU bU bU aU] at hh
  rw [haU, hbU] at hh
  exact hh

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.RicciFlow.Surgery.Topology (ThreeSpace)
open scoped _root_.Manifold ContDiff

universe u

section OpenComparison

variable {N M : Type u}
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace N] in
private theorem _root_.DifferentialGeometry.Geometry.Curvature.slabPullbackMetricOn_ricci
    (F : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel N M ∞)
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ F.source)
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M) (y : U) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel y) :
    ricciTensor (I := Topology.Manifold.ThreeSpaceModel) (PartialDiffeomorph.pullbackMetricOn F U hU g) y v w =
      ricciTensor (I := Topology.Manifold.ThreeSpaceModel) g (F (y : N))
        (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F (y : N) v) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F (y : N) w) := by
  let V : TopologicalSpace.Opens M := ⟨F '' (U : Set N), image_opens_isOpen F hU⟩
  let : SigmaCompactSpace V :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen Topology.Manifold.ThreeSpaceModel V.isOpen)
  let Φ := PartialDiffeomorph.toOpensDiffeo F hU
  have slabPullbackMetricOn_ricci_pullback :=
    CheegerGromovCompactness.ricciTensor_pullback (I := Topology.Manifold.ThreeSpaceModel) (g.restrictOpen V) Φ y v w
  have slabPullbackMetricOn_ricci_restrict :=
    CheegerGromovCompactness.ricciTensor_restrictOpen (I := Topology.Manifold.ThreeSpaceModel) g V (Φ y)
      (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Φ y v) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Φ y w)
  have slabPullbackMetricOn_ricci_subtype_v :=
    mfderiv_subtype_val_apply V (Φ y) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Φ y v)
  have slabPullbackMetricOn_ricci_subtype_w :=
    mfderiv_subtype_val_apply V (Φ y) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Φ y w)
  have slabPullbackMetricOn_ricci_mfderiv_v :=
    PartialDiffeomorph.mfderiv_toOpensDiffeo F hU y v
  have slabPullbackMetricOn_ricci_mfderiv_w :=
    PartialDiffeomorph.mfderiv_toOpensDiffeo F hU y w
  rw [PartialDiffeomorph.pullbackMetricOn]
  calc
    ricciTensor (I := Topology.Manifold.ThreeSpaceModel) (Diffeomorph.pullbackMetric (I := Topology.Manifold.ThreeSpaceModel)
        (g.restrictOpen V) Φ) y v w
        = ricciTensor (I := Topology.Manifold.ThreeSpaceModel) (g.restrictOpen V) (Φ y)
            (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Φ y v) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Φ y w) :=
          slabPullbackMetricOn_ricci_pullback
    _ = ricciTensor (I := Topology.Manifold.ThreeSpaceModel) g ((Φ y : V) : M)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (Subtype.val : V → M) (Φ y : V)
            (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Φ y v))
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (Subtype.val : V → M) (Φ y : V)
            (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Φ y w)) :=
          slabPullbackMetricOn_ricci_restrict
    _ = ricciTensor (I := Topology.Manifold.ThreeSpaceModel) g ((Φ y : V) : M)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Φ y v) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Φ y w) := by
          rw [slabPullbackMetricOn_ricci_subtype_v,
            slabPullbackMetricOn_ricci_subtype_w]
    _ = ricciTensor (I := Topology.Manifold.ThreeSpaceModel) g ((Φ y : V) : M)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F (y : N) v) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F (y : N) w) := by
          rw [slabPullbackMetricOn_ricci_mfderiv_v,
            slabPullbackMetricOn_ricci_mfderiv_w]
    _ = ricciTensor (I := Topology.Manifold.ThreeSpaceModel) g (F (y : N))
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F (y : N) v) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F (y : N) w) := rfl

theorem _root_.DifferentialGeometry.Geometry.Metric.Comparison.MetricComparisonOn.ricciQuadratic_sub_le
    {h : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel N} {g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M}
    {F : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel N M ∞} {K : Set N} {times : Set ℝ}
    {order : ℕ} {eps : ℝ} (P : MetricComparisonOn h g F K times order eps)
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ F.source)
    (hUK : (U : Set N) ⊆ K) (horder : 2 ≤ order)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hsmall : (Module.finrank ℝ ThreeSpace : ℝ) * eps ≤ 1 / 2)
    {s : ℝ} (hs : s ∈ times) (y : U) (v : TangentSpace Topology.Manifold.ThreeSpaceModel y) :
    |ricciTensor (I := Topology.Manifold.ThreeSpaceModel) (g s) (F (y : N))
        (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F (y : N) v) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F (y : N) v) -
      ricciTensor (I := Topology.Manifold.ThreeSpaceModel) (h s) (y : N) v v| ≤
      (Module.finrank ℝ ThreeSpace : ℝ) * (432 * eps) * (h s).inner (y : N) v v := by
  let : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen Topology.Manifold.ThreeSpaceModel U.isOpen)
  have hjet (a : ℕ) (ha : a ≤ 2) :
      metricDerivNorm (I := Topology.Manifold.ThreeSpaceModel) a (PartialDiffeomorph.pullbackMetricOn F U hU (g s))
        ((h s).restrictOpen U) ((h s).restrictOpen U) y ≤ eps := by
    rw [P.metricDerivNorm_of_local_metric U hUK s (PartialDiffeomorph.pullbackMetricOn F U hU (g s)) (fun z v w => PartialDiffeomorph.pullbackMetricOn_inner F U hU (g s) z v w)]
    exact P.close a 0 (by omega) s hs (y : N) (hUK y.2)
  have hb := DifferentialGeometry.Geometry.Curvature.abs_ricciTensor_sub_le_of_metric_jets
    ((h s).restrictOpen U) (PartialDiffeomorph.pullbackMetricOn F U hU (g s)) y heps heps1 hsmall hjet v
  have hp := slabPullbackMetricOn_ricci F U hU (g s) y v v
  have hr := DifferentialGeometry.CheegerGromovCompactness.ricciTensor_restrictOpen (h s) U y v v
  erw [mfderiv_subtype_val_apply] at hr
  have herror := congrArg₂ (fun r q : ℝ => |r - q|) hp hr
  exact (le_of_eq herror.symm).trans hb

end OpenComparison

end DifferentialGeometry.Geometry.Curvature
