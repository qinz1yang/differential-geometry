module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ReferenceChange
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Self
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.OpenTensorJets
public import DifferentialGeometry.Geometry.Metric.Comparison.NormBound
public import DifferentialGeometry.Geometry.Metric.Distance.Closure
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Curvature
public import DifferentialGeometry.Geometry.Metric.TensorInner.ClosedBallTensorNorm
public import DifferentialGeometry.Geometry.Curvature.RicciRestriction
public import DifferentialGeometry.Topology.Manifold.OpenSubtype
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Geometry.Neck (MetricComparisonOn)
open DifferentialGeometry.Topology.ThreeManifold.CapCore (ThreeSpaceModel)

private local instance scalarTransferC1 {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeSpaceModel ∞ M] : IsManifold ThreeSpaceModel 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

private theorem metricComparisonOn_jet_zero_eq {M N : Type*}
    [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
    [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeSpaceModel ∞ N]
    [T2Space N]
    {h : ℝ → SmoothRiemannianMetric ThreeSpaceModel N}
    {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M}
    {F : N → M} {K : Set N} {J : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F K J order eps) (s : ℝ) :
    C.jet 0 s = C.pullback s - metricTensorField (h s) := by
  refine DFunLike.ext _ _ (fun y => ?_)
  have hy : (C.pullback s - metricTensorField (h s)) y =
      C.pullback s y - metricTensorField (h s) y := by
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [hy]
  exact TensorField.tensor0SSpace_ext 2 y (fun v => by
    rw [C.jet_zero, TensorField.Tensor0SSpace.sub_apply, metricTensorField_apply])

private theorem tensor02CovDeriv_succ_sub_metricTensorField {N : Type*}
    [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeSpaceModel ∞ N]
    [T2Space N]
    (g : SmoothRiemannianMetric ThreeSpaceModel N)
    (A : TensorField.Coordinates.Field.Tensor0SField (I := ThreeSpaceModel) (M := N) (n := ∞) 2) (a : ℕ) :
    tensor02CovDeriv (I := ThreeSpaceModel) (A - metricTensorField g) g (a + 1) =
      tensor02CovDeriv (I := ThreeSpaceModel) A g (a + 1) := by
  rw [Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field, Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
    Convergence.CovariantDerivative.covDerivOfField_sub, ← Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField, Convergence.CovariantDerivative.covDeriv_self_succ, sub_zero]

theorem metricComparisonOn_scalar_sub_le_of_ball {M N : Type*}
    [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
    [T2Space M]
    [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeSpaceModel ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    {g₀ : SmoothRiemannianMetric ThreeSpaceModel N}
    (hg₀ : DifferentialGeometry.RiemannianMetricComplete g₀)
    {p : N} {R : ℝ} (hR : 0 < R)
    {order : ℕ} {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps < 1) (horder : 2 ≤ order)
    {h : ℝ → SmoothRiemannianMetric ThreeSpaceModel N}
    {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M}
    {F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel N M ∞} {J : Set ℝ}
    (C : MetricComparisonOn h g F (riemannianClosedBallOf (I := ThreeSpaceModel) g₀ p R) J order eps)
    {s : ℝ} (hs : s ∈ J) {Kb delta : ℝ}
    (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1)
    (hsmall : (Module.finrank ℝ ThreeSpace : ℝ) * delta ≤ 1 / 2)
    (hepsd : eps ≤ delta)
    (hlambda : 4 * (Module.finrank ℝ ThreeSpace : ℝ) * ((1 - eps)⁻¹ - 1) ≤ delta)
    (hKb : ∀ y ∈ riemannianClosedBallOf (I := ThreeSpaceModel) g₀ p R,
      ∀ v : TangentSpace ThreeSpaceModel y,
        |ricciTensor (I := ThreeSpaceModel) (h s) y v v| ≤ Kb * (h s).inner y v v) :
    ∀ x ∈ F.source, x ∈ riemannianClosedBallOf (I := ThreeSpaceModel) g₀ p R →
      |metricScalarAt (I := ThreeSpaceModel) (g s) (F x) -
          metricScalarAt (I := ThreeSpaceModel) (h s) x| ≤
        (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * (864 + 2 * Kb) * delta := by
  intro x hxF hx
  obtain ⟨U, hUF⟩ : ∃ U : TopologicalSpace.Opens N, (U : Set N) = F.source :=
    ⟨⟨F.source, F.open_source⟩, rfl⟩
  have hU : (U : Set N) ⊆ F.source := hUF.subset
  have hxU : x ∈ U := by
    change x ∈ (U : Set N)
    rw [hUF]
    exact hxF
  obtain ⟨xu, rfl⟩ : ∃ xu : U, (xu : N) = x := ⟨⟨x, hxU⟩, rfl⟩
  let _ : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen ThreeSpaceModel U.isOpen)
  have hxuK : xu ∈
      (Subtype.val ⁻¹' riemannianClosedBallOf (I := ThreeSpaceModel) g₀ p R : Set U) := hx
  have hpos : 0 < 1 - eps := by linarith
  have hlam1 : 1 ≤ (1 - eps)⁻¹ := by
    rw [le_inv_comm₀ zero_lt_one hpos, inv_one]
    linarith
  have hlam2 : 1 + eps ≤ (1 - eps)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hpos]
    nlinarith [sq_nonneg eps]
  have hequiv : ∀ v : TangentSpace ThreeSpaceModel xu,
      ((1 - eps)⁻¹)⁻¹ * ((h s).restrictOpen U).inner xu v v ≤
          (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)).inner xu v v ∧
        (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)).inner xu v v ≤
          (1 - eps)⁻¹ * ((h s).restrictOpen U).inner xu v v := by
    intro v
    obtain ⟨hlow, hhigh⟩ := C.equivalence s hs (xu : N) hx v
    have hpb : (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)).inner xu v v =
        C.pullback s (xu : N) (fun _ => v) := by
      rw [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner]
      exact (C.pullback_eq s (xu : N) hx (fun _ => v)).symm
    have href : ((h s).restrictOpen U).inner xu v v = (h s).inner (xu : N) v v := rfl
    rw [hpb, href, inv_inv]
    exact ⟨hlow, hhigh.trans
      (mul_le_mul_of_nonneg_right hlam2
        (DifferentialGeometry.metric_inner_self_nonneg (h s) (xu : N) v))⟩
  have hzero := metricDerivNorm_zero_le_of_equiv_pointwise (I := ThreeSpaceModel) (y := xu)
    (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)) ((h s).restrictOpen U) hlam1 hequiv
  have hfin : (Module.finrank ℝ (TangentSpace ThreeSpaceModel xu) : ℝ) =
      (Module.finrank ℝ ThreeSpace : ℝ) := rfl
  have hstep : Convergence.metricDerivNorm (I := ThreeSpaceModel) 0
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)) ((h s).restrictOpen U)
      ((h s).restrictOpen U) xu ≤
      4 * (Module.finrank ℝ ThreeSpace : ℝ) * ((1 - eps)⁻¹ - 1) := by
    simpa only [hfin] using hzero
  have hcov : ∀ a : ℕ, 1 ≤ a → a ≤ order →
      metricCovDerivNorm (I := ThreeSpaceModel) a
        (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)) ((h s).restrictOpen U) xu ≤ eps := by
    intro a ha1 ha
    let O : Set U := Subtype.val ⁻¹' riemannianBallOf (I := ThreeSpaceModel) g₀ p R
    have hO : IsOpen O := (isOpen_riemannianBallOf g₀ p R).preimage continuous_subtype_val
    have hclosure : closure O =
        (Subtype.val ⁻¹' riemannianClosedBallOf (I := ThreeSpaceModel) g₀ p R : Set U) := by
      calc
        closure O = (Subtype.val : U → N) ⁻¹'
            closure (riemannianBallOf (I := ThreeSpaceModel) g₀ p R) :=
          (IsOpenMap.preimage_closure_eq_closure_preimage (f := (Subtype.val : U → N))
            U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap continuous_subtype_val _).symm
        _ = _ := congrArg (fun S : Set N => (Subtype.val : U → N) ⁻¹' S)
          (DifferentialGeometry.closure_riemannianBallOf g₀ hg₀ p hR)
    have hAB : ∀ y ∈ O,
        metricTensorField (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)) y =
          restrictOpen0S (I := ThreeSpaceModel) 2 (V := U) (C.pullback s) y := by
      intro y hy
      have hyK : (y : N) ∈ riemannianClosedBallOf (I := ThreeSpaceModel) g₀ p R := by
        change riemannianEDistOf (I := ThreeSpaceModel) g₀ p (y : N) ≤ ENNReal.ofReal R
        exact hy.le
      apply TensorField.tensor0SSpace_ext 2 y
      intro v
      change metricTensorField (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)) y v =
        C.pullback s (y : N) v
      rw [metricTensorField_apply, DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner]
      exact (C.pullback_eq s (y : N) hyK v).symm
    have hyclosure : xu ∈ closure O := by
      rw [hclosure]
      exact hxuK
    have hnorm := tensor02CovDerivNormWith_eq_on_closure ((h s).restrictOpen U)
      ((h s).restrictOpen U)
      (metricTensorField (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)))
      (restrictOpen0S (I := ThreeSpaceModel) 2 (V := U) (C.pullback s)) hO hAB a hyclosure
    have hactual : metricCovDerivNorm (I := ThreeSpaceModel) a
        (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)) ((h s).restrictOpen U) xu =
        tensor02CovDerivNormWith a
          (metricTensorField (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)))
          ((h s).restrictOpen U) ((h s).restrictOpen U) xu := by
      simp only [metricCovDerivNorm, tensor02CovDerivNormWith,
        Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField, Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field]
    have hrestrict : tensor02CovDerivNormWith a
        (restrictOpen0S (I := ThreeSpaceModel) 2 (V := U) (C.pullback s))
        ((h s).restrictOpen U) ((h s).restrictOpen U) xu =
        tensor02CovDerivNormWith a (C.pullback s) (h s) (h s) (xu : N) :=
      Convergence.tensor02CovDerivNormWith_restrictOpen0S U (h s) (h s) (C.pullback s) a xu
    have hfield : tensor02CovDeriv (C.pullback s) (h s) a =
        tensor02CovDeriv (C.jet 0 s) (h s) a := by
      obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 1 := ⟨a - 1, by omega⟩
      rw [metricComparisonOn_jet_zero_eq C s, tensor02CovDeriv_succ_sub_metricTensorField]
    have hjetnorm : tensor02CovDerivNormWith a (C.pullback s) (h s) (h s) (xu : N) =
        tensor02CovDerivNormWith a (C.jet 0 s) (h s) (h s) (xu : N) := by
      unfold tensor02CovDerivNormWith
      rw [hfield]
    rw [hactual, hnorm, hrestrict, hjetnorm]
    exact C.close a 0 (by simpa only [mul_zero, add_zero] using ha) s hs (xu : N) hx
  have hjet : ∀ a : ℕ, a ≤ 2 →
      Convergence.metricDerivNorm (I := ThreeSpaceModel) a (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s))
        ((h s).restrictOpen U) ((h s).restrictOpen U) xu ≤ delta := by
    intro a ha
    interval_cases a
    · exact hstep.trans hlambda
    · rw [Convergence.CovariantDerivative.metricDerivNorm_succ_self_reference (I := ThreeSpaceModel)
        (A := DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s))
        (gRef := (h s).restrictOpen U) 0 xu]
      exact (hcov 1 le_rfl (by omega)).trans hepsd
    · rw [Convergence.CovariantDerivative.metricDerivNorm_succ_self_reference (I := ThreeSpaceModel)
        (A := DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s))
        (gRef := (h s).restrictOpen U) 1 xu]
      exact (hcov 2 (by omega) horder).trans hepsd
  have hKbU : ∀ v : TangentSpace ThreeSpaceModel xu,
      |ricciTensor (I := ThreeSpaceModel) ((h s).restrictOpen U) xu v v| ≤
        Kb * ((h s).restrictOpen U).inner xu v v := by
    intro v
    have hv : mfderiv ThreeSpaceModel ThreeSpaceModel (Subtype.val : U → N) xu v = v :=
      mfderiv_subtype_val_apply (I := ThreeSpaceModel) U xu v
    rw [DifferentialGeometry.Geometry.Curvature.RicciRestriction.ricciTensor_restrictOpen,
      SmoothRiemannianMetric.restrictOpen_inner, hv]
    exact hKb (xu : N) hx v
  have hmain := Convergence.Curvature.metricScalar_difference_le_relative_two_jets (I := ThreeSpaceModel)
    (g := (h s).restrictOpen U) (h := DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU (g s)) xu
    hdelta0 hdelta1 hsmall hjet hKbU
  rw [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.metricScalarAt_pullbackMetricOn,
    DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen] at hmain
  exact hmain

end DifferentialGeometry.Geometry.Metric
