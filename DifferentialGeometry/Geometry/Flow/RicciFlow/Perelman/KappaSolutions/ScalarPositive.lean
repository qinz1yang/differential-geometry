module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientScalarMonotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ForwardFlatness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarZeroPropagation

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

noncomputable section

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {D : Analysis.TimeInterval.RealTimeInterval}
variable (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance scalarPositiveTopology : TopologicalSpace F.M := F.topology
local instance scalarPositiveCharted : ChartedSpace H F.M := F.charted
local instance scalarPositiveSmooth : IsManifold I ∞ F.M := F.smooth
local instance scalarPositiveC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞)
    (by decide : (1 : WithTop ℕ∞) ≤ ∞)
local instance scalarPositiveSigmaCompact : SigmaCompactSpace F.M := F.sigmaCompact
local instance scalarPositiveT2 : T2Space F.M := F.t2
local instance scalarPositiveTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle

variable {kappa : Real}

omit [I.Boundaryless] in
theorem ancientKappa_scalar_nonneg (hF : IsAncientKappaSolution kappa F)
    {t : Real} (ht : t ≤ 0) (x : F.M) : 0 ≤ F.S.scalar t x := by
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  exact (hC t (by simpa only [hF.carrier_eq, Set.mem_Iic] using ht) x).1

omit [I.Boundaryless] in
theorem ancientKappa_rmNormLeScalar (hdim : Module.finrank Real E = 3)
    (hF : IsAncientKappaSolution kappa F) :
    PointedFlowRmNormLeScalar (I := I) F (Real.sqrt 3) := by
  intro t ht x
  have hnonnegative : curvatureOperatorLowerBoundAt (I := I) (F.S.metric t) x
      ⟨F.S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (F.S.metric t) x⟩ 0 := by
    intro n c v w
    have h := hF.nonnegativeCurvatureOperator t ht x n c v w
    simpa [algebraicCurvatureOperatorQuadraticEval,
      algebraicCurvatureIdentityQuadraticEval, tensor04StandardAt] using h
  have hbound := sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
    (I := I) F.S hdim t x hnonnegative
  simpa only [PointedFlowData.rmNormSq, Noncollapsing.FlowMetricBall.rmNormSq,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using hbound

omit [I.Boundaryless] in
theorem ancientKappa_rmNormSqBounded (hdim : Module.finrank Real E = 3)
    (hF : IsAncientKappaSolution kappa F) :
    ∃ C : Real, PointedFlowScalarBounded (I := I) F C ∧
      PointedFlowRmNormSqBounded (I := I) F ((Real.sqrt 3 * C) ^ 2) := by
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  exact ⟨C, hC, pointedFlowRmNormSqBounded_of_scalarBounded (I := I) F
    (Real.sqrt_nonneg 3) hC (ancientKappa_rmNormLeScalar F hdim hF)⟩

omit [I.Boundaryless] in
theorem ancientKappa_rmNormSq_eq_zero_of_scalar_eq_zero
    (hF : IsAncientKappaSolution kappa F)
    {t : Real} (ht : t ≤ 0) (x : F.M) (hx : F.S.scalar t x = 0) :
    F.rmNormSq (I := I) t x = 0 := by
  have hbound := hF.rmNorm_le_scalar t
    (by simpa only [hF.carrier_eq, Set.mem_Iic] using ht) x
  rw [hx, mul_zero] at hbound
  have hzero : Real.sqrt (F.rmNormSq (I := I) t x) = 0 :=
    le_antisymm hbound (Real.sqrt_nonneg _)
  have hsquare := Real.sq_sqrt (pointedFlow_rmNormSq_nonneg (I := I) F t x)
  rw [hzero, zero_pow (by decide : 2 ≠ 0)] at hsquare
  exact hsquare.symm

theorem ancientKappa_past_flat_of_scalar_eq_zero
    (hF : IsAncientKappaSolution kappa F)
    {s t : Real} (hst : s < t) (ht : t ≤ 0) (x : F.M)
    (hx : F.S.scalar t x = 0) :
    ∀ y : F.M, F.rmNormSq (I := I) s y = 0 := by
  let : NeZero (Module.finrank Real E) := by
    obtain ⟨r, _hr, y, hy⟩ := hF.notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.metric r) y (by decide : 0 < 4) (F.S.rm04 r y) hy⟩
  let : ConnectedSpace F.M := hF.connected
  let m : Real := (s + t) / 2
  have hsm : s < m := by dsimp only [m]; linarith
  have hmt : m < t := by dsimp only [m]; linarith
  have hm : m < 0 := hmt.trans_le ht
  have hmonotone_x := ancientKappa_scalar_monotoneOn F hF x hm.le ht hmt.le
  change F.S.scalar m x ≤ F.S.scalar t x at hmonotone_x
  have hmx : F.S.scalar m x = 0 := by
    rw [hx] at hmonotone_x
    exact le_antisymm hmonotone_x (ancientKappa_scalar_nonneg F hF hm.le x)
  have hzero_all : ∀ y : F.M, F.S.scalar m y = 0 := by
    apply DifferentialGeometry.RicciFlow.scalar_slice_zero_of_nonnegative_slab F hF.connected
      (a := m - 1) (b := m / 2) (x := x)
    · linarith
    · linarith
    · intro u hu
      rw [hF.regular_eq]
      exact Set.mem_Iio.mpr (by linarith only [hu.2, hm])
    · intro u hu y
      obtain ⟨C, hC⟩ := hF.globalScalarBound
      exact (hC u (by
        rw [hF.carrier_eq]
        exact Set.mem_Iic.mpr (by linarith only [hu.2, hm])) y).1
    · exact hmx
  intro y
  have hmonotone := ancientKappa_scalar_monotoneOn F hF y (hst.le.trans ht) hm.le hsm.le
  have h1 : F.S.scalar s y ≤ F.S.scalar m y := hmonotone
  rw [hzero_all y] at h1
  have hsy : F.S.scalar s y = 0 :=
    le_antisymm h1 (ancientKappa_scalar_nonneg F hF (hst.le.trans ht) y)
  exact ancientKappa_rmNormSq_eq_zero_of_scalar_eq_zero F hF (hst.le.trans ht) y hsy

theorem ancientKappa_scalar_pos
    (hF : IsAncientKappaSolution kappa F) {t : Real} (ht : t ≤ 0) (x : F.M) :
    0 < F.S.scalar t x := by
  apply lt_of_le_of_ne (ancientKappa_scalar_nonneg F hF ht x)
  intro hzero
  have hx : F.S.scalar t x = 0 := hzero.symm
  obtain ⟨tw, htw, y, hy⟩ := hF.notFlat
  have htw0 : tw ≤ 0 := by simpa only [hF.carrier_eq, Set.mem_Iic] using htw
  let a : Real := min tw t - 1
  have hat : a < t := by
    dsimp only [a]
    linarith [min_le_right tw t]
  have hatw : a < tw := by
    dsimp only [a]
    linarith [min_le_left tw t]
  have ha0 : a < 0 := hat.trans_le ht
  have hflat := ancientKappa_past_flat_of_scalar_eq_zero F hF hat ht x hx
  obtain ⟨C, hC⟩ := ancientKappa_rmNormSqBounded_finrank F hF
  have hforward := complete_forward_flatness F ha0
    (by
      intro r hr
      simpa only [hF.carrier_eq, Set.mem_Iic] using hr.2)
    (by
      intro r hr
      simpa only [hF.regular_eq, Set.mem_Iio] using hr.2)
    (fun r hr => hF.complete r (by simpa only [hF.carrier_eq, Set.mem_Iic] using hr.2))
    ⟨C, fun r hr z =>
      hC r (by simpa only [hF.carrier_eq, Set.mem_Iic] using hr.2) z⟩ hflat
  exact hy (hforward tw ⟨hatw.le, htw0⟩ y)

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
