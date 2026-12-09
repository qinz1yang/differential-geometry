module

public import DifferentialGeometry.Analysis.Real.SqrtPow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.LocalAllOrders
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.IntervalTransport
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled

@[expose] public section

open DifferentialGeometry.Analysis.Real
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open scoped _root_.Manifold ContDiff BigOperators _root_.Bundle _root_.Topology

section CurvatureScale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable [I.Boundaryless]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M]
    [BoundarylessManifold I M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)] in
theorem nablaKRm04Field_cast
    (S : SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) :
    nablaKRm04Field (I := I) (S) t k = nablaKRm04Field (I := I) S t k := by
  induction k with
  | zero => simp only [nablaKRm04Field_zero]
  | succ k ih =>
      simp only [nablaKRm04Field_succ]

def curvatureScaleSolution
    (S : SolutionFamily (I := I) (M := M))
    {K : Real} (hK : 0 < K) :
    SolutionFamily (I := I) (M := M) :=
  (parabolicSolution (I := I) S 0 K hK)

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
    [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)] in
@[simp] theorem curvatureScaleSolution_metric
    (S : SolutionFamily (I := I) (M := M))
    {K : Real} (hK : 0 < K)
    (s : Real) :
    (curvatureScaleSolution (I := I) S hK).metric s =
      scaleMetric (I := I) K hK (S.metric (parabolicTime 0 K s)) := rfl

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
    [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)] in
theorem curvatureScaleSolution_metric_zero
    (S : SolutionFamily (I := I) (M := M))
    {K : Real} (hK : 0 < K) :
    (curvatureScaleSolution (I := I) S hK).metric 0 =
      scaleMetric (I := I) K hK (S.metric 0) := by
  rw [curvatureScaleSolution_metric, parabolicTime_zero]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M]
    [BoundarylessManifold I M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)] in
theorem nablaKRm04NormSqIntrinsic_curvatureScaleSolution_eq_paraSolution
    (S : SolutionFamily (I := I) (M := M))
    {K : Real} (hK : 0 < K)
    (k : ℕ) (s : Real) (x : M) :
    nablaKRm04NormSqIntrinsic (I := I) (curvatureScaleSolution (I := I) S hK) k s x =
      nablaKRm04NormSqIntrinsic (I := I) (parabolicSolution (I := I) S 0 K hK) k s x := by
  unfold curvatureScaleSolution
  rfl

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M]
    [BoundarylessManifold I M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)] in
theorem nablaKRm04NormSqIntrinsic_curvatureScaleSolution
    (S : SolutionFamily (I := I) (M := M))
    {K : Real} (hK : 0 < K)
    (k : ℕ) (s : Real) (x : M) :
    nablaKRm04NormSqIntrinsic (I := I) (curvatureScaleSolution (I := I) S hK) k s x =
      (K⁻¹) ^ (2 + k) * nablaKRm04NormSqIntrinsic (I := I) S k (s / K) x := by
  have h := parabolicNablaKRmNormSq (I := I) S 0 K hK k s x
  have hpt : parabolicTime 0 K s = s / K := by
    unfold parabolicTime
    ring
  rw [hpt] at h
  rw [nablaKRm04NormSqIntrinsic_curvatureScaleSolution_eq_paraSolution (I := I) S hK k s x]
  exact h

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [IsManifold I 2 M]
    [SigmaCompactSpace M] [BoundarylessManifold I M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)] in
theorem isSolutionOn_curvatureScaleSolution
    {alpha omega : Real} {halphaomega : alpha < omega}
    (S : SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega
        halphaomega))
    {K : Real} (hK : 0 < K)
    (h0 : (0 : Real) ∈
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega
        halphaomega).carrier) :
    IsSolutionOn (I := I) (curvatureScaleSolution (I := I) S hK)
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen
        (K * alpha) (K * omega) (mul_lt_mul_of_pos_left halphaomega hK)) := by
  refine isSolutionOn_cast (I := I) (parabolicSolution_isSolutionOn (I := I) S hS 0 K hK h0) ?_ ?_
  · rw [parabolicInterval_closedOpen_carrier_eq halphaomega hK h0]
    simp only [sub_zero]
    rfl
  · rw [parabolicInterval_closedOpen_regular_eq halphaomega hK h0]
    simp only [sub_zero]
    rfl

end CurvatureScale

section Corollary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable [I.Boundaryless]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

theorem shi_local_all_orders_curvature_scale_explicit_of_laplacianInput
    {alpha omega : Real} {halphaomega : alpha < omega}
    (S : SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega
        halphaomega))
    {T K R Ksec Clap Cconn : Real} (p : M)
    (halpha : alpha < 0) (hK : 0 < K) (hT : 0 < T) (hTomega : T < omega) (hR : 0 < R)
    (h0 : (0 : Real) ∈
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega
        halphaomega).carrier)
    (hball : IsCompact {y : M |
      riemannianEDistOf (I := I) (S.metric 0) p y ≤
        ENNReal.ofReal (R / Real.sqrt K)})
    (hKsec : Ksec ≤ 0)
    (hsec : ∀ y : M,
      riemannianEDistOf (I := I) (S.metric 0) p y ≤
          ENNReal.ofReal (R / Real.sqrt K) →
        Geometry.Riemannian.SectionalBoundedBelowAt (I := I) (S.metric 0) y Ksec)
    (hu : ∀ s ∈ Set.Icc (0 : Real) T, ∀ y : M,
      riemannianEDistOf (I := I) (S.metric 0) p y ≤
          ENNReal.ofReal (R / Real.sqrt K) →
        nablaKRm04NormSqIntrinsic (I := I) S 0 s y ≤ K ^ 2)
    (hClap : 0 ≤ Clap) (hCconn : 0 ≤ Cconn)
    (hlap : ∀ r ∈ Set.Ioc (R / 2) R,
      InitialDistanceFlowLaplacianBound (I := I)
        (curvatureScaleSolution (I := I) S hK) (K * T) p
        {y : M | riemannianEDistOf (I := I)
          ((curvatureScaleSolution (I := I) S hK).metric 0) p y ≤
            ENNReal.ofReal R}
        r (Ksec / K) Clap Cconn
        (nablaRmSupWeight (I := I) (curvatureScaleSolution (I := I) S hK))) :
    ∀ m : ℕ, ∀ t ∈ Set.Ioc (0 : Real) T, ∀ x : M,
      riemannianEDistOf (I := I) (S.metric 0) p x ≤
          ENNReal.ofReal (R / (2 * Real.sqrt K)) →
        Real.sqrt (t ^ m * nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤
            shiLocalAllOrdersConst (Module.finrank Real E) m (K * T) R Clap Cconn * K ∧
          Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤
            shiLocalAllOrdersConst (Module.finrank Real E) m (K * T) R Clap Cconn * K /
              Real.sqrt t ^ m := by
  intro m
  have hKne : K ≠ 0 := ne_of_gt hK
  have hsk : (0 : Real) < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hradius : Real.sqrt K * (R / Real.sqrt K) = R := by
    field_simp
  have hmet0 : (curvatureScaleSolution (I := I) S hK).metric 0 =
      scaleMetric (I := I) K hK (S.metric 0) :=
    curvatureScaleSolution_metric_zero (I := I) S hK
  have hballEq : {y : M |
      riemannianEDistOf (I := I)
        ((curvatureScaleSolution (I := I) S hK).metric 0) p y ≤
          ENNReal.ofReal R} =
      {y : M | riemannianEDistOf (I := I) (S.metric 0) p y ≤
        ENNReal.ofReal (R / Real.sqrt K)} := by
    have h := riemannianClosedBallOf_scaleMetric (I := I) K hK (S.metric 0) p
      (R / Real.sqrt K)
    rw [hradius] at h
    rw [hmet0]
    exact h
  have hball' : IsCompact {y : M |
      riemannianEDistOf (I := I)
        ((curvatureScaleSolution (I := I) S hK).metric 0) p y ≤
          ENNReal.ofReal R} := by
    rw [hballEq]
    exact hball
  have hsec' : ∀ y : M,
      riemannianEDistOf (I := I)
          ((curvatureScaleSolution (I := I) S hK).metric 0) p y ≤
            ENNReal.ofReal R →
        Geometry.Riemannian.SectionalBoundedBelowAt (I := I)
          ((curvatureScaleSolution (I := I) S hK).metric 0) y (Ksec / K) := by
    intro y hy
    have hmem : y ∈ {z : M | riemannianEDistOf (I := I)
        ((curvatureScaleSolution (I := I) S hK).metric 0) p z ≤
          ENNReal.ofReal R} := hy
    rw [hballEq] at hmem
    have hy' : riemannianEDistOf (I := I) (S.metric 0) p y ≤
        ENNReal.ofReal (R / Real.sqrt K) := hmem
    rw [hmet0]
    exact sectionalBoundedBelowAt_scaleMetric (I := I) (hsec y hy') K hK
  have hKsec' : Ksec / K ≤ 0 := by
    have hKinv : (0 : Real) ≤ K⁻¹ := (inv_pos.mpr hK).le
    have hprod := mul_nonneg (neg_nonneg.mpr hKsec) hKinv
    rw [div_eq_mul_inv]
    nlinarith [hprod]
  have halpha' : K * alpha < 0 := mul_neg_of_pos_of_neg hK halpha
  have hT' : (0 : Real) < K * T := mul_pos hK hT
  have hTomega' : K * T < K * omega := mul_lt_mul_of_pos_left hTomega hK
  have hu' : ∀ s ∈ Set.Icc (0 : Real) (K * T), ∀ y : M,
      riemannianEDistOf (I := I)
          ((curvatureScaleSolution (I := I) S hK).metric 0) p y ≤
            ENNReal.ofReal R →
        nablaKRm04NormSqIntrinsic (I := I) (curvatureScaleSolution (I := I) S hK) 0 s y
          ≤ 1 := by
    intro s hs y hy
    have hmemy : y ∈ {z : M | riemannianEDistOf (I := I)
        ((curvatureScaleSolution (I := I) S hK).metric 0) p z ≤
          ENNReal.ofReal R} := hy
    rw [hballEq] at hmemy
    have hy' : riemannianEDistOf (I := I) (S.metric 0) p y ≤
        ENNReal.ofReal (R / Real.sqrt K) := hmemy
    rw [nablaKRm04NormSqIntrinsic_curvatureScaleSolution (I := I) S hK 0 s y]
    have hsK : s / K ∈ Set.Icc (0 : Real) T := by
      refine ⟨div_nonneg hs.1 hK.le, ?_⟩
      rw [div_le_iff₀ hK]
      calc s ≤ K * T := hs.2
        _ = T * K := by ring
    have hb := hu (s / K) hsK y hy'
    have hpow : (0 : Real) ≤ (K⁻¹) ^ (2 + 0) := by positivity
    calc (K⁻¹) ^ (2 + 0) * nablaKRm04NormSqIntrinsic (I := I) S 0 (s / K) y
        ≤ (K⁻¹) ^ (2 + 0) * K ^ 2 := mul_le_mul_of_nonneg_left hb hpow
      _ = 1 := by
          have h2 : (K⁻¹ : Real) ^ (2 + 0) = (K⁻¹ : Real) ^ 2 := by norm_num
          rw [h2, ← mul_pow, inv_mul_cancel₀ hKne, one_pow]
  have hC :=
    shi_local_all_orders_norm_explicit_of_laplacianInput (I := I)
      (curvatureScaleSolution (I := I) S hK)
      (isSolutionOn_curvatureScaleSolution (I := I) S hS hK h0) p halpha' hT' hTomega' hR
      hball' hKsec' hsec' hu' hClap hCconn hlap m
  set C : Real := shiLocalAllOrdersConst (Module.finrank Real E) m (K * T) R Clap Cconn
    with hCdef
  have hnorm : ∀ s ∈ Set.Ioc (0 : Real) (K * T), ∀ x : M,
      riemannianEDistOf (I := I)
          ((parabolicSolution (I := I) S 0 K hK).metric 0) p x ≤
            ENNReal.ofReal (R / 2) →
        Real.sqrt (s ^ m * nablaKRm04NormSqIntrinsic (I := I)
          (parabolicSolution (I := I) S 0 K hK) m s x) ≤ C := by
    intro s hs x hball
    have hb := (hC s hs x hball).1
    rwa [nablaKRm04NormSqIntrinsic_curvatureScaleSolution_eq_paraSolution
      (I := I) S hK m s x] at hb
  have hmain :=
    shi_local_all_orders_unnormalized_of_normalized (I := I) S (m := m) p hK hnorm
  intro t ht x hball
  have h1 := hmain t ht x hball
  refine ⟨h1, ?_⟩
  have hspos : (0 : Real) < Real.sqrt t ^ m := pow_pos (Real.sqrt_pos.mpr ht.1) m
  rw [le_div_iff₀ hspos]
  have hsplit : Real.sqrt (t ^ m * nablaKRm04NormSqIntrinsic (I := I) S m t x) =
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S m t x) * Real.sqrt t ^ m := by
    rw [Real.sqrt_mul (pow_nonneg ht.1.le m), sqrt_pow_eq_pow_sqrt t ht.1.le, mul_comm]
  rw [← hsplit]
  exact h1

theorem shi_local_all_orders_curvature_scale_of_laplacianInput
    {alpha omega : Real} {halphaomega : alpha < omega}
    (S : SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega
        halphaomega))
    {T K R Ksec Clap Cconn : Real} (p : M)
    (halpha : alpha < 0) (hK : 0 < K) (hT : 0 < T) (hTomega : T < omega) (hR : 0 < R)
    (h0 : (0 : Real) ∈
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen alpha omega
        halphaomega).carrier)
    (hball : IsCompact {y : M |
      riemannianEDistOf (I := I) (S.metric 0) p y ≤
        ENNReal.ofReal (R / Real.sqrt K)})
    (hKsec : Ksec ≤ 0)
    (hsec : ∀ y : M,
      riemannianEDistOf (I := I) (S.metric 0) p y ≤
          ENNReal.ofReal (R / Real.sqrt K) →
        Geometry.Riemannian.SectionalBoundedBelowAt (I := I) (S.metric 0) y Ksec)
    (hu : ∀ s ∈ Set.Icc (0 : Real) T, ∀ y : M,
      riemannianEDistOf (I := I) (S.metric 0) p y ≤
          ENNReal.ofReal (R / Real.sqrt K) →
        nablaKRm04NormSqIntrinsic (I := I) S 0 s y ≤ K ^ 2)
    (hClap : 0 ≤ Clap) (hCconn : 0 ≤ Cconn)
    (hlap : ∀ r ∈ Set.Ioc (R / 2) R,
      InitialDistanceFlowLaplacianBound (I := I)
        (curvatureScaleSolution (I := I) S hK) (K * T) p
        {y : M | riemannianEDistOf (I := I)
          ((curvatureScaleSolution (I := I) S hK).metric 0) p y ≤
            ENNReal.ofReal R}
        r (Ksec / K) Clap Cconn
        (nablaRmSupWeight (I := I) (curvatureScaleSolution (I := I) S hK))) :
    ∀ m : ℕ, ∃ C : Real, 0 ≤ C ∧
      ∀ t ∈ Set.Ioc (0 : Real) T, ∀ x : M,
        riemannianEDistOf (I := I) (S.metric 0) p x ≤
            ENNReal.ofReal (R / (2 * Real.sqrt K)) →
          Real.sqrt (t ^ m * nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤ C * K ∧
            Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤
              C * K / Real.sqrt t ^ m := fun m =>
  ⟨shiLocalAllOrdersConst (Module.finrank Real E) m (K * T) R Clap Cconn,
    shiLocalAllOrdersConst_nonneg _ _ _ _ _ _,
    shi_local_all_orders_curvature_scale_explicit_of_laplacianInput (I := I) S hS p halpha
      hK hT hTomega hR h0 hball hKsec hsec hu hClap hCconn hlap m⟩

end Corollary

end DifferentialGeometry.RicciFlow

end
