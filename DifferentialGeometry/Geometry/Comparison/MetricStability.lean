module

public import DifferentialGeometry.Geometry.Curvature.Bounds.Supremum
public import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic
public import DifferentialGeometry.Geometry.Metric.Basic

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold I 1 M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [IsManifold I 1 N]

private theorem sqrt_le_mul_sqrt_of_le_sq_mul {A F a b c : ℝ} (hF : 0 ≤ F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hA : A ≤ F ^ 2 * a * b * c) :
    Real.sqrt A ≤ F * Real.sqrt a * Real.sqrt b * Real.sqrt c := by
  have hprod : F ^ 2 * a * b * c = (F * Real.sqrt a * Real.sqrt b * Real.sqrt c) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc]
  calc Real.sqrt A ≤ Real.sqrt ((F * Real.sqrt a * Real.sqrt b * Real.sqrt c) ^ 2) := by
        rw [← hprod]
        exact Real.sqrt_le_sqrt hA
    _ = F * Real.sqrt a * Real.sqrt b * Real.sqrt c := Real.sqrt_sq (by positivity)

private theorem sqrt_scale_triple_le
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

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem rmNormSq_le_of_riemannOp_norm_le
    (g : SmoothRiemannianMetric I M) (z : M)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b c : TangentSpace I z,
      Real.sqrt (g.inner z (riemannOp (cov := leviCivitaConnection (I := I) g) z a b c)
          (riemannOp (cov := leviCivitaConnection (I := I) g) z a b c)) ≤
        C * Real.sqrt (g.inner z a a) * Real.sqrt (g.inner z b b) *
          Real.sqrt (g.inner z c c)) :
    normSq0S (I := I) g z 4 (metricRm04At (I := I) g z) ≤
      (Module.finrank ℝ E : ℝ) ^ 4 * C ^ 2 := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g z
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g z basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I z)))) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
  have hcomp : ∀ slots : Fin 4 → Fin (Module.finrank ℝ (TangentSpace I z)),
      |TensorField.Coordinates.component0S (I := I) basis (metricRm04At (I := I) g z) slots| ≤ C := by
    intro slots
    have hunit : ∀ i, Real.sqrt (g.inner z (basis i) (basis i)) = 1 := by
      intro i
      rw [hON i i]
      simp
    have heq : TensorField.Coordinates.component0S (I := I) basis (metricRm04At (I := I) g z) slots =
        g.inner z (basis (slots 3))
          (riemannOp (cov := leviCivitaConnection (I := I) g) z (basis (slots 0)) (basis (slots 1))
            (basis (slots 2))) := by
      have hriem := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp (I := I) g z
        (basis (slots 0)) (basis (slots 1)) (basis (slots 2)) (basis (slots 3))
      rw [← hriem]
      change metricRm04At (I := I) g z (fun a => basis (slots a)) = _
      congr 1
      funext a
      fin_cases a <;> rfl
    rw [heq]
    refine le_trans (DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt (I := I) g z _ _) ?_
    rw [hunit, one_mul]
    have hb := h (basis (slots 0)) (basis (slots 1)) (basis (slots 2))
    rw [hunit, hunit, hunit] at hb
    simpa using hb
  have hcard := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_le_card_of_component_bound (I := I) g z 4 basis hinv
    (metricRm04At (I := I) g z) C hC hcomp
  refine le_trans hcard (le_of_eq ?_)
  have hfr : Module.finrank ℝ (TangentSpace I z) = Module.finrank ℝ E := rfl
  have hc : (Fintype.card (Fin 4 → Fin (Module.finrank ℝ (TangentSpace I z))) : ℝ) =
      (Module.finrank ℝ E : ℝ) ^ 4 := by
    rw [Fintype.card_fun]
    simp [hfr]
  rw [hc]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [IsManifold I 1 M] [SigmaCompactSpace N] [IsManifold I 1 N] in
private theorem pullback_riemannOp_norm_le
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
    refine sqrt_le_mul_sqrt_of_le_sq_mul ?_
      (_root_.DifferentialGeometry.metric_inner_self_nonneg (I := I) hM y _)
      (_root_.DifferentialGeometry.metric_inner_self_nonneg (I := I) hM y _)
      (_root_.DifferentialGeometry.metric_inner_self_nonneg (I := I) hM y _) hDb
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
  exact (hA R).trans (sqrt_scale_triple_le hL0 hCsum0 htri hDb' hRhb
    (hB v) (hB w) (hB u) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [IsManifold I 1 M]
  [SigmaCompactSpace N] [IsManifold I 1 N] in
theorem rmNormSq_le_of_metricComparison
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (F : PartialDiffeomorph I I N M (∞ : WithTop ℕ∞))
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ F.source) (y : U)
    {Λ Λ' Λ'' K : ℝ}
    (hK : 0 ≤ K)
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
    (hscale : Λ ^ 2 * (DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ Λ' Λ'' + Real.sqrt (K ^ 2)) ≤ 10 + 2 * K) :
    normSq0S (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g) y 4
        (metricRm04At (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g) y) ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 * (10 + 2 * K) + 1) ^ 2 := by
  let C := Λ ^ 2 * (DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ Λ' Λ'' + Real.sqrt (K ^ 2))
  have hΛ0 : 0 ≤ Λ := le_trans zero_le_one hEq.1
  have hΛ'0 : 0 ≤ Λ' := le_trans (Real.sqrt_nonneg _) (hJ1 y (by simp))
  have hΛ''0 : 0 ≤ Λ'' := le_trans (Real.sqrt_nonneg _) (hJ2 y (by simp))
  have hC0 : 0 ≤ C := by
    refine mul_nonneg (sq_nonneg _) ?_
    have hC : 0 ≤ DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ Λ' Λ'' := by
      unfold DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC
      positivity
    exact add_nonneg hC (Real.sqrt_nonneg _)
  have hbound := rmNormSq_le_of_riemannOp_norm_le (I := I) (M := U)
    (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g) y hC0
    (pullback_riemannOp_norm_le (I := I) (M := M) (N := N) g h F U hU y
      hEq hJ1 hJ2 hmodel)
  refine hbound.trans ?_
  have hbase : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (10 + 2 * K) := by positivity
  have hsq : C ^ 2 ≤ (10 + 2 * K) ^ 2 := by
    exact pow_le_pow_left₀ hC0 hscale 2
  have hfin : (Module.finrank ℝ E : ℝ) ^ 4 * C ^ 2 ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 * (10 + 2 * K)) ^ 2 := by
    nlinarith [sq_nonneg ((Module.finrank ℝ E : ℝ) ^ 2)]
  refine hfin.trans ?_
  nlinarith [hbase]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [IsManifold I 1 M]
  [SigmaCompactSpace N] [IsManifold I 1 N] in
theorem rmNormSq_le_of_metricComparison_of_quarter_bounds
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (F : PartialDiffeomorph I I N M (∞ : WithTop ℕ∞))
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ F.source) (y : U)
    {Λ Λ' Λ'' K : ℝ}
    (hK : 0 ≤ K)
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
    (hΛ : Λ ≤ 4 / 3) (hΛ' : Λ' ≤ 1 / 4) (hΛ'' : Λ'' ≤ 1 / 4) :
    normSq0S (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g) y 4
        (metricRm04At (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn F U hU g) y) ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 * (10 + 2 * K) + 1) ^ 2 := by
  have hΛ1 : 1 ≤ Λ := hEq.1
  have hΛ0 : 0 ≤ Λ := le_trans zero_le_one hΛ1
  have hΛ'0 : 0 ≤ Λ' := le_trans (Real.sqrt_nonneg _) (hJ1 y (by simp))
  have hΛ''0 : 0 ≤ Λ'' := le_trans (Real.sqrt_nonneg _) (hJ2 y (by simp))
  have h4 : Λ ^ 4 ≤ (4 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ hΛ0 hΛ 4
  have h5 : Λ ^ 5 ≤ (4 / 3 : ℝ) ^ 5 := pow_le_pow_left₀ hΛ0 hΛ 5
  have h6 : Λ ^ 6 ≤ (4 / 3 : ℝ) ^ 6 := pow_le_pow_left₀ hΛ0 hΛ 6
  have h'2 : Λ' ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hΛ'0 hΛ' 2
  have h1 : Λ ^ 4 * Λ'' ≤ (4 / 3 : ℝ) ^ 4 * (1 / 4) :=
    mul_le_mul h4 hΛ'' hΛ''0 (by positivity)
  have h2 : Λ ^ 5 * Λ' ^ 2 ≤ (4 / 3 : ℝ) ^ 5 * (1 / 4) ^ 2 :=
    mul_le_mul h5 h'2 (sq_nonneg _) (by positivity)
  have h3 : Λ ^ 6 * Λ' ^ 2 ≤ (4 / 3 : ℝ) ^ 6 * (1 / 4) ^ 2 :=
    mul_le_mul h6 h'2 (sq_nonneg _) (by positivity)
  have hC : DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ Λ' Λ'' ≤ 128 / 27 := by
    have hEqC : DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ Λ' Λ'' =
        3 * (Λ ^ 4 * Λ'') + 3 * (Λ ^ 5 * Λ' ^ 2) +
          (9 / 2) * (Λ ^ 6 * Λ' ^ 2) := by
      unfold DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC
      ring
    rw [hEqC]
    nlinarith [h1, h2, h3]
  have hsqK : Real.sqrt (K ^ 2) = K := Real.sqrt_sq hK
  have hΛ2 : Λ ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hΛ0 hΛ 2
  have hscale : Λ ^ 2 * (DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ Λ' Λ'' +
      Real.sqrt (K ^ 2)) ≤ 10 + 2 * K := by
    rw [hsqK]
    have hsum : DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ Λ' Λ'' + K ≤
        128 / 27 + K := by linarith
    have hC0 : 0 ≤ DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ Λ' Λ'' := by
      unfold DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC
      positivity
    have hsum0 : 0 ≤ DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC Λ Λ' Λ'' + K := by
      linarith [hC0, hK]
    have hmul := mul_le_mul hΛ2 hsum hsum0 (by positivity)
    nlinarith
  exact rmNormSq_le_of_metricComparison (I := I) (M := M) (N := N) g h F U hU y
    hK hEq hJ1 hJ2 hmodel hscale

end DifferentialGeometry.Geometry.Comparison
