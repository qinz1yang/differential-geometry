module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
public import DifferentialGeometry.Geometry.Comparison.Volume.Radial.Gronwall
public import DifferentialGeometry.Analysis.Multilinear.Norm.HilbertSchmidt

public section

set_option autoImplicit false

noncomputable section

open scoped _root_.Manifold ContDiff

open scoped _root_.Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open scoped BigOperators _root_.Manifold ContDiff

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem eq_inner [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (q : M)
    (J V W : TangentSpace I q) :
    metricRm04StandardAt (I := I) (M := M) g q J V V W =
      g.inner q W
        (riemannOp (leviCivitaConnection (I := I) g) q J V V) := by
  have hcov :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) g
  rw [metricRm04StandardAt_apply,
    DifferentialGeometry.metricRm04At_eq_riemannCurvature04At,
    CovariantDerivative.riemannCurvature04At_apply_const,
    DifferentialGeometry.connectionRiemannCurvatureField_tangentConst_eq_riemannOp
      (cov := leviCivitaConnection (I := I) g) (hcov := hcov)]

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem riemann_quad_le [BoundarylessManifold I M]
    {Idx : Type*} [Finite Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {q : M}
    (basis : Module.Basis Idx Real (TangentSpace I q))
    (hON : ∀ i j : Idx,
      g.inner q (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    {K : Real}
    (hRm :
      Real.sqrt (normSq0S (I := I) g q 4
        (metricRm04At (I := I) (M := M) g q)) ≤ K)
    (J V : TangentSpace I q) :
    g.inner q
        (riemannOp (leviCivitaConnection (I := I) g) q J V V) J ≤
      K * g.inner q J J * g.inner q V V := by
  let := Fintype.ofFinite Idx
  have hJJ : 0 ≤ g.inner q J J :=
    by
      rcases eq_or_ne J 0 with hzero | hne
      · simp [hzero]
      · exact (g.pos q J hne).le
  have hVV : 0 ≤ g.inner q V V :=
    by
      rcases eq_or_ne V 0 with hzero | hne
      · simp [hzero]
      · exact (g.pos q V hne).le
  have hprod :
      (∏ a : Fin 4, Real.sqrt (g.inner q
          ((vec4 (I := I) J V V J) a)
          ((vec4 (I := I) J V V J) a))) =
        g.inner q J J * g.inner q V V := by
    rw [Fin.prod_univ_four]
    change
      Real.sqrt (g.inner q J J) * Real.sqrt (g.inner q V V) *
          Real.sqrt (g.inner q V V) * Real.sqrt (g.inner q J J) =
        g.inner q J J * g.inner q V V
    calc
      Real.sqrt (g.inner q J J) * Real.sqrt (g.inner q V V) *
          Real.sqrt (g.inner q V V) * Real.sqrt (g.inner q J J) =
          (Real.sqrt (g.inner q J J)) ^ 2 *
            (Real.sqrt (g.inner q V V)) ^ 2 := by ring
      _ = g.inner q J J * g.inner q V V := by
        rw [Real.sq_sqrt hJJ, Real.sq_sqrt hVV]
  have hCS := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq0S
    (I := I) g q 4 basis hON
    (metricRm04At (I := I) (M := M) g q)
    (vec4 (I := I) J V V J)
  rw [hprod] at hCS
  have habs :
      |g.inner q J
          (riemannOp (leviCivitaConnection (I := I) g) q J V V)| ≤
        Real.sqrt (normSq0S (I := I) g q 4
          (metricRm04At (I := I) (M := M) g q)) *
            (g.inner q J J * g.inner q V V) := by
    rw [← eq_inner (I := I) g q J V J]
    simpa only [metricRm04StandardAt_apply] using hCS
  calc
    g.inner q
        (riemannOp (leviCivitaConnection (I := I) g) q J V V) J =
        g.inner q J
          (riemannOp (leviCivitaConnection (I := I) g) q J V V) := g.symm _ _ _
    _ ≤ |g.inner q J
          (riemannOp (leviCivitaConnection (I := I) g) q J V V)| := le_abs_self _
    _ ≤ Real.sqrt (normSq0S (I := I) g q 4
          (metricRm04At (I := I) (M := M) g q)) *
            (g.inner q J J * g.inner q V V) := habs
    _ ≤ K * (g.inner q J J * g.inner q V V) :=
      mul_le_mul_of_nonneg_right hRm (mul_nonneg hJJ hVV)
    _ = K * g.inner q J J * g.inner q V V := by ring

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem riemannOp_sq_le
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]
    (g : SmoothRiemannianMetric I M) (q : M)
    (basis : Module.Basis Idx Real (TangentSpace I q))
    (hcard : Fintype.card Idx =
      Module.finrank Real (TangentSpace I q))
    (hON : forall i j : Idx,
      g.inner q (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (J V : TangentSpace I q) :
    g.inner q
        (riemannOp (leviCivitaConnection (I := I) g) q J V V)
        (riemannOp (leviCivitaConnection (I := I) g) q J V V) <=
      (Fintype.card Idx : Real) *
        (Real.sqrt (normSq0S (I := I) g q 4
            (metricRm04At (I := I) (M := M) g q)) *
          Real.sqrt (g.inner q J J) *
          (Real.sqrt (g.inner q V V)) ^ 2) ^ 2 := by
  classical
  let Rv : TangentSpace I q :=
    riemannOp (leviCivitaConnection (I := I) g) q J V V
  let B : Real :=
    Real.sqrt (normSq0S (I := I) g q 4
      (metricRm04At (I := I) (M := M) g q)) *
      Real.sqrt (g.inner q J J) *
      (Real.sqrt (g.inner q V V)) ^ 2
  have hB : 0 <= B := by
    exact mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (sq_nonneg _)
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.inner_self_eq_sum_sq
    (I := I) g q hcard basis hON Rv]
  calc
    (∑ i : Idx, (g.inner q (basis i) Rv) ^ 2) <=
        ∑ _i : Idx, B ^ 2 := by
      apply Finset.sum_le_sum
      intro i _hi
      have hCS := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq0S
        (I := I) g q 4 basis hON
        (metricRm04At (I := I) (M := M) g q)
        (vec4 (I := I) J V V (basis i))
      have hprod := Comparison.Volume.Radial.prod_sqrt_gInner_vec4_le
        (I := I) g basis hON J V i
      have habs : |g.inner q (basis i) Rv| <= B := by
        rw [← eq_inner (I := I) g q J V (basis i)]
        calc
          |metricRm04StandardAt (I := I) (M := M) g q J V V (basis i)| <=
              Real.sqrt (normSq0S (I := I) g q 4
                (metricRm04At (I := I) (M := M) g q)) *
                (∏ a : Fin 4, Real.sqrt (g.inner q
                  ((vec4 (I := I) J V V (basis i)) a)
                  ((vec4 (I := I) J V V (basis i)) a))) := by
            simpa [metricRm04StandardAt_apply] using hCS
          _ <= B := by
            simpa only [B, mul_assoc] using
              mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)
      have hsquare :
          |g.inner q (basis i) Rv| ^ 2 <= B ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) hB).2 habs
      simpa [sq_abs] using hsquare
    _ = (Fintype.card Idx : Real) * B ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card Idx : Real) *
        (Real.sqrt (normSq0S (I := I) g q 4
            (metricRm04At (I := I) (M := M) g q)) *
          Real.sqrt (g.inner q J J) *
          (Real.sqrt (g.inner q V V)) ^ 2) ^ 2 := rfl

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [I.Boundaryless] in
theorem sqrt_inner_riemannOp_le [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (x : M) (v w u : TangentSpace I x) :
    Real.sqrt (g.inner x (riemannOp (leviCivitaConnection g) x v w u)
      (riemannOp (leviCivitaConnection g) x v w u)) ≤
      Real.sqrt (normSq0S g x 4 (metricRm04At g x)) *
        Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) * Real.sqrt (g.inner x u u) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis g x
  let V := riemannOp (leviCivitaConnection g) x v w u
  have h := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq0S g x 4 basis hON (metricRm04At g x) (vec4 v w u V)
  have he : metricRm04At g x (vec4 v w u V) = g.inner x V V :=
    (metricRm04StandardAt_apply g x v w u V).symm.trans
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp g x v w u V)
  rw [he, abs_of_nonneg (DifferentialGeometry.metric_inner_self_nonneg g x V)] at h
  have hp : (∏ a : Fin 4, Real.sqrt (g.inner x (vec4 v w u V a) (vec4 v w u V a))) =
      Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) *
        Real.sqrt (g.inner x u u) * Real.sqrt (g.inner x V V) := by
    simp [vec4, Fin.prod_univ_succ, mul_assoc]
  rw [hp] at h
  have hs := Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g x V)
  have hnonneg : 0 ≤ Real.sqrt (normSq0S g x 4 (metricRm04At g x)) *
      Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) * Real.sqrt (g.inner x u u) := by
    positivity
  change Real.sqrt (g.inner x V V) ≤ _
  nlinarith [Real.sqrt_nonneg (g.inner x V V)]

end Curvature
end Geometry
end DifferentialGeometry

namespace DifferentialGeometry.Geometry.Curvature

open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

theorem riemannOp_normSq_le_of_rmNormSq_le (g : SmoothRiemannianMetric I M) (z : M)
    {Kb : ℝ} (h : normSq0S (I := I) g z 4 (metricRm04At (I := I) g z) ≤ Kb)
    (a b c : TangentSpace I z) :
    g.inner z (riemannOp (cov := leviCivitaConnection (I := I) g) z a b c)
        (riemannOp (cov := leviCivitaConnection (I := I) g) z a b c) ≤
      Kb * g.inner z a a * g.inner z b b * g.inner z c c := by
  have hroot := sqrt_inner_riemannOp_le g z a b c
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hroot
  rw [mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (normSq0S_nonneg g z 4 _),
    Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g z a),
    Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g z b),
    Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g z c),
    Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g z _)] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
      (DifferentialGeometry.metric_inner_self_nonneg g z a)) (DifferentialGeometry.metric_inner_self_nonneg g z b))
    (DifferentialGeometry.metric_inner_self_nonneg g z c))

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

open scoped BigOperators _root_.Manifold ContDiff

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [IsManifold I 1 M]


theorem normSq0S_metricRm04At_le_of_riemannOp_norm_le
    (g : SmoothRiemannianMetric I M) (z : M) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b c : TangentSpace I z,
      Real.sqrt (g.inner z (riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z a b c)
          (riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z a b c)) ≤
        C * Real.sqrt (g.inner z a a) * Real.sqrt (g.inner z b b) *
          Real.sqrt (g.inner z c c)) :
    normSq0S (I := I) g z 4 (metricRm04At (I := I) g z) ≤
      (Module.finrank ℝ E : ℝ) ^ 4 * C ^ 2 := by
  let _ : CompleteSpace E := inferInstance
  classical
  have hC' : 0 ≤ C := hC
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g z
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g z basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I z)))) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
  have hbound : ∀ v : Fin 4 → TangentSpace I z,
      |metricRm04At (I := I) g z v| ≤
        C * ∏ k, Real.sqrt (g.inner z (v k) (v k)) := by
    intro v
    have heq : metricRm04At (I := I) g z v =
        g.inner z (v 3)
          (riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z (v 0) (v 1) (v 2)) := by
      erw [← DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp (I := I) g z
        (v 0) (v 1) (v 2) (v 3)]
      change metricRm04At (I := I) g z v =
        metricRm04At (I := I) g z (vec4 (v 0) (v 1) (v 2) (v 3))
      congr 1
      funext a
      fin_cases a <;> rfl
    calc
      |metricRm04At (I := I) g z v|
          = |g.inner z (v 3)
              (riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z (v 0) (v 1) (v 2))| := by
            rw [heq]
      _ ≤ Real.sqrt (g.inner z (v 3) (v 3)) *
            Real.sqrt (g.inner z
              (riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z (v 0) (v 1) (v 2))
              (riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z (v 0) (v 1) (v 2))) :=
            DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt (I := I) g z _ _
      _ ≤ Real.sqrt (g.inner z (v 3) (v 3)) *
            (C * Real.sqrt (g.inner z (v 0) (v 0)) *
              Real.sqrt (g.inner z (v 1) (v 1)) *
              Real.sqrt (g.inner z (v 2) (v 2))) :=
            mul_le_mul_of_nonneg_left (h (v 0) (v 1) (v 2))
              (Real.sqrt_nonneg _)
      _ = C * ∏ k : Fin 4, Real.sqrt (g.inner z (v k) (v k)) := by
            rw [Fin.prod_univ_four]
            ring
  have hsum := DifferentialGeometry.Analysis.Multilinear.Norm.sum_sq_basisEval_le_of_apply_le_of_orthonormal
    (E := TangentSpace I z) (ι := Fin (Module.finrank ℝ (TangentSpace I z)))
    basis (g.inner z) hON (metricRm04At (I := I) g z) hbound
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g z 4 basis hinv
    (metricRm04At (I := I) g z)]
  refine le_trans hsum ?_
  have hfr : Module.finrank ℝ (TangentSpace I z) = Module.finrank ℝ E := rfl
  simp [hfr]

end DifferentialGeometry.Geometry.Curvature
