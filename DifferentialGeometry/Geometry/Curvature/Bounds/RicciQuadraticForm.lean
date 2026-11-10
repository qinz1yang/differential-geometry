module

public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
public import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
public import DifferentialGeometry.Geometry.Metric.TensorInner.BilinearFormBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped _root_.Manifold ContDiff

local instance leviCivitaConnection_isContMDiff_alias015_RicciQuadraticForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) ∞ :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_isContMDiff (I := I) g

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped BigOperators _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

private theorem sqrt_normSq0S_metricRicciAt_le
    (g : SmoothRiemannianMetric I M) (x : M) :
    Real.sqrt (normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) g x
  let n := Module.finrank ℝ (TangentSpace I x)
  let B := Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x))
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hcomp : ∀ i j : Fin n,
      |metricRicciAt (I := I) g x (vec2 (I := I) (basis i) (basis j))| ≤
        (n : ℝ) * B := by
    intro i j
    simpa only [n, B, Fintype.card_fin] using
      metricRicciComp_le (I := I) g basis hON i j
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Fin n)) := by
    have h := metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h i j
  have hnorm : normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x) =
      ∑ i : Fin n, ∑ j : Fin n,
        (metricRicciAt (I := I) g x (vec2 (I := I) (basis i) (basis j))) ^ 2 := by
    rw [normSq0S_identity_eq_sum_sq (I := I) g x 2 basis hinv]
    rw [sum_fin_two_fun]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (component0S (I := I) basis (metricRicciAt (I := I) g x)
      (slots2 i j)) ^ 2 =
        (metricRicciAt (I := I) g x (vec2 (I := I) (basis i) (basis j))) ^ 2
    have h := ricciCompAt_apply (I := I) basis
      (metricRicciAt (I := I) g x) i j
    simpa only [ricciCompAt] using congrArg (fun z : ℝ => z ^ 2) h
  have hsum := DifferentialGeometry.TensorMetric.sum_sq_le_card_mul_sq
    (ι := Fin n × Fin n)
    (f := fun p : Fin n × Fin n =>
      metricRicciAt (I := I) g x (vec2 (I := I) (basis p.1) (basis p.2)))
    (δ := (n : ℝ) * B) (mul_nonneg (Nat.cast_nonneg n) hB0)
    (fun p => hcomp p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin] at hsum
  have hnorm_le : normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x) ≤
      ((n : ℝ) ^ 2 * B) ^ 2 := by
    rw [hnorm]
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          (metricRicciAt (I := I) g x
            (vec2 (I := I) (basis i) (basis j))) ^ 2)
          ≤ ((n : ℝ) * (n : ℝ)) * ((n : ℝ) * B) ^ 2 := by
            simpa only [Nat.cast_mul] using hsum
      _ = ((n : ℝ) ^ 2 * B) ^ 2 := by ring
  calc
    Real.sqrt (normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x))
        ≤ Real.sqrt (((n : ℝ) ^ 2 * B) ^ 2) := Real.sqrt_le_sqrt hnorm_le
    _ = (n : ℝ) ^ 2 * B :=
      Real.sqrt_sq (mul_nonneg (sq_nonneg _) hB0)
    _ = (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) := by
      rfl

theorem abs_ricciTensor_le_finrank_sq_mul_sqrt_normSq
    (g : SmoothRiemannianMetric I M) {x : M} (v w : TangentSpace I x) :
    |metricRicciAt (I := I) g x (vec2 (I := I) v w)| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) *
          Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by
  have hnorm := sqrt_normSq0S_metricRicciAt_le (I := I) g x
  have heval := abs_apply_le_norm0S (I := I) g x 2
    (metricRicciAt (I := I) g x) (vec2 (I := I) v w)
  have hprod : (∏ a : Fin 2,
      Real.sqrt (g.inner x ((vec2 (I := I) v w) a) ((vec2 (I := I) v w) a))) =
      Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by
    rw [Fin.prod_univ_two]
    simp [vec2]
  rw [hprod] at heval
  calc
    |metricRicciAt (I := I) g x (vec2 (I := I) v w)|
        ≤ Real.sqrt (normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x)) *
            (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) := heval
    _ ≤ ((Module.finrank ℝ E : ℝ) ^ 2 *
          Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x))) *
            (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) := by
          exact mul_le_mul_of_nonneg_right hnorm
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = (Module.finrank ℝ E : ℝ) ^ 2 *
          Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) *
            Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by ring

theorem abs_ricciTensor_self_le_finrank_mul_sqrt_normSq
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    |ricciTensor (I := I) g x v v| ≤
      (Module.finrank ℝ E : ℝ) *
        Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) *
          g.inner x v v := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis (I := I) g x
  have hinv := metricInverseInBasis_of_orthonormal (I := I) g b hb
  let A := ricciEndo (I := I) g x v v
  have htrace : ricciTensor (I := I) g x v v = ∑ i, b.repr (A (b i)) i := by
    rw [ricciTensor_apply, LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    rfl
  rw [htrace]
  calc
    _ ≤ ∑ i, |b.repr (A (b i)) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)),
        Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) *
          g.inner x v v := by
      apply Finset.sum_le_sum
      intro i _
      have hu : g.inner x (b i) (b i) = 1 := by simpa only [ite_true] using hb i i
      have hrepr : b.repr (A (b i)) i = g.inner x (A (b i)) (b i) := by
        rw [basis_repr_eq_sum_inv_inner (I := I) g x b _ hinv]
        simp [identityInvMetric, diagonalInvMetric]
      have heval : b.repr (A (b i)) i =
          metricRm04At (I := I) g x (vec4 (I := I) (b i) v v (b i)) := by
        rw [hrepr]
        change g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (b i) v v) (b i) = _
        rw [g.symm, ← eq_inner, metricRm04StandardAt_apply]
      rw [heval]
      have h := abs_apply_le_norm0S (I := I) g x 4
        (metricRm04At (I := I) g x) (vec4 (I := I) (b i) v v (b i))
      have hprod : (∏ a : Fin 4,
          Real.sqrt (g.inner x ((vec4 (I := I) (b i) v v (b i)) a)
            ((vec4 (I := I) (b i) v v (b i)) a))) = g.inner x v v := by
        simp [vec4, Fin.prod_univ_succ, hu, ← pow_two,
          Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g x v)]
      simpa only [hprod] using h
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]
      ring

end DifferentialGeometry.Geometry.Curvature
