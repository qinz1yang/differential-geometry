module

public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.RicciTrace.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open scoped _root_.Manifold ContDiff

local instance leviCivitaConnection_isContMDiff_alias015_RicciRiemannNorm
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
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}

theorem abs_ricciTensor_apply_le_finrank_mul_norm
    [I.Boundaryless] [T2Space M] (g : SmoothRiemannianMetric I M) (x : M) (w : TangentSpace I x) :
    |ricciTensor (I := I) g x w w| ≤
      (Module.finrank ℝ E : ℝ) *
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 4
          (metricRm04At (I := I) (M := M) g x)) * g.inner x w w := by
  classical
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I) g x
  have hinv := Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g b hb
  let A := ricciEndo (I := I) g x w w
  have htrace : ricciTensor (I := I) g x w w = ∑ i, b.repr (A (b i)) i := by
    rw [ricciTensor_apply, LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    rfl
  rw [htrace]
  calc
    _ ≤ ∑ i, |b.repr (A (b i)) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)),
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 4
          (metricRm04At (I := I) (M := M) g x)) * g.inner x w w := by
      apply Finset.sum_le_sum
      intro i _
      have hu : g.inner x (b i) (b i) = 1 := by simpa only [ite_true] using hb i i
      have hrepr : b.repr (A (b i)) i = g.inner x (A (b i)) (b i) := by
        rw [Tensor0SBundle.basis_repr_eq_sum_inv_inner (I := I) g x b _ hinv]
        simp [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric]
      have heval : b.repr (A (b i)) i =
          metricRm04At (I := I) (M := M) g x
            (vec4 (I := I) (b i) w w (b i)) := by
        rw [hrepr]
        change g.inner x (riemannOp (LeviCivita (I := I) g) x (b i) w w) (b i) = _
        rw [g.symm, ← DifferentialGeometry.CheegerGromovCompactness.metricRm04StandardAt_eq_inner_riemannOp, metricRm04StandardAt_apply]
      rw [heval]
      have h := Tensor0SBundle.abs_apply_le_norm0S (I := I) g x 4
        (metricRm04At (I := I) (M := M) g x) (vec4 (I := I) (b i) w w (b i))
      have hprod : (∏ a : Fin 4,
          Real.sqrt (g.inner x ((vec4 (I := I) (b i) w w (b i)) a)
            ((vec4 (I := I) (b i) w w (b i)) a))) = g.inner x w w := by
        simp [vec4, Fin.prod_univ_succ, hu, ← pow_two,
          Real.sq_sqrt (metric_inner_self_nonneg (I := I) (M := M) g x w)]
      simpa only [hprod] using h
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]
      ring

theorem abs_ricciTensor_le_of_riemann_tensor_norm_le
    [I.Boundaryless] [T2Space M] (g : SmoothRiemannianMetric I M) {Rm : ℝ}
    (hRm : ∀ x, Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 4
      (metricRm04At (I := I) (M := M) g x)) ≤ Rm)
    (x : M) (v : TangentSpace I x) :
    |ricciTensor (I := I) g x v v| ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 * Rm) * g.inner x v v := by
  have hbase := abs_ricciTensor_apply_le_finrank_mul_norm (I := I) g x v
  have hRm0 : 0 ≤ Rm := (Real.sqrt_nonneg _).trans (hRm x)
  have hnn : 0 ≤ g.inner x v v := by
    rcases eq_or_ne v 0 with hv | hv
    · subst v
      simp
    · exact (g.pos x v hv).le
  have hn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have hcoef : (Module.finrank ℝ E : ℝ) *
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 4
        (metricRm04At (I := I) (M := M) g x)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * Rm := by
    have h1 : (Module.finrank ℝ E : ℝ) *
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 4
          (metricRm04At (I := I) (M := M) g x)) ≤
        (Module.finrank ℝ E : ℝ) * Rm :=
      mul_le_mul_of_nonneg_left (hRm x) hn
    by_cases hn0 : Module.finrank ℝ E = 0
    · simp [hn0]
    · have hn1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
      have hnn2 : (Module.finrank ℝ E : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((Module.finrank ℝ E : ℝ) - 1)]
      exact h1.trans (mul_le_mul_of_nonneg_right hnn2 hRm0)
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoef hnn)

theorem ricEndoRaisedFib_gQuadratic_le_of_riemannOp_bound
    [BoundarylessManifold I M] [T2Space M]
    (g : SmoothRiemannianMetric I M) {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ (x : M) (v w u : TangentSpace I x),
      g.inner x (riemannOp (leviCivitaConnection (I := I) g) x v w u)
        (riemannOp (leviCivitaConnection (I := I) g) x v w u) ≤
        C ^ 2 * g.inner x v v * g.inner x w w * g.inner x u u)
    (x : M) (v : TangentSpace I x) :
    g.inner x (ricEndoRaisedFib (I := I) g x v) (ricEndoRaisedFib (I := I) g x v) ≤
      ((Module.finrank ℝ E : ℝ) * C) ^ 2 * g.inner x v v := by
  classical
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I) g x
  let bE : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i => b (Fin.cast (show Module.finrank ℝ E = Module.finrank ℝ (TangentSpace I x) from rfl) i)
  have hbE : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (bE i) (bE j) = if i = j then 1 else 0 := by
    intro i j
    exact hb _ _
  let Λ := ricEndoRaisedFib (I := I) g x v
  have hΛnn : 0 ≤ g.inner x Λ Λ := metric_inner_self_nonneg (I := I) (M := M) g x Λ
  have hgnn : 0 ≤ g.inner x v v := metric_inner_self_nonneg (I := I) (M := M) g x v
  have htrace : g.inner x Λ Λ =
      ∑ i : Fin (Module.finrank ℝ E),
        g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (bE i) v Λ) (bE i) := by
    have h := inner_ricEndoRaisedFib (I := I) g x v Λ
    rw [h]
    exact ricciTensor_eq_orthonormal_trace (I := I) g x v Λ bE hbE
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (bE i) v Λ) (bE i) ≤
        C * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x Λ Λ) := by
    intro i
    set R := riemannOp (leviCivitaConnection (I := I) g) x (bE i) v Λ with hRdef
    have hCS : g.inner x R (bE i) ≤
        Real.sqrt (g.inner x R R) * Real.sqrt (g.inner x (bE i) (bE i)) :=
      (abs_le.mp (SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
        (I := I) (M := M) g x R (bE i))).2
    have hbii : g.inner x (bE i) (bE i) = 1 := by rw [hbE i i]; simp
    rw [hbii, Real.sqrt_one, mul_one] at hCS
    have hRR : g.inner x R R ≤
        (C * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x Λ Λ)) ^ 2 := by
      have hRbound := hR x (bE i) v Λ
      rw [← hRdef] at hRbound
      have hbii' : g.inner x (bE i) (bE i) = 1 := by rw [hbE i i]; simp
      rw [hbii'] at hRbound
      calc
        g.inner x R R ≤ C ^ 2 * g.inner x v v * g.inner x Λ Λ := by
          simpa [mul_assoc] using hRbound
        _ = (C * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x Λ Λ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hgnn, Real.sq_sqrt hΛnn]
    have hsqrt : Real.sqrt (g.inner x R R) ≤
        C * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x Λ Λ) := by
      calc
        Real.sqrt (g.inner x R R) ≤
            Real.sqrt ((C * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x Λ Λ)) ^ 2) :=
          Real.sqrt_le_sqrt hRR
        _ = C * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x Λ Λ) :=
          Real.sqrt_sq (by positivity)
    exact hCS.trans hsqrt
  have hsum : g.inner x Λ Λ ≤
      (Module.finrank ℝ E : ℝ) *
        (C * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x Λ Λ)) := by
    calc
      g.inner x Λ Λ = ∑ i : Fin (Module.finrank ℝ E),
          g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (bE i) v Λ) (bE i) := htrace
      _ ≤ ∑ _i : Fin (Module.finrank ℝ E),
          C * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x Λ Λ) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = (Module.finrank ℝ E : ℝ) *
          (C * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x Λ Λ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let s := Real.sqrt (g.inner x Λ Λ)
  have hsnn : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = g.inner x Λ Λ := Real.sq_sqrt hΛnn
  have hsle : s ≤ (Module.finrank ℝ E : ℝ) * C * Real.sqrt (g.inner x v v) := by
    have hsum' : s * s ≤ s * ((Module.finrank ℝ E : ℝ) * C * Real.sqrt (g.inner x v v)) := by
      calc
        s * s = s ^ 2 := by ring
        _ = g.inner x Λ Λ := hs2
        _ ≤ (Module.finrank ℝ E : ℝ) *
            (C * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x Λ Λ)) := hsum
        _ = s * ((Module.finrank ℝ E : ℝ) * C * Real.sqrt (g.inner x v v)) := by
          rw [show Real.sqrt (g.inner x Λ Λ) = s from rfl]
          ring
    rcases eq_or_lt_of_le hsnn with hzero | hpos
    · rw [← hzero]
      positivity
    · have hsum'' : s * s ≤ ((Module.finrank ℝ E : ℝ) * C * Real.sqrt (g.inner x v v)) * s := by
        simpa [mul_comm] using hsum'
      exact le_of_mul_le_mul_right hsum'' hpos
  calc
    g.inner x Λ Λ = s ^ 2 := by rw [hs2]
    _ ≤ ((Module.finrank ℝ E : ℝ) * C * Real.sqrt (g.inner x v v)) ^ 2 :=
      pow_le_pow_left₀ hsnn hsle 2
    _ = ((Module.finrank ℝ E : ℝ) * C) ^ 2 * g.inner x v v := by
      rw [mul_pow, Real.sq_sqrt hgnn]

end DifferentialGeometry.Geometry.Curvature
