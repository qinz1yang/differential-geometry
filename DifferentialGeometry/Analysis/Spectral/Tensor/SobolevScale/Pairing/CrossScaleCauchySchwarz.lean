module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

public section

section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.CrossScaleCauchySchwarz.Calculus

private theorem sum_wmid_mul_le_sqrt {ι : Type*} (S : Finset ι)
    (wlo wmid whi : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < wlo i ∧ 0 < wmid i ∧ 0 < whi i ∧ wmid i ^ 2 = wlo i * whi i)
    (u v : ι → ℝ) :
    ∑ i ∈ S, wmid i * (u i * v i) ≤
      Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2) *
        Real.sqrt (∑ i ∈ S, wlo i * (v i) ^ 2) := by
  set p : ι → ℝ := fun i => Real.sqrt (whi i) * u i with hp
  set q : ι → ℝ := fun i => Real.sqrt (wlo i) * v i with hq
  have hp_sq : ∀ i ∈ S, (p i) ^ 2 = whi i * (u i) ^ 2 := by
    intro i hi
    obtain ⟨hwlo, hwmid, hwhi, hsq⟩ := hw i hi
    rw [hp, mul_pow, Real.sq_sqrt hwhi.le]
  have hq_sq : ∀ i ∈ S, (q i) ^ 2 = wlo i * (v i) ^ 2 := by
    intro i hi
    obtain ⟨hwlo, hwmid, hwhi, hsq⟩ := hw i hi
    rw [hq, mul_pow, Real.sq_sqrt hwlo.le]
  have hwmid : ∀ i ∈ S, wmid i = Real.sqrt (wlo i) * Real.sqrt (whi i) := by
    intro i hi
    obtain ⟨hwlo, hwmid, hwhi, hsq⟩ := hw i hi
    rw [← Real.sqrt_mul hwlo.le, ← hsq, Real.sqrt_sq_eq_abs, abs_of_pos hwmid]
  have hpq : ∀ i ∈ S, wmid i * (u i * v i) = p i * q i := by
    intro i hi
    rw [hwmid i hi, hp, hq]
    ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S p q
  rw [Finset.sum_congr rfl hp_sq, Finset.sum_congr rfl hq_sq] at hCS
  have hsq : (∑ i ∈ S, wmid i * (u i * v i)) ^ 2 ≤
      (∑ i ∈ S, whi i * (u i) ^ 2) * (∑ i ∈ S, wlo i * (v i) ^ 2) := by
    rw [Finset.sum_congr rfl hpq]
    exact hCS
  have hA0 : 0 ≤ ∑ i ∈ S, whi i * (u i) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).2.2.1.le (sq_nonneg _))
  have hle : ∑ i ∈ S, wmid i * (u i * v i) ≤
      Real.sqrt ((∑ i ∈ S, whi i * (u i) ^ 2) * (∑ i ∈ S, wlo i * (v i) ^ 2)) := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul hA0 (∑ i ∈ S, wlo i * (v i) ^ 2)] at hle
  exact hle

private theorem sum_wmid_mul_le_sqrt_same {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) (u v : ι → ℝ) :
    ∑ i ∈ S, w i * (u i * v i) ≤
      Real.sqrt (∑ i ∈ S, w i * (u i) ^ 2) *
        Real.sqrt (∑ i ∈ S, w i * (v i) ^ 2) := by
  set p : ι → ℝ := fun i => Real.sqrt (w i) * u i with hp
  set q : ι → ℝ := fun i => Real.sqrt (w i) * v i with hq
  have hp_sq : ∀ i ∈ S, (p i) ^ 2 = w i * (u i) ^ 2 := by
    intro i hi
    rw [hp, mul_pow, Real.sq_sqrt (hw i hi).le]
  have hq_sq : ∀ i ∈ S, (q i) ^ 2 = w i * (v i) ^ 2 := by
    intro i hi
    rw [hq, mul_pow, Real.sq_sqrt (hw i hi).le]
  have hpq : ∀ i ∈ S, w i * (u i * v i) = p i * q i := by
    intro i hi
    have hw' : w i = Real.sqrt (w i) * Real.sqrt (w i) := by
      rw [← Real.sqrt_mul (hw i hi).le, ← pow_two, Real.sqrt_sq_eq_abs,
        abs_of_pos (hw i hi)]
    rw [hw', hp, hq]
    ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S p q
  rw [Finset.sum_congr rfl hp_sq, Finset.sum_congr rfl hq_sq] at hCS
  have hsq : (∑ i ∈ S, w i * (u i * v i)) ^ 2 ≤
      (∑ i ∈ S, w i * (u i) ^ 2) * (∑ i ∈ S, w i * (v i) ^ 2) := by
    rw [Finset.sum_congr rfl hpq]
    exact hCS
  have hA0 : 0 ≤ ∑ i ∈ S, w i * (u i) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _))
  have hle : ∑ i ∈ S, w i * (u i * v i) ≤
      Real.sqrt ((∑ i ∈ S, w i * (u i) ^ 2) * (∑ i ∈ S, w i * (v i) ^ 2)) := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul hA0 (∑ i ∈ S, w i * (v i) ^ 2)] at hle
  exact hle

private theorem two_mul_young {x y beta epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    2 * beta * (x * y) ≤ epsilon * x ^ 2 + (beta ^ 2 / epsilon) * y ^ 2 := by
  set s := Real.sqrt epsilon with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hepsilon
  have hs2 : s ^ 2 = epsilon := Real.sq_sqrt hepsilon.le
  have hexpand : (s * x - (beta / s) * y) ^ 2 =
      s ^ 2 * x ^ 2 - 2 * (s * (beta / s)) * (x * y) + (beta ^ 2 / s ^ 2) * y ^ 2 := by
    field_simp
    ring
  have hcancel : s * (beta / s) = beta := by field_simp
  rw [hcancel, hs2] at hexpand
  nlinarith only [sq_nonneg (s * x - (beta / s) * y), hexpand]

private theorem two_mul_young_linear {x gamma epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    2 * gamma * x ≤ epsilon * x ^ 2 + gamma ^ 2 / epsilon := by
  have hkey : epsilon * (epsilon * x ^ 2 + gamma ^ 2 / epsilon - 2 * gamma * x) =
      (epsilon * x - gamma) ^ 2 := by
    field_simp
    ring
  nlinarith only [sq_nonneg (epsilon * x - gamma), hkey, hepsilon]

private theorem two_mul_sum_ladder_core {ι : Type*} (S : Finset ι)
    (wlo wmid whi : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < wlo i ∧ 0 < wmid i ∧ 0 < whi i ∧ wmid i ^ 2 = wlo i * whi i)
    (u fd fs f : ι → ℝ) {alpha beta gamma D : ℝ} (hD : 0 ≤ D)
    (hsplit : ∀ i ∈ S, f i = fd i + fs i)
    (hladder : Real.sqrt (∑ i ∈ S, wlo i * (fd i) ^ 2) ≤
      alpha * Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2) +
        beta * Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2) + gamma)
    (hstat : ∑ i ∈ S, wmid i * (fs i) ^ 2 ≤ D ^ 2) :
    2 * ∑ i ∈ S, wmid i * (u i * f i) ≤
      2 * alpha * (∑ i ∈ S, whi i * (u i) ^ 2) +
        2 * beta * (Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2) *
          Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2)) +
        2 * gamma * Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2) +
        2 * D * Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2) := by
  set A := ∑ i ∈ S, whi i * (u i) ^ 2 with hA
  set E := ∑ i ∈ S, wmid i * (u i) ^ 2 with hE
  set B := ∑ i ∈ S, wlo i * (fd i) ^ 2 with hB
  set C := ∑ i ∈ S, wmid i * (fs i) ^ 2 with hC
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).2.2.1.le (sq_nonneg _))
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).2.1.le (sq_nonneg _))
  set sA := Real.sqrt A with hsA
  set sE := Real.sqrt E with hsE
  have hsA0 : 0 ≤ sA := by rw [hsA]; exact Real.sqrt_nonneg A
  have hsE0 : 0 ≤ sE := by rw [hsE]; exact Real.sqrt_nonneg E
  have hsA2 : sA ^ 2 = A := by rw [hsA]; exact Real.sq_sqrt hA0
  have hsE2 : sE ^ 2 = E := by rw [hsE]; exact Real.sq_sqrt hE0
  have hcross := sum_wmid_mul_le_sqrt S wlo wmid whi hw u fd
  have hcross' : ∑ i ∈ S, wmid i * (u i * fd i) ≤
      alpha * A + beta * (sA * sE) + gamma * sA := by
    calc
      ∑ i ∈ S, wmid i * (u i * fd i) ≤ Real.sqrt A * Real.sqrt B := by
        simpa only [← hA, ← hB] using hcross
      _ = sA * Real.sqrt B := by rw [← hsA]
      _ ≤ sA * (alpha * sA + beta * sE + gamma) := by
        refine mul_le_mul_of_nonneg_left ?_ hsA0
        simpa only [← hA, ← hB, ← hE, ← hsA, ← hsE] using hladder
      _ = alpha * A + beta * (sA * sE) + gamma * sA := by
        rw [show sA * (alpha * sA + beta * sE + gamma) =
          alpha * sA ^ 2 + beta * (sA * sE) + gamma * sA by ring, hsA2]
  have hstatle := sum_wmid_mul_le_sqrt_same S wmid (fun i hi => (hw i hi).2.1) u fs
  have hC_le : Real.sqrt C ≤ D := by
    have h := Real.sqrt_le_sqrt (by simpa only [← hC] using hstat)
    rwa [Real.sqrt_sq hD] at h
  have hstat' : ∑ i ∈ S, wmid i * (u i * fs i) ≤ sE * D := by
    calc
      ∑ i ∈ S, wmid i * (u i * fs i) ≤ Real.sqrt E * Real.sqrt C := by
        simpa only [← hE, ← hC] using hstatle
      _ = sE * Real.sqrt C := by rw [← hsE]
      _ ≤ sE * D := mul_le_mul_of_nonneg_left hC_le hsE0
  have hsum : ∑ i ∈ S, wmid i * (u i * f i) =
      (∑ i ∈ S, wmid i * (u i * fd i)) + ∑ i ∈ S, wmid i * (u i * fs i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hsplit i hi]
    ring
  rw [hsum]
  nlinarith only [hcross', hstat']

theorem two_mul_sum_ladder_le {ι : Type*} (S : Finset ι) (wlo wmid whi : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < wlo i ∧ 0 < wmid i ∧ 0 < whi i ∧ wmid i ^ 2 = wlo i * whi i)
    (u fd fs f : ι → ℝ) {alpha beta D epsilon : ℝ} (hD : 0 ≤ D) (hepsilon : 0 < epsilon)
    (hsplit : ∀ i ∈ S, f i = fd i + fs i)
    (hladder : Real.sqrt (∑ i ∈ S, wlo i * (fd i) ^ 2) ≤
      alpha * Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2) +
        beta * Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2))
    (hstat : ∑ i ∈ S, wmid i * (fs i) ^ 2 ≤ D ^ 2) :
    2 * ∑ i ∈ S, wmid i * (u i * f i) ≤
      (2 * alpha + epsilon) * (∑ i ∈ S, whi i * (u i) ^ 2) +
        (beta ^ 2 / epsilon) * (∑ i ∈ S, wmid i * (u i) ^ 2) +
        2 * D * Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2) := by
  have hcore := two_mul_sum_ladder_core S wlo wmid whi hw u fd fs f (gamma := 0) hD hsplit
    (by simpa using hladder) hstat
  have hA0 : 0 ≤ ∑ i ∈ S, whi i * (u i) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).2.2.1.le (sq_nonneg _))
  have hE0 : 0 ≤ ∑ i ∈ S, wmid i * (u i) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).2.1.le (sq_nonneg _))
  have hyoung := two_mul_young (x := Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2))
    (y := Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2)) (beta := beta)
    (epsilon := epsilon) hepsilon
  rw [Real.sq_sqrt hA0, Real.sq_sqrt hE0] at hyoung
  nlinarith only [hcore, hyoung]

theorem two_mul_sum_ladder_add_le {ι : Type*} (S : Finset ι) (wlo wmid whi : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < wlo i ∧ 0 < wmid i ∧ 0 < whi i ∧ wmid i ^ 2 = wlo i * whi i)
    (u fd fs f : ι → ℝ) {alpha beta gamma D epsilon : ℝ} (hD : 0 ≤ D)
    (hepsilon : 0 < epsilon)
    (hsplit : ∀ i ∈ S, f i = fd i + fs i)
    (hladder : Real.sqrt (∑ i ∈ S, wlo i * (fd i) ^ 2) ≤
      alpha * Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2) +
        beta * Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2) + gamma)
    (hstat : ∑ i ∈ S, wmid i * (fs i) ^ 2 ≤ D ^ 2) :
    2 * ∑ i ∈ S, wmid i * (u i * f i) ≤
      (2 * alpha + 2 * epsilon) * (∑ i ∈ S, whi i * (u i) ^ 2) +
        (beta ^ 2 / epsilon) * (∑ i ∈ S, wmid i * (u i) ^ 2) +
        2 * D * Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2) + gamma ^ 2 / epsilon := by
  have hcore := two_mul_sum_ladder_core S wlo wmid whi hw u fd fs f hD hsplit hladder hstat
  have hA0 : 0 ≤ ∑ i ∈ S, whi i * (u i) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).2.2.1.le (sq_nonneg _))
  have hE0 : 0 ≤ ∑ i ∈ S, wmid i * (u i) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).2.1.le (sq_nonneg _))
  have hyoung := two_mul_young (x := Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2))
    (y := Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2)) (beta := beta)
    (epsilon := epsilon) hepsilon
  rw [Real.sq_sqrt hA0, Real.sq_sqrt hE0] at hyoung
  have hyoung' := two_mul_young_linear (x := Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2))
    (gamma := gamma) (epsilon := epsilon) hepsilon
  rw [Real.sq_sqrt hA0] at hyoung'
  nlinarith only [hcore, hyoung, hyoung']

end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.CrossScaleCauchySchwarz.Calculus

end
end


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.CrossScaleCauchySchwarz

namespace TensorHeatEquation


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

omit [NeZero (Module.finrank ℝ E)] in
theorem abs_sum_sameScale_le
    (S : Finset (EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)) (σ : ℝ)
    (f h : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ) :
    |∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (f i * h i)| ≤
      Real.sqrt (∑ i ∈ S,
        tensorSobolevWeight (I := I) (M := M) i σ * (f i) ^ 2) *
      Real.sqrt (∑ i ∈ S,
        tensorSobolevWeight (I := I) (M := M) i σ * (h i) ^ 2) := by
  let p : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ :=
    fun i => Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) * f i
  let q : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ :=
    fun i => Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) * h i
  have hp : ∀ i, p i ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i σ * (f i) ^ 2 := by
    intro i
    dsimp only [p]
    rw [mul_pow,
      Real.sq_sqrt (tensorSobolevWeight_nonneg (I := I) (M := M) i σ)]
  have hq : ∀ i, q i ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i σ * (h i) ^ 2 := by
    intro i
    dsimp only [q]
    rw [mul_pow,
      Real.sq_sqrt (tensorSobolevWeight_nonneg (I := I) (M := M) i σ)]
  have hpq : ∀ i,
      tensorSobolevWeight (I := I) (M := M) i σ * (f i * h i) = p i * q i := by
    intro i
    dsimp only [p, q]
    have hsqrt := Real.mul_self_sqrt
      (tensorSobolevWeight_nonneg (I := I) (M := M) i σ)
    calc
      _ = (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) *
          Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ)) *
            (f i * h i) := by rw [hsqrt]
      _ = _ := by ring
  have hpqsum : ∑ i ∈ S, p i * q i =
      ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (f i * h i) :=
    Finset.sum_congr rfl fun i _ => (hpq i).symm
  have hpsum : ∑ i ∈ S, p i ^ 2 =
      ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (f i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => hp i
  have hqsum : ∑ i ∈ S, q i ^ 2 =
      ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (h i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => hq i
  have hpos := Real.sum_mul_le_sqrt_mul_sqrt S p q
  have hneg := Real.sum_mul_le_sqrt_mul_sqrt S p (fun i => -q i)
  have hpos' : ∑ i ∈ S,
      tensorSobolevWeight (I := I) (M := M) i σ * (f i * h i) ≤
        Real.sqrt (∑ i ∈ S,
          tensorSobolevWeight (I := I) (M := M) i σ * (f i) ^ 2) *
        Real.sqrt (∑ i ∈ S,
          tensorSobolevWeight (I := I) (M := M) i σ * (h i) ^ 2) := by
    simpa only [hpqsum, hpsum, hqsum] using hpos
  have hneg' : -(Real.sqrt (∑ i ∈ S,
      tensorSobolevWeight (I := I) (M := M) i σ * (f i) ^ 2) *
        Real.sqrt (∑ i ∈ S,
          tensorSobolevWeight (I := I) (M := M) i σ * (h i) ^ 2)) ≤
      ∑ i ∈ S,
        tensorSobolevWeight (I := I) (M := M) i σ * (f i * h i) := by
    have hneg'' : -(∑ i ∈ S, p i * q i) ≤
        Real.sqrt (∑ i ∈ S, p i ^ 2) * Real.sqrt (∑ i ∈ S, q i ^ 2) := by
      simpa only [mul_neg, Finset.sum_neg_distrib, neg_sq] using hneg
    rw [hpqsum, hpsum, hqsum] at hneg''
    linarith
  exact (abs_le).2 ⟨hneg', hpos'⟩

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSobolevWeight_eq_sqrt_succ_mul_sqrt_pred
    (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (σ : ℝ) :
    tensorSobolevWeight (I := I) (M := M) i σ =
      Real.sqrt (tensorSobolevWeight (I := I) (M := M) i (σ + 1)) *
        Real.sqrt (tensorSobolevWeight (I := I) (M := M) i (σ - 1)) := by
  have hbase : (0 : ℝ) < 1 + EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i :=
    lt_of_lt_of_le one_pos (one_le_one_add_lambda (I := I) (M := M) i)
  set x := 1 + EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i with hx
  unfold tensorSobolevWeight
  rw [← hx]
  have hsqrt_u : Real.sqrt (x ^ (σ + 1)) = x ^ ((σ + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hbase.le]
    congr 1; ring
  have hsqrt_l : Real.sqrt (x ^ (σ - 1)) = x ^ ((σ - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hbase.le]
    congr 1; ring
  rw [hsqrt_u, hsqrt_l, ← Real.rpow_add hbase]
  congr 1; ring

omit [NeZero (Module.finrank ℝ E)] in
lemma sq_sum_crossScale_le
    (S : Finset (EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)) (σ : ℝ)
    (f h : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ) :
    (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (f i * h i)) ^ 2 ≤
      (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ + 1) * (f i) ^ 2) *
        ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ - 1) * (h i) ^ 2 := by
  set p : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ :=
    fun i => Real.sqrt (tensorSobolevWeight (I := I) (M := M) i (σ + 1)) * f i with hp_def
  set q : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ :=
    fun i => Real.sqrt (tensorSobolevWeight (I := I) (M := M) i (σ - 1)) * h i with hq_def
  have hsummand : ∀ i,
      tensorSobolevWeight (I := I) (M := M) i σ * (f i * h i) = p i * q i := by
    intro i
    rw [hp_def, hq_def,
      tensorSobolevWeight_eq_sqrt_succ_mul_sqrt_pred (I := I) (M := M) i σ]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hsummand i)]
  have hCS : (∑ i ∈ S, p i * q i) ^ 2 ≤
      (∑ i ∈ S, (p i) ^ 2) * ∑ i ∈ S, (q i) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S p q
  have hp_sq : ∀ i, (p i) ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i (σ + 1) * (f i) ^ 2 := by
    intro i
    rw [hp_def, mul_pow,
      Real.sq_sqrt (tensorSobolevWeight_nonneg (I := I) (M := M) i (σ + 1))]
  have hq_sq : ∀ i, (q i) ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i (σ - 1) * (h i) ^ 2 := by
    intro i
    rw [hq_def, mul_pow,
      Real.sq_sqrt (tensorSobolevWeight_nonneg (I := I) (M := M) i (σ - 1))]
  rw [Finset.sum_congr rfl (fun i _ => hp_sq i),
    Finset.sum_congr rfl (fun i _ => hq_sq i)] at hCS
  exact hCS

omit [NeZero (Module.finrank ℝ E)] in
theorem abs_sum_crossScale_le
    (S : Finset (EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)) (σ : ℝ)
    (f h : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ) :
    |∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (f i * h i)| ≤
      Real.sqrt (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ + 1) * (f i) ^ 2) *
        Real.sqrt (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ - 1) * (h i) ^ 2) := by
  have hhi_nonneg :
      0 ≤ ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ + 1) * (f i) ^ 2 :=
    Finset.sum_nonneg (fun i _ =>
      mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i (σ + 1)) (sq_nonneg _))
  have hlo_nonneg :
      0 ≤ ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ - 1) * (h i) ^ 2 :=
    Finset.sum_nonneg (fun i _ =>
      mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i (σ - 1)) (sq_nonneg _))
  have hsq := sq_sum_crossScale_le (I := I) (M := M) S σ f h
  have hprod_nonneg :
      0 ≤ Real.sqrt (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ + 1) * (f i) ^ 2) *
        Real.sqrt (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ - 1) * (h i) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine abs_le_of_sq_le_sq ?_ hprod_nonneg
  rw [mul_pow, Real.sq_sqrt hhi_nonneg, Real.sq_sqrt hlo_nonneg]
  exact hsq

omit [NeZero (Module.finrank ℝ E)] in
theorem two_mul_sum_crossScale_le_eps
    (S : Finset (EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)) (σ : ℝ)
    (f h : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ) {ε : ℝ} (hε : 0 < ε) :
    2 * ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (f i * h i) ≤
      ε * (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ + 1) * (f i) ^ 2) +
        ε⁻¹ * ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ - 1) * (h i) ^ 2 := by
  set A := ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ + 1) * (f i) ^ 2 with hA
  set B := ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ - 1) * (h i) ^ 2 with hB
  have hA_nonneg : 0 ≤ A :=
    Finset.sum_nonneg (fun i _ =>
      mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i (σ + 1)) (sq_nonneg _))
  have hB_nonneg : 0 ≤ B :=
    Finset.sum_nonneg (fun i _ =>
      mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i (σ - 1)) (sq_nonneg _))
  have habs := abs_sum_crossScale_le (I := I) (M := M) S σ f h
  rw [← hA, ← hB] at habs
  have hle :
      ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (f i * h i) ≤
        Real.sqrt A * Real.sqrt B :=
    le_trans (le_abs_self _) habs
  have hyoung : 2 * (Real.sqrt A * Real.sqrt B) ≤ ε * A + ε⁻¹ * B := by
    set sA := Real.sqrt A with hsA_def
    set sB := Real.sqrt B with hsB_def
    set sε := Real.sqrt ε with hsε_def
    set sεinv := Real.sqrt ε⁻¹ with hsεinv_def
    have hsqA : sA ^ 2 = A := Real.sq_sqrt hA_nonneg
    have hsqB : sB ^ 2 = B := Real.sq_sqrt hB_nonneg
    have hsqε : sε ^ 2 = ε := Real.sq_sqrt hε.le
    have hsqεinv : sεinv ^ 2 = ε⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hε.le)
    have hmix : sε * sεinv = 1 := by
      rw [hsε_def, hsεinv_def, ← Real.sqrt_mul hε.le, mul_inv_cancel₀ hε.ne', Real.sqrt_one]
    have hkey : 0 ≤ (sε * sA - sεinv * sB) ^ 2 := sq_nonneg _
    have hcross : (sε * sA) * (sεinv * sB) = sA * sB := by
      calc (sε * sA) * (sεinv * sB) = (sε * sεinv) * (sA * sB) := by ring
        _ = sA * sB := by rw [hmix, one_mul]
    nlinarith only [hkey, hsqA, hsqB, hsqε, hsqεinv, hcross]
  nlinarith only [hle, hyoung]

omit [NeZero (Module.finrank ℝ E)] in
theorem two_abs_cross_le_eps
    (S : Finset (EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)) (sigma : ℝ)
    (f h : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    2 * |∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i sigma * (f i * h i)| ≤
      epsilon * (∑ i ∈ S,
        tensorSobolevWeight (I := I) (M := M) i (sigma + 1) * (f i) ^ 2) +
        epsilon⁻¹ * ∑ i ∈ S,
          tensorSobolevWeight (I := I) (M := M) i (sigma - 1) * (h i) ^ 2 := by
  let X : ℝ :=
    ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i sigma * (f i * h i)
  let Q : ℝ :=
    epsilon * (∑ i ∈ S,
      tensorSobolevWeight (I := I) (M := M) i (sigma + 1) * (f i) ^ 2) +
      epsilon⁻¹ * ∑ i ∈ S,
        tensorSobolevWeight (I := I) (M := M) i (sigma - 1) * (h i) ^ 2
  have hpos : 2 * X ≤ Q := by
    simpa only [X, Q] using
      two_mul_sum_crossScale_le_eps (I := I) (M := M) S sigma f h hepsilon
  have hnegRaw :=
    two_mul_sum_crossScale_le_eps (I := I) (M := M) S sigma f
      (fun i => -h i) hepsilon
  have hneg : -(2 * X) ≤ Q := by
    simpa only [X, Q, mul_neg, Finset.sum_neg_distrib, neg_sq] using hnegRaw
  have hneg' : -Q ≤ 2 * X := by linarith
  have habs : |2 * X| ≤ Q := (abs_le).2 ⟨hneg', hpos⟩
  calc
    2 * |∑ i ∈ S,
        tensorSobolevWeight (I := I) (M := M) i sigma * (f i * h i)| =
        |2 * X| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ Q := habs
    _ = epsilon * (∑ i ∈ S,
        tensorSobolevWeight (I := I) (M := M) i (sigma + 1) * (f i) ^ 2) +
        epsilon⁻¹ * ∑ i ∈ S,
          tensorSobolevWeight (I := I) (M := M) i (sigma - 1) * (h i) ^ 2 := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma sq_sum_sameScale_le
    (S : Finset (EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)) (σ : ℝ)
    (f h : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ) :
    (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (f i * h i)) ^ 2 ≤
      (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (f i) ^ 2) *
        ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (h i) ^ 2 := by
  set p : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ :=
    fun i => Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) * f i with hp_def
  set q : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ :=
    fun i => Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) * h i with hq_def
  have hsummand : ∀ i,
      tensorSobolevWeight (I := I) (M := M) i σ * (f i * h i) = p i * q i := by
    intro i
    simp only [hp_def, hq_def]
    have hsq : Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) *
        Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) =
        tensorSobolevWeight (I := I) (M := M) i σ :=
      Real.mul_self_sqrt (tensorSobolevWeight_nonneg (I := I) (M := M) i σ)
    rw [show Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) * f i *
          (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) * h i) =
        (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) *
          Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ)) * (f i * h i) by ring,
      hsq]
  rw [Finset.sum_congr rfl (fun i _ => hsummand i)]
  have hCS : (∑ i ∈ S, p i * q i) ^ 2 ≤
      (∑ i ∈ S, (p i) ^ 2) * ∑ i ∈ S, (q i) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S p q
  have hp_sq : ∀ i, (p i) ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i σ * (f i) ^ 2 := by
    intro i
    rw [hp_def, mul_pow,
      Real.sq_sqrt (tensorSobolevWeight_nonneg (I := I) (M := M) i σ)]
  have hq_sq : ∀ i, (q i) ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i σ * (h i) ^ 2 := by
    intro i
    rw [hq_def, mul_pow,
      Real.sq_sqrt (tensorSobolevWeight_nonneg (I := I) (M := M) i σ)]
  rw [Finset.sum_congr rfl (fun i _ => hp_sq i),
    Finset.sum_congr rfl (fun i _ => hq_sq i)] at hCS
  exact hCS

omit [NeZero (Module.finrank ℝ E)] in
theorem two_mul_sum_sameScale_le_sqrt
    (S : Finset (EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)) (σ : ℝ)
    (f h : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hh : ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (h i) ^ 2 ≤ c ^ 2) :
    2 * ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (f i * h i) ≤
      2 * c * Real.sqrt (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (f i) ^ 2) := by
  set A := ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (f i) ^ 2 with hA
  set B := ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (h i) ^ 2 with hB
  have hA_nonneg : 0 ≤ A :=
    Finset.sum_nonneg (fun i _ =>
      mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i σ) (sq_nonneg _))
  have hB_nonneg : 0 ≤ B :=
    Finset.sum_nonneg (fun i _ =>
      mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i σ) (sq_nonneg _))
  have hsq := sq_sum_sameScale_le (I := I) (M := M) S σ f h
  rw [← hA, ← hB] at hsq
  set P := ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (f i * h i) with hP
  have hP_sq : P ^ 2 ≤ A * B := hsq
  have hP_le_sqrtAB : P ≤ Real.sqrt (A * B) := by
    have h1 : P ≤ |P| := le_abs_self _
    have h2 : |P| ≤ Real.sqrt (A * B) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hP_sq
    exact le_trans h1 h2
  have hsqrtAB : Real.sqrt (A * B) = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA_nonneg B
  have hsqrtB_le : Real.sqrt B ≤ c := by
    have := Real.sqrt_le_sqrt hh
    rwa [Real.sqrt_sq hc] at this
  have hmono : Real.sqrt A * Real.sqrt B ≤ Real.sqrt A * c :=
    mul_le_mul_of_nonneg_left hsqrtB_le (Real.sqrt_nonneg A)
  have hP_le : P ≤ Real.sqrt A * Real.sqrt B := by rw [← hsqrtAB]; exact hP_le_sqrtAB
  calc 2 * P ≤ 2 * (Real.sqrt A * Real.sqrt B) := by linarith [hP_le]
    _ ≤ 2 * (Real.sqrt A * c) := by linarith [hmono]
    _ = 2 * c * Real.sqrt A := by ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorSobolevWeight_sq_eq_mul {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (σ : ℝ) :
    tensorSobolevWeight (I := I) (M := M) i σ ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i (σ - 1) *
        tensorSobolevWeight (I := I) (M := M) i (σ + 1) := by
  unfold tensorSobolevWeight
  set b := 1 + EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i with hbdef
  have hb : 0 < b := by
    rw [hbdef]
    linarith [one_le_one_add_lambda (I := I) (M := M) i]
  have hexp : σ * 2 = (σ - 1) + (σ + 1) := by ring
  calc
    (b ^ σ) ^ 2 = (b ^ σ) ^ (2 : ℝ) := by rw [Real.rpow_two]
    _ = b ^ (σ * 2) := (Real.rpow_mul hb.le σ 2).symm
    _ = b ^ ((σ - 1) + (σ + 1)) := by rw [hexp]
    _ = b ^ (σ - 1) * b ^ (σ + 1) := Real.rpow_add hb _ _

omit [NeZero (Module.finrank ℝ E)] in
theorem two_mul_sum_ladder_le
    (S : Finset (EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)) (σ : ℝ)
    (u fd fs f : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ)
    {α β D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε)
    (hsplit : ∀ i ∈ S, f i = fd i + fs i)
    (hladder :
      Real.sqrt (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ - 1) * (fd i) ^ 2) ≤
        α * Real.sqrt
            (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ + 1) * (u i) ^ 2) +
          β * Real.sqrt (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (u i) ^ 2))
    (hstat : ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (fs i) ^ 2 ≤ D ^ 2) :
    2 * ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (u i * f i) ≤
      (2 * α + ε) *
          (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ + 1) * (u i) ^ 2) +
        (β ^ 2 / ε) * (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (u i) ^ 2) +
        2 * D * Real.sqrt (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (u i) ^ 2) := by
  exact DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.CrossScaleCauchySchwarz.Calculus.two_mul_sum_ladder_le
    (S := S)
    (wlo := fun i => tensorSobolevWeight (I := I) (M := M) i (σ - 1))
    (wmid := fun i => tensorSobolevWeight (I := I) (M := M) i σ)
    (whi := fun i => tensorSobolevWeight (I := I) (M := M) i (σ + 1))
    (fun i _ => ⟨tensorSobolevWeight_pos (I := I) (M := M) i (σ - 1),
      tensorSobolevWeight_pos (I := I) (M := M) i σ,
      tensorSobolevWeight_pos (I := I) (M := M) i (σ + 1),
      tensorSobolevWeight_sq_eq_mul i σ⟩)
    u fd fs f (alpha := α) (beta := β) (D := D) (epsilon := ε)
    hD hε hsplit hladder hstat

omit [NeZero (Module.finrank ℝ E)] in
theorem two_sum_ladder_add_le
    (S : Finset (EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)) (σ : ℝ)
    (u fd fs f : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ)
    {α β γ D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε)
    (hsplit : ∀ i ∈ S, f i = fd i + fs i)
    (hladder :
      Real.sqrt (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ - 1) * (fd i) ^ 2) ≤
        α * Real.sqrt
            (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ + 1) * (u i) ^ 2) +
          β * Real.sqrt (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (u i) ^ 2) +
          γ)
    (hstat : ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (fs i) ^ 2 ≤ D ^ 2) :
    2 * ∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (u i * f i) ≤
      (2 * α + 2 * ε) *
          (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i (σ + 1) * (u i) ^ 2) +
        (β ^ 2 / ε) * (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (u i) ^ 2) +
        2 * D * Real.sqrt (∑ i ∈ S, tensorSobolevWeight (I := I) (M := M) i σ * (u i) ^ 2) +
        γ ^ 2 / ε := by
  exact DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.CrossScaleCauchySchwarz.Calculus.two_mul_sum_ladder_add_le
    (S := S)
    (wlo := fun i => tensorSobolevWeight (I := I) (M := M) i (σ - 1))
    (wmid := fun i => tensorSobolevWeight (I := I) (M := M) i σ)
    (whi := fun i => tensorSobolevWeight (I := I) (M := M) i (σ + 1))
    (fun i _ => ⟨tensorSobolevWeight_pos (I := I) (M := M) i (σ - 1),
      tensorSobolevWeight_pos (I := I) (M := M) i σ,
      tensorSobolevWeight_pos (I := I) (M := M) i (σ + 1),
      tensorSobolevWeight_sq_eq_mul i σ⟩)
    u fd fs f (alpha := α) (beta := β) (gamma := γ) (D := D) (epsilon := ε)
    hD hε hsplit hladder hstat

end TensorHeatEquation

end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.CrossScaleCauchySchwarz

end
