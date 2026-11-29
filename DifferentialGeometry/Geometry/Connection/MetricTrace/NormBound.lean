module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
public import DifferentialGeometry.Analysis.InnerProductSpace.TensorTrace

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.InnerProductSpace

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace Tensor0SBundle

open Bundle

open scoped Manifold ContDiff BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}

theorem component_le_sqrt
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {s : Nat} (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Idx)))
    (A : Tensor0SSpace s I x) (slots : Fin s -> Idx) :
    |component0S (I := I) basis A slots| <=
      Real.sqrt (normSq0S (I := I) g x s A) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv A]
  exact Finset.single_le_sum
    (fun slots' _ => sq_nonneg (component0S (I := I) basis A slots'))
    (Finset.mem_univ slots)

theorem trace_normSq_le
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {s : Nat} (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Idx)))
    (T : Tensor0SSpace (s + 2) I x) :
    normSq0S (I := I) g x s (metricTraceFirstTwo0STensor (I := I) g T) <=
      (Fintype.card (Fin s -> Idx) : Real) * (Fintype.card Idx : Real) ^ 2 *
        normSq0S (I := I) g x (s + 2) T := by
  classical
  let D0 := (tangentMetricData (I := I) g x).metric
  let _ : InnerProductSpace.Core ℝ (TangentSpace I x) := D0.toCore
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D0.toCore
  let _ : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D0.toCore.toCore
  have hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    have h := (hinv i j).2
    simpa [identityInvMetric, diagonalInvMetric] using h
  have horth : Orthonormal ℝ basis := by
    rw [orthonormal_iff_ite]
    intro i j
    change g.inner x (basis i) (basis j) = if i = j then 1 else 0
    exact hON i j
  let b := basis.toOrthonormalBasis horth
  have hb : b.toBasis = basis := Module.Basis.toBasis_toOrthonormalBasis basis horth
  have hb' : (b : Idx → TangentSpace I x) = basis := by
    rw [← OrthonormalBasis.coe_toBasis, hb]
  have hinput : ∀ (i : Idx) (tail : Fin s → TangentSpace I x),
      metricTraceInput (I := I) (basis i) (basis i) tail =
        (Fin.cons (basis i) (Fin.cons (basis i) tail) : Fin (s + 2) → TangentSpace I x) := by
    intro i tail
    funext a
    refine Fin.cases ?_ (fun a1 => ?_) a
    · rfl
    · refine Fin.cases ?_ (fun a2 => ?_) a1 <;> rfl
  have htraceComp : forall slots : Fin s -> Idx,
      component0S (I := I) basis (metricTraceFirstTwo0STensor (I := I) g T) slots =
        ∑ i : Idx, T (Fin.cons (basis i) (Fin.cons (basis i) (fun j => basis (slots j)))) := by
    intro slots
    rw [component0S_apply, metricTraceFirstTwo0STensor_apply,
      metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
        (identityInvMetric (Idx := Idx)) hinv]
    simp only [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric,
      ite_mul, one_mul, zero_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
      rw [hinput i (fun j => basis (slots j))]
    · intro j _ hji
      simp only [ite_eq_right (Ne.symm hji)]
    · intro hni
      exact absurd (Finset.mem_univ i) hni
  have hnormTrace : normSq0S (I := I) g x s
        (metricTraceFirstTwo0STensor (I := I) g T) =
      normSq b s (metricTraceFirstTwo b s (fun v : Fin (s + 2) → TangentSpace I x => T v)) := by
    rw [normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv]
    simp only [normSq, metricTraceFirstTwo]
    apply Finset.sum_congr rfl
    intro slots _
    rw [htraceComp slots, hb']
  have hnormT : normSq0S (I := I) g x (s + 2) T =
      normSq b (s + 2) (fun v : Fin (s + 2) → TangentSpace I x => T v) := by
    rw [normSq0S_identity_eq_sum_sq (I := I) g x (s + 2) basis hinv]
    simp only [normSq, component0S]
    rw [hb']
  rw [hnormTrace, hnormT]
  exact normSq_metricTraceFirstTwo_le_card b s
    (fun v : Fin (s + 2) → TangentSpace I x => T v)

theorem trace_normSq_rank_le
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {s : Nat} (T : Tensor0SSpace (s + 2) I x) :
    normSq0S (I := I) g x s (metricTraceFirstTwo0STensor (I := I) g T) <=
      (Module.finrank Real E : Real) ^ (s + 2) *
        normSq0S (I := I) g x (s + 2) T := by
  classical
  let D := (tangentMetricData (I := I) g x).metric
  let _ : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  let _ : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let ob := stdOrthonormalBasis Real (TangentSpace I x)
  let basis := ob.toBasis
  have hON : forall i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0 := by
    intro i j
    have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
      MetricFiberData.toCore_inner D (ob i) (ob j)
    change g.inner x (ob.toBasis i) (ob.toBasis j) = if i = j then (1 : Real) else 0
    rw [← TangentMetricData.realizes_inner (tangentMetricData (I := I) g x)
      (ob.toBasis i) (ob.toBasis j)]
    change D.inner (ob i) (ob j) = if i = j then (1 : Real) else 0
    rw [← hinner]
    exact ob.inner_eq_ite i j
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    intro i j
    constructor <;> simp [identityInvMetric, diagonalInvMetric, hON]
  have h := trace_normSq_le (I := I) g basis hinv T
  have hrank : Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
  rw [hrank] at h
  simpa [basis, pow_add] using h

end Tensor0SBundle
end DifferentialGeometry
