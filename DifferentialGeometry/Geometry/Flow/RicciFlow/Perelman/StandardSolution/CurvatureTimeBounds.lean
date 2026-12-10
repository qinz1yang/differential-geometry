module

public import DifferentialGeometry.Geometry.Connection.MetricTrace.NormBound
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.SolutionResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.TowerEquation
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.CovariantTimeNorm
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.GradientFormula
import all DifferentialGeometry.Geometry.Metric.CovariantTimeDerivative

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.RicciFlow

def curvatureTimeBound (d k : ℕ) (C : ℝ) : ℝ :=
  Real.sqrt ((d : ℝ) ^ (4 + k)) * ((d : ℝ) * C +
    rmResidualCost d k * ((k + 1 : ℕ) : ℝ) * C ^ 2 +
      ((4 + k : ℕ) : ℝ) * (d : ℝ) ^ 2 * C ^ 2)

theorem curvatureTimeBound_nonneg (d k : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    0 ≤ curvatureTimeBound d k C := by
  have hr := rmResidualCost_nonneg d k
  unfold curvatureTimeBound
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem trace_component_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} {x : M} (basis : Module.Basis ι ℝ (TangentSpace I x))
    (T : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (s + 2) I x) (C : ℝ)
    (hC : ∀ m : Fin (s + 2) → ι, |component0S basis T m| ≤ C) (m : Fin s → ι) :
    |component0S basis (metricTrace0S2TensorInBasis basis DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric T) m| ≤
      (Fintype.card ι : ℝ) * C := by
  have he : component0S basis (metricTrace0S2TensorInBasis basis DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric T) m =
      ∑ i : ι, component0S basis T (Fin.cons i (Fin.cons i m)) := by
    rw [component0S_apply, metricTrace0S2TensorInBasis_apply]
    simp only [metricTrace0S2InBasis, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, ite_mul, one_mul, zero_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, component0S_apply]
      congr 1
      funext a
      refine Fin.cases ?_ (fun a1 => ?_) a
      · rfl
      · refine Fin.cases ?_ (fun _ => ?_) a1 <;> rfl
    · intro j _ hji
      simp only [ite_eq_right (Ne.symm hji)]
    · intro hni
      exact absurd (Finset.mem_univ i) hni
  rw [he]
  calc |∑ i : ι, component0S basis T (Fin.cons i (Fin.cons i m))|
      ≤ ∑ i : ι, |component0S basis T (Fin.cons i (Fin.cons i m))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ => hC (Fin.cons i (Fin.cons i m))
    _ = (Fintype.card ι : ℝ) * C := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [BoundarylessManifold I M]

theorem curvature_time_derivative_bound {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (k : ℕ) (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ j ≤ k + 2, Real.sqrt (nablaKRm04NormSqIntrinsic S j (t : ℝ) x) ≤ C) :
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric (t : ℝ)) x (4 + k)
      (DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin S.metric (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S r k x) D.carrier (t : ℝ))) ≤
        curvatureTimeBound (Module.finrank ℝ E) k C := by
  classical
  let d := Module.finrank ℝ E
  let Idx := Fin d
  let g := S.metric (t : ℝ)
  let T := fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S r k x
  obtain ⟨R, hRcost, hpoint⟩ := rmResidual_cost S hS k t
  obtain ⟨basis, horth, hdt⟩ := hpoint x
  have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal g basis horth
  let L := metricTrace0S2TensorInBasis basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
    (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) (k + 2) x)
  let U := DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin S.metric T D.carrier (t : ℝ)
  have hderiv : HasDerivWithinAt T (L + R x) D.carrier (t : ℝ) := by
    let c := DifferentialGeometry.Geometry.TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) (4 + k) x
    have hc : HasDerivWithinAt (fun r => c (T r)) (c (L + R x))
        D.carrier (t : ℝ) :=
      ContinuousMultilinearMap.hasDerivWithinAt_of_basis_eval basis
        (fun m => by
          convert hdt m using 1
          · funext r
            simp only [c, DifferentialGeometry.Geometry.TensorField.tensor0SSpaceFiberContinuousLinearEquiv_apply_apply,
              DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent_apply, T]
          · simp only [c, DifferentialGeometry.Geometry.TensorField.tensor0SSpaceFiberContinuousLinearEquiv_apply_apply,
              L, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent_apply]
            rfl)
    have hh := c.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hc
    convert hh using 1
    · rfl
    · funext r
      rfl
    · rfl
  have hJ : UniqueDiffWithinAt ℝ D.carrier (t : ℝ) := uniqueDiffWithinAt_of_mem_nhds (D.regular_mem_nhds t.2)
  have hU : U = (L + R x) + DifferentialGeometry.Geometry.Metric.ricciTimeCorrection g (T (t : ℝ)) := by
    have he : derivWithin T D.carrier (t : ℝ) = L + R x := hderiv.derivWithin hJ
    exact congrArg (fun V : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + k) I x => V + DifferentialGeometry.Geometry.Metric.ricciTimeCorrection g (T (t : ℝ))) he
  have hcomp (j : ℕ) (hj : j ≤ k + 2) (m : Fin (4 + j) → Idx) :
      |component0S basis (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) j x) m| ≤ C :=
    (MetricTrace.component_le_sqrt g basis hinv _ m).trans (hbound j hj)
  have hLap (m : Fin (4 + k) → Idx) : |component0S basis L m| ≤ (d : ℝ) * C := by
    simpa only [Fintype.card_fin] using trace_component_bound basis
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) (k + 2) x) C (hcomp (k + 2) le_rfl) m
  have hst (j : ℕ) : stNormSq S (t : ℝ) j x basis = nablaKRm04NormSqIntrinsic S j (t : ℝ) x := by
    simpa only [stNormSq, nablaKRm04NormSqIntrinsic] using
      (compNormSqMulti_orthoBasis_eq_normSq0S g basis horth (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) j x))
  have hRc := rmResidualCost_nonneg d k
  have hR (m : Fin (4 + k) → Idx) : |component0S basis (R x) m| ≤
      rmResidualCost d k * ((k + 1 : ℕ) : ℝ) * C ^ 2 := by
    have hh := hRcost.bound x basis (by simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using horth) m
    simp only [hst] at hh
    apply hh.trans
    calc rmResidualCost d k * (∑ j ∈ Finset.range (k + 1),
        Real.sqrt (nablaKRm04NormSqIntrinsic S j (t : ℝ) x) *
          Real.sqrt (nablaKRm04NormSqIntrinsic S (k - j) (t : ℝ) x))
        ≤ rmResidualCost d k * ∑ _j ∈ Finset.range (k + 1), C * C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
            mul_le_mul (hbound j (by simp only [Finset.mem_range] at hj; omega))
              (hbound (k - j) (by omega)) (Real.sqrt_nonneg _) hC) hRc
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hRic (i j : Idx) : |ricciTensor g x (basis i) (basis j)| ≤ (d : ℝ) * C := by
    have hh := metricRicciComp_le g basis horth i j
    rw [metricRicciAt_apply_eq_ricciTensor] at hh
    have h0 : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x 4 (metricRm04At g x)) ≤ C := hbound 0 (by omega)
    apply hh.trans
    simpa only [Fintype.card_fin] using mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg d)
  have hCorrection (m : Fin (4 + k) → Idx) :
      |component0S basis (DifferentialGeometry.Geometry.Metric.ricciTimeCorrection g (T (t : ℝ))) m| ≤
        ((4 + k : ℕ) : ℝ) * (d : ℝ) ^ 2 * C ^ 2 := by
    have hh := DifferentialGeometry.Geometry.Metric.QuadraticBounds.abs_covariantEndomorphismActionArray_le
      (fun i j => ricciTensor g x (basis i) (basis j))
      (fun n => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent (T (t : ℝ)) (fun i => basis i) n)
      ((d : ℝ) * C) (mul_nonneg (Nat.cast_nonneg d) hC) hRic m
    have hcN : compNormSqMulti (fun n => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent (T (t : ℝ)) (fun i => basis i) n) =
        nablaKRm04NormSqIntrinsic S k (t : ℝ) x := by
      simpa only [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent_apply, nablaKRm04NormSqIntrinsic] using
        (compNormSqMulti_orthoBasis_eq_normSq0S g basis horth (T (t : ℝ)))
    rw [hcN] at hh
    rw [show component0S basis (DifferentialGeometry.Geometry.Metric.ricciTimeCorrection g (T (t : ℝ))) m =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent (DifferentialGeometry.Geometry.Metric.ricciTimeCorrection g (T (t : ℝ))) (fun i => basis i) m from rfl,
      DifferentialGeometry.Geometry.Metric.ricciTimeCorrection_component g (T (t : ℝ)) basis horth]
    apply hh.trans
    have he := mul_le_mul_of_nonneg_left (hbound k (by omega))
      (show 0 ≤ ((4 + k : ℕ) : ℝ) * (Fintype.card Idx : ℝ) * ((d : ℝ) * C) by positivity)
    calc _ ≤ ((4 + k : ℕ) : ℝ) * (Fintype.card Idx : ℝ) * ((d : ℝ) * C) * C := he
      _ = ((4 + k : ℕ) : ℝ) * (d : ℝ) ^ 2 * C ^ 2 := by
        simp only [Idx, Fintype.card_fin]
        ring
  let B := (d : ℝ) * C + rmResidualCost d k * ((k + 1 : ℕ) : ℝ) * C ^ 2 +
    ((4 + k : ℕ) : ℝ) * (d : ℝ) ^ 2 * C ^ 2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hUb (m : Fin (4 + k) → Idx) : |component0S basis U m| ≤ B := by
    rw [hU]
    change |component0S basis L m + component0S basis (R x) m +
      component0S basis (DifferentialGeometry.Geometry.Metric.ricciTimeCorrection g (T (t : ℝ))) m| ≤ B
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (hLap m) (hR m))) (hCorrection m))
  have hb := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_le_card_of_orthonormal_component_bound g basis horth U B hUb
  have hc : (Fintype.card (Fin (4 + k) → Idx) : ℝ) = (d : ℝ) ^ (4 + k) := by simp [Idx]
  rw [hc] at hb
  have hs := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_mul (by positivity : 0 ≤ (d : ℝ) ^ (4 + k)), Real.sqrt_sq hB] at hs
  exact hs
end DifferentialGeometry.RicciFlow
