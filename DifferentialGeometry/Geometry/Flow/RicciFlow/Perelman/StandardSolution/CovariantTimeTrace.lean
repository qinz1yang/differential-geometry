module

public import DifferentialGeometry.Geometry.Metric.CovariantTimeNorm
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Components
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.TensorTrace

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M] [BoundarylessManifold I M]

omit [T2Space M] [BoundarylessManifold I M] in
private theorem basis_inverse_orthonormal {ι : Type*} [Finite ι] [DecidableEq ι]
    {x : M} (g : SmoothRiemannianMetric I M) (basis : Module.Basis ι ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0) (i j : ι) :
    basisInvMetric g x basis i j = if i = j then (1 : ℝ) else 0 := by
  let _ := Fintype.ofFinite ι
  have hh := (basisInvMetric_isInverse g x basis i j).1
  simpa only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hh

theorem hasDerivWithinAt_metricTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} {x : M} (g : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ → Tensor0SSpace (s + 2) I x) (Tdot : Tensor0SSpace (s + 2) I x)
    (J : Set ℝ) (t : ℝ) (basis : Module.Basis ι ℝ (TangentSpace I x))
    (horth : ∀ i j, (g t).inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (hRF : ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) J t)
    (hT : ∀ v : Fin (s + 2) → TangentSpace I x,
      HasDerivWithinAt (fun r => T r v) (Tdot v) J t) :
    HasDerivWithinAt (fun r => metricTraceFirstTwo0STensor (g r) (T r))
      (metricTraceFirstTwo0STensor (g t) Tdot + (2 : ℝ) • metricTrace0S2TensorInBasis basis
        (fun i j => ricciTensor (g t) x (basis i) (basis j)) (T t)) J t := by
  classical
  have hB (i j : ι) := basis_inverse_orthonormal (g t) basis horth i j
  have hInv (i j : ι) : HasDerivWithinAt (fun r => basisInvMetric (g r) x basis i j)
      (2 * ricciTensor (g t) x (basis i) (basis j)) J t := by
    have hh := basisInvMetric_hasDerivWithinAt_ricciFlow g x basis J t hRF i j
    simpa only [hB, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hh
  apply hasDerivWithinAt_tensor0S_of_eval
  intro v
  have hh := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun (i : ι) _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) (fun (j : ι) _ =>
      (hInv i j).mul (hT (metricTraceInput (basis i) (basis j) v))))
  have he : (fun r => ∑ i : ι, ∑ j : ι,
      basisInvMetric (g r) x basis i j * T r (metricTraceInput (basis i) (basis j) v)) =
        (fun r => metricTraceFirstTwo0STensor (g r) (T r) v) := by
    funext r
    rw [metricTraceFirstTwo0STensor_apply,
      metricTraceFirstTwo0SAt_eq_sum_basis (g r) basis _ (basisInvMetric_isInverse (g r) x basis)]
    rfl
  change HasDerivWithinAt (fun r => ∑ i : ι, ∑ j : ι,
    basisInvMetric (g r) x basis i j * T r (metricTraceInput (basis i) (basis j) v)) _ J t at hh
  rw [he] at hh
  apply hh.congr_deriv
  change (∑ i : ι, ∑ j : ι,
    ((2 * ricciTensor (g t) x (basis i) (basis j)) * T t (metricTraceInput (basis i) (basis j) v) +
      basisInvMetric (g t) x basis i j * Tdot (metricTraceInput (basis i) (basis j) v))) =
        metricTraceFirstTwo0STensor (g t) Tdot v +
          2 * metricTrace0S2TensorInBasis basis (fun i j => ricciTensor (g t) x (basis i) (basis j)) (T t) v
  rw [metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (g t) basis _ (basisInvMetric_isInverse (g t) x basis),
    metricTrace0S2TensorInBasis_apply]
  simp only [metricTrace0S2InBasis, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  ring

theorem covariantTimeDerivWithin_metricTrace {ι : Type*} [Finite ι] [DecidableEq ι]
    {s : ℕ} {x : M} (g : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ → Tensor0SSpace (s + 2) I x) (Tdot : Tensor0SSpace (s + 2) I x)
    (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t)
    (basis : Module.Basis ι ℝ (TangentSpace I x))
    (horth : ∀ i j, (g t).inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (hRF : ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) J t)
    (hT : ∀ v : Fin (s + 2) → TangentSpace I x,
      HasDerivWithinAt (fun r => T r v) (Tdot v) J t) :
    covariantTimeDerivWithin g (fun r => metricTraceFirstTwo0STensor (g r) (T r)) J t =
      metricTraceFirstTwo0STensor (g t) (covariantTimeDerivWithin g T J t) := by
  let _ := Fintype.ofFinite ι
  have hd : derivWithin T J t = Tdot := (hasDerivWithinAt_tensor0S_of_eval T Tdot J t hT).derivWithin hJ
  let R := metricTrace0S2TensorInBasis basis (fun i j => ricciTensor (g t) x (basis i) (basis j)) (T t)
  have htr : derivWithin (fun r => metricTraceFirstTwo0STensor (g r) (T r)) J t =
      metricTraceFirstTwo0STensor (g t) Tdot + (2 : ℝ) • R :=
    (hasDerivWithinAt_metricTrace g T Tdot J t basis horth hRF hT).derivWithin hJ
  have ha (A B : Tensor0SSpace (s + 2) I x) :
      metricTraceFirstTwo0STensor (g t) (A + B) =
        metricTraceFirstTwo0STensor (g t) A + metricTraceFirstTwo0STensor (g t) B := by
    apply tensor0SSpace_ext s x
    intro v
    rw [add_apply, metricTraceFirstTwo0STensor_apply,
      metricTraceFirstTwo0STensor_apply, metricTraceFirstTwo0STensor_apply]
    exact metricTraceFirstTwo0SAt_add (g t) A B v
  change derivWithin (fun r => metricTraceFirstTwo0STensor (g r) (T r)) J t +
    ricciTimeCorrection (g t) (metricTraceFirstTwo0STensor (g t) (T t)) = _
  calc _ = (metricTraceFirstTwo0STensor (g t) Tdot + (2 : ℝ) • R) +
      ricciTimeCorrection (g t) (metricTraceFirstTwo0STensor (g t) (T t)) :=
        congrArg (fun V : Tensor0SSpace s I x => V +
          ricciTimeCorrection (g t) (metricTraceFirstTwo0STensor (g t) (T t))) htr
    _ = metricTraceFirstTwo0STensor (g t) Tdot +
        (ricciTimeCorrection (g t) (metricTraceFirstTwo0STensor (g t) (T t)) + (2 : ℝ) • R) := by module
    _ = metricTraceFirstTwo0STensor (g t) Tdot +
        metricTraceFirstTwo0STensor (g t) (ricciTimeCorrection (g t) (T t)) := by
          rw [DifferentialGeometry.PDE.RicciFlow.Evolution.covariantTimeDerivWithin_metricTrace
            (g t) (T t) basis horth]
    _ = metricTraceFirstTwo0STensor (g t) (Tdot + ricciTimeCorrection (g t) (T t)) := (ha _ _).symm
    _ = _ := congrArg (fun V : Tensor0SSpace (s + 2) I x =>
      metricTraceFirstTwo0STensor (g t) (V + ricciTimeCorrection (g t) (T t))) hd.symm
end DifferentialGeometry.RicciFlow
