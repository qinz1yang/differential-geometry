module

public import Mathlib.Algebra.Order.Floor.Semiring
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.Cylindrical
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.MinMax
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Neck.NeckBufferSigmaCompact
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.LocalCompact
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
public import DifferentialGeometry.Geometry.Neck.NormalizedDatum.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Bounds.Source.BackwardCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ShrinkingCylinder
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.FlowLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingDatum

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Set Filter Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology NNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_curvature_derivative_bounds_before_time_of_cylinder_convergence
    {δ b : ℝ} (hδ : 0 < δ) (hb : b ≤ 0) {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
    (hS : ∀ n, IsSolutionOn (S n) D) (C : ℝ≥0)
    (hslab : Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b ⊆ D.carrier)
    (hreg : Ioo (b - (12 * ((C : ℝ) + 1))⁻¹) b ⊆ D.regular)
    (hconv : ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsCompact K → MetricCPConvergenceOn K 2
      (fun n => (S n).metric b)
      ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) b).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)))
    (q Q : ℕ → ℝ) (hq : ∀ᶠ n in atTop, q n ≤ 1) (hQ : Tendsto Q atTop atTop)
    (hderiv : ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsCompact K → ∀ᶠ n in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (b - (12 * ((C : ℝ) + 1))⁻¹) b,
        q n < (S n).scalar t x →
        |derivWithin (fun s => (S n).scalar s x) (Iic t) t| ≤ C * (S n).scalar t x ^ 2)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ᶠ n in atTop, PhiAlmostNonnegative (S n)
      (Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b) (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi)) :
    (∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsCompact K → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b, ∀ x ∈ K,
        CurvatureOperator.Derivatives.curvDerivNormSq 0 ((S n).metric t) x ≤ (12 * Real.sqrt 3) ^ 2) ∧
    ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsCompact K → ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      ∀ᶠ n in atTop, ∀ m : ℕ, ∀ t ∈ Icc (b - (12 * ((C : ℝ) + 1))⁻¹ / 2) b,
        ∀ x ∈ K, CurvatureOperator.Derivatives.curvDerivNorm m ((S n).metric t) x ≤ B m := by
  let _ : SigmaCompactSpace (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ).isOpen)
  let R := (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) b).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
  let p : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ := ⟨(Geometry.Neck.spherePoint, 0), by
    have hδinv := inv_pos.mpr hδ
    constructor <;> linarith only [hδinv]⟩
  let F : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel D := fun n => {
    M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := p
    S := S n
    isSolution := hS n }
  have hzero : ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsCompact K → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b, ∀ x ∈ K,
        CurvatureOperator.Derivatives.curvDerivNormSq 0 ((S n).metric t) x ≤ (12 * Real.sqrt 3) ^ 2 := by
    intro K hK
    have hscalarConv : TendstoUniformlyOn (fun n x => (F n).S.scalar b x)
        (fun _ => (1 - b)⁻¹) atTop K := by
      have hc := (hconv K hK).tendstoUniformlyOn_metricScalarAt hK
      have hmodel : (fun x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ => metricScalarAt R x) = fun _ => (1-b)⁻¹ := by
        funext x
        rw [RicciRestriction.metricScalarAt_restrictOpen, DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_scalar (hb.trans_lt zero_lt_one)]
      rw [hmodel] at hc
      exact hc
    have hbound := (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Bounds.Source.eventually_riemannNorm_le_on_backward_interval_of_rescaling_tendsto_atTop
      F (fun _ => id) (C := C) (inv_le_one_of_one_le₀ (by linarith only [hb] : 1 ≤ 1 - b))
      (by simp [Module.finrank_prod]) hslab hscalarConv hq (hderiv K hK) hPhi hQ hpinch).2
    filter_upwards [hbound] with n hn t ht x hx
    have hb := hn x hx t ht
    have hnonneg : 0 ≤ CurvatureOperator.Derivatives.curvDerivNormSq 0 ((S n).metric t) x :=
      normSq0S_nonneg _ _ _ _
    have hs := Real.sq_sqrt hnonneg
    change Real.sqrt (CurvatureOperator.Derivatives.curvDerivNormSq 0 ((S n).metric t) x) ≤ 12 * Real.sqrt 3 at hb
    nlinarith only [hs, hb,
      Real.sqrt_nonneg (CurvatureOperator.Derivatives.curvDerivNormSq 0 ((S n).metric t) x)]
  refine ⟨hzero, ?_⟩
  intro K hK
  have ha : b - (12 * ((C : ℝ) + 1))⁻¹ < b :=
    sub_lt_self _ (by positivity)
  have hterminal : ∀ A : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsCompact A → MetricCPConvergenceOn A 0
      (fun n => (S n).metric b) R R := by
    intro A hA ε hε
    obtain ⟨L, hL, hnorm⟩ := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.exists_metric_deriv_norm_reference_bound hA
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) R 0
    let η := ε / (2 * (L + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨j, hj⟩ := hconv A hA η hη
    refine ⟨j, fun n hn => ?_⟩
    apply lt_of_le_of_lt (DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall A 0 _ _ _
      (ε / 2) (by positivity) ?_) (by linarith only [hε])
    intro m hm x hx
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst m
    have hsource : metricDerivNorm 0 ((S n).metric b) R
        (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x ≤ η :=
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hA (Nat.zero_le 2) _ _ _ hx).trans (hj n hn).le
    have htarget := hnorm ((S n).metric b) R 0 le_rfl x hx
    simp only [Nat.zero_add, Finset.sum_range_one] at htarget
    have hscaled : L * η ≤ ε / 2 := by
      have hcancel : (L + 1) * η = ε / 2 := by
        dsimp only [η]
        field_simp
      rw [← hcancel]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
    exact htarget.trans ((mul_le_mul_of_nonneg_left hsource hL).trans hscaled)
  have hc := exists_eventually_curvDerivNorm_on_compact_of_terminal_convergence S hS R ha
    hslab hreg hterminal
    (fun A hA => ⟨(12 * Real.sqrt 3) ^ 2, hzero A hA⟩) K hK
  have heq : (b - (12 * ((C : ℝ) + 1))⁻¹ + b) / 2 =
      b - (12 * ((C : ℝ) + 1))⁻¹ / 2 := by ring
  rwa [heq] at hc

end DifferentialGeometry.RicciFlow.Surgery.Topology
end

end

noncomputable section
open Set Filter Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology NNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

local instance (priority := high) instNeckModelNormedAddCommGroup :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  inferInstance

local instance (priority := high) instNeckModelNormedSpace :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  inferInstance

private theorem exists_nat_mul_bounds_of_pos {h a b : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hab : a + 2 * h ≤ b) :
    ∃ N : ℕ, 0 < N ∧ a ≤ (N : ℝ) * h ∧ ((N : ℝ) + 1) * h < b := by
  refine ⟨⌈a / h⌉₊, Nat.ceil_pos.mpr (div_pos ha hh), ?_, ?_⟩
  · exact (div_le_iff₀ hh).mp (Nat.le_ceil (a / h))
  · have hc := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ha.le hh.le)) hh
    have hcancel : a / h * h = a := div_mul_cancel₀ a hh.ne'
    linarith only [hc, hcancel, hab]

private theorem exists_nat_mul_step_bounds_of_lt (C : ℝ≥0) {L T : ℝ}
    (hL : 0 < L) (hLT : L < T) :
    ∃ C' : ℝ≥0, C ≤ C' ∧
      let h : ℝ := (12 * ((C' : ℝ) + 1))⁻¹ / 2
      ∃ N : ℕ, 0 < N ∧ L ≤ (N : ℝ) * h ∧ ((N : ℝ) + 1) * h < T ∧
        ∀ n : ℕ, n < N → -T ≤ -((n : ℝ) * h) - 2 * h := by
  have hgap : 0 < T - L := sub_pos.mpr hLT
  let C' : ℝ≥0 := C + ⟨(T - L)⁻¹, (inv_pos.mpr hgap).le⟩
  have hCC' : C ≤ C' := le_add_of_nonneg_right zero_le
  have hC' : (T - L)⁻¹ ≤ (C' : ℝ) := by
    change (T - L)⁻¹ ≤ (C : ℝ) + (T - L)⁻¹
    exact le_add_of_nonneg_left C.coe_nonneg
  let h : ℝ := (12 * ((C' : ℝ) + 1))⁻¹ / 2
  have hh : 0 < h := by dsimp only [h]; positivity
  have hwidth : 2 * h ≤ T - L := by
    have hi : (12 * ((C' : ℝ) + 1))⁻¹ ≤ ((T - L)⁻¹)⁻¹ :=
      inv_anti₀ (inv_pos.mpr hgap) (by linarith only [hC', C'.coe_nonneg])
    simp only [inv_inv] at hi
    dsimp only [h]
    linarith
  obtain ⟨N, hN, hlower, hupper⟩ :=
    exists_nat_mul_bounds_of_pos hh hL (show L + 2 * h ≤ T by linarith)
  refine ⟨C', hCC', N, hN, hlower, hupper, ?_⟩
  intro n hn
  have hn' : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
  have hmul := mul_le_mul_of_nonneg_right hn' hh.le
  change -T ≤ -((n : ℝ) * h) - 2 * h
  linarith only [hmul, hupper]

private theorem cylinder_reset_bounds_on_subinterval
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
    (hS : ∀ n i, IsSolutionOn (S n i) D)
    {T : ℝ} (hslab : Icc (-T) 0 ⊆ D.carrier) (hreg : Ioo (-T) 0 ⊆ D.regular)
    (C : ℝ≥0) (q Q : ℕ → ℝ) (hq : ∀ᶠ i in atTop, q i ≤ 1)
    (hQ : Tendsto Q atTop atTop)
    (hderiv : ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-T) 0,
        q i < (S n i).scalar t x →
        |derivWithin (fun s => (S n i).scalar s x) (Iic t) t| ≤
          C * (S n i).scalar t x ^ 2)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ i in atTop, PhiAlmostNonnegative (S n i)
      (Icc (-T) 0) (DifferentialGeometry.Analysis.rescalePinchingFunction (Q i) Phi))
    {h : ℝ} (he : (12 * ((C : ℝ) + 1))⁻¹ = 2 * h)
    (rho : ℕ → ℕ) (hrho : StrictMono rho) (b : ℝ) (hb : b ≤ 0)
    (hbT : -T ≤ b - 2 * h)
    (hc : ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → MetricCPConvergenceOn K 2
      (fun i => (S n (rho i)).metric b)
      ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) b).restrictOpen
        (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))) :
    ∀ n,
      (∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
        ∀ t ∈ Icc (b - 2 * h) b, ∀ x ∈ K,
          CurvatureOperator.Derivatives.curvDerivNormSq 0 ((S n (rho i)).metric t) x ≤ (12 * Real.sqrt 3) ^ 2) ∧
      (∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∃ B : ℕ → ℝ, (∀ p, 0 ≤ B p) ∧
        ∀ᶠ i in atTop, ∀ p : ℕ, ∀ t ∈ Icc (b - h) b,
          ∀ x ∈ K, CurvatureOperator.Derivatives.curvDerivNorm p ((S n (rho i)).metric t) x ≤ B p) := by
  intro n
  have ht : Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b ⊆ Icc (-T) 0 := by
    rw [he]
    intro t ht
    exact ⟨hbT.trans ht.1, ht.2.trans hb⟩
  have htreg : Ioo (b - (12 * ((C : ℝ) + 1))⁻¹) b ⊆ Ioo (-T) 0 := by
    rw [he]
    intro t ht
    exact ⟨hbT.trans_lt ht.1, ht.2.trans_le hb⟩
  have hd : ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (b - (12 * ((C : ℝ) + 1))⁻¹) b,
        q (rho i) < (S n (rho i)).scalar t x →
        |derivWithin (fun s => (S n (rho i)).scalar s x) (Iic t) t| ≤
          C * (S n (rho i)).scalar t x ^ 2 := by
    intro K hK
    exact (hrho.tendsto_atTop.eventually (hderiv n K hK)).mono
      fun i hi x hx t ht hq => hi x hx t (htreg ht) hq
  have hp : ∀ᶠ i in atTop, PhiAlmostNonnegative (S n (rho i))
      (Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b) (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (rho i)) Phi) :=
    (hrho.tendsto_atTop.eventually (hpinch n)).mono fun i hi t htt x => hi t (ht htt) x
  have hr := exists_curvature_derivative_bounds_before_time_of_cylinder_convergence
    (hδ n) hb (fun i => S n (rho i)) (fun i => hS n (rho i)) C
    (ht.trans hslab) (fun t hti => hreg (htreg hti))
    (hc n) (fun i => q (rho i)) (fun i => Q (rho i))
    (hrho.tendsto_atTop.eventually hq) (hQ.comp hrho.tendsto_atTop) hd hPhi hp
  simpa only [he, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hr

private theorem exists_subsequence_cylinder_convergence_on_finite_steps
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
    (hS : ∀ n i, IsSolutionOn (S n i) D)
    {T : ℝ} (hslab : Icc (-T) 0 ⊆ D.carrier) (hreg : Ioo (-T) 0 ⊆ D.regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).metric 0)
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))))
    (hcompat : ∀ n m t, t ∈ Icc (-T) 0 →
      (fun i => ((S n i).metric t).restrictOpenOfSubset
        (inf_le_left : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) =ᶠ[atTop]
      (fun i => ((S m i).metric t).restrictOpenOfSubset
        (inf_le_right : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m))))
    (C : ℝ≥0) (q Q : ℕ → ℝ) (hq : ∀ᶠ i in atTop, q i ≤ 1)
    (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hderiv : ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-T) 0,
        q i < (S n i).scalar t x →
        |derivWithin (fun s => (S n i).scalar s x) (Iic t) t| ≤
          C * (S n i).scalar t x ^ 2)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ i in atTop, PhiAlmostNonnegative (S n i)
      (Icc (-T) 0) (DifferentialGeometry.Analysis.rescalePinchingFunction (Q i) Phi))
    {h : ℝ} (hh : h = (12 * ((C : ℝ) + 1))⁻¹ / 2)
    {N : ℕ} (hNpos : 0 < N) (hN : ((N : ℝ) + 1) * h ≤ T) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-(N : ℝ) * h) 0,
          metricDerivNormSupOn K p ((S n (rho i)).metric t)
            ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
              (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
            (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) < η := by
  have hNeckManifold : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder := inferInstance
  have hNeckT2 : T2Space DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder := inferInstance
  have hModelFinite : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) := inferInstance
  have hModelComplete : CompleteSpace (EuclideanSpace ℝ (Fin 2) × ℝ) := CompleteSpace.prod
  have hBufferManifold (n : ℕ) : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) :=
    TopologicalSpace.Opens.instIsManifoldSubtypeMem (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))
  have hBufferManifold1 (n : ℕ) : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel 1 (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) :=
    inferInstance
  have hBufferManifold2 (n : ℕ) : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel 2 (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) :=
    TopologicalSpace.Opens.instIsManifoldSubtypeMem (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))
  have hBufferManifold3 (n : ℕ) : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel 3 (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) :=
    TopologicalSpace.Opens.instIsManifoldSubtypeMem (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))
  have hBufferT2 (n : ℕ) : T2Space (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) := instT2SpaceSubtype
  have hBufferInfT2 (n m : ℕ) :
      T2Space ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) : TopologicalSpace.Opens DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder) :=
    instT2SpaceSubtype
  let base (n i : ℕ) :=
    S n i
  have hhpos : 0 < h := by rw [hh]; positivity
  have he : (12 * ((C : ℝ) + 1))⁻¹ = 2 * h := by rw [hh]; ring
  have hsource : 2 * h ≤ T := by
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
    exact (mul_le_mul_of_nonneg_right (by linarith only [hNreal]) hhpos.le).trans hN
  let Conv := fun (rho : ℕ → ℕ) (a : ℝ) =>
    ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc a 0,
        metricDerivNormSupOn K p ((base n (rho i)).metric t)
          ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
            (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
          (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) < η
  let Curv := fun (rho : ℕ → ℕ) (a : ℝ) =>
    ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ p : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Icc a 0, ∀ x ∈ K, CurvatureOperator.Derivatives.curvDerivNorm p ((base n (rho i)).metric t) x ≤ B
  let Bound := fun (rho : ℕ → ℕ) (a : ℝ) =>
    ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ t ∈ Icc a 0, ∀ x ∈ K,
        CurvatureOperator.Derivatives.curvDerivNormSq 0 ((base n (rho i)).metric t) x ≤ (12 * Real.sqrt 3) ^ 2
  have hreset := cylinder_reset_bounds_on_subinterval hδ S hS hslab hreg C q Q hq hQ
    hderiv hPhi hpinch he
  have hind : ∀ k : ℕ, k ≤ N → ∃ rho : ℕ → ℕ, StrictMono rho ∧
      Conv rho (-(k : ℝ) * h) ∧ Curv rho (-(k : ℝ) * h) ∧ Bound rho (-(k : ℝ) * h) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hc : ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → @MetricCPConvergenceOn _ _ _ hModelFinite hModelComplete _ _
          DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) _ _ (hBufferT2 n) (hBufferManifold n) K 2
          (fun i => (base n i).metric 0)
          ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 0).restrictOpen
            (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) := by
        intro n K hK
        simpa only [DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_zero,
          ← DifferentialGeometry.Geometry.Neck.roundCylinderMetric_eq_geometry] using hterminal n K hK 2
      have hr := hreset id strictMono_id 0 le_rfl (by linarith) hc
      refine ⟨id, strictMono_id, ?_, ?_, ?_⟩
      · intro n K hK p η hη
        obtain ⟨j, hj⟩ := hterminal n K hK p η hη
        refine ⟨j, fun i hi t ht => ?_⟩
        have ht0 : t = 0 := by simpa using ht
        subst t
        simpa only [DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_zero,
          ← DifferentialGeometry.Geometry.Neck.roundCylinderMetric_eq_geometry, id_eq] using hj i hi
      · intro n K hK p
        obtain ⟨B, hB, hbound⟩ := (hr n).2 K hK
        refine ⟨B p, hB p, hbound.mono ?_⟩
        intro i hi t ht x hx
        have ht0 : t = 0 := by simpa using ht
        subst t
        exact hi p 0 ⟨by linarith, le_rfl⟩ x hx
      · intro n K hK
        apply ((hr n).1 K hK).mono
        intro i hi t ht x hx
        have ht0 : t = 0 := by simpa using ht
        subst t
        exact hi 0 ⟨by linarith, le_rfl⟩ x hx
    | succ k ih =>
      intro hk
      obtain ⟨rho, hrho, hconv, hcurv, hbound⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
      have hkreal : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hb : -(k : ℝ) * h ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk0) hhpos.le
      have hbT : -T ≤ -(k : ℝ) * h - 2 * h := by
        have hmul := mul_le_mul_of_nonneg_right hkreal hhpos.le
        linarith only [hmul, hN]
      have hc : ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → @MetricCPConvergenceOn _ _ _ hModelFinite hModelComplete _ _
          DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) _ _ (hBufferT2 n) (hBufferManifold n) K 2
          (fun i => (base n (rho i)).metric (-(k : ℝ) * h))
          ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (-(k : ℝ) * h)).restrictOpen
            (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) := by
        intro n K hK η hη
        obtain ⟨j, hj⟩ := hconv n K hK 2 η hη
        exact ⟨j, fun i hi => hj i hi _ ⟨le_rfl, hb⟩⟩
      have hr := hreset rho hrho _ hb hbT hc
      have hnew : -(k + 1 : ℝ) * h < 0 :=
        mul_neg_of_neg_of_pos (neg_neg_of_pos (by linarith only [hk0])) hhpos
      have hnewT : -T < -(k + 1 : ℝ) * h := by linarith only [hbT, hhpos]
      have hcurv' : Curv rho (-(k + 1 : ℝ) * h) := by
        intro n K hK p
        obtain ⟨B, hB, hBbound⟩ := (hr n).2 K hK
        obtain ⟨A, hA, hAbound⟩ := hcurv n K hK p
        refine ⟨max A (B p), le_max_of_le_left hA, ?_⟩
        filter_upwards [hAbound, hBbound] with i hiA hiB t ht x hx
        by_cases htk : t ≤ -(k : ℝ) * h
        · exact (hiB p t ⟨by linarith [ht.1], htk⟩ x hx).trans (le_max_right _ _)
        · exact (hiA t ⟨(lt_of_not_ge htk).le, ht.2⟩ x hx).trans (le_max_left _ _)
      have hbound' : Bound rho (-(k + 1 : ℝ) * h) := by
        intro n K hK
        filter_upwards [hbound n K hK, (hr n).1 K hK] with i hiA hiB t ht x hx
        by_cases htk : t ≤ -(k : ℝ) * h
        · exact hiB t ⟨by linarith [ht.1], htk⟩ x hx
        · exact hiA t ⟨(lt_of_not_ge htk).le, ht.2⟩ x hx
      have hcompat' : ∀ n m t, t ∈ Icc (-(k + 1 : ℝ) * h) 0 →
          (fun i => @SmoothRiemannianMetric.restrictOpenOfSubset _ _ _ _ _
            DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder _ _ hNeckManifold hModelFinite
            (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m))
            ((base n (rho (i - 0))).metric t)
            (inf_le_left : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))
            (hBufferInfT2 n m)) =ᶠ[atTop]
          (fun i => @SmoothRiemannianMetric.restrictOpenOfSubset _ _ _ _ _
            DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder _ _ hNeckManifold hModelFinite
            (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m)) (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m))
            ((base m (rho (i - 0))).metric t)
            (inf_le_right : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m))
            (hBufferInfT2 n m)) := by
        intro n m t ht
        filter_upwards [hrho.tendsto_atTop.eventually
          (hcompat n m t ⟨hnewT.le.trans ht.1, ht.2⟩)] with i hi
        exact hi
      have hpinch' : ∀ n, ∀ t ∈ Icc (-(k + 1 : ℝ) * h) 0, ∀ᶠ i in atTop,
          ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n), @curvatureOperatorLowerBoundAt _ _ _ _ _
            DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) _ _ (hBufferManifold n) ((base n (rho i)).metric t) x
            (@metricAlgebraicCurvatureTensorAt _ _ _ hModelFinite hModelComplete _ _
              DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) _ _ (hBufferManifold n)
              (hBufferManifold1 n) (hBufferManifold2 n) (hBufferManifold3 n) (hBufferT2 n) ((base n (rho i)).metric t) x)
            (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (rho (i + 0))) Phi
              (@metricScalarAt _ _ _ hModelFinite _ _
                DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) _ _ (hBufferManifold n)
                (hBufferManifold1 n) hModelComplete ((base n (rho i)).metric t) x)) := by
        intro n t ht
        exact (hrho.tendsto_atTop.eventually (hpinch n)).mono
          fun i hi x => hi t ⟨hnewT.le.trans ht.1, ht.2⟩ x
      have hbound'' : ∀ n, ∀ t ∈ Icc (-(k + 1 : ℝ) * h) 0,
          ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n), ∀ᶠ i in atTop,
            normSq0S ((base n (rho i)).metric t) x 4
              (metricRm04At ((base n (rho i)).metric t) x) ≤ (12 * Real.sqrt 3) ^ 2 := by
        intro n t ht x
        exact (hbound' n {x} isCompact_singleton).mono
          fun i hi => hi t ht x (mem_singleton x)
      obtain ⟨psi, hpsi, hpsiConv⟩ :=
        Compactness.Limits.exists_subsequence_converges_to_shrinkingCylinder_of_neck_terminal_convergence
          (δ := δ) (D := D) (a := -(k + 1 : ℝ) * h) (Phi := Phi)
          (C := (12 * Real.sqrt 3) ^ 2)
          hδ hδlim (fun n i => S n (rho i)) (fun n i => hS n (rho i)) hnew
          (fun t ht => hslab ⟨hnewT.le.trans ht.1, ht.2⟩)
          (fun t ht => hreg ⟨hnewT.trans_le ht.1, ht.2⟩)
          (fun n => @MetricCInfConvergenceOnCompacts.comp_subseq _ _ _
            hModelFinite hModelComplete _ _ DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))
            _ _ (hBufferManifold n) (hBufferT2 n) _ _ _ (hterminal n) rho hrho) hcurv' (fun _ => 0) hcompat'
          hPhi (fun i => Q (rho i)) (fun i => hQpos (rho i))
          (hQ.comp hrho.tendsto_atTop) hpinch' hbound''
      refine ⟨rho ∘ psi, hrho.comp hpsi, ?_, ?_, ?_⟩
      · dsimp only [Conv]
        simpa only [Nat.cast_succ, Nat.sub_zero, Function.comp_apply] using hpsiConv
      · intro n K hK p
        obtain ⟨B, hB, hBb⟩ := hcurv' n K hK p
        refine ⟨B, hB, ?_⟩
        simpa only [Nat.cast_succ, Function.comp_apply] using hpsi.tendsto_atTop.eventually hBb
      · intro n K hK
        simpa only [Nat.cast_succ, Function.comp_apply] using
          hpsi.tendsto_atTop.eventually (hbound' n K hK)
  obtain ⟨rho, hrho, hconv, _, _⟩ := hind N le_rfl
  exact ⟨rho, hrho, hconv⟩

private theorem exists_subsequence_cylinder_convergence_on_subinterval_of_aligned_sources
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
    (hS : ∀ n i, IsSolutionOn (S n i) D)
    {L T : ℝ} (hL : 0 < L) (hLT : L < T)
    (hslab : Icc (-T) 0 ⊆ D.carrier) (hreg : Ioo (-T) 0 ⊆ D.regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).metric 0)
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))))
    (hcompat : ∀ n m t, t ∈ Icc (-T) 0 →
      (fun i => ((S n i).metric t).restrictOpenOfSubset
        (inf_le_left : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) =ᶠ[atTop]
      (fun i => ((S m i).metric t).restrictOpenOfSubset
        (inf_le_right : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m))))
    (C : ℝ≥0) (q Q : ℕ → ℝ) (hq : ∀ᶠ i in atTop, q i ≤ 1)
    (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hderiv : ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-T) 0,
        q i < (S n i).scalar t x →
        |derivWithin (fun s => (S n i).scalar s x) (Iic t) t| ≤
          C * (S n i).scalar t x ^ 2)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ i in atTop, PhiAlmostNonnegative (S n i)
      (Icc (-T) 0) (DifferentialGeometry.Analysis.rescalePinchingFunction (Q i) Phi)) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-L) 0,
          metricDerivNormSupOn K p ((S n (rho i)).metric t)
            ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
              (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
            (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) < η := by
  obtain ⟨C', hCC', N, hNpos, hNL, hNT, _⟩ := exists_nat_mul_step_bounds_of_lt C hL hLT
  let h : ℝ := (12 * ((C' : ℝ) + 1))⁻¹ / 2
  have hderiv' : ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-T) 0,
        q i < (S n i).scalar t x →
        |derivWithin (fun s => (S n i).scalar s x) (Iic t) t| ≤
          C' * (S n i).scalar t x ^ 2 := by
    intro n K hK
    apply (hderiv n K hK).mono
    intro i hi x hx t ht hqi
    exact (hi x hx t ht hqi).trans
      (mul_le_mul_of_nonneg_right (show (C : ℝ) ≤ C' from hCC') (sq_nonneg _))
  obtain ⟨rho, hrho, hconv⟩ := exists_subsequence_cylinder_convergence_on_finite_steps
    hδ hδlim S hS hslab hreg hterminal hcompat C' q Q hq hQpos hQ hderiv' hPhi hpinch
    (h := h) rfl hNpos hNT.le
  refine ⟨rho, hrho, ?_⟩
  intro n K hK p η hη
  obtain ⟨j, hj⟩ := hconv n K hK p η hη
  refine ⟨j, fun i hi t ht => hj i hi t ⟨?_, ht.2⟩⟩
  change -(N : ℝ) * h ≤ t
  change L ≤ (N : ℝ) * h at hNL
  linarith [ht.1]

theorem exists_subsequence_converges_to_shrinkingCylinder_on_subinterval_of_scalar_deriv_bound
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
    (hS : ∀ n i, IsSolutionOn (S n i) D)
    {L T : ℝ} (hL : 0 < L) (hLT : L < T)
    (hslab : Icc (-T) 0 ⊆ D.carrier) (hreg : Ioo (-T) 0 ⊆ D.regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).metric 0)
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))))
    (N : ℕ → ℕ)
    (hcompat : ∀ n m t, t ∈ Icc (-T) 0 →
      (fun i => ((S n (i - N n)).metric t).restrictOpenOfSubset
        (inf_le_left : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) =ᶠ[atTop]
      (fun i => ((S m (i - N m)).metric t).restrictOpenOfSubset
        (inf_le_right : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m))))
    (C : ℝ≥0) (q Q : ℕ → ℝ) (hq : ∀ᶠ i in atTop, q i ≤ 1)
    (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hderiv : ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-T) 0,
        q (i + N n) < (S n i).scalar t x →
        |derivWithin (fun s => (S n i).scalar s x) (Iic t) t| ≤
          C * (S n i).scalar t x ^ 2)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ i in atTop, PhiAlmostNonnegative (S n i)
      (Icc (-T) 0) (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (i + N n)) Phi)) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-L) 0,
          metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
            ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
              (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
            (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) < η := by
  let S' := fun n i => S n (i - N n)
  have hterminal' : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S' n i).metric 0)
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) := by
    intro n K hK p η hη
    obtain ⟨j, hj⟩ := hterminal n K hK p η hη
    exact ⟨j + N n, fun i hi => hj (i - N n) (by omega)⟩
  have hderiv' : ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-T) 0,
        q i < (S' n i).scalar t x →
        |derivWithin (fun s => (S' n i).scalar s x) (Iic t) t| ≤
          C * (S' n i).scalar t x ^ 2 := by
    intro n K hK
    filter_upwards [(tendsto_sub_atTop_nat (N n)).eventually (hderiv n K hK),
      eventually_ge_atTop (N n)] with i hi hNi
    rwa [Nat.sub_add_cancel hNi] at hi
  have hpinch' : ∀ n, ∀ᶠ i in atTop, PhiAlmostNonnegative (S' n i)
      (Icc (-T) 0) (DifferentialGeometry.Analysis.rescalePinchingFunction (Q i) Phi) := by
    intro n
    filter_upwards [(tendsto_sub_atTop_nat (N n)).eventually (hpinch n),
      eventually_ge_atTop (N n)] with i hi hNi
    rwa [Nat.sub_add_cancel hNi] at hi
  exact exists_subsequence_cylinder_convergence_on_subinterval_of_aligned_sources
    hδ hδlim S' (fun n i => hS n (i - N n)) hL hLT hslab hreg hterminal'
    hcompat C q Q hq hQpos hQ hderiv' hPhi hpinch'

end DifferentialGeometry.RicciFlow.Surgery.Topology
