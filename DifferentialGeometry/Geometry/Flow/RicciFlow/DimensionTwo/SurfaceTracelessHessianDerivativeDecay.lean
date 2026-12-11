module

public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.MetricFamilyTimeShift
public import DifferentialGeometry.Analysis.Parabolic.PowerDecay
public import Mathlib.Order.CompletePartialOrder
public import DifferentialGeometry.Analysis.Parabolic.TowerDecay
public import DifferentialGeometry.Geometry.Operator.WeightedLaplacianTensorNorm
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciTimeCorrection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceIteratedCovariantDerivativeEvolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceTracelessHessianRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceTracelessHessianEvolution
public import DifferentialGeometry.Geometry.Metric.CovariantTimeNorm
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
import all DifferentialGeometry.Geometry.Metric.CovariantTimeDerivative
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Module.PerfectSpace
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Operator.Family

@[expose] public section

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection.MetricTrace
open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T : ℝ} {hT : 0 < T}

local notation "TF " k => TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

theorem surfaceFlow_normSq0S_hasDerivAt (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    {k : ℕ} (B : ℝ → TF k) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    (Bd : TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) k x)
    (hB : ∀ v : Fin k → TangentSpace I x, HasDerivAt (fun s => B s x v) (Bd v) t) :
    HasDerivAt (fun s => normSq0S (S.metric s) x k (B s x))
      (2 * inner0S (S.metric t) x k Bd (B t x) +
        k * S.scalar t x * normSq0S (S.metric t) x k (B t x)) t := by
  have hreg : t ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).regular := ht
  have hflow : ∀ v w : TangentSpace I x, HasDerivWithinAt
      (fun r => (S.metric r).inner x v w)
      (-2 * ricciTensor (S.metric t) x v w) univ t := by
    intro v w
    have h := metricDerivAt S hS ⟨t, hreg⟩ x v w
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor
      ] at h
    exact h.hasDerivWithinAt
  obtain ⟨b, hb⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (S.metric t) x
  have hB' : ∀ v : Fin k → TangentSpace I x,
      HasDerivWithinAt (fun r => B r x v) (Bd v) univ t := fun v => (hB v).hasDerivWithinAt
  have hd := DifferentialGeometry.Geometry.Metric.hasDerivWithinAt_normSq0S_covariantTime S.metric (fun r => B r x) Bd univ
    t uniqueDiffWithinAt_univ b hb hflow hB'
  have he : DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin S.metric (fun r => B r x) univ t =
      Bd + ((k : ℝ) * (S.scalar t x / 2)) • B t x := by
    have hh : derivWithin (fun r => B r x) univ t = Bd :=
      (DifferentialGeometry.Geometry.Metric.hasDerivWithinAt_tensor0S_of_eval (fun r => B r x) Bd univ t hB').derivWithin
        uniqueDiffWithinAt_univ
    rw [DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin, hh, ricciTimeCorrection_eq_smul_of_finrank_two hdim]
    rfl
  rw [he, hasDerivWithinAt_univ] at hd
  refine hd.congr_deriv ?_
  rw [inner0S_add_left, inner0S_smul_left]
  unfold normSq0S
  ring

def towerU (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (Tst : ℝ)
    (Mf : ℝ → TF 2) (q : ℕ) (t : ℝ) (x : M) : ℝ :=
  (2 * (Tst - t)) ^ (2 + q) *
    normSq0S (S.metric t) x (2 + q) (iterCov (S.metric t) 2 (Mf t) q x)

def towerCtl (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (Tst : ℝ)
    (Mf : ℝ → TF 2) (n : ℕ) (t : ℝ) (x : M) : ℝ :=
  ∑ b ∈ Finset.range (n + 1), max (towerU S Tst Mf b t x) 0

omit [I.Boundaryless] in
theorem towerCtl_nonneg (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Tst : ℝ) (Mf : ℝ → TF 2) (n : ℕ) (t : ℝ) (x : M) : 0 ≤ towerCtl S Tst Mf n t x :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

omit [I.Boundaryless] in
theorem towerCtl_mono (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Tst : ℝ) (Mf : ℝ → TF 2) (n : ℕ) (t : ℝ) (x : M) :
    towerCtl S Tst Mf n t x ≤ towerCtl S Tst Mf (n + 1) t x := by
  unfold towerCtl
  rw [Finset.sum_range_succ _ (n + 1)]
  exact le_add_of_nonneg_right (le_max_right _ _)

omit [I.Boundaryless] in
theorem towerCtl_eq_sum (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {Tst : ℝ} (Mf : ℝ → TF 2) (n : ℕ) {t : ℝ} (ht : t < Tst) (x : M) :
    towerCtl S Tst Mf n t x = ∑ j ∈ Finset.range (n + 1), towerU S Tst Mf j t x :=
  Finset.sum_congr rfl fun j _ => max_eq_left (by
    simpa only [towerU] using
      mul_nonneg (pow_nonneg (by linarith) _) (normSq0S_nonneg _ _ _ _))

omit [I.Boundaryless] in
theorem towerU_le_towerCtl (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {Tst : ℝ} (Mf : ℝ → TF 2) (q : ℕ) {t : ℝ} (ht : t < Tst) (x : M) :
    towerU S Tst Mf q t x ≤ towerCtl S Tst Mf q t x := by
  rw [towerCtl_eq_sum S Mf q ht x, Finset.sum_range_succ]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => by
    simpa only [towerU] using
      mul_nonneg (pow_nonneg (by linarith) _) (normSq0S_nonneg _ _ _ _))

private theorem surfaceFlow_towerU_step_estimate
    (q : ℕ) (ρ N N1 iE iL NE R U KE KR : ℝ) (hρ : 0 < ρ) (hNn : 0 ≤ N)
    (hUq : ρ ^ (2 + q) * N ≤ U) (hU0 : 0 ≤ U)
    (hCS : 2 * ρ * iE ≤ ρ ^ 2 * NE + N)
    (hE : ρ ^ (q + 4) * NE ≤ KE * U) (hR : ρ ^ 2 * R ^ 2 ≤ KR) :
    -2 * (2 + q) * ρ ^ (1 + q) * N +
        ρ ^ (2 + q) * (2 * iL + 2 * iE + (2 + q) * R * N) ≤
      ρ ^ (2 + q) * (2 * iL + 2 * N1) +
        (-2 * (ρ ^ (2 + q) * ρ * N1) + ((2 + q) * (1 + |KR|) + 1 + |KE|) * U) / ρ := by
  have hP : ρ ^ (2 + q) = ρ ^ (1 + q) * ρ := by
    rw [← pow_succ, show 1 + q + 1 = 2 + q by omega]
  have hP4 : ρ ^ (q + 4) = ρ ^ (2 + q) * ρ ^ 2 := by
    rw [← pow_add, show 2 + q + 2 = q + 4 by omega]
  have hPn : 0 ≤ ρ ^ (2 + q) := pow_nonneg hρ.le _
  have hEb : ρ ^ (2 + q) * ρ ^ 2 * NE ≤ KE * U := by
    rw [← hP4]
    exact hE
  have hRb : ρ * R ≤ (1 + |KR|) / 2 := by
    have h := hR
    have hsq : 0 ≤ (ρ * R - 1) ^ 2 := sq_nonneg _
    have e1 : (ρ * R - 1) ^ 2 = (ρ * R) ^ 2 - 2 * (ρ * R) + 1 := by ring
    have e2 : ρ ^ 2 * R ^ 2 = (ρ * R) ^ 2 := by ring
    linarith only [h, hsq, e1, e2, le_abs_self KR]
  have hT1 : ρ ^ (2 + q) * (2 * ρ * iE) ≤ KE * U + ρ ^ (2 + q) * N := by
    calc ρ ^ (2 + q) * (2 * ρ * iE) ≤ ρ ^ (2 + q) * (ρ ^ 2 * NE + N) :=
          mul_le_mul_of_nonneg_left hCS hPn
      _ = ρ ^ (2 + q) * ρ ^ 2 * NE + ρ ^ (2 + q) * N := by ring
      _ ≤ KE * U + ρ ^ (2 + q) * N := add_le_add hEb le_rfl
  have hT2 : (2 + q) * (ρ * R) * (ρ ^ (2 + q) * N) ≤
      (2 + q) * ((1 + |KR|) / 2) * (ρ ^ (2 + q) * N) := by
    have hq : (0 : ℝ) ≤ 2 + q := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRb hq) (mul_nonneg hPn hNn)
  have hKEU : KE * U ≤ |KE| * U := mul_le_mul_of_nonneg_right (le_abs_self _) hU0
  have key : (-2 * (2 + q) * ρ ^ (1 + q) * N +
      ρ ^ (2 + q) * (2 * iL + 2 * iE + (2 + q) * R * N) -
      ρ ^ (2 + q) * (2 * iL + 2 * N1)) * ρ ≤
      -2 * (ρ ^ (2 + q) * ρ * N1) + ((2 + q) * (1 + |KR|) + 1 + |KE|) * U := by
    have e : (-2 * (2 + q) * ρ ^ (1 + q) * N +
        ρ ^ (2 + q) * (2 * iL + 2 * iE + (2 + q) * R * N) -
        ρ ^ (2 + q) * (2 * iL + 2 * N1)) * ρ =
        -2 * (2 + q) * (ρ ^ (2 + q) * N) + ρ ^ (2 + q) * (2 * ρ * iE) +
          (2 + q) * (ρ * R) * (ρ ^ (2 + q) * N) - 2 * (ρ ^ (2 + q) * ρ * N1) := by
      rw [hP]; ring
    rw [e]
    have hq0 : (0 : ℝ) ≤ 2 + q := by positivity
    let u : ℝ := ρ ^ (2 + q) * N
    have hu0 : 0 ≤ u := mul_nonneg hPn hNn
    have ha : 0 ≤ (2 + q) * ((1 + |KR|) / 2) + 1 := by positivity
    have hA1 : ((2 + q) * ((1 + |KR|) / 2) + 1) * u ≤ ((2 + q) * ((1 + |KR|) / 2) + 1) * U :=
      mul_le_mul_of_nonneg_left hUq ha
    have hA2 : ((2 + q) * ((1 + |KR|) / 2) + 1) * U ≤ ((2 + q) * (1 + |KR|) + 1) * U := by
      refine mul_le_mul_of_nonneg_right ?_ hU0
      have : 0 ≤ (2 + q) * (1 + |KR|) := mul_nonneg hq0 (by positivity)
      linarith only [this]
    have hB : 0 ≤ 2 * (2 + q) * u := by positivity
    have e3 : ((2 + q) * (1 + |KR|) + 1 + |KE|) * U =
        ((2 + q) * (1 + |KR|) + 1) * U + |KE| * U := by ring
    rw [e3]
    have e4 : (2 + q) * ((1 + |KR|) / 2) * u + u =
        ((2 + q) * ((1 + |KR|) / 2) + 1) * u := by ring
    linarith only [hT1, hT2, hKEU, hA1, hA2, hB, e4]
  have := (le_div_iff₀ hρ).mpr key
  linarith only [this]

theorem surfaceFlow_towerU_step (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    {Tst : ℝ} (hTT : T ≤ Tst) (Mf : ℝ → TF 2) (Err : (q : ℕ) → ℝ → TF (2 + q)) {t₀ : ℝ}
    (hD : ∀ q : ℕ, ∀ t ∈ Ioo 0 T, ∀ x (v : Fin (2 + q) → TangentSpace I x),
      HasDerivAt (fun s => iterCov (S.metric s) 2 (Mf s) q x v)
        ((lapField (S.metric t) (2 + q) (iterCov (S.metric t) 2 (Mf t) q) +
          Err q t) x v) t)
    (q : ℕ) {KE KR : ℝ}
    (hKE : ∀ t ∈ Ico t₀ T, ∀ x, (2 * (Tst - t)) ^ (q + 4) *
        normSq0S (S.metric t) x (2 + q) (Err q t x) ≤ KE * towerCtl S Tst Mf q t x)
    (hKR : ∀ t ∈ Ico t₀ T, ∀ x, (2 * (Tst - t)) ^ 2 * S.scalar t x ^ 2 ≤ KR)
    {t : ℝ} (ht : t ∈ Ioo t₀ T) (ht₀ : 0 < t₀) (x : M) :
    ∃ d : ℝ, HasDerivAt (fun s => towerU S Tst Mf q s x) d t ∧
      d ≤ laplacianAt (flowG S) t (towerU S Tst Mf q t) x +
        (-2 * towerU S Tst Mf (q + 1) t x + ((2 + q) * (1 + |KR|) + 1 + |KE|) *
          ∑ j ∈ Finset.range (q + 1), towerU S Tst Mf j t x) / (2 * (Tst - t)) := by
  have ht' : t ∈ Ioo 0 T := ⟨ht₀.trans ht.1, ht.2⟩
  have htJ : t ∈ Ico t₀ T := ⟨ht.1.le, ht.2⟩
  have hτ : 0 < Tst - t := sub_pos.mpr (ht.2.trans_le hTT)
  set g := S.metric t with hg
  set ρ := 2 * (Tst - t) with hρdef
  have hρ : 0 < ρ := by positivity
  set Aq := iterCov g 2 (Mf t) q with hAq
  set N := normSq0S g x (2 + q) (Aq x) with hN
  set N1 := normSq0S g x (2 + (q + 1)) (iterCov g 2 (Mf t) (q + 1) x) with hN1
  set iE := inner0S g x (2 + q) (Err q t x) (Aq x) with hiE
  set iL := inner0S g x (2 + q) (lapField g (2 + q) Aq x) (Aq x) with hiL
  set NE := normSq0S g x (2 + q) (Err q t x) with hNE
  set R := S.scalar t x with hR
  set U := towerCtl S Tst Mf q t x with hU
  have hdN := surfaceFlow_normSq0S_hasDerivAt hdim S hS
    (fun s => iterCov (S.metric s) 2 (Mf s) q) ht' x _ (hD q t ht' x)
  have h1 : HasDerivAt (fun s => 2 * (Tst - s)) (-2) t := by
    simpa using ((hasDerivAt_id t).const_sub Tst).const_mul 2
  have hdu := (h1.pow (2 + q)).mul hdN
  refine ⟨_, hdu, ?_⟩
  have hlap : laplacianAt (flowG S) t (towerU S Tst Mf q t) x =
      ρ ^ (2 + q) * (2 * iL + 2 * N1) := by
    have hfun : towerU S Tst Mf q t = ρ ^ (2 + q) • fun y => normSq0S g y (2 + q) (Aq y) := by
      funext y; rfl
    have hsm := normSq0S_smooth g Aq
    rw [hfun, laplacianAt_smul (flowG S) t _ (fun y => (hsm y).mdifferentiableAt (by simp))
      (gradientFun_mdiffAt _ hsm x)]
    have hl : laplacianAt (flowG S) t (fun y => normSq0S g y (2 + q) (Aq y)) x =
        ΔG g (⟨fun y => normSq0S g y (2 + q) (Aq y), hsm⟩ : C^∞⟮I, M; ℝ⟯) x :=
      laplacian_levi_eq g hsm x
    rw [hl, laplacian_normSq0S_eq]
    have hle : lapField g (2 + q) Aq x = roughLap0STensor g (iterCov g (2 + q) Aq 2 x) := by
      rw [lapField, metricTraceFirstTwoField_apply]; rfl
    rw [← hle]
    rfl
  rw [hlap]
  have hder : (↑(2 + q) * ρ ^ (2 + q - 1) * -2) * N +
      ρ ^ (2 + q) * (2 * inner0S g x (2 + q)
        ((lapField g (2 + q) Aq + Err q t) x) (Aq x) + ↑(2 + q) * R * N) =
      -2 * (2 + q) * ρ ^ (1 + q) * N + ρ ^ (2 + q) * (2 * iL + 2 * iE + (2 + q) * R * N) := by
    rw [ContMDiffSection.coe_add, Pi.add_apply, inner0S_add_left,
      show 2 + q - 1 = 1 + q by omega]
    push_cast
    ring
  change (↑(2 + q) * ρ ^ (2 + q - 1) * -2) * N +
      ρ ^ (2 + q) * (2 * inner0S g x (2 + q)
        ((lapField g (2 + q) Aq + Err q t) x) (Aq x) + ↑(2 + q) * R * N) ≤ _
  rw [hder]
  have hP1 : ρ ^ (2 + (q + 1)) = ρ ^ (2 + q) * ρ := pow_succ ρ (2 + q)
  have huq : towerU S Tst Mf q t x = ρ ^ (2 + q) * N := rfl
  have huq1 : towerU S Tst Mf (q + 1) t x = ρ ^ (2 + q) * ρ * N1 := by
    rw [← hP1]; rfl
  have hsum : ∑ j ∈ Finset.range (q + 1), towerU S Tst Mf j t x = U := by
    rw [hU, towerCtl_eq_sum S Mf q (ht.2.trans_le hTT) x]
  rw [hsum, huq1]
  have hNn : 0 ≤ N := normSq0S_nonneg _ _ _ _
  have hUq : ρ ^ (2 + q) * N ≤ U := by
    rw [← huq, hU]; exact towerU_le_towerCtl S Mf q (ht.2.trans_le hTT) x
  have hU0 : 0 ≤ U := towerCtl_nonneg S Tst Mf q t x
  have hCS : 2 * ρ * iE ≤ ρ ^ 2 * NE + N := by
    have h := two_inner0S_le g x (2 + q) (ρ • Err q t x) (Aq x)
    rw [inner0S_smul_left, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul] at h
    simpa only [mul_assoc] using h
  exact surfaceFlow_towerU_step_estimate q ρ N N1 iE iL NE R U KE KR hρ hNn hUq hU0 hCS
    (hKE t htJ x) (hKR t htJ x)

end Helpers

section Frozen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {T : ℝ} {hT : 0 < T}

omit [NeZero (Module.finrank ℝ E)] in
theorem surfaceFlow_tracelessHess_derivative_decay (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hscal : ∀ x, 0 < S.scalar 0 x) (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hfeq : ∀ t ∈ Ioo 0 T, ∀ x,
      ΔG (S.metric t) (f t) x = S.scalar t x - 1 / (flowExtinctionTime S - t))
    {a : ℝ → ℝ} (hft : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => f s x)
      (S.scalar t x + f t x / (flowExtinctionTime S - t) + a t) t)
    (Mf : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x)
    {t₀ C₀ c : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) (hc : 0 < c)
    (hdecay : ∀ t ∈ Ico t₀ T, ∀ x,
      (flowExtinctionTime S - t) ^ 2 * normSq0S (S.metric t) x 2 (Mf t x) ≤
        C₀ * (flowExtinctionTime S - t) ^ c)
    (hshi : ∀ q : ℕ, ∃ B : ℝ, ∀ t ∈ Ico t₀ T, ∀ x,
      normSq0S (S.metric t) x (4 + q)
          (iterCov (S.metric t) 4 (metricRm04 (S.metric t)) q x) ≤
        B * (flowExtinctionTime S - t) ^ (-(2 + q : ℝ))) :
    ∀ q : ℕ, ∃ C γ : ℝ, 0 < γ ∧ ∀ t ∈ Ico t₀ T, ∀ x,
      (flowExtinctionTime S - t) ^ (2 + q) *
          normSq0S (S.metric t) x (2 + q) (iterCov (S.metric t) 2 (Mf t) q x) ≤
        C * (flowExtinctionTime S - t) ^ γ := by
  classical
  rcases isEmpty_or_nonempty M with hM0 | hM0
  · intro q
    exact ⟨0, c, hc, fun _ _ x => (IsEmpty.false x).elim⟩
  set Tst := flowExtinctionTime S with hTst
  have hTT : T ≤ Tst := surfaceFlow_le_extinctionTime hT S hS hdim hscal
  have hJ : ∀ t ∈ Ico t₀ T, 0 < Tst - t := fun t ht => by linarith [ht.2]
  have hρJ : ∀ t ∈ Ico t₀ T, 0 ≤ 2 * (Tst - t) := fun t ht => by linarith [hJ t ht]
  have hU0 := towerCtl_nonneg S Tst Mf
  have hUm := towerCtl_mono S Tst Mf
  have hM2 : IterCovCtl (fun t => S.metric t) (fun t => 2 * (Tst - t)) (Ico t₀ T)
      (towerCtl S Tst Mf) 2 0 Mf := by
    intro p
    refine ⟨1, fun t ht x => ?_⟩
    rw [one_mul, Nat.zero_add]
    exact towerU_le_towerCtl S Mf p (by linarith [hJ t ht]) x
  set e₀ : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 := fun t => (1 / (Tst - t)) • Mf t -
    (2 : ℝ) • TensorField.Coordinates.tensor0SFieldSmulByFun (∞ : WithTop ℕ∞) (S.scalar t) (scalarSmoothOfSolution S t)
      (Mf t) with he₀
  have hR := IterCovCtl.scalarField_ctl hdim S hJ hshi
  have he0 : IterCovCtl (fun t => S.metric t) (fun t => 2 * (Tst - t)) (Ico t₀ T)
      (towerCtl S Tst Mf) 4 0 e₀ := by
    have h1 := hM2.timeSmul hρJ hU0 (fun t => 1 / (Tst - t)) (L := 2) (fun t ht => by
      have hτ := hJ t ht
      rw [abs_of_pos (one_div_pos.mpr hτ)]
      field_simp
      rfl)
    have h2 := (hR.smulByFun hρJ hU0 hUm (fun t => S.scalar t)
      (fun t => scalarSmoothOfSolution S t) hM2).smul 2
    exact h1.sub hρJ h2
  have h0 : ∀ t ∈ Ioo 0 T, ∀ x (v : Fin 2 → TangentSpace I x),
      HasDerivAt (fun s => Mf s x v) ((lapField (S.metric t) 2 (Mf t) + e₀ t) x v) t := by
    intro t ht x v
    refine (surfaceFlow_tracelessHess_tensor_evolution hdim S hS hscal f hf hfeq hft Mf hM t ht
      x v).congr_deriv ?_
    have hl : lapField (S.metric t) 2 (Mf t) x =
        roughLap0STensor (S.metric t) (iterCov (S.metric t) 2 (Mf t) 2 x) := by
      rw [lapField, metricTraceFirstTwoField_apply]; rfl
    rw [ContMDiffSection.coe_add, Pi.add_apply, add_apply, hl, he₀]
    simp only [ContMDiffSection.coe_sub, ContMDiffSection.coe_smul, Pi.sub_apply, Pi.smul_apply,
      TensorField.Tensor0SSpace.sub_apply, TensorField.Tensor0SSpace.smul_apply, TensorField.Coordinates.tensor0SField_smulByFun_apply,
      smul_eq_mul]
    ring
  have hreg := tracelessHess_iterCov_apply_contMDiffOn S hS f hf Mf hM
  have hD := flow_iterCov_hasDerivAt hdim S hS Mf e₀ hreg h0
  have hE := IterCovCtl.errField_ctl hdim hJ hshi hU0 hUm hM2 he0
  choose KE hKE using fun q => hE q 0
  obtain ⟨KR, hKR⟩ := hR 0
  have hKR' : ∀ t ∈ Ico t₀ T, ∀ x, (2 * (Tst - t)) ^ 2 * S.scalar t x ^ 2 ≤ KR := by
    intro t ht x
    have h := hKR t ht x
    change (2 * (Tst - t)) ^ (2 + 0) * normSq0S (S.metric t) x 0
      (TensorField.Coordinates.Field.Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) (S.scalar t) (scalarSmoothOfSolution S t)
        x) ≤ KR * 1 at h
    rw [normSq0S_fromScalarField, mul_one] at h
    exact h
  have htower : ∀ q, ∀ t ∈ Ioo t₀ T, ∀ x, ∃ d : ℝ,
      HasDerivAt (fun s => towerU S Tst Mf q s x) d t ∧
        d ≤ laplacianAt (flowG S) t (towerU S Tst Mf q t) x +
          (-2 * towerU S Tst Mf (q + 1) t x +
            (fun q : ℕ => (2 + (q : ℝ)) * (1 + |KR|) + 1 + |KE q|) q *
              ∑ j ∈ Finset.range (q + 1), towerU S Tst Mf j t x) / (2 * (Tst - t)) :=
    fun q t ht x => surfaceFlow_towerU_step hdim S hS hTT Mf (errField S Mf e₀) hD q
      (fun t ht x => hKE q t ht x) hKR' ht ht₀.1 x
  have hu : ∀ q, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => towerU S Tst Mf q p.1 p.2) (Ioo 0 T ×ˢ univ) := fun q =>
    ((contMDiffOn_const.mul (contMDiffOn_const.sub contMDiffOn_fst)).pow (2 + q)).mul
      (tracelessHess_iterCov_normSq_contMDiffOn S hS f hf Mf hM q)
  have hnonneg : ∀ q, ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ towerU S Tst Mf q t x := fun q t ht x => by
    simpa only [towerU] using
      mul_nonneg (pow_nonneg (by linarith [ht.2]) _) (normSq0S_nonneg _ _ _ _)
  have hinit : ∃ K : ℝ, ∀ t ∈ Ico t₀ T, ∀ x, towerU S Tst Mf 0 t x ≤ K * (Tst - t) ^ c := by
    refine ⟨4 * C₀, fun t ht x => ?_⟩
    have h := hdecay t ht x
    change (2 * (Tst - t)) ^ 2 * normSq0S (S.metric t) x 2 (Mf t x) ≤ _
    calc (2 * (Tst - t)) ^ 2 * normSq0S (S.metric t) x 2 (Mf t x)
        = 4 * ((Tst - t) ^ 2 * normSq0S (S.metric t) x 2 (Mf t x)) := by ring
      _ ≤ 4 * (C₀ * (Tst - t) ^ c) := by linarith
      _ = 4 * C₀ * (Tst - t) ^ c := by ring
  have hdec := DifferentialGeometry.Analysis.Parabolic.heat_tower_decay (flowG S) hTT hc.le ht₀
    (towerU S Tst Mf) hu hnonneg _ htower hinit
  intro q
  obtain ⟨K, hK⟩ := hdec q
  refine ⟨K / 2 ^ (2 + q), c, hc, fun t ht x => ?_⟩
  have h := hK t ht x
  have h2 : (0 : ℝ) < 2 ^ (2 + q) := by positivity
  have e : towerU S Tst Mf q t x = 2 ^ (2 + q) * ((Tst - t) ^ (2 + q) *
      normSq0S (S.metric t) x (2 + q) (iterCov (S.metric t) 2 (Mf t) q x)) := by
    rw [towerU, mul_pow]; ring
  rw [e] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  linarith

end Frozen

end DifferentialGeometry.Geometry
