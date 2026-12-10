module

public import DifferentialGeometry.Analysis.Heat.Kernel.Basic
public import DifferentialGeometry.Analysis.Heat.Kernel.Semigroup
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ScalarPath
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Field.Basic
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.AddGroupWithTop
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Commute
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Module.Convex
import all Mathlib.Analysis.Normed.Module.RCLike.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.ENat.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.SmoothApprox
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import all Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
import all Mathlib.MeasureTheory.Measure.OpenPos
import all Mathlib.Order.Defs.Prop
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Module.PerfectSpace
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Metrizable.Urysohn
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Analysis.Heat.Kernel
open Spectral Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev (tensorComponentEuclideanChart)
open Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth)
open Set
open scoped _root_.Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [CompactSpace M]
local notation "EuclN" => EuclideanSpace Real (Fin (Module.finrank Real E))

private theorem heatKernel_pair_jet_uniform (g : SmoothRiemannianMetric I M)
    (α β : M) (N : Nat) {K L : Set EuclN} (hK : IsCompact K) (hL : IsCompact L)
    (hKsub : K ⊆ chartTargetEuclid (I := I) α)
    (hLsub : L ⊆ chartTargetEuclid (I := I) β) :
    ∃ (C : Real) (p : Nat), 0 ≤ C ∧ ∀ m : Nat, m ≤ N →
      ∀ (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0) z, z ∈ K ×ˢ L →
        ‖iteratedFDerivWithin Real m
          (fun q : EuclN × EuclN =>
            tensorComponentEuclideanChart g 0 0 (eigenvectorSmooth g 0 0 i)
              α Fin.elim0 Fin.elim0 q.1 *
            tensorComponentEuclideanChart g 0 0 (eigenvectorSmooth g 0 0 i)
              β Fin.elim0 Fin.elim0 q.2)
          (chartTargetEuclid (I := I) α ×ˢ chartTargetEuclid (I := I) β) z‖ ≤
          C * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i) ^ p := by
  obtain ⟨Cα, pα, hCα, hα⟩ := scalar_jet_uniform g α N hK hKsub
  obtain ⟨Cβ, pβ, hCβ, hβ⟩ := scalar_jet_uniform g β N hL hLsub
  let Oα := chartTargetEuclid (I := I) α
  let Oβ := chartTargetEuclid (I := I) β
  have hOα : IsOpen Oα := chartTargetEuclid_isOpen α
  have hOβ : IsOpen Oβ := chartTargetEuclid_isOpen β
  let ψα := fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0 =>
    tensorComponentEuclideanChart g 0 0 (eigenvectorSmooth g 0 0 i) α Fin.elim0 Fin.elim0
  let ψβ := fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0 =>
    tensorComponentEuclideanChart g 0 0 (eigenvectorSmooth g 0 0 i) β Fin.elim0 Fin.elim0
  have hψα (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0) : ContDiffOn Real ∞ (ψα i) Oα :=
    Sobolev.rawPullR_contDiffOn g 0 0 (eigenvectorSmooth g 0 0 i) α Fin.elim0 Fin.elim0
  have hψβ (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0) : ContDiffOn Real ∞ (ψβ i) Oβ :=
    Sobolev.rawPullR_contDiffOn g 0 0 (eigenvectorSmooth g 0 0 i) β Fin.elim0 Fin.elim0
  refine ⟨2 ^ N * Cα * Cβ, pα + pβ, by positivity, ?_⟩
  intro m hm i z hz
  have hzO : z ∈ Oα ×ˢ Oβ := ⟨hKsub hz.1, hLsub hz.2⟩
  have hfst : ContDiffOn Real ∞ (fun q : EuclN × EuclN => ψα i q.1) (Oα ×ˢ Oβ) :=
    (hψα i).comp contDiffOn_fst (fun q hq => hq.1)
  have hsnd : ContDiffOn Real ∞ (fun q : EuclN × EuclN => ψβ i q.2) (Oα ×ˢ Oβ) :=
    (hψβ i).comp contDiffOn_snd (fun q hq => hq.2)
  have hleft (j : Nat) (hj : j ≤ N) :
      ‖iteratedFDerivWithin Real j (fun q : EuclN × EuclN => ψα i q.1) (Oα ×ˢ Oβ) z‖ ≤
        Cα * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i) ^ pα := by
    let F : (EuclN × EuclN) →L[Real] EuclN := ContinuousLinearMap.fst Real EuclN EuclN
    have hpre : IsOpen (F ⁻¹' Oα) := hOα.preimage F.continuous
    have heq := F.iteratedFDerivWithin_comp_right (hψα i) hOα.uniqueDiffOn
      hpre.uniqueDiffOn hzO.1 (i := j) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen j (hOα.prod hOβ) hzO]
    rw [iteratedFDerivWithin_of_isOpen j hpre hzO.1] at heq
    change iteratedFDeriv Real j (fun q : EuclN × EuclN => ψα i q.1) z = _ at heq
    rw [heq]
    refine ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_).trans
      (hα j hj i z.1 hz.1)
    have hprod : (∏ _j : Fin j, ‖F‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg F) (fun _ _ => ContinuousLinearMap.norm_fst_le ..)
    exact mul_le_of_le_one_right (norm_nonneg _) hprod
  have hright (j : Nat) (hj : j ≤ N) :
      ‖iteratedFDerivWithin Real j (fun q : EuclN × EuclN => ψβ i q.2) (Oα ×ˢ Oβ) z‖ ≤
        Cβ * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i) ^ pβ := by
    let F : (EuclN × EuclN) →L[Real] EuclN := ContinuousLinearMap.snd Real EuclN EuclN
    have hpre : IsOpen (F ⁻¹' Oβ) := hOβ.preimage F.continuous
    have heq := F.iteratedFDerivWithin_comp_right (hψβ i) hOβ.uniqueDiffOn
      hpre.uniqueDiffOn hzO.2 (i := j) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen j (hOα.prod hOβ) hzO]
    rw [iteratedFDerivWithin_of_isOpen j hpre hzO.2] at heq
    change iteratedFDeriv Real j (fun q : EuclN × EuclN => ψβ i q.2) z = _ at heq
    rw [heq]
    refine ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_).trans
      (hβ j hj i z.2 hz.2)
    have hprod : (∏ _j : Fin j, ‖F‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg F) (fun _ _ => ContinuousLinearMap.norm_snd_le ..)
    exact mul_le_of_le_one_right (norm_nonneg _) hprod
  have hbase : 0 ≤ 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i := by
    linarith [tensor_lambda_nonneg (I := I) (M := M) i]
  have hle := norm_iteratedFDerivWithin_mul_le hfst hsnd (hOα.prod hOβ).uniqueDiffOn hzO
    (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
  refine hle.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : Real) *
        ((Cα * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i) ^ pα) *
          (Cβ * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i) ^ pβ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hprod := mul_le_mul (hleft j (hjm.trans hm))
        (hright (m - j) ((Nat.sub_le m j).trans hm))
        (norm_nonneg _) (mul_nonneg hCα (pow_nonneg hbase _))
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod
        (Nat.cast_nonneg (m.choose j))
    _ = 2 ^ m * (Cα * Cβ) * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i) ^ (pα + pβ) := by
      rw [← Finset.sum_mul]
      have hsum : (∑ j ∈ Finset.range (m + 1), (m.choose j : Real)) = 2 ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [hsum, pow_add]
      ring
    _ ≤ _ := by
      simp only [mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : Real) ≤ 2) hm)
        (mul_nonneg hCα (mul_nonneg hCβ (pow_nonneg hbase _)))

private theorem heatKernel_time_deriv_majorant (g : SmoothRiemannianMetric I M)
    {a : Real} (ha : 0 < a) (j m : Nat) :
    ∃ C : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0 → Real, Summable C ∧ ∀ i t, a ≤ t →
      Tensor.SobolevScale.tensorSobolevWeight i (m : Real) *
        (iteratedDeriv j (fun s => Real.exp (-Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i * s)) t) ^ 2 ≤ C i := by
  have hsum := summable_weighted_heat_trace (scalar_eigen_tail g)
    (m + 2 * j : Nat) (by positivity) ha
  refine ⟨fun i => Tensor.SobolevScale.tensorSobolevWeight i (m + 2 * j : Nat) *
    Real.exp (-(2 * Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i * a)), hsum, ?_⟩
  intro i t hat
  have hnonneg := tensor_lambda_nonneg (I := I) (M := M) i
  have hbase : 0 ≤ 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i := by linarith
  have hpow : ((-Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i) ^ j) ^ 2 =
      Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i ^ (2 * j) := by
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul, neg_sq, ← pow_mul]
  have hexp : (Real.exp (-Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i * t)) ^ 2 =
      Real.exp (-(2 * Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i * t)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [iteratedDeriv_exp_const_mul]
  dsimp only
  rw [mul_pow, hpow, hexp]
  have hpower : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i ^ (2 * j) ≤
      (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i) ^ (2 * j) :=
    pow_le_pow_left₀ hnonneg (by linarith) _
  have htime : Real.exp (-(2 * Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i * t)) ≤
      Real.exp (-(2 * Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i * a)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  simp only [Tensor.SobolevScale.tensorSobolevWeight, Real.rpow_natCast]
  calc
    _ ≤ (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i) ^ m *
        ((1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i) ^ (2 * j) *
          Real.exp (-(2 * Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i * a))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hpower htime (Real.exp_pos _).le (pow_nonneg hbase _))
        (pow_nonneg hbase _)
    _ = _ := by rw [← mul_assoc, ← pow_add]

private theorem heatKernel_chart_contDiffOn (g : SmoothRiemannianMetric I M)
    {a b : Real} (ha : 0 < a) (hab : a < b) (α β : M) (N : Nat)
    {K L : Set EuclN} (hK : IsCompact K) (hL : IsCompact L)
    (hKuniq : UniqueDiffOn Real K) (hLuniq : UniqueDiffOn Real L)
    (hKconv : Convex Real K) (hLconv : Convex Real L)
    (hKne : K.Nonempty) (hLne : L.Nonempty)
    (hKsub : K ⊆ chartTargetEuclid (I := I) α)
    (hLsub : L ⊆ chartTargetEuclid (I := I) β) :
    ContDiffOn Real (N : Nat)
      (fun q : Real × (EuclN × EuclN) =>
        ∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0,
          Real.exp (-Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i * q.1) *
            (tensorComponentEuclideanChart g 0 0 (eigenvectorSmooth g 0 0 i)
              α Fin.elim0 Fin.elim0 q.2.1 *
            tensorComponentEuclideanChart g 0 0 (eigenvectorSmooth g 0 0 i)
              β Fin.elim0 Fin.elim0 q.2.2))
      (Icc a b ×ˢ (K ×ˢ L)) := by
  let Oα := chartTargetEuclid (I := I) α
  let Oβ := chartTargetEuclid (I := I) β
  let ψ := fun (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0) (z : EuclN × EuclN) =>
    tensorComponentEuclideanChart g 0 0 (eigenvectorSmooth g 0 0 i)
      α Fin.elim0 Fin.elim0 z.1 *
    tensorComponentEuclideanChart g 0 0 (eigenvectorSmooth g 0 0 i)
      β Fin.elim0 Fin.elim0 z.2
  let c := fun (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0) (t : Real) => Real.exp (-Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i * t)
  have hψ (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0) : ContDiffOn Real ∞ (ψ i) (Oα ×ˢ Oβ) :=
    ((Sobolev.rawPullR_contDiffOn g 0 0 (eigenvectorSmooth g 0 0 i)
      α Fin.elim0 Fin.elim0).comp contDiffOn_fst Set.mapsTo_fst_prod).mul
      ((Sobolev.rawPullR_contDiffOn g 0 0 (eigenvectorSmooth g 0 0 i)
        β Fin.elim0 Fin.elim0).comp contDiffOn_snd (fun z hz => hz.2))
  have hc (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0) : ContDiff Real ∞ (c i) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  obtain ⟨Csp, pSp, hCsp, hsp⟩ := heatKernel_pair_jet_uniform g α β N hK hL hKsub hLsub
  have hmajor (k : Nat) : ∃ v : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0 → Real, k ≤ N → Summable v ∧
      ∀ i q, q ∈ Icc a b ×ˢ (K ×ˢ L) →
        ‖iteratedFDerivWithin Real k
          (fun z : Real × (EuclN × EuclN) => c i z.1 * ψ i z.2)
          (Icc a b ×ˢ (K ×ˢ L)) q‖ ≤ v i := by
    by_cases hk : k ≤ N
    · obtain ⟨v, hv, hbound⟩ := prodMode_majorant g (scalar_eigen_tail g) hab k c
        isOpen_univ (subset_univ _) (fun i => (hc i).contDiffOn.of_le (by exact_mod_cast le_top))
        (fun j _ m => by
          obtain ⟨C, hC, hbound⟩ := heatKernel_time_deriv_majorant g ha j m
          exact ⟨C, hC, fun i t ht => hbound i t ht.1⟩)
        ψ ((chartTargetEuclid_isOpen α).prod (chartTargetEuclid_isOpen β)) hψ
        (hKuniq.prod hLuniq) (prod_mono hKsub hLsub) Csp pSp hCsp
        (fun m hm i z hz => hsp m (hm.trans hk) i z hz)
      exact ⟨v, fun _ => ⟨hv, hbound⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose v hv using hmajor
  have hmode (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0) :
      ContDiffOn Real (N : Nat) (fun z : Real × (EuclN × EuclN) => c i z.1 * ψ i z.2)
        (Icc a b ×ˢ (K ×ˢ L)) := by
    exact ((hc i).contDiffOn.comp contDiffOn_fst (mapsTo_univ _ _)).mul
      ((hψ i).comp contDiffOn_snd (fun z hz => by exact ⟨hKsub hz.2.1, hLsub hz.2.2⟩)) |>.of_le
        (by exact_mod_cast le_top)
  obtain ⟨x, hx⟩ := hKne
  obtain ⟨y, hy⟩ := hLne
  have hpoint : (a, (x, y)) ∈ Icc a b ×ˢ (K ×ˢ L) := ⟨⟨le_rfl, hab.le⟩, hx, hy⟩
  exact DifferentialGeometry.Analysis.contDiffOn_tsum
    ((uniqueDiffOn_Icc hab).prod (hKuniq.prod hLuniq))
    (convex_Icc a b |>.prod (hKconv.prod hLconv)) hmode
    (fun k hk => (hv k (by exact_mod_cast hk)).1)
    (fun k i q hq hk => (hv k (by exact_mod_cast hk)).2 i q hq)
    hpoint

theorem contMDiffOn_heatKernel (g : SmoothRiemannianMetric I M) :
    ContMDiffOn (𝓘(Real, Real).prod (I.prod I)) 𝓘(Real, Real) ∞
      (fun q : Real × (M × M) => heatKernel g q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  rw [contMDiffOn_infty]
  intro N q hq
  have ht : 0 < q.1 := hq.1
  let α := q.2.1
  let β := q.2.2
  let x : EuclN := toEuclidean (E := E) (extChartAt I α α)
  let y : EuclN := toEuclidean (E := E) (extChartAt I β β)
  have hxO : x ∈ chartTargetEuclid (I := I) α :=
    Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid α (mem_chart_source H α)
  have hyO : y ∈ chartTargetEuclid (I := I) β :=
    Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid β (mem_chart_source H β)
  obtain ⟨rx, hrx, hxball⟩ := Metric.isOpen_iff.mp (chartTargetEuclid_isOpen (I := I) α) x hxO
  obtain ⟨ry, hry, hyball⟩ := Metric.isOpen_iff.mp (chartTargetEuclid_isOpen (I := I) β) y hyO
  let K := Metric.closedBall x (rx / 2)
  let L := Metric.closedBall y (ry / 2)
  have hKsub : K ⊆ chartTargetEuclid (I := I) α := by
    intro z hz
    apply hxball
    rw [Metric.mem_ball]
    have h := Metric.mem_closedBall.mp hz
    linarith
  have hLsub : L ⊆ chartTargetEuclid (I := I) β := by
    intro z hz
    apply hyball
    rw [Metric.mem_ball]
    have h := Metric.mem_closedBall.mp hz
    linarith
  have hKint : (interior K).Nonempty := by
    rw [show interior K = Metric.ball x (rx / 2) by
      exact interior_closedBall x (ne_of_gt (half_pos hrx))]
    exact ⟨x, Metric.mem_ball_self (half_pos hrx)⟩
  have hLint : (interior L).Nonempty := by
    rw [show interior L = Metric.ball y (ry / 2) by
      exact interior_closedBall y (ne_of_gt (half_pos hry))]
    exact ⟨y, Metric.mem_ball_self (half_pos hry)⟩
  have hab : q.1 / 2 < q.1 + 1 := by linarith
  let G : Real × (EuclN × EuclN) → Real := fun z =>
    ∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0, Real.exp (-Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i * z.1) *
      (tensorComponentEuclideanChart g 0 0 (eigenvectorSmooth g 0 0 i)
        α Fin.elim0 Fin.elim0 z.2.1 *
      tensorComponentEuclideanChart g 0 0 (eigenvectorSmooth g 0 0 i)
        β Fin.elim0 Fin.elim0 z.2.2)
  have hG : ContDiffOn Real (N : Nat) G (Icc (q.1 / 2) (q.1 + 1) ×ˢ (K ×ˢ L)) :=
    heatKernel_chart_contDiffOn g (half_pos ht) hab α β N
      (isCompact_closedBall x (rx / 2)) (isCompact_closedBall y (ry / 2))
      (uniqueDiffOn_convex (convex_closedBall x (rx / 2)) hKint)
      (uniqueDiffOn_convex (convex_closedBall y (ry / 2)) hLint)
      (convex_closedBall x (rx / 2)) (convex_closedBall y (ry / 2))
      ⟨x, Metric.mem_closedBall_self (half_pos hrx).le⟩
      ⟨y, Metric.mem_closedBall_self (half_pos hry).le⟩ hKsub hLsub
  have hGa : ContDiffAt Real (N : Nat) G (q.1, (x, y)) :=
    hG.contDiffAt (prod_mem_nhds
      (Icc_mem_nhds (half_lt_self ht) (by linarith : q.1 < q.1 + 1))
      (prod_mem_nhds (Metric.closedBall_mem_nhds x (half_pos hrx))
        (Metric.closedBall_mem_nhds y (half_pos hry))))
  let F : Real × (M × M) → Real × (EuclN × EuclN) := fun z =>
    (z.1, (toEuclidean (E := E) (extChartAt I α z.2.1),
      toEuclidean (E := E) (extChartAt I β z.2.2)))
  have hα : ContMDiffAt I 𝓘(Real, EuclN) ∞
      (fun z => toEuclidean (E := E) (extChartAt I α z)) α :=
    (toEuclidean (E := E)).toContinuousLinearMap.contMDiff.contMDiffAt.comp α
      (contMDiffAt_extChartAt (I := I))
  have hβ : ContMDiffAt I 𝓘(Real, EuclN) ∞
      (fun z => toEuclidean (E := E) (extChartAt I β z)) β :=
    (toEuclidean (E := E)).toContinuousLinearMap.contMDiff.contMDiffAt.comp β
      (contMDiffAt_extChartAt (I := I))
  have hF : ContMDiffAt (𝓘(Real, Real).prod (I.prod I))
      𝓘(Real, Real × (EuclN × EuclN)) (N : Nat) F q :=
    (contMDiffAt_fst.prodMk_space
      ((hα.comp q contMDiffAt_snd.fst).prodMk_space
        (hβ.comp q contMDiffAt_snd.snd))).of_le (by exact_mod_cast le_top)
  have hcomp : ContMDiffAt (𝓘(Real, Real).prod (I.prod I)) 𝓘(Real, Real) (N : Nat) (G ∘ F) q :=
    hGa.comp_contMDiffAt (f := F) (x := q) hF
  have hEq : (fun z : Real × (M × M) => heatKernel g z.1 z.2.1 z.2.2) =ᶠ[𝓝 q] G ∘ F := by
    have hnx := (continuous_snd.fst.tendsto q)
      ((chartAt H α).open_source.mem_nhds (mem_chart_source H α))
    have hny := (continuous_snd.snd.tendsto q)
      ((chartAt H β).open_source.mem_nhds (mem_chart_source H β))
    filter_upwards [hnx, hny] with z hx hy
    have hchart (γ w : M) (hw : w ∈ (chartAt H γ).source) (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0) :
        tensorComponentEuclideanChart g 0 0 (eigenvectorSmooth g 0 0 i) γ Fin.elim0 Fin.elim0
          (toEuclidean (E := E) (extChartAt I γ w)) = (Scalar.scalarEigenFunction g i).toFun w := by
      have h := scalarMode_eq g (fun _ _ => 1) γ i (t := 0)
        (Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid γ hw)
      dsimp only [scalarMode, one_mul] at h
      rw [Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.symm_toEuclidean_symm_toEuclidean_extChartAt γ hw] at h
      simpa only [one_mul, Scalar.scalarEigenFunction] using h
    change (∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0,
      Real.exp (-Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i * z.1) * (Scalar.scalarEigenFunction g i).toFun z.2.1 *
        (Scalar.scalarEigenFunction g i).toFun z.2.2) = _
    dsimp only [Function.comp_apply, G, F]
    apply tsum_congr
    intro i
    rw [hchart α z.2.1 hx i, hchart β z.2.2 hy i]
    ring
  exact (hcomp.congr_of_eventuallyEq hEq).contMDiffWithinAt

end DifferentialGeometry.Analysis.Heat.Kernel

end

end

section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Analysis.Heat.Kernel
open MeasureTheory Set
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection (leviCivitaConnection)
open DifferentialGeometry.Geometry.Operator.Family (laplacianAt)
open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open DifferentialGeometry.Geometry.Metric.Family (stationaryMetricFamily)
open scoped _root_.Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem exists_heatKernel_eq_scalarHeatFlow (g : SmoothRiemannianMetric I M)
    {a : Real} (ha : 0 < a) (y : M) :
    ∃ u₀ : Lp Real 2 (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g),
      ∀ t : Real, a < t → ∀ x : M,
        heatKernel g t x y = scalarHeatFlow g u₀ (t - a) x := by
  let : IsFiniteMeasure (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) :=
    Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hcont : Continuous (fun z : M => heatKernel g a z y) :=
    (continuousOn_heatKernel g).comp_continuous
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      (fun z => ⟨ha, Set.mem_univ _⟩)
  have hmem : MemLp (fun z : M => heatKernel g a z y) 2
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) :=
    hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hmem.toLp _, ?_⟩
  intro t hat x
  have hta : 0 < t - a := sub_pos.mpr hat
  calc
    _ = ∫ z, heatKernel g (t - a) x z * heatKernel g a z y
        ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g := by
      rw [heatKernel_convolution g ha hta, sub_add_cancel]
    _ = ∫ z, heatKernel g (t - a) x z * hmem.toLp _ z
        ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g := by
      apply integral_congr_ae
      filter_upwards [hmem.coeFn_toLp] with z hz
      rw [hz]
    _ = _ := integral_heatKernel_mul_eq_scalarHeatFlow g (hmem.toLp _) hta x

theorem contMDiffOn_heatKernel_left (g : SmoothRiemannianMetric I M) (y : M) :
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : Real × M => heatKernel g q.1 q.2 y) (Ioi 0 ×ˢ univ) := by
  exact (contMDiffOn_heatKernel g).comp
    (contMDiff_fst.prodMk (contMDiff_snd.prodMk contMDiff_const)).contMDiffOn
    (fun q hq => ⟨hq.1, mem_univ _⟩)

theorem heatKernel_left_contMDiff (g : SmoothRiemannianMetric I M)
    {t : Real} (ht : 0 < t) (y : M) :
    ContMDiff I 𝓘(Real, Real) ∞ (fun x => heatKernel g t x y) := by
  have h := (contMDiffOn_heatKernel_left g y).comp (s := univ)
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun x _ => ⟨ht, mem_univ _⟩)
  exact contMDiffOn_univ.mp h

theorem heatKernel_right_contMDiff (g : SmoothRiemannianMetric I M)
    {t : Real} (ht : 0 < t) (x : M) :
    ContMDiff I 𝓘(Real, Real) ∞ (fun y => heatKernel g t x y) := by
  simpa only [heatKernel_symm g t x] using heatKernel_left_contMDiff g ht x

theorem heatKernel_hasDerivAt (g : SmoothRiemannianMetric I M)
    {t : Real} (ht : 0 < t) (x y : M) :
    HasDerivAt (fun s => heatKernel g s x y)
      (laplacian (leviCivitaConnection g) g (fun z => heatKernel g t z y) x) t := by
  obtain ⟨u₀, heq⟩ := exists_heatKernel_eq_scalarHeatFlow g (half_pos ht) y
  have hab : t / 4 < t + 1 := by linarith
  have hu := scalarHeatFlow_isHeatOnStationary g u₀ hab (by linarith : 0 < t / 4)
  have ht' : t - t / 2 ∈
      (RealTimeInterval.closed (t / 4) (t + 1) hab.le).regular := by
    change t / 4 < t - t / 2 ∧ t - t / 2 < t + 1
    constructor <;> linarith
  have hderiv := (hu.equation (t - t / 2) ht' x).comp t
    ((hasDerivAt_id t).sub_const (t / 2))
  have hEq : (fun s => heatKernel g s x y) =ᶠ[𝓝 t]
      (fun s => scalarHeatFlow g u₀ (s - t / 2) x) := by
    filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with s hs
    exact heq s hs x
  have hfun : (fun z => heatKernel g t z y) = scalarHeatFlow g u₀ (t - t / 2) :=
    funext (heq t (half_lt_self ht))
  rw [hfun]
  simpa only [mul_one, zero_mul, add_zero, laplacianAt, stationaryMetricFamily] using hderiv.congr_of_eventuallyEq hEq

theorem heatKernel_isHeatOnStationary (g : SmoothRiemannianMetric I M)
    (D : RealTimeInterval) (hD : D.carrier ⊆ Ioi 0) (y : M) :
    Parabolic.IsHeatOnStationary D g (fun t x => heatKernel g t x y) where
  jointSmooth := (contMDiffOn_heatKernel_left g y).mono
    (_root_.Set.prod_mono (D.regular_subset.trans hD) Subset.rfl)
  jointCont := (contMDiffOn_heatKernel_left g y).continuousOn.mono
    (_root_.Set.prod_mono hD Subset.rfl)
  sliceSmooth t ht := heatKernel_left_contMDiff g (hD ht) y
  equation t ht x := by
    simpa only [zero_mul, add_zero, laplacianAt, stationaryMetricFamily] using
      heatKernel_hasDerivAt g (hD (D.regular_subset ht)) x y

end DifferentialGeometry.Analysis.Heat.Kernel

end

end

section

noncomputable section

namespace DifferentialGeometry.Analysis.Heat.Kernel

open MeasureTheory Set
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open DifferentialGeometry.Analysis.Elliptic.Regularity (SmoothScalar)
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain (smoothToLp)
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem heatKernel_nonneg (g : SmoothRiemannianMetric I M)
    {t : Real} (ht : 0 < t) (x y : M) : 0 ≤ heatKernel g t x y := by
  classical
  let μ := Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g
  let : μ.IsOpenPosMeasure := Integration.Measure.Riemannian.riemannianVolumeMeasure_isOpenPosMeasure g
  have hK : Continuous (fun z => heatKernel g t x z) :=
    (continuousOn_heatKernel g).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun z => ⟨ht, mem_univ _⟩)
  by_contra hn
  have hneg : heatKernel g t x y < 0 := lt_of_not_ge hn
  have hU : {z | heatKernel g t x z < 0} ∈ 𝓝 y :=
    hK.continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg)
  obtain ⟨f, _, hf⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) y).mem_iff.mp hU
  let u : SmoothScalar g := ⟨f, f.contMDiff⟩
  have hu := scalarHeatFlow_smoothInitial_nonneg g u ht.le
    (fun z => f.nonneg (x := z)) t ⟨ht.le, le_rfl⟩ x
  have heq : (∫ z, heatKernel g t x z * f z ∂μ) =
      scalarHeatFlow g (smoothToLp g u) t x := by
    rw [← integral_heatKernel_mul_eq_scalarHeatFlow g (smoothToLp g u) ht x]
    apply integral_congr_ae
    filter_upwards [u.memLp_two.coeFn_toLp] with z hz
    rw [DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.smoothToLp_apply]
    exact congrArg (heatKernel g t x z * ·) hz.symm
  have hF : Continuous (fun z => -(heatKernel g t x z * f z)) :=
    (hK.mul f.contMDiff.continuous).neg
  have hFint : Integrable (fun z => -(heatKernel g t x z * f z)) μ :=
    DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      g hF (HasCompactSupport.of_compactSpace _)
  have hFnonneg : 0 ≤ (fun z => -(heatKernel g t x z * f z)) := by
    intro z
    change 0 ≤ -(heatKernel g t x z * f z)
    by_cases hz : z ∈ tsupport f
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hf hz).le f.nonneg)
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, neg_zero]
  have hFy : -(heatKernel g t x y * f y) ≠ 0 := by
    rw [f.eq_one, mul_one]
    exact neg_ne_zero.mpr hneg.ne
  have hpos := integral_pos_of_integrable_nonneg_ne_zero hF hFint hFnonneg hFy
  rw [integral_neg, heq] at hpos
  linarith

theorem integral_heatKernel (g : SmoothRiemannianMetric I M)
    {t : Real} (ht : 0 < t) (x : M) :
    (∫ y, heatKernel g t x y ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) = 1 := by
  let u : SmoothScalar g := ⟨fun _ => 1, contMDiff_const⟩
  have hv : Parabolic.IsHeatOnStationary
      (Analysis.TimeInterval.RealTimeInterval.closed 0 t ht.le) g (fun _ _ => 1) := by
    refine ⟨contMDiffOn_const, continuousOn_const, fun _ _ => contMDiff_const, ?_⟩
    intro s hs y
    simpa only [DifferentialGeometry.Geometry.Operator.Family.laplacianAt, DifferentialGeometry.Geometry.Metric.Family.stationaryMetricFamily,
      Geometry.Operator.laplacian_const, mul_one, add_zero] using
      hasDerivAt_const s (1 : Real)
  have hconst := scalarHeatFlow_smoothInitial_unique g u ht.le (fun _ _ => 1) hv
    (fun _ => rfl) t ⟨ht.le, le_rfl⟩ x
  rw [hconst]
  calc
    _ = ∫ y, heatKernel g t x y * smoothToLp g u y
        ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g := by
      apply integral_congr_ae
      filter_upwards [u.memLp_two.coeFn_toLp] with y hy
      rw [DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.smoothToLp_apply, hy]
      exact (mul_one _).symm
    _ = _ := integral_heatKernel_mul_eq_scalarHeatFlow g (smoothToLp g u) ht x

theorem heatKernel_pos [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) {t : Real} (ht : 0 < t) (x y : M) :
    0 < heatKernel g t x y := by
  let u : SmoothScalar g := ⟨fun z => heatKernel g (t / 2) x z,
    heatKernel_right_contMDiff g (half_pos ht) x⟩
  have hnonneg : ∀ z, 0 ≤ u.toFun z := heatKernel_nonneg g (half_pos ht) x
  obtain ⟨c, hc⟩ : ∃ c, 0 < u.toFun c := by
    by_contra h
    have hz : ∀ c, u.toFun c = 0 := fun c =>
      le_antisymm (not_lt.mp (not_exists.mp h c)) (hnonneg c)
    have hi := integral_heatKernel g (half_pos ht) x
    change (∫ z, u.toFun z ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) = 1 at hi
    simp_rw [hz, integral_zero] at hi
    exact zero_ne_one hi
  have hpos := scalarHeatFlow_smoothInitial_strict_pos_of_nonzero g u ht.le
    hnonneg hc (show t / 2 ∈ Ioo 0 t from ⟨half_pos ht, half_lt_self ht⟩) y
  rw [← integral_heatKernel_mul_eq_scalarHeatFlow g (smoothToLp g u) (half_pos ht) y] at hpos
  have heq : (∫ z, heatKernel g (t / 2) y z * smoothToLp g u z
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) = heatKernel g t x y := by
    calc
      _ = ∫ z, heatKernel g (t / 2) y z * heatKernel g (t / 2) z x
          ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g := by
        apply integral_congr_ae
        filter_upwards [u.memLp_two.coeFn_toLp] with z hz
        rw [DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.smoothToLp_apply, hz]
        exact congrArg (heatKernel g (t / 2) y z * ·) (heatKernel_symm g (t / 2) x z)
      _ = _ := by
        rw [heatKernel_convolution g (half_pos ht) (half_pos ht), add_halves,
          heatKernel_symm g t y x]
  exact heq ▸ hpos

end DifferentialGeometry.Analysis.Heat.Kernel

end

end

section

noncomputable section

namespace DifferentialGeometry.Analysis.Heat.Kernel

open MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem heatKernel_integrable (g : SmoothRiemannianMetric I M)
    {t : Real} (ht : 0 < t) (x : M) :
    Integrable (fun y => heatKernel g t x y) (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) := by
  exact DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
    g ((continuousOn_heatKernel g).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun _ => ⟨ht, mem_univ _⟩)) (HasCompactSupport.of_compactSpace _)

theorem norm_integral_heatKernel_mul_le (g : SmoothRiemannianMetric I M)
    {t : Real} (ht : 0 < t) (x : M) {f : M → Real} {C : Real}
    (hf : ∀ᵐ y ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g, ‖f y‖ ≤ C) :
    ‖∫ y, heatKernel g t x y * f y ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g‖ ≤ C := by
  have hi := (heatKernel_integrable g ht x).mul_const C
  have hb := norm_integral_le_of_norm_le hi (show ∀ᵐ y ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g,
      ‖heatKernel g t x y * f y‖ ≤ heatKernel g t x y * C from by
    filter_upwards [hf] with y hy
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg g ht x y)]
    exact mul_le_mul_of_nonneg_left hy (heatKernel_nonneg g ht x y))
  simpa only [integral_mul_const, integral_heatKernel g ht x, one_mul] using hb

def heatDuhamel (g : SmoothRiemannianMetric I M) (F : ℝ → M → ℝ) (a t : ℝ) (x : M) : ℝ :=
  ∫ s in Ioo a t, ∫ y, heatKernel g (t - s) x y * F s y
    ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g

theorem norm_heatDuhamel_le (g : SmoothRiemannianMetric I M)
    {F : ℝ → M → ℝ} {a t C : ℝ} (hat : a ≤ t) (x : M)
    (hF : ∀ s ∈ Ioo a t, ∀ᵐ y ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g, ‖F s y‖ ≤ C) :
    ‖heatDuhamel g F a t x‖ ≤ (t - a) * C := by
  have hb := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioo a t))
    (f := fun s => ∫ y, heatKernel g (t - s) x y * F s y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)
    (C := C) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact norm_integral_heatKernel_mul_le g (sub_pos.mpr hs.2) x (hF s hs))
  simpa only [heatDuhamel, Measure.restrict_apply_univ, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hat), mul_comm C] using hb

end DifferentialGeometry.Analysis.Heat.Kernel

end

end

section

noncomputable section

namespace DifferentialGeometry.Analysis.Heat.Kernel

open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_heatKernel_mul_smoothScalar_eq_scalarHeatFlow
    (g : SmoothRiemannianMetric I M) (F : Elliptic.Regularity.SmoothScalar g)
    {t : ℝ} (ht : 0 < t) (x : M) :
    (∫ y, heatKernel g t x y * F.toFun y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) =
      scalarHeatFlow g (smoothToLp g F) t x := by
  rw [← integral_heatKernel_mul_eq_scalarHeatFlow g (smoothToLp g F) ht x]
  apply integral_congr_ae
  filter_upwards [F.memLp_two.coeFn_toLp] with y hy
  rw [smoothToLp_apply, hy]

end DifferentialGeometry.Analysis.Heat.Kernel

end

end

section

noncomputable section

namespace DifferentialGeometry.Analysis.Heat.Kernel

open MeasureTheory Filter Set
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem tendsto_integral_heatKernel_mul_smoothScalar
    (g : SmoothRiemannianMetric I M) (u₀ : Elliptic.Regularity.SmoothScalar g) (x : M) :
    Tendsto (fun r : ℝ => ∫ y, heatKernel g r x y * u₀.toFun y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)
      (𝓝[>] 0) (𝓝 (u₀.toFun x)) := by
  have hcont : ContinuousOn
      (fun r : ℝ => scalarHeatFlow g (smoothToLp g u₀) r x) (Icc 0 1) :=
    (scalarHeatFlow_smoothInitial_contMDiffOn_closed g u₀
      (T := 1) zero_lt_one).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨hr, mem_univ x⟩)
  have hlim := (hcont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left
    (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  rw [nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one : (0 : ℝ) < 1),
    scalarHeatFlow_smoothInitial_zero_apply] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (integral_heatKernel_mul_smoothScalar_eq_scalarHeatFlow g u₀ hr x).symm

private theorem integrable_heatKernel_mul_continuous
    (g : SmoothRiemannianMetric I M) {r : ℝ} (hr : 0 < r) (x : M)
    {f : M → ℝ} (hf : Continuous f) :
    Integrable (fun y => heatKernel g r x y * f y)
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) := by
  apply DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
    g _ (HasCompactSupport.of_compactSpace _)
  exact ((continuousOn_heatKernel g).comp_continuous
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    (fun _ => ⟨hr, mem_univ _⟩)).mul hf

theorem tendsto_integral_heatKernel_mul_of_continuous
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : Continuous f) (x : M) :
    Tendsto (fun r : ℝ => ∫ y, heatKernel g r x y * f y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)
      (𝓝[>] 0) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, hv, _⟩ := hf.exists_contMDiff_approx I (⊤ : ℕ∞)
    (continuous_const : Continuous (fun _ : M => ε / 3)) (fun _ => by positivity)
  let u : Elliptic.Regularity.SmoothScalar g := ⟨v, v.contMDiff⟩
  have hlim := (Metric.tendsto_nhds.mp
    (tendsto_integral_heatKernel_mul_smoothScalar g u x)) (ε / 3) (by positivity)
  filter_upwards [hlim, self_mem_nhdsWithin] with r hr hrpos
  have hif := integrable_heatKernel_mul_continuous g hrpos x hf
  have hiu := integrable_heatKernel_mul_continuous g hrpos x u.smooth.continuous
  have heq : (∫ y, heatKernel g r x y * f y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) -
      (∫ y, heatKernel g r x y * u.toFun y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y, heatKernel g r x y * (f y - u.toFun y)
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g := by
    simp_rw [mul_sub]
    exact (integral_sub hif hiu).symm
  have hb : dist (∫ y, heatKernel g r x y * f y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)
      (∫ y, heatKernel g r x y * u.toFun y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) ≤ ε / 3 := by
    rw [dist_eq_norm, heq]
    apply norm_integral_heatKernel_mul_le g hrpos x
    exact Filter.Eventually.of_forall (fun y => by
      simpa only [← dist_eq_norm, dist_comm] using (hv y).le)
  have hx : dist (u.toFun x) (f x) < ε / 3 := hv x
  have htri := dist_triangle
    (∫ y, heatKernel g r x y * f y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)
    (∫ y, heatKernel g r x y * u.toFun y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) (f x)
  have htri' := dist_triangle
    (∫ y, heatKernel g r x y * u.toFun y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) (u.toFun x) (f x)
  linarith

private theorem tendsto_integral_heatKernel_mul_sub
    (g : SmoothRiemannianMetric I M) {u : ℝ → M → ℝ} {U : Set ℝ} {t : ℝ}
    (hu : ContinuousOn u.uncurry (U ×ˢ univ)) (ht : t ∈ U) (x : M) :
    Tendsto (fun s : ℝ => ∫ y, heatKernel g (t - s) x y * (u s y - u t y)
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) (𝓝[U ∩ Iio t] t) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, hv, hvu⟩ := isCompact_univ.mem_uniformity_of_prod hu ht
    (Metric.dist_mem_uniformity (α := ℝ) (half_pos hε))
  have hle : 𝓝[U ∩ Iio t] t ≤ 𝓝[U] t := nhdsWithin_mono _ inter_subset_left
  filter_upwards [hle hv, self_mem_nhdsWithin] with s hs hst
  have hb := norm_integral_heatKernel_mul_le g (sub_pos.mpr hst.2) x
    (show ∀ᵐ y ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g,
      ‖u s y - u t y‖ ≤ ε / 2 from by
      filter_upwards with y
      exact le_of_lt (by
        simpa only [Set.mem_ofPred_eq, dist_eq_norm] using hvu s hs y (mem_univ y)))
  simpa only [dist_zero_right] using lt_of_le_of_lt hb (half_lt_self hε)

theorem tendsto_integral_heatKernel_mul_time_dependent
    (g : SmoothRiemannianMetric I M) {u : ℝ → M → ℝ} {U : Set ℝ} {t : ℝ}
    (hu : ContinuousOn u.uncurry (U ×ˢ univ)) (ht : t ∈ U) (x : M) :
    Tendsto (fun s : ℝ => ∫ y, heatKernel g (t - s) x y * u s y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)
      (𝓝[U ∩ Iio t] t) (𝓝 (u t x)) := by
  have hut : Continuous (u t) := hu.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨ht, mem_univ y⟩)
  have hsub : Tendsto (fun s : ℝ => t - s) (𝓝[U ∩ Iio t] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [sub_self] using
        (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
          Tendsto (fun s : ℝ => t - s) (𝓝[U ∩ Iio t] t) (𝓝 (t - t)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact show 0 < t - s from sub_pos.mpr hs.2
  have hfixed := (tendsto_integral_heatKernel_mul_of_continuous g hut x).comp hsub
  have hsum := (tendsto_integral_heatKernel_mul_sub g hu ht x).add hfixed
  rw [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hus : Continuous (u s) := hu.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨hs.1, mem_univ y⟩)
  have hi₁ := integrable_heatKernel_mul_continuous g (sub_pos.mpr hs.2) x (hus.sub hut)
  have hi₂ := integrable_heatKernel_mul_continuous g (sub_pos.mpr hs.2) x hut
  change (∫ y, heatKernel g (t - s) x y * (u s y - u t y)
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) +
      (∫ y, heatKernel g (t - s) x y * u t y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) = _
  calc
    _ = ∫ y, (heatKernel g (t - s) x y * (u s y - u t y) +
        heatKernel g (t - s) x y * u t y)
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g :=
      (integral_add hi₁ hi₂).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      ring

theorem tendsto_integral_heatKernel_mul_time_dependent_Icc
    (g : SmoothRiemannianMetric I M) {u : ℝ → M → ℝ} {a t : ℝ}
    (hat : a < t) (hu : ContinuousOn u.uncurry (Icc a t ×ˢ univ)) (x : M) :
    Tendsto (fun s : ℝ => ∫ y, heatKernel g (t - s) x y * u s y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) (𝓝[<] t) (𝓝 (u t x)) := by
  apply (tendsto_integral_heatKernel_mul_time_dependent g hu ⟨hat.le, le_rfl⟩ x).mono_left
  rw [← nhdsWithin_Ico_eq_nhdsLT hat]
  exact nhdsWithin_mono _ (fun s hs => ⟨⟨hs.1, hs.2.le⟩, hs.2⟩)

end DifferentialGeometry.Analysis.Heat.Kernel

end

end


noncomputable section

namespace DifferentialGeometry.Analysis.Heat.Kernel

open Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green
open scoped _root_.Manifold ContDiff _root_.Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem continuousOn_integral_heatKernel_mul_time_dependent
    (g : SmoothRiemannianMetric I M) {u : ℝ → M → ℝ} {U : Set ℝ} (t : ℝ)
    (hu : ContinuousOn u.uncurry (U ×ˢ univ)) (x : M) :
    ContinuousOn (fun s : ℝ => ∫ y, heatKernel g (t - s) x y * u s y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) (U ∩ Iio t) := by
  let _ := Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  apply continuousOn_integral_of_compact_support (k := (univ : Set M)) isCompact_univ
  · apply ContinuousOn.mul
    · exact (continuousOn_heatKernel g).comp
        (show ContinuousOn (fun q : ℝ × M => (t - q.1, (x, q.2)))
          ((U ∩ Iio t) ×ˢ univ) from by fun_prop)
        (fun q hq => ⟨show 0 < t - q.1 from sub_pos.mpr hq.1.2, mem_univ _⟩)
    · exact hu.mono (fun q hq => ⟨hq.1.1, hq.2⟩)
  · exact fun _ y _ hy => (hy (mem_univ y)).elim

theorem tendsto_integral_heatKernel_mul_time_dependent_left
    (g : SmoothRiemannianMetric I M) {u : ℝ → M → ℝ} {a t : ℝ}
    (hat : a < t) (hu : ContinuousOn u.uncurry (Icc a t ×ˢ univ)) (x : M) :
    Tendsto (fun s : ℝ => ∫ y, heatKernel g (t - s) x y * u s y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) (𝓝[>] a)
      (𝓝 (∫ y, heatKernel g (t - a) x y * u a y
        ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)) := by
  have hc := continuousOn_integral_heatKernel_mul_time_dependent g t hu x
  have hlim := (hc a ⟨⟨le_rfl, hat.le⟩, hat⟩).tendsto
  apply hlim.mono_left
  rw [← nhdsWithin_Ioo_eq_nhdsGT hat]
  exact nhdsWithin_mono _ (fun s hs => ⟨⟨hs.1.le, hs.2.le⟩, hs.2⟩)

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M] in
private theorem continuous_deriv_slice_of_jointSmoothOn
    {U : Set ℝ} (hU : IsOpen U)
    (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => f q.1 q.2) (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U) :
    Continuous (fun y => deriv (fun r => f r y) t) := by
  have hdf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => deriv (fun r => f r q.2) q.1) (U ×ˢ univ) := by
    intro q hq
    exact (timeDeriv_smoothAt ((hf q hq).contMDiffAt
      ((hU.prod isOpen_univ).mem_nhds hq)) (by simp)).contMDiffWithinAt
  exact hdf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun y => ⟨ht, mem_univ y⟩)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem hasDerivAt_integral_jointSmoothOn
    (g : SmoothRiemannianMetric I M) {U : Set ℝ} (hU : IsOpen U)
    (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => f q.1 q.2) (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s => ∫ y, f s y ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)
      (∫ y, deriv (fun s => f s y) t ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) t := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  have hdf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => deriv (fun s => f s q.2) q.1) (U ×ˢ univ) := by
    intro q hq
    exact (timeDeriv_smoothAt ((hf q hq).contMDiffAt
      ((hU.prod isOpen_univ).mem_nhds hq)) (by simp)).contMDiffWithinAt
  have hslice (s : ℝ) (hs : s ∈ U) (y : M) : DifferentiableAt ℝ (fun r => f r y) s := by
    have hat := (hf (s, y) ⟨hs, mem_univ y⟩).contMDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hs, mem_univ y⟩)
    have hcomp := hat.comp s (contMDiffAt_id.prodMk contMDiffAt_const)
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by simp)
  let μ := Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hd := hasFDerivAt_integral_compactOn μ hU f
    (fun s y => L (deriv (fun r => f r y) s)) hf.continuousOn
    (L.continuous.comp_continuousOn hdf.continuousOn)
    (fun s hs y => (hslice s hs y).hasDerivAt.hasFDerivAt) t ht
  have hi : Integrable (fun y => L (deriv (fun r => f r y) t)) μ := by
    have hcont := (L.continuous.comp_continuousOn hdf.continuousOn).comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨ht, mem_univ y⟩)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomm := ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) hi
  apply hd.hasDerivAt.congr_deriv
  calc
    _ = ∫ y, L (deriv (fun r => f r y) t) 1 ∂μ := hcomm.symm
    _ = _ := by simp [L, μ]

private theorem heatKernel_hasDerivAt_right (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    HasDerivAt (fun s => heatKernel g s x y)
      (laplacian (leviCivitaConnection g) g (fun z => heatKernel g t x z) y) t := by
  simpa only [heatKernel_symm g _ x] using heatKernel_hasDerivAt g ht y x

private theorem contMDiffOn_heatKernel_mul_forced
    (g : SmoothRiemannianMetric I M) {D : TimeInterval.RealTimeInterval}
    {f u : ℝ → M → ℝ} (hu : Parabolic.IsHeatForcedOnStationary D g f u)
    (t : ℝ) (x : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => heatKernel g (t-q.1) x q.2 * u q.1 q.2)
      ((D.regular ∩ Iio t) ×ˢ univ) := by
  let U := D.regular ∩ Iio t
  have hksmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => heatKernel g (t-q.1) x q.2) (U ×ˢ univ) := by
    have harg : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × M => (t-q.1, q.2)) :=
      (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
    have h := (contMDiffOn_heatKernel_left g x).comp (s := U ×ˢ univ)
      harg.contMDiffOn
      (by
        intro q hq
        constructor
        · change 0 < t - q.1
          exact sub_pos.mpr hq.1.2
        · exact mem_univ q.2)
    convert h using 1
    ext q
    simp [heatKernel_symm]
  have husmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => u q.1 q.2) (U ×ˢ univ) :=
    hu.jointSmooth.mono (_root_.Set.prod_mono inter_subset_left Subset.rfl)
  exact hksmooth.mul husmooth

private theorem deriv_heatKernel_mul_forced
    (g : SmoothRiemannianMetric I M) {D : TimeInterval.RealTimeInterval}
    {f u : ℝ → M → ℝ} (hu : Parabolic.IsHeatForcedOnStationary D g f u)
    {s t : ℝ} (hs : s ∈ D.regular) (hst : s < t) (x y : M) :
    deriv (fun r => heatKernel g (t - r) x y * u r y) s =
      (heatKernel g (t - s) x y * ΔG g ⟨u s, hu.sliceSmooth s (D.regular_subset hs)⟩ y -
        u s y * ΔG g ⟨fun z => heatKernel g (t - s) x z,
          heatKernel_right_contMDiff g (sub_pos.mpr hst) x⟩ y) +
            heatKernel g (t - s) x y * f s y := by
  have hpos := sub_pos.mpr hst
  have hku := heatKernel_right_contMDiff g hpos x
  have hus := hu.sliceSmooth s (D.regular_subset hs)
  have hk := (heatKernel_hasDerivAt_right g hpos x y).comp s
    ((hasDerivAt_id s).const_sub t)
  have hh := hk.mul (hu.equation s hs y)
  have hpoint : HasDerivAt (fun r => heatKernel g (t - r) x y * u r y)
      (laplacian (leviCivitaConnection g) g (fun z => heatKernel g (t - s) x z) y * -1 * u s y +
        heatKernel g (t - s) x y *
          (Family.laplacianAt (DifferentialGeometry.Geometry.Metric.Family.stationaryMetricFamily g) s (u s) y + f s y)) s := by
    exact hh
  have hlu : Family.laplacianAt (DifferentialGeometry.Geometry.Metric.Family.stationaryMetricFamily g) s (u s) y = ΔG g ⟨_, hus⟩ y :=
    laplacianAt_eq_delta (DifferentialGeometry.Geometry.Metric.Family.stationaryMetricFamily g) s hus
      rfl y
  exact hpoint.deriv.trans (by
    rw [laplacian_levi_eq g hku, hlu]; ring)

theorem hasDerivAt_integral_heatKernel_mul_forced
    (g : SmoothRiemannianMetric I M) {D : TimeInterval.RealTimeInterval}
    {f u : ℝ → M → ℝ} (hu : Parabolic.IsHeatForcedOnStationary D g f u)
    {s t : ℝ} (hs : s ∈ D.regular) (hst : s < t) (x : M) :
    HasDerivAt
      (fun r => ∫ y, heatKernel g (t - r) x y * u r y
        ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)
      (∫ y, heatKernel g (t - s) x y * f s y
        ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) s := by
  let U := D.regular ∩ Iio t
  have hU : IsOpen U := D.regular_isOpen.inter isOpen_Iio
  have hsU : s ∈ U := ⟨hs, hst⟩
  have hjoint := contMDiffOn_heatKernel_mul_forced g hu t x
  have hd := hasDerivAt_integral_jointSmoothOn g hU
    (fun r y => heatKernel g (t - r) x y * u r y) hjoint hsU
  have hpos := sub_pos.mpr hst
  have hku := heatKernel_right_contMDiff g hpos x
  have hus := hu.sliceSmooth s (D.regular_subset hs)
  have hder (y : M) := deriv_heatKernel_mul_forced g hu hs hst x y
  have hdercont := continuous_deriv_slice_of_jointSmoothOn hU
    (fun r y => heatKernel g (t - r) x y * u r y) hjoint hsU
  let μ := Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hcancel : Integrable (fun y =>
      heatKernel g (t - s) x y * ΔG g ⟨u s, hus⟩ y -
        u s y * ΔG g ⟨fun z => heatKernel g (t - s) x z, hku⟩ y) μ :=
    ((hku.continuous.mul (Δ_g_contMDiff g ⟨u s, hus⟩).continuous).sub
      (hus.continuous.mul (Δ_g_contMDiff g ⟨_, hku⟩).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hforce : Integrable (fun y => heatKernel g (t - s) x y * f s y) μ := by
    have hdint := hdercont.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    have hint := hdint.sub hcancel
    apply hint.congr
    filter_upwards [] with y
    change deriv (fun r => heatKernel g (t - r) x y * u r y) s -
      (heatKernel g (t - s) x y * ΔG g ⟨u s, hus⟩ y -
        u s y * ΔG g ⟨fun z => heatKernel g (t - s) x z, hku⟩ y) =
      heatKernel g (t - s) x y * f s y
    rw [hder y]
    ring
  apply hd.congr_deriv
  simp_rw [hder]
  rw [integral_add hcancel hforce,
    green_second_integral_smul_laplacian_sub_eq_zero g hku hus, zero_add]

theorem intervalIntegrable_integral_heatKernel_mul_of_bounded
    (g : SmoothRiemannianMetric I M) {F : ℝ → M → ℝ} {a t C : ℝ}
    (hat : a ≤ t) (x : M) (hF : ContinuousOn F.uncurry (Ioo a t ×ˢ univ))
    (hbound : ∀ s ∈ Ioo a t, ∀ y, ‖F s y‖ ≤ C) :
    IntervalIntegrable (fun s => ∫ y, heatKernel g (t - s) x y * F s y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) volume a t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hat]
  apply IntegrableOn.of_bound (C := C) measure_Ioo_lt_top
    (((continuousOn_integral_heatKernel_mul_time_dependent g t hF x).mono
      (fun s hs => ⟨hs, hs.2⟩)).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact norm_integral_heatKernel_mul_le g (sub_pos.mpr hs.2) x
    (ae_of_all _ (hbound s hs))

theorem intervalIntegrable_integral_heatKernel_mul
    (g : SmoothRiemannianMetric I M) {F : ℝ → M → ℝ} {a t : ℝ}
    (hat : a ≤ t) (x : M) (hF : ContinuousOn F.uncurry (Icc a t ×ˢ univ)) :
    IntervalIntegrable (fun s => ∫ y, heatKernel g (t - s) x y * F s y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) volume a t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set M))).exists_bound_of_continuousOn hF
  apply intervalIntegrable_integral_heatKernel_mul_of_bounded (C := C) g hat x
    (hF.mono (fun q hq => ⟨⟨hq.1.1.le, hq.1.2.le⟩, hq.2⟩))
  intro s hs y
  exact hC (s, y) ⟨⟨hs.1.le, hs.2.le⟩, mem_univ _⟩

theorem heatDuhamel_eq_sub_integral_heatKernel_mul
    (g : SmoothRiemannianMetric I M) {f u : ℝ → M → ℝ}
    {a t : ℝ} (hat : a < t)
    (hu : Parabolic.IsHeatForcedOnStationary (TimeInterval.RealTimeInterval.closed a t hat.le) g f u)
    (x : M)
    (hint : IntervalIntegrable (fun s => ∫ y, heatKernel g (t - s) x y * f s y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) volume a t) :
    heatDuhamel g f a t x = u t x -
      ∫ y, heatKernel g (t - a) x y * u a y
        ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g := by
  have hright := tendsto_integral_heatKernel_mul_time_dependent_Icc g hat hu.jointCont x
  have hleft := tendsto_integral_heatKernel_mul_time_dependent_left g hat hu.jointCont x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hat
    (fun s hs => hasDerivAt_integral_heatKernel_mul_forced g hu hs hs.2 x)
    hint hleft hright
  simpa only [intervalIntegral.integral_of_le hat.le, integral_Ioc_eq_integral_Ioo,
    heatDuhamel] using hFTC

theorem heatDuhamel_eq_sub_integral_heatKernel_mul_of_bounded
    (g : SmoothRiemannianMetric I M) {f u : ℝ → M → ℝ}
    {a t C : ℝ} (hat : a < t)
    (hu : Parabolic.IsHeatForcedOnStationary (TimeInterval.RealTimeInterval.closed a t hat.le) g f u)
    (hf : ContinuousOn f.uncurry (Ioo a t ×ˢ univ))
    (hbound : ∀ s ∈ Ioo a t, ∀ y, ‖f s y‖ ≤ C) (x : M) :
    heatDuhamel g f a t x = u t x -
      ∫ y, heatKernel g (t - a) x y * u a y
        ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g :=
  heatDuhamel_eq_sub_integral_heatKernel_mul g hat hu x
    (intervalIntegrable_integral_heatKernel_mul_of_bounded g hat.le x hf hbound)

theorem heatDuhamel_eq_sub_integral_heatKernel_mul_of_continuous
    (g : SmoothRiemannianMetric I M) {f u : ℝ → M → ℝ}
    {a t : ℝ} (hat : a < t)
    (hu : Parabolic.IsHeatForcedOnStationary (TimeInterval.RealTimeInterval.closed a t hat.le) g f u)
    (hf : ContinuousOn f.uncurry (Icc a t ×ˢ univ)) (x : M) :
    heatDuhamel g f a t x = u t x -
      ∫ y, heatKernel g (t - a) x y * u a y
        ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g :=
  heatDuhamel_eq_sub_integral_heatKernel_mul g hat hu x
    (intervalIntegrable_integral_heatKernel_mul g hat.le x hf)

theorem heatDuhamel_eq_sub_of_initial_pairing_tendsto
    (g : SmoothRiemannianMetric I M) {D : TimeInterval.RealTimeInterval}
    {f u : ℝ → M → ℝ} (hu : Parabolic.IsHeatForcedOnStationary D g f u)
    {a t L : ℝ} (hat : a < t)
    (hreg : Ioo a t ⊆ D.regular) (ht : t ∈ D.carrier) (x : M)
    (hint : IntervalIntegrable (fun s => ∫ y, heatKernel g (t - s) x y * f s y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) volume a t)
    (hinit : Tendsto (fun s => ∫ y, heatKernel g (t - s) x y * u s y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) (𝓝[>] a) (𝓝 L)) :
    heatDuhamel g f a t x = u t x - L := by
  have hcar : Ioc a t ⊆ D.carrier := by
    intro s hs
    rcases hs.2.eq_or_lt with hst | hst
    · exact hst ▸ ht
    · exact D.regular_subset (hreg ⟨hs.1, hst⟩)
  obtain ⟨b, hab, hbt⟩ := exists_between hat
  have hright := tendsto_integral_heatKernel_mul_time_dependent_Icc g hbt
    (hu.jointCont.mono (_root_.Set.prod_mono ((Icc_subset_Ioc_left hab).trans hcar) Subset.rfl)) x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hat
    (fun s hs => hasDerivAt_integral_heatKernel_mul_forced g hu (hreg hs) hs.2 x)
    hint hinit hright
  simpa only [intervalIntegral.integral_of_le hat.le,
    integral_Ioc_eq_integral_Ioo, heatDuhamel] using hFTC

theorem norm_sub_heatKernel_le_of_initial_pairing_tendsto
    (g : SmoothRiemannianMetric I M) {D : TimeInterval.RealTimeInterval}
    {f u : ℝ → M → ℝ} (hu : Parabolic.IsHeatForcedOnStationary D g f u)
    {a t C : ℝ} (hat : a < t)
    (hreg : Ioo a t ⊆ D.regular) (ht : t ∈ D.carrier)
    (x p : M)
    (hint : IntervalIntegrable (fun s => ∫ y, heatKernel g (t - s) x y * f s y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) volume a t)
    (hbound : ∀ s ∈ Ioo a t, ∀ᵐ y ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g,
      ‖f s y‖ ≤ C)
    (hinit : Tendsto (fun s => ∫ y, heatKernel g (t - s) x y * u s y
      ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) (𝓝[>] a)
        (𝓝 (heatKernel g (t - a) x p))) :
    ‖u t x - heatKernel g (t - a) x p‖ ≤ (t - a) * C := by
  rw [← heatDuhamel_eq_sub_of_initial_pairing_tendsto g hu hat hreg ht x hint hinit]
  exact norm_heatDuhamel_le g hat.le x hbound

end

end DifferentialGeometry.Analysis.Heat.Kernel
