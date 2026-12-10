module

public import DifferentialGeometry.Analysis.Calculus.ContDiff.Tsum
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.SmoothRepresentative
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Regularity.ScalarEigenfunctionJets
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components.RankZero
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2Pointwise
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.AddGroupWithTop
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Module.Convex
import all Mathlib.Analysis.Normed.Module.RCLike.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.ENat.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Sequences

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev

section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter Topology DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth toEuclidean_extChartAt_mem_chartTargetEuclid symm_toEuclidean_symm_toEuclidean_extChartAt)
open DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components (scalar0_raw_eq)
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

noncomputable def scalarMode
    (g : SmoothRiemannianMetric I M)
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ → ℝ)
    (α : M) (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0) :
    ℝ × EuclN → ℝ :=
  fun q => c i q.1 *
    tensorComponentEuclideanChart (I := I) (M := M) g 0 0
      (eigenvectorSmooth (I := I) (M := M) g 0 0 i)
      α Fin.elim0 Fin.elim0 q.2

noncomputable def scalarSpecSum
    (g : SmoothRiemannianMetric I M)
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ → ℝ) :
    ℝ → M → ℝ :=
  fun t x =>
    ∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0,
      c i t * TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
        (eigenvectorSmooth (I := I) (M := M) g 0 0 i).toSection x

omit [BoundarylessManifold I M] in
theorem scalarSpec_cc
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) :
    scalarSpecSum (I := I) (M := M) g
        (fun i _ => Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0)
          (SmoothCcTensor.toL2 S) i) 0 =
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection := by
  classical
  let σ : ℝ := ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ)
  have hσ : 0 ≤ σ := by
    dsimp only [σ]
    positivity
  let V : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 σ :=
    TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 σ S
  let P : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0) →
      SmoothCcTensor g 0 0 := fun F =>
    ∑ i ∈ F, V.coeff i •
      eigenvectorSmooth (I := I) (M := M) g 0 0 i
  have hP_hs (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0)) :
      TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 σ (P F) =
        ∑ i ∈ F, V.coeff i •
          Tensor.SobolevScale.tensorHsBasisVec (I := I) (M := M)
            (g := g) (r := 0) (s := 0) σ i := by
    rw [← ccToHsLin_apply]
    simp only [P, map_sum, map_smul, ccToHsLin_apply,
      ccToHs_eigen (I := I) (M := M) g 0 hσ]
  have hP_tendsto : Tendsto
      (fun F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0) =>
        TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 σ (P F))
      atTop (𝓝 V) := by
    rw [show (fun F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0) =>
        TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 σ (P F)) =
      fun F => ∑ i ∈ F, V.coeff i •
        Tensor.SobolevScale.tensorHsBasisVec (I := I) (M := M)
          (g := g) (r := 0) (s := 0) σ i by
      funext F
      exact hP_hs F]
    exact Tensor.SobolevScale.TensorHs.hasSum_smul_basisVec (I := I) (M := M) V
  funext x
  obtain ⟨C, hC, heval⟩ := scalar0_abs_le_hs (I := I) (M := M) g
  have hscalar_tendsto : Tendsto
      (fun F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0) =>
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) (P F).toSection x)
      atTop
      (𝓝 (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hdiff : Tendsto
        (fun F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0) =>
          TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 σ (P F) - V)
        atTop (𝓝 0) := by
      simpa only [sub_self] using hP_tendsto.sub
        (tendsto_const_nhds : Tendsto
          (fun _ : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0) => V)
          atTop (𝓝 V))
    have hupper : Tendsto
        (fun F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0) =>
          C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 σ (P F) - V‖)
        atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul hdiff.norm
    refine squeeze_zero (fun F => dist_nonneg) (fun F => ?_) hupper
    rw [Real.dist_eq]
    have h := heval (P F - S) x
    rw [SmoothCcTensor.toSection_sub, TensorRSField.scalar0_sub,
      Pi.sub_apply] at h
    change |TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) (P F).toSection x -
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection x| ≤
      C * ‖ccToHsLin (I := I) (M := M) g 0 σ (P F - S)‖ at h
    rw [map_sub, ccToHsLin_apply, ccToHsLin_apply] at h
    simpa only [V] using h
  have hP_scalar (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0)) :
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) (P F).toSection x =
        ∑ i ∈ F, V.coeff i *
          TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
            (eigenvectorSmooth (I := I) (M := M) g 0 0 i).toSection x := by
    induction F using Finset.induction_on with
    | empty => simp [P]
    | @insert i F hi ih =>
        simp [P, hi, ih, smul_eq_mul]
  have hsum : HasSum
      (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 =>
        V.coeff i * TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
          (eigenvectorSmooth (I := I) (M := M) g 0 0 i).toSection x)
      (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection x) := by
    change Tendsto
      (fun F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0) =>
        ∑ i ∈ F, V.coeff i *
          TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
            (eigenvectorSmooth (I := I) (M := M) g 0 0 i).toSection x)
      atTop
      (𝓝 (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection x))
    simpa only [hP_scalar] using hscalar_tendsto
  unfold scalarSpecSum
  simpa only [V, TensorHilbert.CovariantJet.ccTensorToHs_coeff] using hsum.tsum_eq

omit [BoundarylessManifold I M] in
lemma scalarMode_eq
    (g : SmoothRiemannianMetric I M)
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ → ℝ)
    (α : M) (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0)
    {t : ℝ} {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    scalarMode (I := I) (M := M) g c α i (t, y) =
      c i t * TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
        (eigenvectorSmooth (I := I) (M := M) g 0 0 i).toSection
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  unfold scalarMode
  rw [tensorComponentEuclideanChart, Function.comp_apply, Function.comp_apply]
  exact congrArg (c i t * ·)
    (scalar0_raw_eq (I := I) (M := M) g
      (eigenvectorSmooth (I := I) (M := M) g 0 0 i) α
      (Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource
        (I := I) (M := M) α hy))

omit [BoundarylessManifold I M] in
lemma scalarSpec_chart
    (g : SmoothRiemannianMetric I M)
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ → ℝ)
    (α : M) {t : ℝ} {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0,
        scalarMode (I := I) (M := M) g c α i (t, y)) =
      scalarSpecSum (I := I) (M := M) g c t
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  unfold scalarSpecSum
  apply tsum_congr
  intro i
  exact scalarMode_eq (I := I) (M := M) g c α i hy

omit [BoundarylessManifold I M] in
lemma scalarMode_smooth
    (g : SmoothRiemannianMetric I M)
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ → ℝ)
    (α : M) (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0)
    {U : Set ℝ} {N : WithTop ℕ∞}
    (hN : N ≤ (∞ : WithTop ℕ∞))
    (hc : ContDiffOn ℝ N (c i) U) :
    ContDiffOn ℝ N (scalarMode (I := I) (M := M) g c α i)
      (U ×ˢ chartTargetEuclid (I := I) (M := M) α) := by
  have ht : ContDiffOn ℝ N (fun q : ℝ × EuclN => c i q.1)
      (U ×ˢ chartTargetEuclid (I := I) (M := M) α) :=
    hc.comp contDiffOn_fst Set.mapsTo_fst_prod
  have hx : ContDiffOn ℝ N
      (fun q : ℝ × EuclN =>
        tensorComponentEuclideanChart (I := I) (M := M) g 0 0
          (eigenvectorSmooth (I := I) (M := M) g 0 0 i)
          α Fin.elim0 Fin.elim0 q.2)
      (U ×ˢ chartTargetEuclid (I := I) (M := M) α) :=
    ((rawPullR_contDiffOn (I := I) (M := M) g 0 0
      (eigenvectorSmooth (I := I) (M := M) g 0 0 i)
      α Fin.elim0 Fin.elim0).of_le
        hN).comp
        contDiffOn_snd Set.mapsTo_snd_prod
  exact ht.mul hx

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem prodMode_majorant
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : SmoothRiemannianMetric I M)
    (htail : EigenvalueTailSummable (I := I) (M := M) g 0 0)
    {a b : ℝ} (hab : a < b) (n : ℕ)
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ → ℝ)
    {U : Set ℝ} (hU : IsOpen U) (hIccU : Set.Icc a b ⊆ U)
    (hc : ∀ i, ContDiffOn ℝ (n : ℕ) (c i) U)
    (hmass : ∀ j : ℕ, j ≤ n → ∀ m : ℕ,
      ∃ Cm : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ,
        Summable Cm ∧
        ∀ i t, t ∈ Set.Icc a b →
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (iteratedDeriv j (c i) t) ^ 2 ≤ Cm i)
    (ψ : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → X → ℝ)
    {O B : Set X} (hO : IsOpen O)
    (hψ : ∀ i, ContDiffOn ℝ ∞ (ψ i) O)
    (hBuniq : UniqueDiffOn ℝ B) (hBO : B ⊆ O)
    (Csp : ℝ) (pSp : ℕ) (hCsp : 0 ≤ Csp)
    (hsp : ∀ m : ℕ, m ≤ n →
      ∀ i y, y ∈ B →
        ‖iteratedFDerivWithin ℝ m (ψ i) O y‖ ≤
          Csp * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp) :
    ∃ v : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ,
      Summable v ∧
      ∀ i q, q ∈ Set.Icc a b ×ˢ B →
        ‖iteratedFDerivWithin ℝ n
            (fun z : ℝ × X => c i z.1 * ψ i z.2)
            (Set.Icc a b ×ˢ B) q‖ ≤ v i := by
  obtain ⟨v, hv, hv_bound⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_summable_iteratedFDerivWithin_mul
      (ι := Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0) (X := X)
      (f := c) (ψ := ψ) (ρ := fun i => 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i)
      hab n hU hIccU hc
      (by
        intro j hj m
        simpa only [Tensor.SobolevScale.tensorSobolevWeight] using hmass j hj m)
      (by
        intro i
        linarith [tensor_lambda_nonneg (I := I) (M := M) i])
      htail hO hψ hBuniq hBO Csp pSp hCsp hsp
  exact ⟨v, hv, hv_bound⟩


lemma scalar_jet_uniform
    (g : SmoothRiemannianMetric I M) (α : M) (n : ℕ)
    {K : Set EuclN} (hK : IsCompact K)
    (hKO : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
      ∀ m : ℕ, m ≤ n →
        ∀ (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0) y,
          y ∈ K →
            ‖iteratedFDerivWithin ℝ m
                (tensorComponentEuclideanChart (I := I) (M := M) g 0 0
                  (eigenvectorSmooth (I := I) (M := M) g 0 0 i)
                  α Fin.elim0 Fin.elim0)
                (chartTargetEuclid (I := I) (M := M) α) y‖ ≤
              C * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ p := by
  classical
  set kE : ℕ := Module.finrank ℝ E + 2 * n + 1 with hkE_def
  have hper : ∀ m : ℕ, ∃ Cm : ℝ, m ≤ n →
      0 ≤ Cm ∧
      ∀ (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0) y,
        y ∈ K →
          ‖iteratedFDerivWithin ℝ m
              (tensorComponentEuclideanChart (I := I) (M := M) g 0 0
                (eigenvectorSmooth (I := I) (M := M) g 0 0 i)
                α Fin.elim0 Fin.elim0)
              (chartTargetEuclid (I := I) (M := M) α) y‖ ≤
            Cm * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE) := by
    intro m
    by_cases hm : m ≤ n
    · have hsuper : 2 * kE > Module.finrank ℝ E + 2 * m := by
        rw [hkE_def]
        omega
      obtain ⟨Cm, hCm, hbound⟩ :=
        scalarEig_jet_le (I := I) (M := M) g α m kE hsuper hK hKO
      exact ⟨Cm, fun _ => ⟨hCm, hbound⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose Cmf hCmf using hper
  set C : ℝ := ∑ m ∈ Finset.range (n + 1), Cmf m with hC_def
  have hC_nn : 0 ≤ C := by
    rw [hC_def]
    exact Finset.sum_nonneg (fun m hm =>
      (hCmf m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).1)
  refine ⟨C, 2 * kE, hC_nn, ?_⟩
  intro m hm i y hy
  have hCm_le : Cmf m ≤ C := by
    rw [hC_def]
    exact Finset.single_le_sum
      (fun j hj => (hCmf j
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1)
      (Finset.mem_range.mpr (by omega))
  have hbase_nn : 0 ≤ 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i := by
    linarith [tensor_lambda_nonneg (I := I) (M := M) i]
  exact ((hCmf m hm).2 i y hy).trans
    (mul_le_mul_of_nonneg_right hCm_le (pow_nonneg hbase_nn _))

theorem scalarMode_majorant
    (g : SmoothRiemannianMetric I M)
    (htail : EigenvalueTailSummable (I := I) (M := M) g 0 0)
    {a b : ℝ} (hab : a < b) (n : ℕ)
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ → ℝ)
    {U : Set ℝ} (hU : IsOpen U) (hIccU : Set.Icc a b ⊆ U)
    (hc : ∀ i, ContDiffOn ℝ (n : ℕ) (c i) U)
    (hmass : ∀ j : ℕ, j ≤ n → ∀ m : ℕ,
      ∃ Cm : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ,
        Summable Cm ∧
        ∀ i t, t ∈ Set.Icc a b →
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (iteratedDeriv j (c i) t) ^ 2 ≤ Cm i)
    (α : M) {K : Set EuclN} (hK : IsCompact K)
    (hKuniq : UniqueDiffOn ℝ K)
    (hKO : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ v : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ,
      Summable v ∧
      ∀ i q, q ∈ Set.Icc a b ×ˢ K →
        ‖iteratedFDerivWithin ℝ n
            (scalarMode (I := I) (M := M) g c α i)
            (Set.Icc a b ×ˢ K) q‖ ≤ v i := by
  obtain ⟨Csp, pSp, hCsp, hsp⟩ :=
    scalar_jet_uniform (I := I) (M := M) g α n hK hKO
  let ψ : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → EuclN → ℝ :=
    fun i => tensorComponentEuclideanChart (I := I) (M := M) g 0 0
      (eigenvectorSmooth (I := I) (M := M) g 0 0 i)
      α Fin.elim0 Fin.elim0
  have hψ : ∀ i, ContDiffOn ℝ ∞ (ψ i)
      (chartTargetEuclid (I := I) (M := M) α) := fun i =>
    rawPullR_contDiffOn (I := I) (M := M) g 0 0
      (eigenvectorSmooth (I := I) (M := M) g 0 0 i)
      α Fin.elim0 Fin.elim0
  obtain ⟨v, hv, hbound⟩ :=
    prodMode_majorant (I := I) (M := M) (X := EuclN) g htail hab n c
      hU hIccU hc hmass ψ
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
      hψ hKuniq hKO Csp pSp hCsp hsp
  refine ⟨v, hv, ?_⟩
  intro i q hq
  have h := hbound i q hq
  change ‖iteratedFDerivWithin ℝ n
      (scalarMode (I := I) (M := M) g c α i)
      (Set.Icc a b ×ˢ K) q‖ ≤ v i at h
  exact h

theorem scalarTsum_chart
    (g : SmoothRiemannianMetric I M)
    (htail : EigenvalueTailSummable (I := I) (M := M) g 0 0)
    {a b : ℝ} (hab : a < b) (N : ℕ)
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ → ℝ)
    {U : Set ℝ} (hU : IsOpen U) (hIccU : Set.Icc a b ⊆ U)
    (hc : ∀ i, ContDiffOn ℝ (N : ℕ) (c i) U)
    (hmass : ∀ j : ℕ, j ≤ N → ∀ m : ℕ,
      ∃ Cm : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ,
        Summable Cm ∧
        ∀ i t, t ∈ Set.Icc a b →
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (iteratedDeriv j (c i) t) ^ 2 ≤ Cm i)
    (α : M) {K : Set EuclN} (hK : IsCompact K)
    (hKuniq : UniqueDiffOn ℝ K) (hKconv : Convex ℝ K)
    (hKne : K.Nonempty)
    (hKO : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContDiffOn ℝ (N : ℕ)
      (fun q : ℝ × EuclN =>
        ∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0,
          scalarMode (I := I) (M := M) g c α i q)
      (Set.Icc a b ×ˢ K) := by
  classical
  set s : Set (ℝ × EuclN) := Set.Icc a b ×ˢ K with hs_def
  have hUD : UniqueDiffOn ℝ s := (uniqueDiffOn_Icc hab).prod hKuniq
  have hconv : Convex ℝ s := (convex_Icc a b).prod hKconv
  have hmode : ∀ i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0,
      ContDiffOn ℝ (N : ℕ)
        (scalarMode (I := I) (M := M) g c α i) s := by
    intro i
    exact (scalarMode_smooth (I := I) (M := M) g c α i
      (by exact_mod_cast le_top) (hc i)).mono (fun q hq =>
        ⟨hIccU hq.1, hKO hq.2⟩)
  have hmajor : ∀ k : ℕ,
      ∃ v : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ,
        k ≤ N → Summable v ∧
          ∀ i q, q ∈ s →
            ‖iteratedFDerivWithin ℝ k
                (scalarMode (I := I) (M := M) g c α i) s q‖ ≤ v i := by
    intro k
    by_cases hk : k ≤ N
    · obtain ⟨v, hv, hv_bound⟩ := scalarMode_majorant
        (I := I) (M := M) g htail hab k c hU hIccU
        (fun i => (hc i).of_le (by exact_mod_cast hk))
        (fun j hj m => hmass j (le_trans hj hk) m)
        α hK hKuniq hKO
      exact ⟨v, fun _ => ⟨hv, hv_bound⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose v hv using hmajor
  obtain ⟨y₀, hy₀⟩ := hKne
  exact DifferentialGeometry.Analysis.contDiffOn_tsum
    hUD hconv hmode
    (fun k hk => (hv k (by exact_mod_cast hk)).1)
    (fun k i q hq hk => (hv k (by exact_mod_cast hk)).2 i q hq)
    (x₀ := (a, y₀)) ⟨Set.left_mem_Icc.mpr hab.le, hy₀⟩

theorem scalarTsum_smooth
    (g : SmoothRiemannianMetric I M)
    (htail : EigenvalueTailSummable (I := I) (M := M) g 0 0)
    {a b : ℝ} (hab : a < b) (N : ℕ)
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ → ℝ)
    {U : Set ℝ} (hU : IsOpen U) (hIccU : Set.Icc a b ⊆ U)
    (hc : ∀ i, ContDiffOn ℝ (N : ℕ) (c i) U)
    (hmass : ∀ j : ℕ, j ≤ N → ∀ m : ℕ,
      ∃ Cm : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ,
        Summable Cm ∧
        ∀ i t, t ∈ Set.Icc a b →
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (iteratedDeriv j (c i) t) ^ 2 ≤ Cm i)
    (α : M) :
    ContDiffOn ℝ (N : ℕ)
      (fun q : ℝ × EuclN =>
        ∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0,
          scalarMode (I := I) (M := M) g c α i q)
      (Set.Icc a b ×ˢ chartTargetEuclid (I := I) (M := M) α) := by
  let Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α
  have hΩ : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  refine contDiffOn_of_locally_contDiffOn ?_
  rintro ⟨t₀, y₀⟩ hmem
  obtain ⟨_ht₀, hy₀⟩ := hmem
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ y₀ hy₀
  refine ⟨Set.univ ×ˢ Metric.ball y₀ (r / 2),
    isOpen_univ.prod Metric.isOpen_ball,
    ⟨Set.mem_univ t₀, Metric.mem_ball_self (by positivity)⟩, ?_⟩
  set B : Set EuclN := Metric.ball y₀ (r / 2) with hB_def
  set Bc : Set EuclN := Metric.closedBall y₀ (r / 2) with hBc_def
  have hBBc : B ⊆ Bc := by
    simpa only [hB_def, hBc_def] using
      (Metric.ball_subset_closedBall :
        Metric.ball y₀ (r / 2) ⊆ Metric.closedBall y₀ (r / 2))
  have hBcΩ : Bc ⊆ Ω := by
    intro y hy
    exact hball (by
      rw [Metric.mem_ball]
      have hy' := hy
      rw [hBc_def, Metric.mem_closedBall] at hy'
      linarith)
  have hBΩ : B ⊆ Ω := hBBc.trans hBcΩ
  have hinter :
      (Set.Icc a b ×ˢ Ω) ∩ (Set.univ ×ˢ B) = Set.Icc a b ×ˢ B := by
    rw [Set.prod_inter_prod, Set.inter_univ,
      Set.inter_eq_right.mpr hBΩ]
  rw [hinter]
  have hBc_compact : IsCompact Bc := isCompact_closedBall y₀ (r / 2)
  have hBc_int : (interior Bc).Nonempty := by
    rw [hBc_def, interior_closedBall y₀ (by positivity : r / 2 ≠ 0)]
    exact ⟨y₀, Metric.mem_ball_self (by positivity)⟩
  have hBc_convergence : Convex ℝ Bc := convex_closedBall y₀ (r / 2)
  have hBc_uniq : UniqueDiffOn ℝ Bc :=
    uniqueDiffOn_convex hBc_convergence hBc_int
  have hBc_ne : Bc.Nonempty :=
    ⟨y₀, Metric.mem_closedBall_self (by positivity)⟩
  exact (scalarTsum_chart (I := I) (M := M) g htail hab N c
    hU hIccU hc hmass α hBc_compact hBc_uniq hBc_convergence hBc_ne hBcΩ).mono
      (Set.prod_mono (le_refl _) hBBc)

theorem scalarSpec_local
    (g : SmoothRiemannianMetric I M)
    (htail : EigenvalueTailSummable (I := I) (M := M) g 0 0)
    {a b : ℝ} (hab : a < b) (N : ℕ)
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ → ℝ)
    {U : Set ℝ} (hU : IsOpen U) (hIccU : Set.Icc a b ⊆ U)
    (hc : ∀ i, ContDiffOn ℝ (N : ℕ) (c i) U)
    (hmass : ∀ j : ℕ, j ≤ N → ∀ m : ℕ,
      ∃ Cm : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ,
        Summable Cm ∧
        ∀ i t, t ∈ Set.Icc a b →
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (iteratedDeriv j (c i) t) ^ 2 ≤ Cm i)
    (α : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (N : ℕ)
      (fun q : ℝ × M => scalarSpecSum (I := I) (M := M) g c q.1 q.2)
      (Set.Icc a b ×ˢ (chartAt H α).source) := by
  set G : ℝ × EuclN → ℝ :=
    fun q => ∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0,
      scalarMode (I := I) (M := M) g c α i q with hG_def
  have hGEuclid : ContDiffOn ℝ (N : ℕ) G
      (Set.Icc a b ×ˢ chartTargetEuclid (I := I) (M := M) α) :=
    scalarTsum_smooth (I := I) (M := M) g htail hab N c
      hU hIccU hc hmass α
  set f : ℝ × M → ℝ × EuclN := fun q =>
    (q.1, toEuclidean (E := E) (extChartAt I α q.2)) with hf_def
  have hchart : ContMDiffOn I 𝓘(ℝ, EuclN) ∞
      (fun x : M => toEuclidean (E := E) (extChartAt I α x))
      (chartAt H α).source := by
    exact (toEuclidean (E := E)).toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt (I := I) (x := α))
  have hf_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × EuclN) (N : ℕ) f
      (Set.Icc a b ×ˢ (chartAt H α).source) := by
    refine ContMDiffOn.prodMk_space contMDiffOn_fst ?_
    exact (hchart.comp contMDiffOn_snd Set.mapsTo_snd_prod).of_le
      (by exact_mod_cast le_top)
  have hmaps : Set.MapsTo f
      (Set.Icc a b ×ˢ (chartAt H α).source)
      (Set.Icc a b ×ˢ chartTargetEuclid (I := I) (M := M) α) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨ht, ?_⟩
    exact toEuclidean_extChartAt_mem_chartTargetEuclid
      (I := I) (M := M) α hx
  have heq : Set.EqOn
      (fun q : ℝ × M => scalarSpecSum (I := I) (M := M) g c q.1 q.2)
      (G ∘ f)
      (Set.Icc a b ×ˢ (chartAt H α).source) := by
    rintro ⟨t, x⟩ ⟨_, hx⟩
    simp only [Function.comp_apply, hG_def, hf_def]
    rw [scalarSpec_chart (I := I) (M := M) g c α
      (toEuclidean_extChartAt_mem_chartTargetEuclid
        (I := I) (M := M) α hx),
      symm_toEuclidean_symm_toEuclidean_extChartAt
        (I := I) (M := M) α hx]
  intro q hq
  refine ContMDiffWithinAt.congr ?_ (fun y hy => heq hy) (heq hq)
  have hGf : ContDiffWithinAt ℝ (N : ℕ) G
      (Set.Icc a b ×ˢ chartTargetEuclid (I := I) (M := M) α) (f q) :=
    hGEuclid.contDiffWithinAt (hmaps hq)
  exact hGf.comp_contMDiffWithinAt (hf_smooth q hq) hmaps

theorem scalarSpec_d1
    (g : SmoothRiemannianMetric I M)
    (htail : EigenvalueTailSummable (I := I) (M := M) g 0 0)
    {a b : ℝ} (hab : a < b)
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ → ℝ)
    {U : Set ℝ} (hU : IsOpen U) (hIccU : Set.Icc a b ⊆ U)
    (hc : ∀ i, ContDiffOn ℝ (1 : ℕ) (c i) U)
    (hmass : ∀ j : ℕ, j ≤ 1 → ∀ m : ℕ,
      ∃ Cm : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ,
        Summable Cm ∧
        ∀ i t, t ∈ Set.Icc a b →
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (iteratedDeriv j (c i) t) ^ 2 ≤ Cm i)
    (x : M) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt
      (fun s => scalarSpecSum (I := I) (M := M) g c s x)
      (scalarSpecSum (I := I) (M := M) g
        (fun i s => deriv (c i) s) t x)
      (Set.Icc a b) t := by
  classical
  let y₀ : EuclN := toEuclidean (E := E) (extChartAt I x x)
  have hxsrc : x ∈ (chartAt H x).source := mem_chart_source H x
  have hyΩ : y₀ ∈ chartTargetEuclid (I := I) (M := M) x := by
    simpa only [y₀] using
      toEuclidean_extChartAt_mem_chartTargetEuclid
        (I := I) (M := M) x hxsrc
  let Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) x
  have hΩ : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ y₀ hyΩ
  let K : Set EuclN := Metric.closedBall y₀ (r / 2)
  have hK : IsCompact K := isCompact_closedBall y₀ (r / 2)
  have hKint : (interior K).Nonempty := by
    change (interior (Metric.closedBall y₀ (r / 2))).Nonempty
    rw [interior_closedBall y₀ (by positivity : r / 2 ≠ 0)]
    exact ⟨y₀, Metric.mem_ball_self (by positivity)⟩
  have hKconv : Convex ℝ K := convex_closedBall y₀ (r / 2)
  have hKuniq : UniqueDiffOn ℝ K :=
    uniqueDiffOn_convex hKconv hKint
  have hKO : K ⊆ chartTargetEuclid (I := I) (M := M) x := by
    intro y hy
    exact hball (by
      rw [Metric.mem_ball]
      have hy' := hy
      change y ∈ Metric.closedBall y₀ (r / 2) at hy'
      rw [Metric.mem_closedBall] at hy'
      linarith)
  have hyK : y₀ ∈ K := by
    exact Metric.mem_closedBall_self (by positivity)
  let dc : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ → ℝ :=
    fun i s => deriv (c i) s
  have hdc : ∀ i, ContDiffOn ℝ (0 : ℕ) (dc i) U := by
    intro i
    simpa only [dc] using
      (hc i).deriv_of_isOpen hU (by norm_num)
  have hdmass : ∀ j : ℕ, j ≤ 0 → ∀ m : ℕ,
      ∃ Cm : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ,
        Summable Cm ∧
        ∀ i z, z ∈ Set.Icc a b →
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (iteratedDeriv j (dc i) z) ^ 2 ≤ Cm i := by
    intro j hj m
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    obtain ⟨Cm, hCm, hCm_le⟩ := hmass 1 (by omega) m
    refine ⟨Cm, hCm, ?_⟩
    intro i z hz
    simpa only [dc, iteratedDeriv_zero, iteratedDeriv_one] using
      hCm_le i z hz
  obtain ⟨v0, hv0, hv0_le⟩ := scalarMode_majorant
    (I := I) (M := M) g htail hab 0 c hU hIccU
      (fun i => (hc i).of_le (by norm_num))
      (fun j hj m => hmass j (by omega) m)
      x hK hKuniq hKO
  obtain ⟨vd, hvd, hvd_le⟩ := scalarMode_majorant
    (I := I) (M := M) g htail hab 0 dc hU hIccU hdc hdmass
      x hK hKuniq hKO
  have hf0 : Summable
      (fun i => scalarMode (I := I) (M := M) g c x i (a, y₀)) := by
    refine Summable.of_norm_bounded hv0 (fun i => ?_)
    simpa only [norm_iteratedFDerivWithin_zero] using
      hv0_le i (a, y₀) ⟨Set.left_mem_Icc.mpr hab.le, hyK⟩
  have hterm : ∀ i z, z ∈ Set.Icc a b →
      HasDerivWithinAt
        (fun s => scalarMode (I := I) (M := M) g c x i (s, y₀))
        (scalarMode (I := I) (M := M) g dc x i (z, y₀))
        (Set.Icc a b) z := by
    intro i z hz
    have hd : HasDerivAt (c i) (deriv (c i) z) z :=
      (((hc i).differentiableOn (by norm_num) z (hIccU hz)).differentiableAt
        (hU.mem_nhds (hIccU hz))).hasDerivAt
    simpa only [scalarMode, dc] using
      (hd.mul_const
        (tensorComponentEuclideanChart (I := I) (M := M) g 0 0
          (eigenvectorSmooth (I := I) (M := M) g 0 0 i)
          x Fin.elim0 Fin.elim0 y₀)).hasDerivWithinAt
  have hdbd : ∀ i z, z ∈ Set.Icc a b →
      ‖ContinuousLinearMap.toSpanSingleton ℝ
        (scalarMode (I := I) (M := M) g dc x i (z, y₀))‖ ≤ vd i := by
    intro i z hz
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    simpa only [norm_iteratedFDerivWithin_zero] using
      hvd_le i (z, y₀) ⟨hz, hyK⟩
  have hF := DifferentialGeometry.Analysis.hasFDerivWithinAt_tsum
    (f := fun i z => scalarMode (I := I) (M := M) g c x i (z, y₀))
    (f' := fun i z => ContinuousLinearMap.toSpanSingleton ℝ
      (scalarMode (I := I) (M := M) g dc x i (z, y₀)))
    (u := vd) (s := Set.Icc a b)
    (fun i z hz => (hterm i z hz).hasFDerivWithinAt)
    hdbd hvd (convex_Icc a b)
    (Set.left_mem_Icc.mpr hab.le) hf0 ht
  have hsumF : Summable fun i => ContinuousLinearMap.toSpanSingleton ℝ
      (scalarMode (I := I) (M := M) g dc x i (t, y₀)) := by
    refine Summable.of_norm_bounded hvd (fun i => hdbd i t ht)
  have heval :
      (∑' i, ContinuousLinearMap.toSpanSingleton ℝ
        (scalarMode (I := I) (M := M) g dc x i (t, y₀))) (1 : ℝ) =
      ∑' i, scalarMode (I := I) (M := M) g dc x i (t, y₀) := by
    rw [show
      (∑' i, ContinuousLinearMap.toSpanSingleton ℝ
        (scalarMode (I := I) (M := M) g dc x i (t, y₀))) (1 : ℝ) =
          (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
            (∑' i, ContinuousLinearMap.toSpanSingleton ℝ
              (scalarMode (I := I) (M := M) g dc x i (t, y₀))) from rfl,
      ContinuousLinearMap.map_tsum (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) hsumF]
    refine tsum_congr (fun i => ?_)
    simp [ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
  have hD : HasDerivWithinAt
      (fun z => ∑' i, scalarMode (I := I) (M := M) g c x i (z, y₀))
      (∑' i, scalarMode (I := I) (M := M) g dc x i (t, y₀))
      (Set.Icc a b) t := by
    have h := hF.hasDerivWithinAt
    rwa [heval] at h
  have hchart (z : ℝ) :
      (∑' i, scalarMode (I := I) (M := M) g c x i (z, y₀)) =
        scalarSpecSum (I := I) (M := M) g c z x := by
    rw [scalarSpec_chart (I := I) (M := M) g c x hyΩ,
      symm_toEuclidean_symm_toEuclidean_extChartAt
        (I := I) (M := M) x hxsrc]
  have hdchart :
      (∑' i, scalarMode (I := I) (M := M) g dc x i (t, y₀)) =
        scalarSpecSum (I := I) (M := M) g dc t x := by
    rw [scalarSpec_chart (I := I) (M := M) g dc x hyΩ,
      symm_toEuclidean_symm_toEuclidean_extChartAt
        (I := I) (M := M) x hxsrc]
  simpa only [dc] using
    (hD.congr (fun z _hz => (hchart z).symm) (hchart t).symm).congr_deriv hdchart

theorem scalar_path_recon
    (g : SmoothRiemannianMetric I M)
    (htail : EigenvalueTailSummable (I := I) (M := M) g 0 0)
    {a b : ℝ} (hab : a < b) (N : ℕ)
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ → ℝ)
    {U : Set ℝ} (hU : IsOpen U) (hIccU : Set.Icc a b ⊆ U)
    (hc : ∀ i, ContDiffOn ℝ (N : ℕ) (c i) U)
    (hmass : ∀ j : ℕ, j ≤ N → ∀ m : ℕ,
      ∃ Cm : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ,
        Summable Cm ∧
        ∀ i t, t ∈ Set.Icc a b →
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (iteratedDeriv j (c i) t) ^ 2 ≤ Cm i) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (N : ℕ)
      (fun q : ℝ × M => scalarSpecSum (I := I) (M := M) g c q.1 q.2)
      (Set.Icc a b ×ˢ (Set.univ : Set M)) := by
  refine contMDiffOn_of_locally_contMDiffOn ?_
  rintro ⟨t, x⟩ ⟨_, _⟩
  refine ⟨Set.univ ×ˢ (chartAt H x).source,
    isOpen_univ.prod (chartAt H x).open_source,
    ⟨Set.mem_univ t, mem_chart_source H x⟩, ?_⟩
  simpa only [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter] using
    scalarSpec_local (I := I) (M := M) g htail hab N c
      hU hIccU hc hmass x

end DifferentialGeometry.Analysis.Spectral
