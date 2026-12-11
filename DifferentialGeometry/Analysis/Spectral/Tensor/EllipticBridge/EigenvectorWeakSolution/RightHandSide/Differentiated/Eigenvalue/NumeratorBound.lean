module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.HigherOrderSobolevBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.ArbitraryOrderChartSobolev
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.EigenvalueInverse
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.NumeratorBound
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.CompactSupport
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Data.Finset.BooleanAlgebra
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Nat
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]


open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated

open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
lemma sharp_wkpNorm_coef_mul_factor_le_uniform
    (α : M) (K : ℕ)
    {coef : EuclN → ℝ}
    (hcoef_chart : ContDiffOn ℝ (⊤ : ℕ∞) coef
      (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ factor : EuclN → ℝ,
      MemWkp (d := Module.finrank ℝ E) K 2 factor
          (chartTargetEuclid (I := I) (M := M) α) →
      (factor =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) →
      MemWkp (d := Module.finrank ℝ E) K 2
          (fun y => coef y * factor y)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => coef y * factor y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
              (chartTargetEuclid (I := I) (M := M) α) := by
  exact exists_wkpNorm_mul_le_of_contDiffOn_of_ae_zero_off_compact
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (chartPouKernel_isCompact (I := I) (M := M) α)
    (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)
    hcoef_chart

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma sharp_memWkp_finset_sum
    {α : M} {K : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclN → ℝ}
    (hf : ∀ i ∈ s, MemWkp (d := Module.finrank ℝ E) K 2 (f i)
      (chartTargetEuclid (I := I) (M := M) α)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ∑ i ∈ s, f i y) (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemWkp_zero_fun (d := Module.finrank ℝ E)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open
  | insert i s his ih =>
      have hi : MemWkp (d := Module.finrank ℝ E) K 2 (f i)
          (chartTargetEuclid (I := I) (M := M) α) :=
        hf i (Finset.mem_insert_self _ _)
      have hsum := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have h_eq : (fun y => ∑ j ∈ insert i s, f j y) =
          (fun y => f i y + ∑ j ∈ s, f j y) := by
        funext y; rw [Finset.sum_insert his]
      rw [h_eq]
      exact MemWkp.add (d := Module.finrank ℝ E)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_open hi hsum

omit [CompleteSpace E] in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma iteratedWeakSobolevNorm_sub_le
    {K : ℕ} {Ω : Set EuclN}
    (hΩ : IsOpen Ω) {u v : EuclN → ℝ}
    (hu : MemWkp (d := Module.finrank ℝ E) K 2 u Ω)
    (hv : MemWkp (d := Module.finrank ℝ E) K 2 v Ω) :
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (fun y => u y - v y) Ω ≤
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 u Ω
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 v Ω := by
  classical
  have h_fun : (fun y => u y - v y) = (fun y => u y + (fun y => - v y) y) := by
    funext y; ring
  rw [h_fun]
  have hv_neg : MemWkp (d := Module.finrank ℝ E) K 2 (fun y => - v y) Ω :=
    MemWkp.neg (d := Module.finrank ℝ E) (by norm_num) hΩ hv
  refine le_trans (wkpNorm_add_le (d := Module.finrank ℝ E) (by norm_num) hΩ hu hv_neg) ?_
  have h_neg_eq : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (fun y => - v y) Ω =
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 v Ω := by
    have h_smul : (fun y => - v y) = (fun y => (-1 : ℝ) * v y) := by
      funext y; ring
    rw [h_smul, wkpNorm_const_smul (d := Module.finrank ℝ E) (by norm_num) hΩ hv (-1)]
    simp
  rw [h_neg_eq]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma sharp_wkpNorm_add_sub_add_add_le
    {K : ℕ} {Ω : Set EuclN} (hΩ : IsOpen Ω)
    {u v w x y : EuclN → ℝ}
    (hu : MemWkp (d := Module.finrank ℝ E) K 2 u Ω)
    (hv : MemWkp (d := Module.finrank ℝ E) K 2 v Ω)
    (hw : MemWkp (d := Module.finrank ℝ E) K 2 w Ω)
    (hx : MemWkp (d := Module.finrank ℝ E) K 2 x Ω)
    (hy : MemWkp (d := Module.finrank ℝ E) K 2 y Ω) :
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun z => u z + v z - w z + x z + y z) Ω ≤
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 u Ω +
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 v Ω +
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 w Ω +
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 x Ω +
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 y Ω := by
  have huv := MemWkp.add (d := Module.finrank ℝ E) (by norm_num) hΩ hu hv
  have huvw := MemWkp.sub (d := Module.finrank ℝ E) (by norm_num) hΩ huv hw
  have huvwx := MemWkp.add (d := Module.finrank ℝ E) (by norm_num) hΩ huvw hx
  have h₁ := wkpNorm_add_le (d := Module.finrank ℝ E) (by norm_num) hΩ hu hv
  have h₂ := iteratedWeakSobolevNorm_sub_le (E := E) hΩ huv hw
  have h₃ := wkpNorm_add_le (d := Module.finrank ℝ E) (by norm_num) hΩ huvw hx
  have h₄ := wkpNorm_add_le (d := Module.finrank ℝ E) (by norm_num) hΩ huvwx hy
  exact h₄.trans (add_le_add
    (h₃.trans (add_le_add (h₂.trans (add_le_add h₁ (le_refl _)))
      (le_refl _))) (le_refl _))

omit [CompleteSpace E] in
lemma eigenvectorChartIteratedPartial_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (j K : ℕ)
    (idx : Fin j → Fin (Module.finrank ℝ E)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ j idx)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have h_chart_compact : MemWkp (d := Module.finrank ℝ E) (K + j) 2
      (Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) :=
    Regularity.eigenvector_chartComponent_memWkp_arbitrary (I := I) (M := M)
      g r s i (K + j) α P₀
  exact (IteratedRegularity.eigenvectorChartIteratedPartial_wkpNorm_le_of_memWkp
    (I := I) (M := M) g r s i α P₀ j K h_chart_compact idx).1

omit [CompleteSpace E] in
lemma sharp_invGramDerivCoeff_mul_iteratedPartial_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (CatomA : ℝ) (eAtomA : ℕ) (hCatomA_nn : 0 ≤ CatomA)
    (hAtomA_bd : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (a : Fin (Module.finrank ℝ E)),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomA * (i.fst.val)⁻¹ ^ eAtomA) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ∑ a : Fin (Module.finrank ℝ E),
              ∑ b : Fin (Module.finrank ℝ E),
                (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                      (l (Fin.last m))) y)
                    (EuclideanSpace.single b 1) *
                  eigenvectorChartIteratedPartial (I := I) (M := M)
                    g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * CatomA * (i.fst.val)⁻¹ ^ eAtomA) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  let n : ℕ := Module.finrank ℝ E
  have h_per_pair_exists : ∀ a b : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ factor : EuclN → ℝ,
      MemWkp (d := Module.finrank ℝ E) K 2 factor
          (chartTargetEuclid (I := I) (M := M) α) →
      (factor =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) →
      MemWkp (d := Module.finrank ℝ E) K 2
          (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                  (l (Fin.last m))) y)
                (EuclideanSpace.single b 1) * factor y)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                    (l (Fin.last m))) y)
                  (EuclideanSpace.single b 1) * factor y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
              (chartTargetEuclid (I := I) (M := M) α) :=
    fun a b => sharp_wkpNorm_coef_mul_factor_le_uniform (I := I) (M := M) α K
      (Sobolev.weightedInvGramDerivOnEuclid_fderiv_contDiffOn (I := I) (M := M) g α m l a b)
  let Kab : Fin n → Fin n → ℝ := fun a b => (h_per_pair_exists a b).choose
  have hKab_nn : ∀ a b : Fin n, 0 ≤ Kab a b :=
    fun a b => (h_per_pair_exists a b).choose_spec.1
  have hKab_bd : ∀ a b : Fin n, ∀ factor : EuclN → ℝ,
      MemWkp (d := Module.finrank ℝ E) K 2 factor
          (chartTargetEuclid (I := I) (M := M) α) →
      (factor =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) →
      MemWkp (d := Module.finrank ℝ E) K 2
          (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                  (l (Fin.last m))) y)
                (EuclideanSpace.single b 1) * factor y)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                    (l (Fin.last m))) y)
                  (EuclideanSpace.single b 1) * factor y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (Kab a b) *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
              (chartTargetEuclid (I := I) (M := M) α) :=
    fun a b => (h_per_pair_exists a b).choose_spec.2
  let Csum : ℝ := ∑ a : Fin n, ∑ b : Fin n, Kab a b
  have hCsum_nn : 0 ≤ Csum :=
    Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hKab_nn a b
  refine ⟨Csum, hCsum_nn, fun i => ?_⟩
  have h_iter_mem : ∀ a : Fin n,
      MemWkp (d := Module.finrank ℝ E) K 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
        (chartTargetEuclid (I := I) (M := M) α) := fun a =>
    eigenvectorChartIteratedPartial_memWkp (I := I) (M := M) g r s i α P₀ (m + 1) K
      (Fin.cons a (Fin.init l))
  have h_iter_ae_zero : ∀ a : Fin n,
      eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l))
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) := fun a =>
    IteratedRegularity.eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l))
  have h_per_pair_bd : ∀ a b : Fin n,
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                  (l (Fin.last m))) y)
                (EuclideanSpace.single b 1) *
            eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
    intro a b
    obtain ⟨_h_mem, h_bd⟩ := hKab_bd a b _ (h_iter_mem a) (h_iter_ae_zero a)
    refine le_trans h_bd ?_
    refine le_trans (mul_le_mul' (le_refl _) (hAtomA_bd i a)) ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hKab_nn a b),
      mul_assoc (Kab a b) CatomA]
  have h_per_pair_mem : ∀ a b : Fin n,
      MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                (l (Fin.last m))) y)
              (EuclideanSpace.single b 1) *
          eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
        (chartTargetEuclid (I := I) (M := M) α) :=
    fun a b => (hKab_bd a b _ (h_iter_mem a) (h_iter_ae_zero a)).1
  have h_inner_mem : ∀ a : Fin n,
      MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => ∑ b : Fin n,
          (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                (l (Fin.last m))) y)
              (EuclideanSpace.single b 1) *
            eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
        (chartTargetEuclid (I := I) (M := M) α) :=
    fun a => sharp_memWkp_finset_sum (α := α) (K := K) Finset.univ
      (fun b _ => h_per_pair_mem a b)
  have h_inner_tri : ∀ a : Fin n,
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ∑ b : Fin n,
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                  (l (Fin.last m))) y)
                (EuclideanSpace.single b 1) *
              eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ∑ b : Fin n,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                    (l (Fin.last m))) y)
                  (EuclideanSpace.single b 1) *
              eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
            (chartTargetEuclid (I := I) (M := M) α) :=
    fun a => wkpNorm_sum_le (d := Module.finrank ℝ E) (by norm_num) hΩ_open
      Finset.univ _ (fun b _ => h_per_pair_mem a b)
  have h_outer_tri :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ∑ a : Fin n, ∑ b : Fin n,
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                  (l (Fin.last m))) y)
                (EuclideanSpace.single b 1) *
              eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ∑ a : Fin n,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ∑ b : Fin n,
              (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
                    (l (Fin.last m))) y)
                  (EuclideanSpace.single b 1) *
                eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y)
            (chartTargetEuclid (I := I) (M := M) α) :=
    wkpNorm_sum_le (d := Module.finrank ℝ E) (by norm_num) hΩ_open Finset.univ
      _ (fun a _ => h_inner_mem a)
  refine le_trans h_outer_tri ?_
  refine le_trans (Finset.sum_le_sum (fun a _ =>
    (h_inner_tri a).trans (Finset.sum_le_sum (fun b _ => h_per_pair_bd a b)))) ?_
  have h1 : (0 : ℝ) ≤ (i.fst.val)⁻¹ := by
    have := Differentiated.Lp.eigen_inv_one_le (I := I) (M := M) g r s i
    linarith
  have h2 : 0 ≤ (i.fst.val)⁻¹ ^ eAtomA := pow_nonneg h1 _
  have hk_nn_full : ∀ a b : Fin n,
      0 ≤ Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA := fun a b =>
    mul_nonneg (mul_nonneg (hKab_nn a b) hCatomA_nn) h2
  have hpull1 :
      ∑ a : Fin n, ∑ b : Fin n,
          ENNReal.ofReal (Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖
        = (∑ a : Fin n, ∑ b : Fin n,
            ENNReal.ofReal (Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA)) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
  have hpull2 :
      ∑ a : Fin n, ∑ b : Fin n,
          ENNReal.ofReal (Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA)
        = ENNReal.ofReal
            (∑ a : Fin n, ∑ b : Fin n,
              Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA) := by
    rw [show (∑ a : Fin n, ∑ b : Fin n,
              ENNReal.ofReal (Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA)) =
            ∑ a : Fin n, ENNReal.ofReal
              (∑ b : Fin n, Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA) from ?_,
        ← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
          (fun a _ => Finset.sum_nonneg (fun b _ => hk_nn_full a b))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (fun b _ => hk_nn_full a b)]
  have hcollapse : ∑ a : Fin n, ∑ b : Fin n,
        Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA =
      Csum * CatomA * (i.fst.val)⁻¹ ^ eAtomA := by
    change ∑ a : Fin n, ∑ b : Fin n,
        Kab a b * CatomA * (i.fst.val)⁻¹ ^ eAtomA =
      (∑ a : Fin n, ∑ b : Fin n, Kab a b) * CatomA * (i.fst.val)⁻¹ ^ eAtomA
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [hpull1, hpull2, hcollapse]

omit [CompleteSpace E] in
lemma sharp_invGramCoeff_mul_iteratedPartialWeakDeriv_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (CatomB : ℝ) (eAtomB : ℕ) (hCatomB_nn : 0 ≤ CatomB)
    (hAtomB_bd : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (a b : Fin (Module.finrank ℝ E)),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 b
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomB * (i.fst.val)⁻¹ ^ eAtomB) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ∑ a : Fin (Module.finrank ℝ E),
              ∑ b : Fin (Module.finrank ℝ E),
                weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
                  DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                    (d := Module.finrank ℝ E) 2 b
                    (eigenvectorChartIteratedPartial (I := I) (M := M)
                      g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
                    (chartTargetEuclid (I := I) (M := M) α) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * CatomB * (i.fst.val)⁻¹ ^ eAtomB) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  let n : ℕ := Module.finrank ℝ E
  have h_per_pair_exists : ∀ a b : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ factor : EuclN → ℝ,
      MemWkp (d := Module.finrank ℝ E) K 2 factor
          (chartTargetEuclid (I := I) (M := M) α) →
      (factor =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) →
      MemWkp (d := Module.finrank ℝ E) K 2
          (fun y => weightedInvGramDerivOnEuclid (I := I) g α a b
              (l (Fin.last m)) y * factor y)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => weightedInvGramDerivOnEuclid (I := I) g α a b
                (l (Fin.last m)) y * factor y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
              (chartTargetEuclid (I := I) (M := M) α) :=
    fun a b => sharp_wkpNorm_coef_mul_factor_le_uniform (I := I) (M := M) α K
      (weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α a b (l (Fin.last m)))
  let Kab : Fin n → Fin n → ℝ := fun a b => (h_per_pair_exists a b).choose
  have hKab_nn : ∀ a b : Fin n, 0 ≤ Kab a b :=
    fun a b => (h_per_pair_exists a b).choose_spec.1
  have hKab_bd : ∀ a b : Fin n, ∀ factor : EuclN → ℝ,
      MemWkp (d := Module.finrank ℝ E) K 2 factor
          (chartTargetEuclid (I := I) (M := M) α) →
      (factor =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) →
      MemWkp (d := Module.finrank ℝ E) K 2
          (fun y => weightedInvGramDerivOnEuclid (I := I) g α a b
              (l (Fin.last m)) y * factor y)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => weightedInvGramDerivOnEuclid (I := I) g α a b
                (l (Fin.last m)) y * factor y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (Kab a b) *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
              (chartTargetEuclid (I := I) (M := M) α) :=
    fun a b => (h_per_pair_exists a b).choose_spec.2
  let Csum : ℝ := ∑ a : Fin n, ∑ b : Fin n, Kab a b
  have hCsum_nn : 0 ≤ Csum :=
    Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hKab_nn a b
  refine ⟨Csum, hCsum_nn, fun i => ?_⟩
  have h_inner_memWkp_succ : ∀ a : Fin n,
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
        (chartTargetEuclid (I := I) (M := M) α) := fun a =>
    eigenvectorChartIteratedPartial_memWkp (I := I) (M := M) g r s i α P₀ (m + 1) (K + 1)
      (Fin.cons a (Fin.init l))
  have h_chosen_mem : ∀ a b : Fin n,
      MemWkp (d := Module.finrank ℝ E) K 2
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 b
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
    fun a b => (h_inner_memWkp_succ a).chosenWeakPartial_mem b
  have h_iter_ae_zero : ∀ a : Fin n,
      eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l))
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) := fun a =>
    IteratedRegularity.eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l))
  have h_chosen_ae_zero : ∀ a b : Fin n,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 b
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α)
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) :=
    fun a b => IteratedRegularity.chosenWeakPartialOrZero_ae_zero_off_chartPouKernel_of_ae_zero
      (I := I) (M := M) α (h_iter_ae_zero a) b
  have h_per_pair_bd : ∀ a b : Fin n,
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => weightedInvGramDerivOnEuclid (I := I) g α a b
              (l (Fin.last m)) y *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) 2 b
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
              (chartTargetEuclid (I := I) (M := M) α) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
    intro a b
    obtain ⟨_h_mem, h_bd⟩ := hKab_bd a b _ (h_chosen_mem a b) (h_chosen_ae_zero a b)
    refine le_trans h_bd ?_
    refine le_trans (mul_le_mul' (le_refl _) (hAtomB_bd i a b)) ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hKab_nn a b),
      mul_assoc (Kab a b) CatomB]
  have h_per_pair_mem : ∀ a b : Fin n,
      MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => weightedInvGramDerivOnEuclid (I := I) g α a b
            (l (Fin.last m)) y *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 b
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α) y)
        (chartTargetEuclid (I := I) (M := M) α) :=
    fun a b => (hKab_bd a b _ (h_chosen_mem a b) (h_chosen_ae_zero a b)).1
  have h_inner_mem : ∀ a : Fin n,
      MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => ∑ b : Fin n,
          weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) 2 b
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
              (chartTargetEuclid (I := I) (M := M) α) y)
        (chartTargetEuclid (I := I) (M := M) α) :=
    fun a => sharp_memWkp_finset_sum (α := α) (K := K) Finset.univ
      (fun b _ => h_per_pair_mem a b)
  have h_inner_tri : ∀ a : Fin n,
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ∑ b : Fin n,
            weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
              DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                (d := Module.finrank ℝ E) 2 b
                (eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
                (chartTargetEuclid (I := I) (M := M) α) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ∑ b : Fin n,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => weightedInvGramDerivOnEuclid (I := I) g α a b
                (l (Fin.last m)) y *
              DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                (d := Module.finrank ℝ E) 2 b
                (eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
                (chartTargetEuclid (I := I) (M := M) α) y)
            (chartTargetEuclid (I := I) (M := M) α) :=
    fun a => wkpNorm_sum_le (d := Module.finrank ℝ E) (by norm_num) hΩ_open
      Finset.univ _ (fun b _ => h_per_pair_mem a b)
  have h_outer_tri :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ∑ a : Fin n, ∑ b : Fin n,
            weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
              DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                (d := Module.finrank ℝ E) 2 b
                (eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
                (chartTargetEuclid (I := I) (M := M) α) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ∑ a : Fin n,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ∑ b : Fin n,
              weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
                DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                  (d := Module.finrank ℝ E) 2 b
                  (eigenvectorChartIteratedPartial (I := I) (M := M)
                    g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
                  (chartTargetEuclid (I := I) (M := M) α) y)
            (chartTargetEuclid (I := I) (M := M) α) :=
    wkpNorm_sum_le (d := Module.finrank ℝ E) (by norm_num) hΩ_open Finset.univ
      _ (fun a _ => h_inner_mem a)
  refine le_trans h_outer_tri ?_
  refine le_trans (Finset.sum_le_sum (fun a _ =>
    (h_inner_tri a).trans (Finset.sum_le_sum (fun b _ => h_per_pair_bd a b)))) ?_
  have h1 : (0 : ℝ) ≤ (i.fst.val)⁻¹ := by
    have := Differentiated.Lp.eigen_inv_one_le (I := I) (M := M) g r s i
    linarith
  have h2 : 0 ≤ (i.fst.val)⁻¹ ^ eAtomB := pow_nonneg h1 _
  have hk_nn_full : ∀ a b : Fin n,
      0 ≤ Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB := fun a b =>
    mul_nonneg (mul_nonneg (hKab_nn a b) hCatomB_nn) h2
  have hpull1 :
      ∑ a : Fin n, ∑ b : Fin n,
          ENNReal.ofReal (Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖
        = (∑ a : Fin n, ∑ b : Fin n,
            ENNReal.ofReal (Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB)) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
  have hpull2 :
      ∑ a : Fin n, ∑ b : Fin n,
          ENNReal.ofReal (Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB)
        = ENNReal.ofReal
            (∑ a : Fin n, ∑ b : Fin n,
              Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB) := by
    rw [show (∑ a : Fin n, ∑ b : Fin n,
              ENNReal.ofReal (Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB)) =
            ∑ a : Fin n, ENNReal.ofReal
              (∑ b : Fin n, Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB) from ?_,
        ← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
          (fun a _ => Finset.sum_nonneg (fun b _ => hk_nn_full a b))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (fun b _ => hk_nn_full a b)]
  have hcollapse : ∑ a : Fin n, ∑ b : Fin n,
        Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB =
      Csum * CatomB * (i.fst.val)⁻¹ ^ eAtomB := by
    change ∑ a : Fin n, ∑ b : Fin n,
        Kab a b * CatomB * (i.fst.val)⁻¹ ^ eAtomB =
      (∑ a : Fin n, ∑ b : Fin n, Kab a b) * CatomB * (i.fst.val)⁻¹ ^ eAtomB
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [hpull1, hpull2, hcollapse]

omit [CompleteSpace E] in
lemma sharp_densityDeriv_mul_iteratedPartial_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (CatomC : ℝ) (eAtomC : ℕ)
    (hAtomC_bd : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m (Fin.init l))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomC * (i.fst.val)⁻¹ ^ eAtomC) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y =>
              densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
                eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ m (Fin.init l) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * CatomC * (i.fst.val)⁻¹ ^ eAtomC) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  obtain ⟨Kc, hKc_nn, hKc⟩ := sharp_wkpNorm_coef_mul_factor_le_uniform
    (I := I) (M := M) α K
    (densityDerivOnEuclid_contDiffOn (I := I) g α (l (Fin.last m)))
  refine ⟨Kc, hKc_nn, fun i => ?_⟩
  have h_iter_mem : MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ m (Fin.init l))
      (chartTargetEuclid (I := I) (M := M) α) :=
    eigenvectorChartIteratedPartial_memWkp (I := I) (M := M) g r s i α P₀ m K (Fin.init l)
  have h_iter_ae_zero :
      eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m (Fin.init l)
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) :=
    IteratedRegularity.eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ m (Fin.init l)
  obtain ⟨_h_mem, h_bd⟩ := hKc _ h_iter_mem h_iter_ae_zero
  refine le_trans h_bd ?_
  refine le_trans (mul_le_mul' (le_refl _) (hAtomC_bd i)) ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hKc_nn, mul_assoc Kc CatomC]

omit [CompleteSpace E] in
lemma sharp_densityDeriv_mul_prevChartFun_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → EuclN → ℝ)
    (h_prev_mem : ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      MemWkp (d := Module.finrank ℝ E) K 2 (fChartEffectivePrev i)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_zero : ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      fChartEffectivePrev i =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)))
    (CatomD : ℝ) (eAtomD : ℕ)
    (hAtomD_bd : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (fChartEffectivePrev i)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomD * (i.fst.val)⁻¹ ^ eAtomD) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y =>
              densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
                fChartEffectivePrev i y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * CatomD * (i.fst.val)⁻¹ ^ eAtomD) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  obtain ⟨Kc, hKc_nn, hKc⟩ := sharp_wkpNorm_coef_mul_factor_le_uniform
    (I := I) (M := M) α K
    (densityDerivOnEuclid_contDiffOn (I := I) g α (l (Fin.last m)))
  refine ⟨Kc, hKc_nn, fun i => ?_⟩
  obtain ⟨_h_mem, h_bd⟩ := hKc _ (h_prev_mem i) (h_prev_zero i)
  refine le_trans h_bd ?_
  refine le_trans (mul_le_mul' (le_refl _) (hAtomD_bd i)) ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hKc_nn, mul_assoc Kc CatomD]

omit [CompleteSpace E] in
lemma sharp_density_mul_prevChartFunWeakDeriv_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → EuclN → ℝ)
    (h_prev_mem_succ : ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2 (fChartEffectivePrev i)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_zero : ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      fChartEffectivePrev i =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)))
    (CatomE : ℝ) (eAtomE : ℕ)
    (hAtomE_bd : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 (l (Fin.last m))
            (fChartEffectivePrev i)
            (chartTargetEuclid (I := I) (M := M) α))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomE * (i.fst.val)⁻¹ ^ eAtomE) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y =>
              densityOnEuclid (I := I) g α y *
                DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                  (d := Module.finrank ℝ E) 2 (l (Fin.last m))
                  (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * CatomE * (i.fst.val)⁻¹ ^ eAtomE) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  obtain ⟨Kc, hKc_nn, hKc⟩ := sharp_wkpNorm_coef_mul_factor_le_uniform
    (I := I) (M := M) α K (densityOnEuclid_contDiffOn (I := I) g α)
  refine ⟨Kc, hKc_nn, fun i => ?_⟩
  have h_chosen_mem : MemWkp (d := Module.finrank ℝ E) K 2
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 (l (Fin.last m))
        (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α))
      (chartTargetEuclid (I := I) (M := M) α) :=
    (h_prev_mem_succ i).chosenWeakPartial_mem (l (Fin.last m))
  have h_chosen_ae_zero :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 (l (Fin.last m))
          (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α)
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) :=
    IteratedRegularity.chosenWeakPartialOrZero_ae_zero_off_chartPouKernel_of_ae_zero
      (I := I) (M := M) α (h_prev_zero i) (l (Fin.last m))
  obtain ⟨_h_mem, h_bd⟩ := hKc _ h_chosen_mem h_chosen_ae_zero
  refine le_trans h_bd ?_
  refine le_trans (mul_le_mul' (le_refl _) (hAtomE_bd i)) ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hKc_nn, mul_assoc Kc CatomE]

omit [CompleteSpace E] in
theorem eigenvectorChartRHSDiffNumerator_wkpNorm_le_chartcpt_sharp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → EuclN → ℝ)
    (CatomA : ℝ) (eAtomA : ℕ) (hCatomA_nn : 0 ≤ CatomA)
    (hAtomA_bd : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (a : Fin (Module.finrank ℝ E)),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomA * (i.fst.val)⁻¹ ^ eAtomA) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (CatomB : ℝ) (eAtomB : ℕ) (hCatomB_nn : 0 ≤ CatomB)
    (hAtomB_bd : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (a b : Fin (Module.finrank ℝ E)),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 b
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomB * (i.fst.val)⁻¹ ^ eAtomB) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (CatomC : ℝ) (eAtomC : ℕ) (hCatomC_nn : 0 ≤ CatomC)
    (hAtomC_bd : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m (Fin.init l))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomC * (i.fst.val)⁻¹ ^ eAtomC) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (CatomD : ℝ) (eAtomD : ℕ) (hCatomD_nn : 0 ≤ CatomD)
    (hAtomD_bd : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (fChartEffectivePrev i)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomD * (i.fst.val)⁻¹ ^ eAtomD) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (CatomE : ℝ) (eAtomE : ℕ) (hCatomE_nn : 0 ≤ CatomE)
    (hAtomE_bd : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 (l (Fin.last m))
            (fChartEffectivePrev i)
            (chartTargetEuclid (I := I) (M := M) α))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomE * (i.fst.val)⁻¹ ^ eAtomE) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (h_prev_mem_succ : ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2 (fChartEffectivePrev i)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_zero : ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      fChartEffectivePrev i =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) :
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => eigenvectorChartRHSDiffNumerator (I := I) (M := M)
              g r s i α P₀ m l (fChartEffectivePrev i) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ e) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  have h_prev_mem_K : ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      MemWkp (d := Module.finrank ℝ E) K 2 (fChartEffectivePrev i)
        (chartTargetEuclid (I := I) (M := M) α) := fun i =>
    (h_prev_mem_succ i).le_of_le (Nat.le_succ K)
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    sharp_invGramDerivCoeff_mul_iteratedPartial_wkpNorm_le (I := I) (M := M) g r s α P₀ m K l
      CatomA eAtomA hCatomA_nn hAtomA_bd
  obtain ⟨CB, hCB_nn, hCB⟩ :=
    sharp_invGramCoeff_mul_iteratedPartialWeakDeriv_wkpNorm_le (I := I) (M := M) g r s α P₀ m K l
      CatomB eAtomB hCatomB_nn hAtomB_bd
  obtain ⟨CC, hCC_nn, hCC⟩ :=
    sharp_densityDeriv_mul_iteratedPartial_wkpNorm_le (I := I) (M := M) g r s α P₀ m K l
      CatomC eAtomC hAtomC_bd
  obtain ⟨CD, hCD_nn, hCD⟩ :=
    sharp_densityDeriv_mul_prevChartFun_wkpNorm_le (I := I) (M := M) g r s α m K l
      fChartEffectivePrev h_prev_mem_K h_prev_zero CatomD eAtomD hAtomD_bd
  obtain ⟨CE, hCE_nn, hCE⟩ :=
    sharp_density_mul_prevChartFunWeakDeriv_wkpNorm_le (I := I) (M := M) g r s α m K l
      fChartEffectivePrev h_prev_mem_succ h_prev_zero CatomE eAtomE hAtomE_bd
  let C5 : Fin 5 → ℝ :=
    ![CA * CatomA, CB * CatomB, CC * CatomC, CD * CatomD, CE * CatomE]
  let e5 : Fin 5 → ℕ := ![eAtomA, eAtomB, eAtomC, eAtomD, eAtomE]
  have hCA_prod_nn : 0 ≤ CA * CatomA := mul_nonneg hCA_nn hCatomA_nn
  have hCB_prod_nn : 0 ≤ CB * CatomB := mul_nonneg hCB_nn hCatomB_nn
  have hCC_prod_nn : 0 ≤ CC * CatomC := mul_nonneg hCC_nn hCatomC_nn
  have hCD_prod_nn : 0 ≤ CD * CatomD := mul_nonneg hCD_nn hCatomD_nn
  have hCE_prod_nn : 0 ≤ CE * CatomE := mul_nonneg hCE_nn hCatomE_nn
  have hC5_nn : ∀ j, 0 ≤ C5 j := by
    intro j
    fin_cases j
    · simpa [C5] using hCA_prod_nn
    · simpa [C5] using hCB_prod_nn
    · simpa [C5] using hCC_prod_nn
    · simpa [C5] using hCD_prod_nn
    · simpa [C5] using hCE_prod_nn
  refine ⟨∑ j, C5 j, Finset.univ.sup e5, Finset.sum_nonneg (fun j _ => hC5_nn j), fun i => ?_⟩
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  set Rhs : ℝ≥0∞ := ENNReal.ofReal
      ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i‖ with hRhs_def
  set layerA : EuclN → ℝ := fun y => ∑ a : Fin (Module.finrank ℝ E),
    ∑ b : Fin (Module.finrank ℝ E),
      (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
            (l (Fin.last m))) y)
          (EuclideanSpace.single b 1) *
        eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)) y with hlayerA_def
  set layerB : EuclN → ℝ := fun y => ∑ a : Fin (Module.finrank ℝ E),
    ∑ b : Fin (Module.finrank ℝ E),
      weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 b
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α) y with hlayerB_def
  set layerC : EuclN → ℝ := fun y =>
    densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
      eigenvectorChartIteratedPartial (I := I) (M := M) g r s i α P₀
        m (Fin.init l) y with hlayerC_def
  set layerD : EuclN → ℝ := fun y =>
    densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
      fChartEffectivePrev i y with hlayerD_def
  set layerE : EuclN → ℝ := fun y =>
    densityOnEuclid (I := I) g α y *
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 (l (Fin.last m))
        (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α) y
    with hlayerE_def
  have h_num_eq : (fun y => eigenvectorChartRHSDiffNumerator
      (I := I) (M := M)
      g r s i α P₀ m l (fChartEffectivePrev i) y) =
      fun y => layerA y + layerB y - layerC y + layerD y + layerE y := rfl
  have hmul_mem {coef factor : EuclN → ℝ}
      (hcoef : ContDiffOn ℝ (⊤ : ℕ∞) coef
        (chartTargetEuclid (I := I) (M := M) α))
      (hfactor : MemWkp (d := Module.finrank ℝ E) K 2 factor
        (chartTargetEuclid (I := I) (M := M) α))
      (hzero : factor =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) :
      MemWkp (d := Module.finrank ℝ E) K 2 (fun y => coef y * factor y)
        (chartTargetEuclid (I := I) (M := M) α) := by
    obtain ⟨_, _, hcoef_mul⟩ :=
      sharp_wkpNorm_coef_mul_factor_le_uniform (I := I) (M := M) α K hcoef
    exact (hcoef_mul factor hfactor hzero).1
  have hA_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerA
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine sharp_memWkp_finset_sum (α := α) (K := K) Finset.univ
      (fun a _ => ?_)
    refine sharp_memWkp_finset_sum (α := α) (K := K) Finset.univ
      (fun b _ => ?_)
    exact hmul_mem
      (Sobolev.weightedInvGramDerivOnEuclid_fderiv_contDiffOn (I := I) (M := M) g α m l a b)
      (eigenvectorChartIteratedPartial_memWkp (I := I) (M := M) g r s i α P₀ (m + 1) K
        (Fin.cons a (Fin.init l)))
      (IteratedRegularity.eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ (m + 1)
        (Fin.cons a (Fin.init l)))
  have hB_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerB
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine sharp_memWkp_finset_sum (α := α) (K := K) Finset.univ
      (fun a _ => ?_)
    refine sharp_memWkp_finset_sum (α := α) (K := K) Finset.univ
      (fun b _ => ?_)
    have h_chosen_mem : MemWkp (d := Module.finrank ℝ E) K 2
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 b
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      (eigenvectorChartIteratedPartial_memWkp (I := I) (M := M) g r s i α P₀ (m + 1)
        (K + 1) (Fin.cons a (Fin.init l))).chosenWeakPartial_mem b
    have h_chosen_ae_zero :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 b
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α)
          =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α \
              chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) :=
      IteratedRegularity.chosenWeakPartialOrZero_ae_zero_off_chartPouKernel_of_ae_zero
        (I := I) (M := M) α
        (IteratedRegularity.eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
          (I := I) (M := M) g r s i α P₀ (m + 1)
          (Fin.cons a (Fin.init l))) b
    exact hmul_mem
      (weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α a b (l (Fin.last m)))
      h_chosen_mem h_chosen_ae_zero
  have hC_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerC
      (chartTargetEuclid (I := I) (M := M) α) := by
    exact hmul_mem
      (densityDerivOnEuclid_contDiffOn (I := I) g α (l (Fin.last m)))
      (eigenvectorChartIteratedPartial_memWkp (I := I) (M := M) g r s i α P₀ m K
        (Fin.init l))
      (IteratedRegularity.eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ m (Fin.init l))
  have hD_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerD
      (chartTargetEuclid (I := I) (M := M) α) := by
    exact hmul_mem
      (densityDerivOnEuclid_contDiffOn (I := I) g α (l (Fin.last m)))
      (h_prev_mem_K i) (h_prev_zero i)
  have hE_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerE
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_chosen_mem : MemWkp (d := Module.finrank ℝ E) K 2
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 (l (Fin.last m))
          (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      (h_prev_mem_succ i).chosenWeakPartial_mem (l (Fin.last m))
    have h_chosen_ae_zero :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 (l (Fin.last m))
            (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α)
          =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α \
              chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) :=
      IteratedRegularity.chosenWeakPartialOrZero_ae_zero_off_chartPouKernel_of_ae_zero
        (I := I) (M := M) α (h_prev_zero i) (l (Fin.last m))
    exact hmul_mem (densityOnEuclid_contDiffOn (I := I) g α)
      h_chosen_mem h_chosen_ae_zero
  rw [h_num_eq]
  have h_tri := sharp_wkpNorm_add_sub_add_add_le (E := E)
    hΩ_open hA_mem hB_mem hC_mem hD_mem hE_mem
  refine le_trans h_tri ?_
  let x5 : Fin 5 → ℝ≥0∞ := ![
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerA
      (chartTargetEuclid (I := I) (M := M) α),
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerB
      (chartTargetEuclid (I := I) (M := M) α),
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerC
      (chartTargetEuclid (I := I) (M := M) α),
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerD
      (chartTargetEuclid (I := I) (M := M) α),
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerE
      (chartTargetEuclid (I := I) (M := M) α)]
  have hx5 : ∀ j, x5 j ≤
      ENNReal.ofReal (C5 j * (i.fst.val)⁻¹ ^ e5 j) * Rhs := by
    intro j
    fin_cases j
    · simpa [x5, C5, e5, hRhs_def, mul_assoc] using hCA i
    · simpa [x5, C5, e5, hRhs_def, mul_assoc] using hCB i
    · simpa [x5, C5, e5, hRhs_def, mul_assoc] using hCC i
    · simpa [x5, C5, e5, hRhs_def, mul_assoc] using hCD i
    · simpa [x5, C5, e5, hRhs_def, mul_assoc] using hCE i
  have hμ : 0 < i.fst.val ∧ i.fst.val ≤ 1 :=
    one_le_inv_iff₀.mp
      (Differentiated.Lp.eigen_inv_one_le (I := I) (M := M) g r s i)
  have hsum := DifferentialGeometry.Analysis.Estimates.finset_sum_le_of_le_ofReal_mul_pow_inv
    (μ := i.fst.val) hμ.1 hμ.2 x5 C5 e5 Rhs hC5_nn hx5
  simpa [x5, Fin.sum_univ_succ, add_assoc] using hsum




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue

end
