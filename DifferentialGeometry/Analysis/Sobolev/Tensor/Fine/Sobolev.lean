module

public import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.SmoothMulQuant
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Completeness.IteratedSobolevQuot
public import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Wkp.Quotient
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.UniformSpace.Pi

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Tensor

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qone_smul
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qsmul (I := I) (M := M) r s k p hp 1 a = a := by
  refine Quotient.inductionOn a ?_
  intro S
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) (1 • S) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp) S
  rw [one_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qmul_smul
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (a b : ℝ)
    (u : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qsmul (I := I) (M := M) r s k p hp (a * b) u =
      qsmul (I := I) (M := M) r s k p hp a
        (qsmul (I := I) (M := M) r s k p hp b u) := by
  refine Quotient.inductionOn u ?_
  intro S
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) ((a * b) • S) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp)
      (a • b • S)
  rw [mul_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qsmul_zero
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℝ) :
    qsmul (I := I) (M := M) r s k p hp c
        (qzero (I := I) (M := M) r s k p hp) =
      qzero (I := I) (M := M) r s k p hp := by
  apply Quotient.sound
  change TensorAEEq (I := I) (M := M)
    (c • (0 : RSTensorSection I M r s)) 0
  rw [smul_zero]
  exact TensorAEEq.rfl (I := I) (M := M) 0

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qsmul_add
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℝ)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qsmul (I := I) (M := M) r s k p hp c
        (qadd (I := I) (M := M) r s k p hp a b) =
      qadd (I := I) (M := M) r s k p hp
        (qsmul (I := I) (M := M) r s k p hp c a)
        (qsmul (I := I) (M := M) r s k p hp c b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro S T
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) (c • (S + T)) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp)
      (c • S + c • T)
  rw [smul_add]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qadd_smul
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (a b : ℝ)
    (u : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qsmul (I := I) (M := M) r s k p hp (a + b) u =
      qadd (I := I) (M := M) r s k p hp
        (qsmul (I := I) (M := M) r s k p hp a u)
        (qsmul (I := I) (M := M) r s k p hp b u) := by
  refine Quotient.inductionOn u ?_
  intro S
  change Quotient.mk
      (tensorChartSetoid (I := I) (M := M) r s k p hp) ((a + b) • S) =
    Quotient.mk (tensorChartSetoid (I := I) (M := M) r s k p hp)
      (a • S + b • S)
  rw [add_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem qzero_smul
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    qsmul (I := I) (M := M) r s k p hp 0 u =
      qzero (I := I) (M := M) r s k p hp := by
  refine Quotient.inductionOn u ?_
  intro S
  simp only [qsmul_mk, qzero, zero_smul]
  rfl

@[reducible] noncomputable instance tensorQZero
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Zero (WkpTensorQuot (I := I) (M := M) r s k p hp) :=
  ⟨qzero (I := I) (M := M) r s k p hp⟩

@[reducible] noncomputable instance tensorQAdd
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Add (WkpTensorQuot (I := I) (M := M) r s k p hp) :=
  ⟨qadd (I := I) (M := M) r s k p hp⟩

@[reducible] noncomputable instance tensorQNeg
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Neg (WkpTensorQuot (I := I) (M := M) r s k p hp) :=
  ⟨qneg (I := I) (M := M) r s k p hp⟩

@[reducible] private noncomputable instance tensorQSub
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Sub (WkpTensorQuot (I := I) (M := M) r s k p hp) :=
  ⟨qsub (I := I) (M := M) r s k p hp⟩

@[reducible] noncomputable def tensorQAddGroup
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    AddCommGroup (WkpTensorQuot (I := I) (M := M) r s k p hp) where
  zero := qzero (I := I) (M := M) r s k p hp
  add := qadd (I := I) (M := M) r s k p hp
  neg := qneg (I := I) (M := M) r s k p hp
  sub := qsub (I := I) (M := M) r s k p hp
  add_assoc := qadd_assoc (I := I) (M := M) r s k hp
  zero_add := qzero_add (I := I) (M := M) r s k hp
  add_zero := qadd_zero (I := I) (M := M) r s k hp
  add_comm := qadd_comm (I := I) (M := M) r s k hp
  neg_add_cancel := qneg_add_self (I := I) (M := M) r s k hp
  sub_eq_add_neg := qsub_eq_add_neg (I := I) (M := M) r s k hp
  nsmul := nsmulRec
  zsmul := zsmulRec

@[reducible] noncomputable instance tensorQAddGroupInst
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    AddCommGroup (WkpTensorQuot (I := I) (M := M) r s k p hp) :=
  tensorQAddGroup (I := I) (M := M) r s k p hp

@[reducible] noncomputable def tensorQModule
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    @Module ℝ
      (WkpTensorQuot (I := I) (M := M) r s k p hp)
      _ (tensorQAddGroup (I := I) (M := M) r s k p hp).toAddCommMonoid where
  smul := fun c => qsmul (I := I) (M := M) r s k p hp c
  one_smul := qone_smul (I := I) (M := M) r s k hp
  mul_smul := qmul_smul (I := I) (M := M) r s k hp
  smul_zero := qsmul_zero (I := I) (M := M) r s k hp
  smul_add := qsmul_add (I := I) (M := M) r s k hp
  add_smul := qadd_smul (I := I) (M := M) r s k hp
  zero_smul := qzero_smul (I := I) (M := M) r s k hp

@[reducible] private noncomputable instance tensorQModuleInst
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Module ℝ (WkpTensorQuot (I := I) (M := M) r s k p hp) :=
  tensorQModule (I := I) (M := M) r s k p hp

@[reducible] noncomputable def tensorQNorm
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Norm (WkpTensorQuot (I := I) (M := M) r s k p hp) where
  norm a :=
    (wkpTensorQNorm (I := I) (M := M) r s k p hp a).toReal

@[reducible] private noncomputable instance tensorQNormInst
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Norm (WkpTensorQuot (I := I) (M := M) r s k p hp) :=
  tensorQNorm (I := I) (M := M) r s k p hp

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorQCore
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    @NormedSpace.Core ℝ
      (WkpTensorQuot (I := I) (M := M) r s k p hp)
      _ (tensorQAddGroup (I := I) (M := M) r s k p hp)
      (tensorQModule (I := I) (M := M) r s k p hp)
      (tensorQNorm (I := I) (M := M) r s k p hp) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c a := by
    change (wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qsmul (I := I) (M := M) r s k p hp c a)).toReal =
      ‖c‖ *
        (wkpTensorQNorm (I := I) (M := M) r s k p hp a).toReal
    rw [qnorm_smul (I := I) (M := M) r s k hp,
      ENNReal.toReal_mul]
    norm_cast
  norm_triangle a b := by
    change (wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qadd (I := I) (M := M) r s k p hp a b)).toReal ≤
      (wkpTensorQNorm (I := I) (M := M) r s k p hp a).toReal +
        (wkpTensorQNorm (I := I) (M := M) r s k p hp b).toReal
    have ha_ne : wkpTensorQNorm (I := I) (M := M) r s k p hp a ≠ ⊤ :=
      (qnorm_lt_top (I := I) (M := M) r s k hp a).ne
    have hb_ne : wkpTensorQNorm (I := I) (M := M) r s k p hp b ≠ ⊤ :=
      (qnorm_lt_top (I := I) (M := M) r s k hp b).ne
    have hadd := qnorm_add_le (I := I) (M := M) r s k hp a b
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ha_ne, hb_ne⟩) hadd
    rwa [ENNReal.toReal_add ha_ne hb_ne] at hreal
  norm_eq_zero_iff a := by
    change (wkpTensorQNorm (I := I) (M := M) r s k p hp a).toReal = 0 ↔
      a = qzero (I := I) (M := M) r s k p hp
    constructor
    · intro hzero
      rcases (ENNReal.toReal_eq_zero_iff _).mp hzero with hqzero | hqtop
      · exact (qnorm_eq_zero (I := I) (M := M) r s k hp a).mp hqzero
      · exact ((qnorm_lt_top (I := I) (M := M) r s k hp a).ne hqtop).elim
    · intro ha
      rw [ha, qnorm_zero (I := I) (M := M) r s k hp]
      exact ENNReal.toReal_zero

@[reducible] noncomputable def tensorQNormedGroup
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    NormedAddCommGroup
      (WkpTensorQuot (I := I) (M := M) r s k p hp) :=
  @NormedAddCommGroup.ofCore ℝ
    (WkpTensorQuot (I := I) (M := M) r s k p hp)
    _ (tensorQAddGroup (I := I) (M := M) r s k p hp)
    (tensorQModule (I := I) (M := M) r s k p hp)
    (tensorQNorm (I := I) (M := M) r s k p hp)
    (tensorQCore (I := I) (M := M) r s k p hp)

@[reducible] noncomputable def tensorQNormedSpace
    (r s k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    @NormedSpace ℝ
      (WkpTensorQuot (I := I) (M := M) r s k p hp)
      _ (@NormedAddCommGroup.toSeminormedAddCommGroup
        (WkpTensorQuot (I := I) (M := M) r s k p hp)
        (tensorQNormedGroup (I := I) (M := M) r s k p hp)) :=
  @NormedSpace.ofCore ℝ
    (WkpTensorQuot (I := I) (M := M) r s k p hp)
    _ (@NormedAddCommGroup.toSeminormedAddCommGroup
      (WkpTensorQuot (I := I) (M := M) r s k p hp)
      (tensorQNormedGroup (I := I) (M := M) r s k p hp))
    (tensorQModule (I := I) (M := M) r s k p hp)
    (tensorQCore (I := I) (M := M) r s k p hp)

theorem tensorQComplete
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    @CompleteSpace
      (WkpTensorQuot (I := I) (M := M) r s k p hp)
      (tensorQNormedGroup (I := I) (M := M) r s k p hp).toUniformSpace := by
  let : NormedAddCommGroup
      (WkpTensorQuot (I := I) (M := M) r s k p hp) :=
    tensorQNormedGroup (I := I) (M := M) r s k p hp
  let : NormedSpace ℝ
      (WkpTensorQuot (I := I) (M := M) r s k p hp) :=
    tensorQNormedSpace (I := I) (M := M) r s k p hp
  have hnorm (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
      ‖a‖ =
        (wkpTensorQNorm (I := I) (M := M) r s k p hp a).toReal := rfl
  have hsub (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
      a - b = qsub (I := I) (M := M) r s k p hp a b := rfl
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hq_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      qdist (I := I) (M := M) r s k p hp (u m) (u n) < ε := by
    rw [Metric.cauchySeq_iff] at hu
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, ?_⟩
    intro m n hm hn
    have hmn := hN m hm n hn
    rw [dist_eq_norm] at hmn
    simpa only [qdist, hnorm, hsub] using hmn
  obtain ⟨v, hv⟩ :=
    qdist_limit (I := I) (M := M) r s k hp hp_top u hq_cauchy
  refine ⟨v, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hv' := hv
  change Tendsto (fun n => dist (u n) v) atTop (𝓝 0)
  simpa only [dist_eq_norm, qdist, hnorm, hsub] using hv'

abbrev EuclidWkpQUniv (d k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) : Type _ :=
  @EuclidWkpQ d k p hp Set.univ ⟨isOpen_univ⟩

abbrev FineWkpArray (ι : Type*) (r s k : ℕ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) :=
  ι → TensorCompIdx (E := E) r s →
    EuclidWkpQUniv (Module.finrank ℝ E) k p hp

@[reducible] noncomputable def fineWkpGroup
    (ι : Type*) [Fintype ι] (r s k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    NormedAddCommGroup (FineWkpArray (E := E) ι r s k p hp) := by
  letI : NormedAddCommGroup
      (EuclidWkpQUniv (Module.finrank ℝ E) k p hp) :=
    @ewkpNormedGroup (Module.finrank ℝ E) k p hp Set.univ ⟨isOpen_univ⟩
  infer_instance

@[reducible] noncomputable def fineWkpSpace
    (ι : Type*) [Fintype ι] (r s k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    @NormedSpace ℝ (FineWkpArray (E := E) ι r s k p hp) _
      (@NormedAddCommGroup.toSeminormedAddCommGroup
        (FineWkpArray (E := E) ι r s k p hp)
        (fineWkpGroup (E := E) ι r s k p hp)) := by
  letI : NormedAddCommGroup
      (EuclidWkpQUniv (Module.finrank ℝ E) k p hp) :=
    @ewkpNormedGroup (Module.finrank ℝ E) k p hp Set.univ ⟨isOpen_univ⟩
  letI : NormedSpace ℝ
      (EuclidWkpQUniv (Module.finrank ℝ E) k p hp) :=
    @ewkpNormedSpace (Module.finrank ℝ E) k p hp Set.univ ⟨isOpen_univ⟩
  infer_instance

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
omit [FiniteDimensional ℝ E] in
theorem fineWkpComplete
    (ι : Type*) [Fintype ι] (r s k : ℕ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    @CompleteSpace (FineWkpArray (E := E) ι r s k p hp)
      (fineWkpGroup (E := E) ι r s k p hp).toUniformSpace := by
  let : NormedAddCommGroup
      (EuclidWkpQUniv (Module.finrank ℝ E) k p hp) :=
    @ewkpNormedGroup (Module.finrank ℝ E) k p hp Set.univ ⟨isOpen_univ⟩
  let : NormedSpace ℝ
      (EuclidWkpQUniv (Module.finrank ℝ E) k p hp) :=
    @ewkpNormedSpace (Module.finrank ℝ E) k p hp Set.univ ⟨isOpen_univ⟩
  let : CompleteSpace
      (EuclidWkpQUniv (Module.finrank ℝ E) k p hp) :=
    @ewkpComplete (Module.finrank ℝ E) k p hp Set.univ ⟨isOpen_univ⟩
  let : NormedAddCommGroup (FineWkpArray (E := E) ι r s k p hp) :=
    fineWkpGroup (E := E) ι r s k p hp
  let : NormedSpace ℝ (FineWkpArray (E := E) ι r s k p hp) :=
    fineWkpSpace (E := E) ι r s k p hp
  infer_instance

local notation "EuclN" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

instance instFactIsOpenUnivSobolevFine : Fact (IsOpen (Set.univ : Set EuclN)) :=
  ⟨isOpen_univ⟩

omit [NeZero (Module.finrank ℝ E)] in
private theorem chartMul_mem
    (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (φ : C^∞⟮I, M; ℝ⟯) (α : M) {u : M → ℝ}
    (hu : MemWkp (d := Module.finrank ℝ E) k p
      (Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α u)
      (Chart.chartTargetEuclid (I := I) (M := M) α)) :
    MemWkp (d := Module.finrank ℝ E) k p
      (Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α
        (fun x => (φ : M → ℝ) x * u x))
      (Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  obtain ⟨b, hb_smooth, _, hb_one, hb_support⟩ :=
    Chart.exists_chart_cutoff_M (I := I) (M := M) α
  have hbφ_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => b x * (φ : M → ℝ) x) :=
    hb_smooth.mul φ.contMDiff
  have hbφ_support : tsupport (fun x : M => b x * (φ : M → ℝ) x) ⊆
      (chartAt H α).source := by
    have heq : (fun x : M => b x * (φ : M → ℝ) x) =
        (fun x : M => b x • (φ : M → ℝ) x) := by
      funext x
      rfl
    rw [heq]
    exact (tsupport_smul_subset_left (f := b)
      (g := (φ : M → ℝ))).trans hb_support
  obtain ⟨C, _hC, hC⟩ :=
    Chart.smoothExtensionScalar_iteratedFDeriv_bound
      (I := I) (M := M) α hbφ_smooth hbφ_support k
  let Ω : Set EuclN :=
    Chart.chartTargetEuclid (I := I) (M := M) α
  let Λ : EuclN → ℝ :=
    Chart.smoothExtensionScalar (I := I) (M := M) α
      (fun x : M => b x * (φ : M → ℝ) x)
  have hΩ : IsOpen Ω :=
    Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  have hΛ : ContDiff ℝ (⊤ : ℕ∞) Λ := by
    exact Chart.contDiff_smoothExtensionScalar
      (I := I) (M := M) α hbφ_smooth hbφ_support
  have hfactor :
      Chart.chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          (fun x => (φ : M → ℝ) x * u x) =ᵐ[volume.restrict Ω]
        (fun y => Λ y *
          Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α u y) := by
    refine (MeasureTheory.ae_restrict_iff'
      (Chart.chartTargetEuclid_measurableSet
        (I := I) (M := M) α)).mpr ?_
    refine Filter.Eventually.of_forall (fun y hy => ?_)
    exact Chart.chartPushed_mul_eq_smoothExtension_mul_chartPushed
      (I := I) (M := M) (α := α) (b := b)
      (φ := (φ : M → ℝ)) (u := u) hb_one hy
  have hΛbound : ∀ j ≤ k, ∀ y ∈ Ω,
      ‖iteratedFDeriv ℝ j Λ y‖ ≤ C :=
    fun j hj y _ => hC j hj y
  have hprod : MemWkp (d := Module.finrank ℝ E) k p
      (fun y => Λ y *
        Chart.chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α u y) Ω :=
    MemWkp.smul_smooth_bounded (d := Module.finrank ℝ E)
      k hp hΩ hΛ hΛbound hu
  exact (MemWkp_congr_ae (d := Module.finrank ℝ E)
    hp hΩ hfactor.symm).mp hprod

noncomputable def fineLocalComp
    (r s : ℕ) (φ : C^∞⟮I, M; ℝ⟯)
    (S : RSTensorSection I M r s) (α : M)
    (P : TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  Chart.chartPushedRaw (I := I) (M := M) α
    (fun x =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
        ((φ : M → ℝ) x *
          secCompRaw (I := I) (M := M) r s S α P.1 P.2 x))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem fineLocal_apply
    (r s : ℕ) (φ : C^∞⟮I, M; ℝ⟯)
    (S : RSTensorSection I M r s) (α : M)
    (P : TensorCompIdx (E := E) r s) {y : EuclN}
    (hy : y ∈ Chart.chartTargetEuclid (I := I) (M := M) α) :
    fineLocalComp (I := I) (M := M) r s φ S α P y =
      (φ : M → ℝ)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
        secChartComp (I := I) (M := M) r s S α P.1 P.2 y := by
  rw [fineLocalComp,
    Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy,
    secComp_apply_mem (I := I) (M := M) r s S α P.1 P.2 hy]
  unfold secCompPou
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem fineLocal_apply_off
    (r s : ℕ) (φ : C^∞⟮I, M; ℝ⟯)
    (S : RSTensorSection I M r s) (α : M)
    (P : TensorCompIdx (E := E) r s) {y : EuclN}
    (hy : y ∉ Chart.chartTargetEuclid (I := I) (M := M) α) :
    fineLocalComp (I := I) (M := M) r s φ S α P y = 0 := by
  unfold fineLocalComp
  exact Chart.chartPushedRaw_apply_of_notMem
    (I := I) (M := M) α _ hy

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem fineLocal_add
    (r s : ℕ) (φ : C^∞⟮I, M; ℝ⟯)
    (S T : RSTensorSection I M r s) (α : M)
    (P : TensorCompIdx (E := E) r s) :
    fineLocalComp (I := I) (M := M) r s φ (S + T) α P =
      fineLocalComp (I := I) (M := M) r s φ S α P +
        fineLocalComp (I := I) (M := M) r s φ T α P := by
  funext y
  by_cases hy : y ∈ Chart.chartTargetEuclid (I := I) (M := M) α
  · rw [fineLocal_apply (I := I) (M := M) r s φ (S + T) α P hy]
    simp only [Pi.add_apply]
    rw [
      fineLocal_apply (I := I) (M := M) r s φ S α P hy,
      fineLocal_apply (I := I) (M := M) r s φ T α P hy,
      secChartComp_add (I := I) (M := M) r s S T α P.1 P.2]
    simp only [Pi.add_apply]
    ring
  · rw [fineLocal_apply_off (I := I) (M := M) r s φ (S + T) α P hy]
    simp only [Pi.add_apply]
    rw [
      fineLocal_apply_off (I := I) (M := M) r s φ S α P hy,
      fineLocal_apply_off (I := I) (M := M) r s φ T α P hy]
    simp

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem fineLocal_smul
    (r s : ℕ) (φ : C^∞⟮I, M; ℝ⟯) (c : ℝ)
    (S : RSTensorSection I M r s) (α : M)
    (P : TensorCompIdx (E := E) r s) :
    fineLocalComp (I := I) (M := M) r s φ (c • S) α P =
      c • fineLocalComp (I := I) (M := M) r s φ S α P := by
  funext y
  by_cases hy : y ∈ Chart.chartTargetEuclid (I := I) (M := M) α
  · rw [fineLocal_apply (I := I) (M := M) r s φ (c • S) α P hy]
    simp only [Pi.smul_apply]
    rw [
      fineLocal_apply (I := I) (M := M) r s φ S α P hy,
      secChartComp_smul (I := I) (M := M) r s c S α P.1 P.2]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · rw [fineLocal_apply_off (I := I) (M := M) r s φ (c • S) α P hy]
    simp only [Pi.smul_apply]
    rw [
      fineLocal_apply_off (I := I) (M := M) r s φ S α P hy]
    simp

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem fineLocal_support
    (r s : ℕ) (φ : C^∞⟮I, M; ℝ⟯)
    (S : RSTensorSection I M r s) (α : M)
    (P : TensorCompIdx (E := E) r s) :
    tsupport (fineLocalComp (I := I) (M := M) r s φ S α P) ⊆
      Chart.chartTargetEuclid (I := I) (M := M) α := by
  unfold fineLocalComp
  exact Sobolev.Chart.tsupport_chartPushedRaw_mul_chartAtlasPOU_subset_chartTargetEuclid
    (I := I) (M := M) α
      (fun x => (φ : M → ℝ) x *
        secCompRaw (I := I) (M := M) r s S α P.1 P.2 x)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem fineLocal_compact
    (r s : ℕ) (φ : C^∞⟮I, M; ℝ⟯)
    (S : RSTensorSection I M r s) (α : M)
    (P : TensorCompIdx (E := E) r s) :
    HasCompactSupport
      (fineLocalComp (I := I) (M := M) r s φ S α P) := by
  unfold fineLocalComp
  exact Sobolev.Chart.hasCompactSupport_chartPushedRaw_mul_chartAtlasPOU
    (I := I) (M := M) α
      (fun x => (φ : M → ℝ) x *
        secCompRaw (I := I) (M := M) r s S α P.1 P.2 x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private theorem fineLocal_target_ae
    (r s : ℕ) (φ : C^∞⟮I, M; ℝ⟯)
    (S : RSTensorSection I M r s) (α : M)
    (P : TensorCompIdx (E := E) r s) :
    fineLocalComp (I := I) (M := M) r s φ S α P =ᵐ[
      volume.restrict
        (Chart.chartTargetEuclid (I := I) (M := M) α)]
      Chart.chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        (fun x => (φ : M → ℝ) x *
          secCompRaw (I := I) (M := M) r s S α P.1 P.2 x) := by
  simpa only [fineLocalComp] using
    (Chart.chartPushedRaw_pou_mul_ae_eq_chartPushed_on_target
      (I := I) (M := M) (chartAtlasPOU I M) α
      (fun x => (φ : M → ℝ) x *
        secCompRaw (I := I) (M := M) r s S α P.1 P.2 x))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private theorem secComp_target_ae
    (r s : ℕ) (S : RSTensorSection I M r s) (α : M)
    (P : TensorCompIdx (E := E) r s) :
    secChartComp (I := I) (M := M) r s S α P.1 P.2 =ᵐ[
      volume.restrict
        (Chart.chartTargetEuclid (I := I) (M := M) α)]
      Chart.chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        (secCompRaw (I := I) (M := M) r s S α P.1 P.2) := by
  have h := Chart.chartPushedRaw_pou_mul_ae_eq_chartPushed_on_target
    (I := I) (M := M) (chartAtlasPOU I M) α
    (secCompRaw (I := I) (M := M) r s S α P.1 P.2)
  change secChartComp (I := I) (M := M) r s S α P.1 P.2 =ᵐ[
      volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α)]
    Chart.chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
      (secCompRaw (I := I) (M := M) r s S α P.1 P.2) at h
  exact h

theorem fineLocal_joint
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    (P : TensorCompIdx (E := E) r s) :
    ∃ K : ℝ, 0 < K ∧
      ∀ S : WkpTensor (I := I) (M := M) r s k p hp,
        MemWkp (d := Module.finrank ℝ E) k p
            (fineLocalComp (I := I) (M := M) r s φ S.1 α P)
            (Chart.chartTargetEuclid (I := I) (M := M) α) ∧
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
              (fineLocalComp (I := I) (M := M) r s φ S.1 α P)
              (Chart.chartTargetEuclid (I := I) (M := M) α) ≤
            ENNReal.ofReal K *
              wkpTensorNorm (I := I) (M := M) k p S.1 := by
  obtain ⟨K, hK, hKbound⟩ :=
    Chart.MemWkpChart_smooth_mul_per_chart_quant
      (I := I) (M := M) k hp hp_top φ α
  refine ⟨K, hK, ?_⟩
  intro S
  let Ω : Set EuclN :=
    Chart.chartTargetEuclid (I := I) (M := M) α
  have hΩ : IsOpen Ω :=
    Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  have hsecRaw : MemWkp (d := Module.finrank ℝ E) k p
      (secChartComp (I := I) (M := M) r s S.1 α P.1 P.2) Ω :=
    S.2 α P.1 P.2
  have hsec : MemWkp (d := Module.finrank ℝ E) k p
      (Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α
        (secCompRaw (I := I) (M := M) r s S.1 α P.1 P.2)) Ω :=
    (MemWkp_congr_ae (d := Module.finrank ℝ E) hp hΩ
      (secComp_target_ae (I := I) (M := M) r s S.1 α P)).mp hsecRaw
  have hlocChart := chartMul_mem (I := I) (M := M)
    k hp φ α hsec
  have hloc : MemWkp (d := Module.finrank ℝ E) k p
      (fineLocalComp (I := I) (M := M) r s φ S.1 α P) Ω :=
    (MemWkp_congr_ae (d := Module.finrank ℝ E) hp hΩ
      (fineLocal_target_ae (I := I) (M := M) r s φ S.1 α P).symm).mp
        hlocChart
  refine ⟨hloc, ?_⟩
  calc
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
        (fineLocalComp (I := I) (M := M) r s φ S.1 α P) Ω =
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
        (Chart.chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α
          (fun x => (φ : M → ℝ) x *
            secCompRaw (I := I) (M := M) r s S.1 α P.1 P.2 x)) Ω :=
        wkpNorm_congr_ae (d := Module.finrank ℝ E) hp hΩ
          (fineLocal_target_ae (I := I) (M := M) r s φ S.1 α P)
    _ ≤ ENNReal.ofReal K *
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
          (Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α
            (secCompRaw (I := I) (M := M) r s S.1 α P.1 P.2)) Ω :=
      hKbound hsec
    _ = ENNReal.ofReal K *
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
          (secChartComp (I := I) (M := M) r s S.1 α P.1 P.2) Ω := by
      exact congrArg (ENNReal.ofReal K * ·)
        (wkpNorm_congr_ae (d := Module.finrank ℝ E) hp hΩ
          (secComp_target_ae (I := I) (M := M) r s S.1 α P).symm)
    _ ≤ ENNReal.ofReal K *
        wkpTensorNorm (I := I) (M := M) k p S.1 :=
      mul_le_mul_right
        (wkpNorm_secComp_le (I := I) (M := M) k p
          S.1 α P.1 P.2) _

theorem fineLocal_mem_univ
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    (P : TensorCompIdx (E := E) r s)
    (S : WkpTensor (I := I) (M := M) r s k p hp) :
    MemWkp (d := Module.finrank ℝ E) k p
      (fineLocalComp (I := I) (M := M) r s φ S.1 α P) Set.univ := by
  apply MemWkp.extend_zero (d := Module.finrank ℝ E) hp
    (Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
    isOpen_univ (subset_univ _)
  · exact ((fineLocal_joint (I := I) (M := M) r s k hp hp_top
      φ α P).choose_spec.2 S).1
  · exact fineLocal_support (I := I) (M := M) r s φ S.1 α P
  · exact fineLocal_compact (I := I) (M := M) r s φ S.1 α P

theorem fineLocal_norm_univ
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    (P : TensorCompIdx (E := E) r s)
    (S : WkpTensor (I := I) (M := M) r s k p hp) :
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
        (fineLocalComp (I := I) (M := M) r s φ S.1 α P) Set.univ =
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
        (fineLocalComp (I := I) (M := M) r s φ S.1 α P)
        (Chart.chartTargetEuclid (I := I) (M := M) α) := by
  exact wkpNorm_extend_zero (d := Module.finrank ℝ E) hp
    (Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
    isOpen_univ (subset_univ _)
    ((fineLocal_joint (I := I) (M := M) r s k hp hp_top
      φ α P).choose_spec.2 S).1
    (fineLocal_support (I := I) (M := M) r s φ S.1 α P)
    (fineLocal_compact (I := I) (M := M) r s φ S.1 α P)

noncomputable def fineLocalWkp
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    (P : TensorCompIdx (E := E) r s)
    (S : WkpTensor (I := I) (M := M) r s k p hp) :
    @EuclidWkp (Module.finrank ℝ E) k p hp Set.univ ⟨isOpen_univ⟩ :=
  ⟨fineLocalComp (I := I) (M := M) r s φ S.1 α P,
    fineLocal_mem_univ (I := I) (M := M) r s k hp hp_top φ α P S⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem fineLocal_ae
    (r s : ℕ)
    (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    (P : TensorCompIdx (E := E) r s)
    {S T : RSTensorSection I M r s}
    (hST : TensorAEEq (I := I) (M := M) S T) :
    fineLocalComp (I := I) (M := M) r s φ S α P =ᵐ[volume]
      fineLocalComp (I := I) (M := M) r s φ T α P := by
  let Ω : Set EuclN :=
    Chart.chartTargetEuclid (I := I) (M := M) α
  apply MeasureTheory.ae_of_ae_restrict_of_ae_restrict_compl Ω
  · have hmem : ∀ᵐ y ∂(volume : Measure EuclN).restrict Ω, y ∈ Ω :=
      ae_restrict_mem
        (Chart.chartTargetEuclid_measurableSet (I := I) (M := M) α)
    filter_upwards [hST α P.1 P.2, hmem] with y hSy hy
    rw [fineLocal_apply (I := I) (M := M) r s φ S α P hy,
      fineLocal_apply (I := I) (M := M) r s φ T α P hy, hSy]
  · have hmem : ∀ᵐ y ∂(volume : Measure EuclN).restrict Ωᶜ, y ∈ Ωᶜ :=
      ae_restrict_mem
        (Chart.chartTargetEuclid_measurableSet
          (I := I) (M := M) α).compl
    filter_upwards [hmem] with y hy
    rw [fineLocal_apply_off (I := I) (M := M) r s φ S α P hy,
      fineLocal_apply_off (I := I) (M := M) r s φ T α P hy]

noncomputable def fineLocalMap
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    (P : TensorCompIdx (E := E) r s) :
    WkpTensorQuot (I := I) (M := M) r s k p hp →
      EuclidWkpQUniv (Module.finrank ℝ E) k p hp :=
  Quotient.lift
    (fun S => Quotient.mk
      (@euclidWkpSetoid (Module.finrank ℝ E) k p hp Set.univ
        ⟨isOpen_univ⟩)
      (fineLocalWkp (I := I) (M := M) r s k hp hp_top φ α P S))
    (fun S T hST => Quotient.sound (by
      change fineLocalComp (I := I) (M := M) r s φ S.1 α P =ᵐ[
        volume.restrict Set.univ]
          fineLocalComp (I := I) (M := M) r s φ T.1 α P
      simpa only [Measure.restrict_univ] using
        fineLocal_ae (I := I) (M := M) r s φ α P hST))

theorem fineLocalMap_add
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    (P : TensorCompIdx (E := E) r s)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    fineLocalMap (I := I) (M := M) r s k hp hp_top φ α P
        (qadd (I := I) (M := M) r s k p hp a b) =
      eadd k p hp Set.univ
        (fineLocalMap (I := I) (M := M) r s k hp hp_top φ α P a)
        (fineLocalMap (I := I) (M := M) r s k hp hp_top φ α P b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro S T
  apply Quotient.sound
  change fineLocalComp (I := I) (M := M) r s φ (S.1 + T.1) α P =ᵐ[
      volume.restrict Set.univ]
    (fineLocalComp (I := I) (M := M) r s φ S.1 α P +
      fineLocalComp (I := I) (M := M) r s φ T.1 α P)
  exact Filter.Eventually.of_forall (fun y =>
    congrFun (fineLocal_add (I := I) (M := M) r s φ S.1 T.1 α P) y)

theorem fineLocalMap_smul
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    (P : TensorCompIdx (E := E) r s) (c : ℝ)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    fineLocalMap (I := I) (M := M) r s k hp hp_top φ α P
        (qsmul (I := I) (M := M) r s k p hp c a) =
      esmul k p hp Set.univ c
        (fineLocalMap (I := I) (M := M) r s k hp hp_top φ α P a) := by
  refine Quotient.inductionOn a ?_
  intro S
  apply Quotient.sound
  change fineLocalComp (I := I) (M := M) r s φ (c • S.1) α P =ᵐ[
      volume.restrict Set.univ]
    (c • fineLocalComp (I := I) (M := M) r s φ S.1 α P)
  exact Filter.Eventually.of_forall (fun y =>
    congrFun (fineLocal_smul (I := I) (M := M) r s φ c S.1 α P) y)

theorem fineLocalMap_bound
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    (P : TensorCompIdx (E := E) r s) :
    ∃ K : ℝ, 0 < K ∧
      ∀ a : WkpTensorQuot (I := I) (M := M) r s k p hp,
        ewkpNorm (d := Module.finrank ℝ E) k p hp Set.univ
            (fineLocalMap (I := I) (M := M) r s k hp hp_top φ α P a) ≤
          ENNReal.ofReal K *
            wkpTensorQNorm (I := I) (M := M) r s k p hp a := by
  obtain ⟨K, hK, hjoint⟩ :=
    fineLocal_joint (I := I) (M := M) r s k hp hp_top φ α P
  refine ⟨K, hK, ?_⟩
  intro a
  refine Quotient.inductionOn a ?_
  intro S
  change iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
      (fineLocalComp (I := I) (M := M) r s φ S.1 α P) Set.univ ≤
    ENNReal.ofReal K *
      wkpTensorNorm (I := I) (M := M) k p S.1
  rw [fineLocal_norm_univ (I := I) (M := M) r s k hp hp_top φ α P S]
  exact (hjoint S).2

noncomputable def fineExtractMap
    {ι : Type*} (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (φ : ι → C^∞⟮I, M; ℝ⟯) (α : ι → M) :
    WkpTensorQuot (I := I) (M := M) r s k p hp →
      FineWkpArray (E := E) ι r s k p hp :=
  fun a z P =>
    fineLocalMap (I := I) (M := M) r s k hp hp_top (φ z) (α z) P a

theorem fineExtract_add
    {ι : Type*} (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (φ : ι → C^∞⟮I, M; ℝ⟯) (α : ι → M)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    fineExtractMap (I := I) (M := M) r s k hp hp_top φ α
        (qadd (I := I) (M := M) r s k p hp a b) =
      fun z P => eadd k p hp Set.univ
        (fineExtractMap (I := I) (M := M) r s k hp hp_top φ α a z P)
        (fineExtractMap (I := I) (M := M) r s k hp hp_top φ α b z P) := by
  funext z P
  exact fineLocalMap_add (I := I) (M := M) r s k hp hp_top
    (φ z) (α z) P a b

theorem fineExtract_smul
    {ι : Type*} (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (φ : ι → C^∞⟮I, M; ℝ⟯) (α : ι → M) (c : ℝ)
    (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    fineExtractMap (I := I) (M := M) r s k hp hp_top φ α
        (qsmul (I := I) (M := M) r s k p hp c a) =
      fun z P => esmul k p hp Set.univ c
        (fineExtractMap (I := I) (M := M) r s k hp hp_top φ α a z P) := by
  funext z P
  exact fineLocalMap_smul (I := I) (M := M) r s k hp hp_top
    (φ z) (α z) P c a

end Tensor
end Sobolev
end Analysis
end DifferentialGeometry
