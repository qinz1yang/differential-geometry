module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap.BootstrapMixed
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap.BootstrapStep
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.GlobalMultiplier
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm.ChartIntegrationByParts
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology Function
open scoped Manifold Topology ContDiff BigOperators Matrix InnerProductSpace
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section UniformMultiplier

variable {d : ℕ} [NeZero d]

local notation "EE" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma wkpNorm_chosenWeakPartial_le_succ
    (k : ℕ) {Ω : Set EE} (u : EE → ℝ) (i : Fin d) :
    iteratedWeakSobolevNorm (d := d) k 2 (chosenWeakPartialOrZero 2 i u Ω) Ω ≤
      iteratedWeakSobolevNorm (d := d) (k + 1) 2 u Ω := by
  classical
  rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) k 2 Ω u]
  refine le_trans ?_ le_add_self
  exact Finset.single_le_sum
    (f := fun j : Fin d => iteratedWeakSobolevNorm (d := d) k 2 (chosenWeakPartialOrZero 2 j u Ω) Ω)
    (fun j _ => zero_le) (Finset.mem_univ i)

omit [NeZero d] in
theorem wkpNorm_smul_globalSmooth_uniform
    (k : ℕ) {η : EE → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ j ≤ k, ∀ x : EE, ‖iteratedFDeriv ℝ j η x‖ ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Set EE}, IsOpen Ω → ∀ {u : EE → ℝ},
      MemWkp (d := d) k 2 u Ω →
      iteratedWeakSobolevNorm (d := d) k 2 (fun x => η x * u x) Ω ≤
        ENNReal.ofReal K * iteratedWeakSobolevNorm (d := d) k 2 u Ω := by
  obtain ⟨K, hK_nn, hK⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_uniform_wkpNorm_smul_le
      (d := d) (k := k) (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hη_smooth hC hbound
  exact ⟨K, hK_nn, fun hΩ u hu => (hK hΩ hu).2⟩

end UniformMultiplier

section Headline

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

local notation "dimE" => Module.finrank ℝ E

private structure ChartCutoff (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    where
  toFun : EuclN → ℝ
  smooth : ContDiff ℝ ∞ toFun
  one_on : ∀ y ∈ K, toFun y = 1
  tsupport_subset : tsupport toFun ⊆ chartTargetEuclid (I := I) (M := M) α
  hasCompactSupport : HasCompactSupport toFun

omit [NeZero dimE] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private lemma exists_chartCutoff (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Nonempty (ChartCutoff (I := I) (M := M) α hK hK_target) := by
  classical
  have hcTE_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨L, hL_compact, hKL, hL_target⟩ :=
    exists_compact_between hK hcTE_open hK_target
  obtain ⟨ζ, hζ_one, hζ_zero, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, EuclN))
      (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hζ_cd : ContDiff ℝ ∞ (fun y => ζ y) :=
    (contMDiff_iff_contDiff (n := (⊤ : ℕ∞))).mp ζ.contMDiff
  have hζ_support : tsupport (fun y => ζ y) ⊆ L := by
    refine closure_minimal (fun y hy => ?_) hL_compact.isClosed
    rw [Function.mem_support] at hy
    by_contra hyL
    exact hy (hζ_zero y hyL)
  exact ⟨{ toFun := fun y => ζ y
           smooth := hζ_cd
           one_on := fun y hy =>
             (hζ_one.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds
           tsupport_subset := hζ_support.trans hL_target
           hasCompactSupport := HasCompactSupport.of_support_subset_isCompact
             hL_compact ((subset_tsupport _).trans hζ_support) }⟩

omit [NeZero dimE] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private lemma cutoff_mul_coeff_contDiff (α : M) {K : Set EuclN}
    {hK : IsCompact K} {hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α}
    (ζ : ChartCutoff (I := I) (M := M) α hK hK_target)
    {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α)) :
    ContDiff ℝ ∞ (fun y => ζ.toFun y * c y) := by
  classical
  refine contDiff_of_contDiffOn_of_eq_zero_off_closed
    (U := chartTargetEuclid (I := I) (M := M) α) (K := tsupport ζ.toFun)
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) (isClosed_tsupport _)
    ζ.tsupport_subset (ζ.smooth.contDiffOn.mul hc) ?_
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

omit [NeZero dimE] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private lemma exists_wkpNorm_chartCoeff_mul_le (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (m : ℕ) {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {v : EuclN → ℝ}, ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport v ⊆ K → ∀ {Ω'' : Set EuclN}, IsOpen Ω'' →
      Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α →
      MemWkp (d := dimE) m 2 (fun y => c y * v y) Ω'' ∧
        iteratedWeakSobolevNorm (d := dimE) m 2 (fun y => c y * v y) Ω'' ≤
          ENNReal.ofReal Kc * iteratedWeakSobolevNorm (d := dimE) m 2 v Ω'' := by
  classical
  obtain ⟨ζ⟩ := exists_chartCutoff (I := I) (M := M) α hK hK_target
  have hζc_smooth : ContDiff ℝ ∞ (fun y => ζ.toFun y * c y) :=
    cutoff_mul_coeff_contDiff (I := I) (M := M) α ζ hc
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      (d := dimE)
      (η := fun y => ζ.toFun y * c y)
      (by simpa using hζc_smooth)
      (ζ.hasCompactSupport.mul_right) m
  have hC_bound' : ∀ j ≤ m, ∀ x : EuclN, ‖iteratedFDeriv ℝ j
      (fun y => ζ.toFun y * c y) x‖ ≤ C := fun j hj x => hC_bound x j hj
  obtain ⟨K₀, hK₀_nn, hK₀⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_uniform_wkpNorm_smul_le
      (d := dimE) (k := m) (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (η := fun y => ζ.toFun y * c y) hζc_smooth hC_nn hC_bound'
  refine ⟨K₀, hK₀_nn, ?_⟩
  intro v hv_smooth hv_compact hv_K Ω'' hΩ''_open _hΩ''_target
  have hv_mem : MemWkp (d := dimE) m 2 v Ω'' :=
    memWkp_of_smooth_compactSupport_anyOpen (d := dimE) hΩ''_open
      (by simpa using hv_smooth) hv_compact (by norm_num : (1 : ℝ≥0∞) ≤ 2) m
  have h_eq : (fun y => c y * v y) = (fun y => (ζ.toFun y * c y) * v y) := by
    funext y
    by_cases hyK : y ∈ K
    · rw [ζ.one_on y hyK, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun hy => hyK (hv_K hy)),
        mul_zero, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [h_eq]
    exact (hK₀ hΩ''_open hv_mem).1
  · rw [h_eq]
    exact (hK₀ hΩ''_open hv_mem).2

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma euclidPartial_contDiff {v : EuclN → ℝ} (hv : ContDiff ℝ ∞ v)
    (l : Fin dimE) :
    ContDiff ℝ ∞ (euclidPartial (E := E) l v) := by
  have h := contDiff_partial_eta (d := dimE) (by simpa using hv) l
  change ContDiff ℝ ∞
    (fun x => fderiv ℝ v x (EuclideanSpace.single l (1 : ℝ)))
  exact h

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma euclidPartial_tsupport_subset {v : EuclN → ℝ}
    (l : Fin dimE) :
    tsupport (euclidPartial (E := E) l v) ⊆ tsupport v := by
  refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
  rw [Function.mem_support] at hy
  by_contra hyv
  exact hy (euclidPartial_eq_zero_of_notMem_tsupport (E := E) l hyv)

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma euclidPartial_hasCompactSupport {K : Set EuclN} (hK : IsCompact K)
    {v : EuclN → ℝ} (hv_K : tsupport v ⊆ K) (l : Fin dimE) :
    HasCompactSupport (euclidPartial (E := E) l v) :=
  HasCompactSupport.of_support_subset_isCompact hK
    ((subset_tsupport _).trans
      ((euclidPartial_tsupport_subset (E := E) l).trans hv_K))

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma wkpNorm_euclidPartial_le {m : ℕ} {Ω'' : Set EuclN}
    (hΩ'' : IsOpen Ω'') {v : EuclN → ℝ} (hv_smooth : ContDiff ℝ ∞ v)
    (hv : MemWkp (d := dimE) (m + 1) 2 v Ω'') (l : Fin dimE) :
    iteratedWeakSobolevNorm (d := dimE) m 2 (euclidPartial (E := E) l v) Ω'' ≤
      iteratedWeakSobolevNorm (d := dimE) (m + 1) 2 v Ω'' := by
  change iteratedWeakSobolevNorm (d := dimE) m 2
      (fun x => (fderiv ℝ v x) (EuclideanSpace.single l 1)) Ω'' ≤
    iteratedWeakSobolevNorm (d := dimE) (m + 1) 2 v Ω''
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.classicalPartial_memWkp_and_wkpNorm_le
    (d := dimE) (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ''
    (by simpa using hv_smooth) hv l).2

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma memWkp_euclidPartial {m : ℕ} {Ω'' : Set EuclN}
    (hΩ'' : IsOpen Ω'') {v : EuclN → ℝ} (hv_smooth : ContDiff ℝ ∞ v)
    (hv : MemWkp (d := dimE) (m + 1) 2 v Ω'') (l : Fin dimE) :
    MemWkp (d := dimE) m 2 (euclidPartial (E := E) l v) Ω'' := by
  change MemWkp (d := dimE) m 2
    (fun x => (fderiv ℝ v x) (EuclideanSpace.single l 1)) Ω''
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.classicalPartial_memWkp_and_wkpNorm_le
    (d := dimE) (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ''
    (by simpa using hv_smooth) hv l).1

omit [NeZero dimE] [I.Boundaryless] [T2Space M] [CompactSpace M] in
lemma covDerivLowerOrderTerm_eq_sum_componentEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M) (k : Fin dimE)
    (Idx : Fin r → Fin dimE) (Jdx : Fin s → Fin dimE)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    covDerivLowerOrderTerm (I := I) (M := M) g r s T α k Idx Jdx y =
      ∑ p : CompIdx E r s,
        covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx p.1 Jdx p.2 y *
          tensorComponentEuclid (I := I) (M := M) g r s T α p y := by
  classical
  rw [covDerivLowerOrderTerm_def]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [tensorComponentEuclid_apply_of_mem (I := I) (M := M) g r s T α p hy]

omit [NeZero dimE] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private lemma chartCoeff_mul_contDiff (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α))
    {v : EuclN → ℝ} (hv : ContDiff ℝ ∞ v) (hv_K : tsupport v ⊆ K) :
    ContDiff ℝ ∞ (fun y => c y * v y) := by
  classical
  obtain ⟨ζ⟩ := exists_chartCutoff (I := I) (M := M) α hK hK_target
  have hζc_smooth : ContDiff ℝ ∞ (fun y => ζ.toFun y * c y) :=
    cutoff_mul_coeff_contDiff (I := I) (M := M) α ζ hc
  have h_eq : (fun y => c y * v y) = (fun y => (ζ.toFun y * c y) * v y) := by
    funext y
    by_cases hyK : y ∈ K
    · rw [ζ.one_on y hyK, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun hy => hyK (hv_K hy)),
        mul_zero, mul_zero]
  rw [h_eq]
  exact hζc_smooth.mul hv

omit [NeZero dimE] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
lemma chartCoeffSum_contDiff (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    {ι : Type*} (S : Finset ι) (c v : ι → EuclN → ℝ)
    (hc : ∀ a ∈ S, ContDiffOn ℝ ∞ (c a)
      (chartTargetEuclid (I := I) (M := M) α))
    (hv : ∀ a ∈ S, ContDiff ℝ ∞ (v a))
    (hv_K : ∀ a ∈ S, tsupport (v a) ⊆ K) :
    ContDiff ℝ ∞ (fun y => ∑ a ∈ S, c a y * v a y) := by
  classical
  refine ContDiff.sum (fun a ha => ?_)
  exact chartCoeff_mul_contDiff (I := I) (M := M) α hK hK_target
    (hc a ha) (hv a ha) (hv_K a ha)

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma chartCoeffSum_hasCompactSupport {K : Set EuclN}
    (hK : IsCompact K)
    {ι : Type*} (S : Finset ι) (c v : ι → EuclN → ℝ)
    (hv_K : ∀ a ∈ S, tsupport (v a) ⊆ K) :
    HasCompactSupport (fun y => ∑ a ∈ S, c a y * v a y) := by
  classical
  have hterm : ∀ a ∈ S, HasCompactSupport (fun y => c a y * v a y) := by
    intro a ha
    refine HasCompactSupport.of_support_subset_isCompact hK ?_
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyK
    exact hy (by
      rw [image_eq_zero_of_notMem_tsupport (fun hy' => hyK (hv_K a ha hy')),
        mul_zero])
  convert HasCompactSupport.finset_sum hterm using 1
  funext y
  rw [Finset.sum_apply]

omit [NeZero dimE] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private lemma exists_wkpNorm_chartCoeffSum_le (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (m : ℕ) {ι : Type*} (S : Finset ι) (c : ι → EuclN → ℝ)
    (hc : ∀ a ∈ S, ContDiffOn ℝ ∞ (c a)
      (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {v : ι → EuclN → ℝ},
      (∀ a ∈ S, ContDiff ℝ ∞ (v a)) → (∀ a ∈ S, HasCompactSupport (v a)) →
      (∀ a ∈ S, tsupport (v a) ⊆ K) → ∀ {Ω'' : Set EuclN}, IsOpen Ω'' →
      Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α →
      MemWkp (d := dimE) m 2 (fun y => ∑ a ∈ S, c a y * v a y) Ω'' ∧
        iteratedWeakSobolevNorm (d := dimE) m 2 (fun y => ∑ a ∈ S, c a y * v a y) Ω'' ≤
          ENNReal.ofReal Kc *
            ∑ a ∈ S, iteratedWeakSobolevNorm (d := dimE) m 2 (v a) Ω'' := by
  classical
  have hper : ∀ a ∈ S, ∃ Ka : ℝ, 0 ≤ Ka ∧
      ∀ {v : EuclN → ℝ}, ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport v ⊆ K → ∀ {Ω'' : Set EuclN}, IsOpen Ω'' →
      Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α →
      MemWkp (d := dimE) m 2 (fun y => c a y * v y) Ω'' ∧
        iteratedWeakSobolevNorm (d := dimE) m 2 (fun y => c a y * v y) Ω'' ≤
          ENNReal.ofReal Ka * iteratedWeakSobolevNorm (d := dimE) m 2 v Ω'' :=
    fun a ha => exists_wkpNorm_chartCoeff_mul_le (I := I) (M := M)
      α hK hK_target m (hc a ha)
  choose! Ka hKa_nn hKa using hper
  refine ⟨∑ a ∈ S, Ka a, Finset.sum_nonneg (fun a ha => hKa_nn a ha), ?_⟩
  intro v hv_smooth hv_compact hv_K Ω'' hΩ''_open hΩ''_target
  have h_term_mem : ∀ a ∈ S,
      MemWkp (d := dimE) m 2 (fun y => c a y * v a y) Ω'' :=
    fun a ha => (hKa a ha (hv_smooth a ha) (hv_compact a ha) (hv_K a ha)
      hΩ''_open hΩ''_target).1
  refine ⟨memWkp_finset_sum (d := dimE) hΩ''_open S _ h_term_mem, ?_⟩
  set D : ℝ≥0∞ := ∑ a ∈ S, iteratedWeakSobolevNorm (d := dimE) m 2 (v a) Ω'' with hD_def
  have h_term_le : ∀ a ∈ S,
      iteratedWeakSobolevNorm (d := dimE) m 2 (fun y => c a y * v a y) Ω'' ≤
        ENNReal.ofReal (Ka a) * D := by
    intro a ha
    refine ((hKa a ha (hv_smooth a ha) (hv_compact a ha) (hv_K a ha)
      hΩ''_open hΩ''_target).2).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (zero_le)
    exact Finset.single_le_sum
      (f := fun b => iteratedWeakSobolevNorm (d := dimE) m 2 (v b) Ω'') (fun b _ => zero_le) ha
  refine (wkpNorm_finset_sum_le (d := dimE) hΩ''_open S _ h_term_mem
    Ka (fun a ha => hKa_nn a ha) D h_term_le).trans ?_
  rw [hD_def]

omit [NeZero dimE] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
lemma exists_wkpNorm_chartCoeffSum_bddBy (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (m : ℕ) {ι : Type*} (S : Finset ι) (c : ι → EuclN → ℝ)
    (hc : ∀ a ∈ S, ContDiffOn ℝ ∞ (c a)
      (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {v : ι → EuclN → ℝ},
      (∀ a ∈ S, ContDiff ℝ ∞ (v a)) → (∀ a ∈ S, HasCompactSupport (v a)) →
      (∀ a ∈ S, tsupport (v a) ⊆ K) → ∀ {Ω'' : Set EuclN}, IsOpen Ω'' →
      Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α → ∀ {G : ℝ≥0∞},
      (∀ a ∈ S, iteratedWeakSobolevNorm (d := dimE) m 2 (v a) Ω'' ≤ G) →
      MemWkp (d := dimE) m 2 (fun y => ∑ a ∈ S, c a y * v a y) Ω'' ∧
        iteratedWeakSobolevNorm (d := dimE) m 2 (fun y => ∑ a ∈ S, c a y * v a y) Ω'' ≤
          ENNReal.ofReal Kc * G := by
  classical
  obtain ⟨Kc, hKc_nn, hKc⟩ :=
    exists_wkpNorm_chartCoeffSum_le (I := I) (M := M) α hK hK_target m S c hc
  refine ⟨Kc * (S.card : ℝ), mul_nonneg hKc_nn (by positivity), ?_⟩
  intro v hv_cd hv_compact hv_K Ω'' hΩ''_open hΩ''_target G hG
  obtain ⟨h_mem, h_le⟩ := hKc hv_cd hv_compact hv_K hΩ''_open hΩ''_target
  refine ⟨h_mem, h_le.trans ?_⟩
  have hsum : (∑ a ∈ S, iteratedWeakSobolevNorm (d := dimE) m 2 (v a) Ω'') ≤ S.card • G :=
    Finset.sum_le_card_nsmul S _ G hG
  refine (mul_le_mul_of_nonneg_left hsum (zero_le)).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul hKc_nn, ENNReal.ofReal_natCast]

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma eqOn_open_imp_ae_restrict {U : Set EuclN} (hU : IsOpen U)
    {f h : EuclN → ℝ} (hfh : Set.EqOn f h U) :
    f =ᵐ[volume.restrict U] h := by
  have hmem : ∀ᵐ y ∂(volume.restrict U), y ∈ U :=
    ae_restrict_mem hU.measurableSet
  filter_upwards [hmem] with y hy using hfh hy

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma euclidPartial_congr_of_eqOn_open {U : Set EuclN} (hU : IsOpen U)
    {f h : EuclN → ℝ} (hfh : Set.EqOn f h U)
    (l : Fin dimE) {y : EuclN} (hy : y ∈ U) :
    euclidPartial (E := E) l f y = euclidPartial (E := E) l h y := by
  have hevt : f =ᶠ[𝓝 y] h :=
    Filter.eventually_of_mem (hU.mem_nhds hy) (fun z hz => hfh hz)
  rw [euclidPartial_def, euclidPartial_def, Filter.EventuallyEq.fderiv_eq hevt]

end Headline

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry

end
