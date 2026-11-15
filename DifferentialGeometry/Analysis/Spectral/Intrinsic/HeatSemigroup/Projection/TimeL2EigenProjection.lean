module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Spectral.SmoothRepresentativeRealization
public import DifferentialGeometry.Analysis.InnerProductSpace.FiniteRankProjection
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.MeasureTheory.Function.L2Space
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : SmoothRiemannianMetric I M)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma norm_finiteEigenComboHs_self_le (σ : ℝ)
    (F : Finset (Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) g 0 2))
    (W : TensorHs (I := I) (M := M) g 0 2 σ) :
    ‖finiteEigenComboHs (I := I) (M := M) g F W.coeff σ‖ ≤ ‖W‖ := by
  classical
  have hle_sq :
      ‖finiteEigenComboHs (I := I) (M := M) g F W.coeff σ‖ ^ 2 ≤ ‖W‖ ^ 2 := by
    rw [TensorHs.norm_sq_eq_tsum (I := I) (M := M)
        (finiteEigenComboHs (I := I) (M := M) g F W.coeff σ),
      TensorHs.norm_sq_eq_tsum (I := I) (M := M) W]
    refine Summable.tsum_le_tsum (fun i => ?_)
      (finiteEigenComboHs (I := I) (M := M) g F W.coeff σ).weighted_summable
      W.weighted_summable
    refine mul_le_mul_of_nonneg_left ?_ (tensorSobolevWeight_nonneg (I := I) (M := M) i σ)
    simp only [finiteEigenComboHs_coeff]
    split_ifs with hi
    · exact le_refl _
    · simpa using sq_nonneg (W.coeff i)
  calc ‖finiteEigenComboHs (I := I) (M := M) g F W.coeff σ‖
      = Real.sqrt (‖finiteEigenComboHs (I := I) (M := M) g F W.coeff σ‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖W‖ ^ 2) := Real.sqrt_le_sqrt hle_sq
    _ = ‖W‖ := Real.sqrt_sq (norm_nonneg _)

def spatialEigenProjectionLinearMap (σ : ℝ) (N : ℕ) :
    TensorHs (I := I) (M := M) g 0 2 σ →ₗ[ℝ] TensorHs (I := I) (M := M) g 0 2 σ where
  toFun W :=
    finiteEigenComboHs (I := I) (M := M) g (eigenIdxFinset (I := I) (M := M) g N) W.coeff σ
  map_add' W₁ W₂ := by
    refine TensorHs.ext (funext fun i => ?_)
    simp only [TensorHs.add_coeff, finiteEigenComboHs_coeff]
    by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N <;> simp [hi]
  map_smul' c W := by
    refine TensorHs.ext (funext fun i => ?_)
    simp only [TensorHs.smul_coeff, finiteEigenComboHs_coeff, RingHom.id_apply]
    by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N <;> simp [hi]

def spatialEigenProj (σ : ℝ) (N : ℕ) :
    TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ] TensorHs (I := I) (M := M) g 0 2 σ :=
  LinearMap.mkContinuous (spatialEigenProjectionLinearMap (I := I) (M := M) g σ N) 1 (fun W => by
    rw [one_mul]
    exact norm_finiteEigenComboHs_self_le (I := I) (M := M) g σ
      (eigenIdxFinset (I := I) (M := M) g N) W)

omit [BoundarylessManifold I M] in
@[simp] lemma spatialEigenProj_apply (σ : ℝ) (N : ℕ) (W : TensorHs (I := I) (M := M) g 0 2 σ) :
    spatialEigenProj (I := I) (M := M) g σ N W =
      finiteEigenComboHs (I := I) (M := M) g (eigenIdxFinset (I := I) (M := M) g N) W.coeff σ :=
  rfl

open scoped Classical in
omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
private lemma tensorHsHilbertBasis_coeff (σ : ℝ)
    (i j : Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) g 0 2) :
    ((tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ) j).coeff i =
      if i = j then (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ else 0 := by
  have h := tensorHsHilbertBasis_repr_apply_apply (I := I) (M := M)
    (g := g) (r := 0) (s := 2) σ
    ((tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ) j) i
  rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_apply] at h
  have hw (k : Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) g 0 2) :
      Real.sqrt (tensorSobolevWeight (I := I) (M := M) k σ) ≠ 0 :=
    (Real.sqrt_pos.2 (tensorSobolevWeight_pos (I := I) (M := M) k σ)).ne'
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl] at h
    rw [ite_eq_left rfl]
    exact eq_inv_of_mul_eq_one_right h.symm
  · rw [ite_eq_right hij] at h
    rw [ite_eq_right hij]
    exact (mul_eq_zero.mp h.symm).resolve_left (hw i)

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
private lemma tensorHs_sum_coeff (σ : ℝ)
    (S : Finset (Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (v : Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) g 0 2 → TensorHs (I := I) (M := M) g 0 2 σ)
    (j : Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) g 0 2) :
    (∑ i ∈ S, c i • v i).coeff j = ∑ i ∈ S, c i * (v i).coeff j := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (c a • v a).coeff j + (∑ i ∈ s, c i • v i).coeff j =
        c a * (v a).coeff j + ∑ i ∈ s, c i * (v i).coeff j
      rw [TensorHs.smul_coeff, ih]

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
private lemma tensorHsHilbertBasis_inner (σ : ℝ)
    (i : Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) g 0 2)
    (W : TensorHs (I := I) (M := M) g 0 2 σ) :
    inner ℝ (tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ i) W =
      Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) * W.coeff i := by
  classical
  rw [TensorHs.inner_def]
  rw [tsum_eq_single i]
  · rw [tensorHsHilbertBasis_coeff, ite_eq_left rfl]
    have hw : Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) ≠ 0 :=
      (Real.sqrt_pos.2 (tensorSobolevWeight_pos (I := I) (M := M) i σ)).ne'
    field_simp [hw]
    rw [Real.sq_sqrt (tensorSobolevWeight_nonneg (I := I) (M := M) i σ)]
  · intro k hk
    rw [tensorHsHilbertBasis_coeff, ite_eq_right hk]
    simp

open scoped Classical in
omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
private lemma finsetProjection_tensorHs_coeff (σ : ℝ)
    (S : Finset (Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) g 0 2))
    (W : TensorHs (I := I) (M := M) g 0 2 σ)
    (j : Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) g 0 2) :
    ((tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ).finsetProjection S W).coeff j =
      if j ∈ S then W.coeff j else 0 := by
  classical
  rw [HilbertBasis.finsetProjection_apply, tensorHs_sum_coeff]
  have hterm (i : Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) g 0 2) :
      inner ℝ (tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ i) W *
          (tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ i).coeff j =
        if j = i then W.coeff j else 0 := by
    rw [tensorHsHilbertBasis_inner, tensorHsHilbertBasis_coeff]
    by_cases hji : j = i
    · subst i
      rw [ite_eq_left rfl]
      have hw : Real.sqrt (tensorSobolevWeight (I := I) (M := M) j σ) ≠ 0 :=
        (Real.sqrt_pos.2 (tensorSobolevWeight_pos (I := I) (M := M) j σ)).ne'
      field_simp [hw]
      simp
    · rw [ite_eq_right hji, ite_eq_right hji]
      ring
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]

omit [BoundarylessManifold I M] in
theorem spatialEigenProj_eq_finsetProjection (σ : ℝ) (N : ℕ) :
    spatialEigenProj (I := I) (M := M) g σ N =
      (tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ).finsetProjection
        (eigenIdxFinset (I := I) (M := M) g N) := by
  ext W i
  rw [spatialEigenProj_apply, finiteEigenComboHs_coeff,
    finsetProjection_tensorHs_coeff]

omit [BoundarylessManifold I M] in
lemma norm_spatialEigenProj_le_one (σ : ℝ) (N : ℕ) :
    ‖spatialEigenProj (I := I) (M := M) g σ N‖ ≤ 1 := by
  rw [spatialEigenProj_eq_finsetProjection]
  exact HilbertBasis.norm_finsetProjection_le_one _ _

omit [BoundarylessManifold I M] in
lemma norm_spatialEigenProj_apply_le (σ : ℝ) (N : ℕ)
    (W : TensorHs (I := I) (M := M) g 0 2 σ) :
    ‖spatialEigenProj (I := I) (M := M) g σ N W‖ ≤ ‖W‖ := by
  rw [spatialEigenProj_apply]
  exact norm_finiteEigenComboHs_self_le (I := I) (M := M) g σ
    (eigenIdxFinset (I := I) (M := M) g N) W

omit [BoundarylessManifold I M] in
lemma spatialEigenProj_tendsto (σ : ℝ) (W : TensorHs (I := I) (M := M) g 0 2 σ) :
    Tendsto (fun N => spatialEigenProj (I := I) (M := M) g σ N W) atTop (𝓝 W) := by
  simp only [spatialEigenProj_eq_finsetProjection]
  exact HilbertBasis.tendsto_finsetProjection
    (eigenIdxFinset_mono (I := I) (M := M) g)
    (exists_mem_eigenIdxFinset (I := I) (M := M) g) W

def timeL2EigenProj (σ T : ℝ) (N : ℕ) :
    timeL2 (TensorHs (I := I) (M := M) g 0 2 σ) T →L[ℝ]
      timeL2 (TensorHs (I := I) (M := M) g 0 2 σ) T :=
  (spatialEigenProj (I := I) (M := M) g σ N).compLpL 2 (timeMeasure T)

omit [BoundarylessManifold I M] in
lemma norm_timeL2EigenProj_le_one (σ T : ℝ) (N : ℕ) :
    ‖timeL2EigenProj (I := I) (M := M) g σ T N‖ ≤ 1 := by
  refine le_trans ?_ (norm_spatialEigenProj_le_one (I := I) (M := M) g σ N)
  exact ContinuousLinearMap.norm_compLpL_le (spatialEigenProj (I := I) (M := M) g σ N)

omit [BoundarylessManifold I M] in
lemma timeL2EigenProj_tendsto (σ T : ℝ) (x : timeL2 (TensorHs (I := I) (M := M) g 0 2 σ) T) :
    Tendsto (fun N => timeL2EigenProj (I := I) (M := M) g σ T N x) atTop (𝓝 x) := by
  classical
  have hcoeFn : ∀ N, ⇑(timeL2EigenProj (I := I) (M := M) g σ T N x - x)
      =ᵐ[timeMeasure T] fun t => spatialEigenProj (I := I) (M := M) g σ N (x t) - x t := by
    intro N
    have h1 := Lp.coeFn_sub (timeL2EigenProj (I := I) (M := M) g σ T N x) x
    have h2 : ⇑(timeL2EigenProj (I := I) (M := M) g σ T N x)
        =ᵐ[timeMeasure T] fun t => spatialEigenProj (I := I) (M := M) g σ N (x t) :=
      ContinuousLinearMap.coeFn_compLpL (spatialEigenProj (I := I) (M := M) g σ N) x
    filter_upwards [h1, h2] with t ht1 ht2
    rw [ht1, Pi.sub_apply, ht2]
  have hAE : ∀ᵐ t ∂(timeMeasure T), ∀ N,
      ⇑(timeL2EigenProj (I := I) (M := M) g σ T N x - x) t =
        spatialEigenProj (I := I) (M := M) g σ N (x t) - x t :=
    ae_all_iff.2 hcoeFn
  have hbound_int : Integrable (fun t => 4 * ‖x t‖ ^ 2) (timeMeasure T) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)).const_mul 4
  have hbound : ∀ N, ∀ᵐ t ∂(timeMeasure T),
      ‖‖⇑(timeL2EigenProj (I := I) (M := M) g σ T N x - x) t‖ ^ 2‖ ≤ 4 * ‖x t‖ ^ 2 := by
    intro N
    filter_upwards [hcoeFn N] with t ht
    rw [Real.norm_of_nonneg (by positivity), ht]
    have hle : ‖spatialEigenProj (I := I) (M := M) g σ N (x t) - x t‖ ≤ 2 * ‖x t‖ := by
      calc ‖spatialEigenProj (I := I) (M := M) g σ N (x t) - x t‖
          ≤ ‖spatialEigenProj (I := I) (M := M) g σ N (x t)‖ + ‖x t‖ := norm_sub_le _ _
        _ ≤ ‖x t‖ + ‖x t‖ := by
            gcongr
            exact norm_spatialEigenProj_apply_le (I := I) (M := M) g σ N (x t)
        _ = 2 * ‖x t‖ := by ring
    nlinarith [hle, norm_nonneg (spatialEigenProj (I := I) (M := M) g σ N (x t) - x t),
      norm_nonneg (x t)]
  have hlim : ∀ᵐ t ∂(timeMeasure T),
      Tendsto (fun N => ‖⇑(timeL2EigenProj (I := I) (M := M) g σ T N x - x) t‖ ^ 2)
        atTop (𝓝 ((fun _ => (0 : ℝ)) t)) := by
    filter_upwards [hAE] with t ht
    have hconv :
        Tendsto (fun N => spatialEigenProj (I := I) (M := M) g σ N (x t) - x t)
          atTop (𝓝 0) := by
      have h0 :
          Tendsto (fun N => spatialEigenProj (I := I) (M := M) g σ N (x t) - x t)
            atTop (𝓝 (x t - x t)) :=
        (spatialEigenProj_tendsto (I := I) (M := M) g σ (x t)).sub tendsto_const_nhds
      simpa using h0
    have hsq :
        Tendsto (fun N => ‖spatialEigenProj (I := I) (M := M) g σ N (x t) - x t‖ ^ 2)
          atTop (𝓝 0) := by
      have hn : Tendsto (fun N => ‖spatialEigenProj (I := I) (M := M) g σ N (x t) - x t‖)
          atTop (𝓝 0) := by simpa using hconv.norm
      simpa using hn.pow 2
    refine hsq.congr (fun N => ?_)
    rw [ht N]
  have hdom := tendsto_integral_of_dominated_convergence (μ := timeMeasure T)
    (F := fun N t => ‖⇑(timeL2EigenProj (I := I) (M := M) g σ T N x - x) t‖ ^ 2)
    (f := fun _ => (0 : ℝ)) (bound := fun t => 4 * ‖x t‖ ^ 2)
    (fun N => (Lp.aestronglyMeasurable _).norm.pow 2) hbound_int hbound hlim
  simp only [integral_zero] at hdom
  have hsq0 :
      Tendsto (fun N => ‖timeL2EigenProj (I := I) (M := M) g σ T N x - x‖ ^ 2) atTop (𝓝 0) :=
    hdom.congr (fun N => (norm_sq_eq_integral _).symm)
  have hnorm0 :
      Tendsto (fun N => ‖timeL2EigenProj (I := I) (M := M) g σ T N x - x‖) atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hc
    refine hc.congr (fun N => ?_)
    exact Real.sqrt_sq (norm_nonneg _)
  exact tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0)

omit [BoundarylessManifold I M] in
theorem exists_timeL2EigenProjection (σ T : ℝ) :
    ∃ P : ℕ → (timeL2 (TensorHs (I := I) (M := M) g 0 2 σ) T →L[ℝ]
        timeL2 (TensorHs (I := I) (M := M) g 0 2 σ) T),
      (∀ N, ‖P N‖ ≤ 1) ∧ (∀ x, Tendsto (fun N => P N x) atTop (𝓝 x)) :=
  ⟨timeL2EigenProj (I := I) (M := M) g σ T,
    fun N => norm_timeL2EigenProj_le_one (I := I) (M := M) g σ T N,
    fun x => timeL2EigenProj_tendsto (I := I) (M := M) g σ T x⟩

end Spectral
end Analysis
end DifferentialGeometry
