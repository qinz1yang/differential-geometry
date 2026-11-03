module

public import DifferentialGeometry.Analysis.Sobolev.DirichletHs.Defs

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Hs

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev Inclusion.I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

lemma dirichletSobolevWeight_mono {g : SmoothRiemannianMetric (Inclusion.I_half n) M}
    (i : DirichletLaplacianEigenIndex g) {τ σ : ℝ} (hτσ : τ ≤ σ) :
    dirichletSobolevWeight i τ ≤
      dirichletSobolevWeight i σ := by
  unfold dirichletSobolevWeight
  exact Real.rpow_le_rpow_of_exponent_le
    (one_le_one_add_dirichletLaplacianEigenvalue i) hτσ

namespace DirichletHs

variable {g : SmoothRiemannianMetric (Inclusion.I_half n) M}

lemma weighted_summable_of_le {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : DirichletHs g σ) :
    Summable (fun i : DirichletLaplacianEigenIndex g =>
      dirichletSobolevWeight i τ * (T.coeff i) ^ 2) := by
  refine Summable.of_nonneg_of_le ?_ ?_ T.weighted_summable
  · intro i
    exact mul_nonneg (dirichletSobolevWeight_nonneg i τ) (sq_nonneg _)
  · intro i
    exact mul_le_mul_of_nonneg_right
      (dirichletSobolevWeight_mono i hτσ) (sq_nonneg _)

def inclusionFun {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : DirichletHs g σ) :
    DirichletHs g τ where
  coeff := T.coeff
  weighted_summable := weighted_summable_of_le hτσ T

@[simp] lemma inclusionFun_coeff {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : DirichletHs g σ) :
    (inclusionFun hτσ T).coeff = T.coeff := rfl

lemma inclusionFun_add {τ σ : ℝ} (hτσ : τ ≤ σ)
    (S T : DirichletHs g σ) :
    inclusionFun hτσ (S + T) =
      inclusionFun hτσ S +
        inclusionFun hτσ T := by
  ext i
  simp only [inclusionFun_coeff, add_coeff]

lemma inclusionFun_smul {τ σ : ℝ} (hτσ : τ ≤ σ) (c : ℝ)
    (T : DirichletHs g σ) :
    inclusionFun hτσ (c • T) =
      c • inclusionFun hτσ T := by
  ext i
  simp only [inclusionFun_coeff, smul_coeff]

lemma norm_inclusionFun_le {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : DirichletHs g σ) :
    ‖inclusionFun hτσ T‖ ≤ ‖T‖ := by
  let eσ := weightedL2IsometryEquiv (g := g) (σ := σ)
  let eτ := weightedL2IsometryEquiv (g := g) (σ := τ)
  have hmap : eτ (inclusionFun hτσ T) =
      _root_.DifferentialGeometry.Analysis.WeightedL2.inclusion
        (fun i : DirichletLaplacianEigenIndex g =>
          dirichletSobolevWeight (g := g) i τ)
        (fun i : DirichletLaplacianEigenIndex g =>
          dirichletSobolevWeight (g := g) i σ)
        (fun i => dirichletSobolevWeight_pos (g := g) i τ)
        (fun i => dirichletSobolevWeight_pos (g := g) i σ)
        (fun i => dirichletSobolevWeight_mono (g := g) i hτσ) (eσ T) := by
    ext i
    rfl
  calc
    ‖inclusionFun hτσ T‖ = ‖eτ (inclusionFun hτσ T)‖ := by
      rw [eτ.norm_map]
    _ = ‖_root_.DifferentialGeometry.Analysis.WeightedL2.inclusion
          (fun i : DirichletLaplacianEigenIndex g =>
            dirichletSobolevWeight (g := g) i τ)
          (fun i : DirichletLaplacianEigenIndex g =>
            dirichletSobolevWeight (g := g) i σ)
          (fun i => dirichletSobolevWeight_pos (g := g) i τ)
          (fun i => dirichletSobolevWeight_pos (g := g) i σ)
          (fun i => dirichletSobolevWeight_mono (g := g) i hτσ) (eσ T)‖ := by
      rw [hmap]
    _ ≤ ‖eσ T‖ :=
        _root_.DifferentialGeometry.Analysis.WeightedL2.norm_inclusion_apply_le
          (fun i : DirichletLaplacianEigenIndex g =>
            dirichletSobolevWeight (g := g) i τ)
          (fun i : DirichletLaplacianEigenIndex g =>
            dirichletSobolevWeight (g := g) i σ)
          (fun i => dirichletSobolevWeight_pos (g := g) i τ)
          (fun i => dirichletSobolevWeight_pos (g := g) i σ)
          (fun i => dirichletSobolevWeight_mono (g := g) i hτσ) (eσ T)
    _ = ‖T‖ := by
      rw [eσ.norm_map]

end DirichletHs

def dirichletHsInclusion {g : SmoothRiemannianMetric (Inclusion.I_half n) M} {τ σ : ℝ}
    (hτσ : τ ≤ σ) :
    DirichletHs g σ →L[ℝ]
      DirichletHs g τ :=
  LinearMap.mkContinuous
    { toFun := DirichletHs.inclusionFun hτσ
      map_add' := DirichletHs.inclusionFun_add hτσ
      map_smul' := fun c T =>
        DirichletHs.inclusionFun_smul hτσ c T }
    1
    (fun T => by
      change ‖DirichletHs.inclusionFun hτσ T‖ ≤ 1 * ‖T‖
      rw [one_mul]
      exact DirichletHs.norm_inclusionFun_le hτσ T)

namespace DirichletHs

variable {g : SmoothRiemannianMetric (Inclusion.I_half n) M}

@[simp] lemma dirichletHsInclusion_apply {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : DirichletHs g σ) :
    dirichletHsInclusion (g := g) hτσ T =
      inclusionFun hτσ T := rfl

@[simp] theorem dirichletHsInclusion_coeff_fun {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : DirichletHs g σ) :
    (dirichletHsInclusion (g := g) hτσ T).coeff =
      T.coeff := rfl

@[simp] theorem dirichletHsInclusion_coeff {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : DirichletHs g σ)
    (i : DirichletLaplacianEigenIndex g) :
    (dirichletHsInclusion (g := g) hτσ T).coeff i =
      T.coeff i := rfl

theorem dirichletHsInclusion_opNorm_le_one {τ σ : ℝ} (hτσ : τ ≤ σ) :
    ‖dirichletHsInclusion (g := g) hτσ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun T => by
    rw [dirichletHsInclusion_apply]
    simpa using norm_inclusionFun_le (g := g) hτσ T)

theorem dirichletHsInclusion_norm_le {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : DirichletHs g σ) :
    ‖dirichletHsInclusion (g := g) hτσ T‖ ≤ ‖T‖ :=
  norm_inclusionFun_le hτσ T

theorem dirichletHsInclusion_injective {τ σ : ℝ} (hτσ : τ ≤ σ) :
    Function.Injective
      (dirichletHsInclusion (g := g) hτσ) := by
  intro S T hST
  let eσ := weightedL2IsometryEquiv (g := g) (σ := σ)
  let eτ := weightedL2IsometryEquiv (g := g) (σ := τ)
  have hmapS : eτ (dirichletHsInclusion (g := g) hτσ S) =
      _root_.DifferentialGeometry.Analysis.WeightedL2.inclusion
        (fun i : DirichletLaplacianEigenIndex g =>
          dirichletSobolevWeight (g := g) i τ)
        (fun i : DirichletLaplacianEigenIndex g =>
          dirichletSobolevWeight (g := g) i σ)
        (fun i => dirichletSobolevWeight_pos (g := g) i τ)
        (fun i => dirichletSobolevWeight_pos (g := g) i σ)
        (fun i => dirichletSobolevWeight_mono (g := g) i hτσ) (eσ S) := by
    ext i
    rfl
  have hmapT : eτ (dirichletHsInclusion (g := g) hτσ T) =
      _root_.DifferentialGeometry.Analysis.WeightedL2.inclusion
        (fun i : DirichletLaplacianEigenIndex g =>
          dirichletSobolevWeight (g := g) i τ)
        (fun i : DirichletLaplacianEigenIndex g =>
          dirichletSobolevWeight (g := g) i σ)
        (fun i => dirichletSobolevWeight_pos (g := g) i τ)
        (fun i => dirichletSobolevWeight_pos (g := g) i σ)
        (fun i => dirichletSobolevWeight_mono (g := g) i hτσ) (eσ T) := by
    ext i
    rfl
  have hgen :
      _root_.DifferentialGeometry.Analysis.WeightedL2.inclusion
        (fun i : DirichletLaplacianEigenIndex g =>
          dirichletSobolevWeight (g := g) i τ)
        (fun i : DirichletLaplacianEigenIndex g =>
          dirichletSobolevWeight (g := g) i σ)
        (fun i => dirichletSobolevWeight_pos (g := g) i τ)
        (fun i => dirichletSobolevWeight_pos (g := g) i σ)
        (fun i => dirichletSobolevWeight_mono (g := g) i hτσ) (eσ S) =
      _root_.DifferentialGeometry.Analysis.WeightedL2.inclusion
        (fun i : DirichletLaplacianEigenIndex g =>
          dirichletSobolevWeight (g := g) i τ)
        (fun i : DirichletLaplacianEigenIndex g =>
          dirichletSobolevWeight (g := g) i σ)
        (fun i => dirichletSobolevWeight_pos (g := g) i τ)
        (fun i => dirichletSobolevWeight_pos (g := g) i σ)
        (fun i => dirichletSobolevWeight_mono (g := g) i hτσ) (eσ T) := by
    rw [← hmapS, ← hmapT, hST]
  have hcoeff := _root_.DifferentialGeometry.Analysis.WeightedL2.inclusion_injective
    (fun i : DirichletLaplacianEigenIndex g =>
      dirichletSobolevWeight (g := g) i τ)
    (fun i : DirichletLaplacianEigenIndex g =>
      dirichletSobolevWeight (g := g) i σ)
    (fun i => dirichletSobolevWeight_pos (g := g) i τ)
    (fun i => dirichletSobolevWeight_pos (g := g) i σ)
    (fun i => dirichletSobolevWeight_mono (g := g) i hτσ) hgen
  exact eσ.injective hcoeff

@[simp] theorem dirichletHsInclusion_refl {σ : ℝ} :
    dirichletHsInclusion (g := g) (le_refl σ) =
      ContinuousLinearMap.id ℝ
        (DirichletHs g σ) := by
  refine ContinuousLinearMap.ext (fun T => ?_)
  refine DirichletHs.ext ?_
  funext i
  rw [dirichletHsInclusion_coeff, ContinuousLinearMap.id_apply]

theorem dirichletHsInclusion_refl_apply {σ : ℝ}
    (T : DirichletHs g σ) :
    dirichletHsInclusion (g := g) (le_refl σ) T = T := by
  ext i
  simp only [dirichletHsInclusion_coeff]

theorem dirichletHsInclusion_trans {τ₁ σ τ₂ : ℝ}
    (h₁ : τ₁ ≤ σ) (h₂ : σ ≤ τ₂) :
    dirichletHsInclusion (g := g) (h₁.trans h₂) =
      (dirichletHsInclusion (g := g) h₁).comp
        (dirichletHsInclusion (g := g) h₂) := by
  ext T i
  simp only [dirichletHsInclusion_coeff, ContinuousLinearMap.coe_comp,
    Function.comp_apply]

theorem dirichletHsInclusion_trans_apply {τ₁ σ τ₂ : ℝ}
    (h₁ : τ₁ ≤ σ) (h₂ : σ ≤ τ₂)
    (T : DirichletHs g τ₂) :
    dirichletHsInclusion (g := g) (h₁.trans h₂) T =
      dirichletHsInclusion (g := g) h₁
        (dirichletHsInclusion (g := g) h₂ T) := by
  ext i
  simp only [dirichletHsInclusion_coeff]

lemma coeff_summable_sq_of_nonneg {σ : ℝ} (hσ : 0 ≤ σ)
    (T : DirichletHs g σ) :
    Summable (fun i : DirichletLaplacianEigenIndex g =>
      (T.coeff i) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_
    T.weighted_summable
  intro i
  have hw : 1 ≤ dirichletSobolevWeight i σ :=
    one_le_dirichletSobolevWeight i hσ
  calc (T.coeff i) ^ 2 = 1 * (T.coeff i) ^ 2 := (one_mul _).symm
    _ ≤ dirichletSobolevWeight i σ * (T.coeff i) ^ 2 :=
      mul_le_mul_of_nonneg_right hw (sq_nonneg _)

def toL2Seq {σ : ℝ} (hσ : 0 ≤ σ)
    (T : DirichletHs g σ) :
    lp (fun _ : DirichletLaplacianEigenIndex g => ℝ) 2 :=
  ⟨T.coeff, by
    apply memℓp_gen
    have hpr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h_eq :
        (fun i : DirichletLaplacianEigenIndex g =>
          ‖T.coeff i‖ ^ (2 : ℝ≥0∞).toReal) =
        (fun i => (T.coeff i) ^ 2) := by
      funext i
      rw [hpr, Real.norm_eq_abs, ← sq_abs]
      norm_num
    rw [h_eq]
    exact coeff_summable_sq_of_nonneg hσ T⟩

@[simp] lemma toL2Seq_apply {σ : ℝ} (hσ : 0 ≤ σ)
    (T : DirichletHs g σ)
    (i : DirichletLaplacianEigenIndex g) :
    (toL2Seq hσ T : _ → ℝ) i = T.coeff i := rfl

def toL2Fun {σ : ℝ} (hσ : 0 ≤ σ)
    (T : DirichletHs g σ) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := Inclusion.I_half n) (M := M) g) :=
  (dirichletLaplacianHilbertBasis g).repr.symm
    (toL2Seq hσ T)

@[simp] lemma dirichletL2Coeff_toL2Fun {σ : ℝ} (hσ : 0 ≤ σ)
    (T : DirichletHs g σ)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletL2Coeff
        (toL2Fun hσ T) i = T.coeff i := by
  unfold dirichletL2Coeff toL2Fun
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma toL2Seq_add {σ : ℝ} (hσ : 0 ≤ σ)
    (S T : DirichletHs g σ) :
    toL2Seq hσ (S + T) =
      toL2Seq hσ S + toL2Seq hσ T := by
  apply lp.ext
  funext i
  simp only [toL2Seq_apply, lp.coeFn_add, Pi.add_apply, add_coeff]

lemma toL2Seq_smul {σ : ℝ} (hσ : 0 ≤ σ) (c : ℝ)
    (T : DirichletHs g σ) :
    toL2Seq hσ (c • T) =
      c • toL2Seq hσ T := by
  apply lp.ext
  funext i
  simp only [toL2Seq_apply, lp.coeFn_smul, Pi.smul_apply, smul_coeff,
    smul_eq_mul]

lemma toL2Fun_add {σ : ℝ} (hσ : 0 ≤ σ)
    (S T : DirichletHs g σ) :
    toL2Fun hσ (S + T) =
      toL2Fun hσ S + toL2Fun hσ T := by
  unfold toL2Fun
  rw [toL2Seq_add hσ S T]
  exact (dirichletLaplacianHilbertBasis g).repr.symm.map_add _ _

lemma toL2Fun_smul {σ : ℝ} (hσ : 0 ≤ σ) (c : ℝ)
    (T : DirichletHs g σ) :
    toL2Fun hσ (c • T) =
      c • toL2Fun hσ T := by
  unfold toL2Fun
  rw [toL2Seq_smul hσ c T]
  exact (dirichletLaplacianHilbertBasis g).repr.symm.map_smul _ _

private lemma dirichletParseval_norm_sq
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := Inclusion.I_half n) (M := M) g)) :
    ‖u‖ ^ 2 =
      ∑' i : DirichletLaplacianEigenIndex g,
        ‖⟪dirichletLaplacianHilbertBasis g i,
            u⟫_ℝ‖ ^ 2 := by
  rw [← (dirichletLaplacianHilbertBasis g).repr.norm_map u,
    ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  refine tsum_congr ?_
  intro i
  rw [real_inner_self_eq_norm_sq, HilbertBasis.repr_apply_apply]

lemma norm_toL2Fun_le {σ : ℝ} (hσ : 0 ≤ σ)
    (T : DirichletHs g σ) :
    ‖toL2Fun hσ T‖ ≤ ‖T‖ := by
  have h_l2_norm : ‖toL2Fun hσ T‖ = ‖toL2Seq hσ T‖ :=
    (dirichletLaplacianHilbertBasis g).repr.symm.norm_map (toL2Seq hσ T)
  have h_hs_norm : ‖rescaleEquivL2 (g := g) (σ := σ) T‖ = ‖T‖ :=
    (rescaleEquivL2 (g := g) (σ := σ)).norm_map T
  rw [h_l2_norm, ← h_hs_norm]
  apply lp.norm_mono
  · norm_num
  · intro i
    rw [toL2Seq_apply, rescaleEquivL2_apply, norm_mul,
      Real.norm_eq_abs (Real.sqrt (dirichletSobolevWeight i σ)),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have h_root : (1 : ℝ) ≤ Real.sqrt (dirichletSobolevWeight i σ) := by
      simpa only [Real.sqrt_one] using
        Real.sqrt_le_sqrt (one_le_dirichletSobolevWeight i hσ)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right h_root (norm_nonneg (T.coeff i))

end DirichletHs

def dirichletHsToL2 {g : SmoothRiemannianMetric (Inclusion.I_half n) M} {σ : ℝ} (hσ : 0 ≤ σ) :
    DirichletHs g σ →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := Inclusion.I_half n) (M := M) g) :=
  LinearMap.mkContinuous
    { toFun := DirichletHs.toL2Fun hσ
      map_add' := DirichletHs.toL2Fun_add hσ
      map_smul' := fun c T => DirichletHs.toL2Fun_smul hσ c T }
    1
    (fun T => by
      change ‖DirichletHs.toL2Fun hσ T‖ ≤ 1 * ‖T‖
      rw [one_mul]
      exact DirichletHs.norm_toL2Fun_le hσ T)

namespace DirichletHs

variable {g : SmoothRiemannianMetric (Inclusion.I_half n) M}

@[simp] lemma dirichletHsToL2_apply {σ : ℝ} (hσ : 0 ≤ σ)
    (T : DirichletHs g σ) :
    dirichletHsToL2 (g := g) hσ T =
      toL2Fun hσ T := rfl

theorem dirichletHsToL2_opNorm_le_one {σ : ℝ} (hσ : 0 ≤ σ) :
    ‖dirichletHsToL2 (g := g) hσ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem dirichletL2Coeff_dirichletHsToL2 {σ : ℝ} (hσ : 0 ≤ σ)
    (T : DirichletHs g σ)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletL2Coeff
        (dirichletHsToL2 (g := g) hσ T) i = T.coeff i := by
  rw [dirichletHsToL2_apply]
  exact dirichletL2Coeff_toL2Fun hσ T i

theorem dirichletHsToL2_injective {σ : ℝ} (hσ : 0 ≤ σ) :
    Function.Injective
      (dirichletHsToL2 (g := g) hσ) := by
  intro S T hST
  ext i
  have hS := dirichletL2Coeff_dirichletHsToL2 hσ S i
  have hT := dirichletL2Coeff_dirichletHsToL2 hσ T i
  rw [← hS, ← hT, hST]

end DirichletHs

def dirichletHsZeroEquivL2 (g : SmoothRiemannianMetric (Inclusion.I_half n) M) :
    DirichletHs g 0 ≃ₗᵢ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := Inclusion.I_half n) (M := M) g) :=
  (DirichletHs.rescaleEquivL2
    (g := g) (σ := 0)).trans
    (dirichletLaplacianHilbertBasis g).repr.symm

namespace DirichletHs

variable {g : SmoothRiemannianMetric (Inclusion.I_half n) M}

theorem dirichletHsZeroEquivL2_dirichletL2Coeff
    (T : DirichletHs g 0)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletL2Coeff
        (dirichletHsZeroEquivL2 g T) i =
      T.coeff i := by
  unfold dirichletHsZeroEquivL2 dirichletL2Coeff
  rw [LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  change (DirichletHs.rescaleEquivL2 T : _ → ℝ) i = T.coeff i
  rw [DirichletHs.rescaleEquivL2_apply]
  simp only [dirichletSobolevWeight_zero, Real.sqrt_one, one_mul]

@[simp] theorem dirichletHsZeroEquivL2_symm_coeff
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := Inclusion.I_half n) (M := M) g))
    (i : DirichletLaplacianEigenIndex g) :
    ((dirichletHsZeroEquivL2 g).symm u).coeff i =
      dirichletL2Coeff u i := by
  have h := dirichletHsZeroEquivL2_dirichletL2Coeff
    ((dirichletHsZeroEquivL2 g).symm u) i
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

end DirichletHs

theorem dirichletHsToL2_comp_dirichletHsInclusion
    {g : SmoothRiemannianMetric (Inclusion.I_half n) M} {τ σ : ℝ}
    (hτ : 0 ≤ τ) (hτσ : τ ≤ σ) :
    (dirichletHsToL2 (g := g) hτ).comp
        (dirichletHsInclusion (g := g) hτσ) =
      dirichletHsToL2 (g := g) (hτ.trans hτσ) := by
  refine ContinuousLinearMap.ext (fun T => ?_)
  refine (dirichletLaplacianHilbertBasis g).repr.injective ?_
  ext i
  have hlhs : ((dirichletLaplacianHilbertBasis g).repr
      ((dirichletHsToL2 (g := g) hτ).comp
        (dirichletHsInclusion (g := g) hτσ) T)) i =
      T.coeff i := by
    have h := DirichletHs.dirichletL2Coeff_dirichletHsToL2 hτ
      (dirichletHsInclusion (g := g) hτσ T) i
    rw [DirichletHs.dirichletHsInclusion_coeff] at h
    simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      dirichletL2Coeff] using h
  have hrhs : ((dirichletLaplacianHilbertBasis g).repr
      (dirichletHsToL2 (g := g) (hτ.trans hτσ) T)) i =
      T.coeff i := by
    have h := DirichletHs.dirichletL2Coeff_dirichletHsToL2
      (hτ.trans hτσ) T i
    simpa only [dirichletL2Coeff] using h
  rw [hlhs, hrhs]

theorem dirichletHsToL2_dirichletHsInclusion
    {g : SmoothRiemannianMetric (Inclusion.I_half n) M} {τ σ : ℝ}
    (hτ : 0 ≤ τ) (hτσ : τ ≤ σ)
    (T : DirichletHs g σ) :
    dirichletHsToL2 (g := g) hτ
        (dirichletHsInclusion (g := g) hτσ T) =
      dirichletHsToL2 (g := g) (hτ.trans hτσ) T := by
  have h := dirichletHsToL2_comp_dirichletHsInclusion
    (g := g) hτ hτσ
  exact congrArg (fun L => L T) h

end Hs
end Sobolev
end Analysis
end DifferentialGeometry

end
