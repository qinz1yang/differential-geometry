module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs

public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale


namespace Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

end TensorHs

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorHsInclusion_apply {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ T =
      TensorHs.inclusionFun (I := I) (M := M) hτσ T := rfl

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHsInclusion_coeff {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    (SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ T).coeff =
      T.coeff := rfl

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHsInclusion_coeff_apply
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {τ σ : ℝ}
    (hτσ : τ ≤ σ) (T : TensorHs (I := I) (M := M) g r s σ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ T).coeff i =
      T.coeff i := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_opNorm_le_one {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {τ σ : ℝ} (hτσ : τ ≤ σ) :
    ‖SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_norm_le {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    ‖SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ T‖ ≤ ‖T‖ :=
  TensorHs.norm_inclusionFun_le (I := I) (M := M) hτσ T

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_injective {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {τ σ : ℝ} (hτσ : τ ≤ σ) :
    Function.Injective
      (SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ) := by
  intro S T hST
  ext i
  have h := congrArg (fun U => TensorHs.coeff U i) hST
  simpa only [tensorHsInclusion_coeff] using h

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHsInclusion_refl {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {σ : ℝ} :
    SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) (le_refl σ) =
      ContinuousLinearMap.id ℝ
        (TensorHs (I := I) (M := M) g r s σ) := by
  refine ContinuousLinearMap.ext (fun T => ?_)
  refine TensorHs.ext ?_
  funext i
  rw [tensorHsInclusion_coeff_apply, ContinuousLinearMap.id_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_refl_apply
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}
    (T : TensorHs (I := I) (M := M) g r s σ) :
    SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) (le_refl σ) T = T := by
  ext i
  simp only [tensorHsInclusion_coeff_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_trans {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {ρ τ σ : ℝ} (hρτ : ρ ≤ τ) (hτσ : τ ≤ σ) :
    SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) (hρτ.trans hτσ) =
      (SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hρτ).comp
        (SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ) := by
  ext T i
  simp only [tensorHsInclusion_coeff_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsInclusion_trans_apply {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {ρ τ σ : ℝ} (hρτ : ρ ≤ τ) (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) (hρτ.trans hτσ) T =
      SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hρτ
        (SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hτσ T) := by
  ext i
  simp only [tensorHsInclusion_coeff_apply]

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma _root_.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs.mem_finiteSupportSubmodule {σ : ℝ}
    (T : TensorHs (I := I) (M := M) g r s σ) :
    T ∈ TensorHs.finiteSupportSubmodule (I := I) (M := M) (g := g) (r := r) (s := s) σ ↔
      (Function.support T.coeff).Finite := Iff.rfl

end TensorHs

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] in
lemma _root_.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs.rescaleEquivL2_smul_basisVec
    (T : TensorHs (I := I) (M := M) g r s σ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    TensorHs.rescaleEquivL2 (I := I) (M := M) (σ := σ)
        (T.coeff i • tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i) =
      lp.single 2 i
        (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) *
          T.coeff i) := by
  classical
  apply lp.ext
  funext j
  rw [TensorHs.rescaleEquivL2_apply, lp.single_apply]
  simp only [TensorHs.smul_coeff, tensorHsBasisVec_coeff]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

omit [NeZero (Module.finrank ℝ E)] in
theorem _root_.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs.hasSum_smul_basisVec
    (T : TensorHs (I := I) (M := M) g r s σ) :
    HasSum (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      T.coeff i • tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i) T := by
  classical
  rw [← ContinuousLinearEquiv.hasSum'
    (e := (TensorHs.rescaleEquivL2 (I := I) (M := M)
      (σ := σ)).toContinuousLinearEquiv)]
  have h_l2 : HasSum
      (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
        lp.single 2 i
          (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) *
            T.coeff i))
      (TensorHs.rescaleEquivL2 (I := I) (M := M)
        (σ := σ) T) := by
    have h := lp.hasSum_single (α := TensorEigenIdx (I := I) (M := M) g r s)
      (E := fun _ => ℝ) (p := 2) (by norm_num)
      (TensorHs.rescaleEquivL2 (I := I) (M := M)
        (σ := σ) T)
    refine h.congr_fun (fun i => ?_)
    rw [TensorHs.rescaleEquivL2_apply]
  refine h_l2.congr_fun (fun i => ?_)
  rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    TensorHs.rescaleEquivL2_smul_basisVec]

omit [NeZero (Module.finrank ℝ E)] in
theorem _root_.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs.mem_closure_finiteSupportSubmodule
    (T : TensorHs (I := I) (M := M) g r s σ) :
    T ∈ closure
      (TensorHs.finiteSupportSubmodule (I := I) (M := M) (g := g) (r := r) (s := s) σ :
        Set (TensorHs (I := I) (M := M) g r s σ)) := by
  classical
  refine mem_closure_of_tendsto
    (TensorHs.hasSum_smul_basisVec (I := I) (M := M) T) ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  refine Submodule.sum_mem _ (fun i _ => ?_)
  refine Submodule.smul_mem _ _ ?_
  rw [TensorHs.mem_finiteSupportSubmodule]
  refine Set.Finite.subset (Set.finite_singleton i) ?_
  intro j hj
  simp only [Function.mem_support, tensorHsBasisVec_coeff, ne_eq,
    ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hj
  simpa using hj

end TensorHs

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsFiniteSupportSubmodule_topologicalClosure
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ} :
    (TensorHs.finiteSupportSubmodule (I := I) (M := M) (g := g) (r := r) (s := s)
        σ).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro T _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact TensorHs.mem_closure_finiteSupportSubmodule (I := I) (M := M) T

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsFiniteSupportSubmodule_dense
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ} :
    Dense (TensorHs.finiteSupportSubmodule (I := I) (M := M) (g := g) (r := r) (s := s)
      σ :
      Set (TensorHs (I := I) (M := M) g r s σ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact tensorHsFiniteSupportSubmodule_topologicalClosure
    (I := I) (M := M) (g := g) (r := r) (s := s)

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHs_dense_finiteSupport {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {σ : ℝ} :
    Dense {T : TensorHs (I := I) (M := M) g r s σ |
      (Function.support T.coeff).Finite} :=
  tensorHsFiniteSupportSubmodule_dense (I := I) (M := M) (g := g) (r := r) (s := s)

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsBasisVec_span_dense {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {σ : ℝ} :
    Dense (Submodule.span ℝ
      (Set.range (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ)) :
      Set (TensorHs (I := I) (M := M) g r s σ)) := by
  classical
  refine tensorHsFiniteSupportSubmodule_dense (I := I) (M := M) (g := g) (r := r) (s := s)
    |>.mono ?_
  intro T hT
  rw [SetLike.mem_coe, TensorHs.mem_finiteSupportSubmodule] at hT
  classical
  have h_eq : T = ∑ i ∈ hT.toFinset,
      T.coeff i • tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ i := by
    refine TensorHs.ext ?_
    funext j
    have h_sum : (∑ i ∈ hT.toFinset,
          T.coeff i • tensorHsBasisVec (I := I) (M := M) σ i).coeff j =
        ∑ i ∈ hT.toFinset,
          (if j = i then T.coeff i else 0) := by
      induction hT.toFinset using Finset.induction with
      | empty => simp
      | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih,
            TensorHs.add_coeff]
          simp only [TensorHs.smul_coeff, tensorHsBasisVec_coeff,
            mul_ite, mul_one, mul_zero]
    rw [h_sum]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · intro hj
      have hzero : T.coeff j = 0 := by
        by_contra hne
        exact hj (hT.mem_toFinset.mpr (Function.mem_support.mpr hne))
      simp [hzero]
  rw [h_eq]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHsHilbertBasis_repr_apply_apply
    {g : SmoothRiemannianMetric I M} {r s : ℕ} (σ : ℝ)
    (T : TensorHs (I := I) (M := M) g r s σ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ((SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
        (g := g) (r := r) (s := s) σ).repr T : _ → ℝ) i =
      Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) * T.coeff i :=
  rfl

end Embedding


end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale

end
