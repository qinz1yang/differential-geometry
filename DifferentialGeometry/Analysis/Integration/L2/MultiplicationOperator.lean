module

public import DifferentialGeometry.Analysis.Integration.L2.Hilbert.Operators
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormIdentity
public import DifferentialGeometry.Geometry.Operator.TensorHom.Application

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise)
open DifferentialGeometry.Analysis.Integration.L2.Tensor

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Manifold MeasureTheory Set Filter Bundle DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Integration.L2



open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
section SmoothSide

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem norm_homTensorRSApply_sq_eq_integral
    (Ψ : Π x : M, TensorRSSpace r s I x →L[ℝ] TensorRSSpace r s I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z →L[ℝ] TensorRSSpace r s I z) x (Ψ x)))
    (W : SmoothSections.SmoothCcTensor g r s) :
    ‖DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSApply (I := I) (M := M) g r s s Ψ hΨ W‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g r s x (Ψ x (W.toSection x))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [SmoothSections.SmoothCcTensor.norm_def]
  refine (tensorL2Norm_sq_eq_integral_riemannianFiberNormSq (I := I) (M := M) g r s
    (fun x => (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSApply (I := I) (M := M) g r s s Ψ hΨ W).toSection x)).trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by
    simp only [DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSApply_toSection (I := I) (M := M) g r s s Ψ hΨ W]))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem integrable_riemannianFiberNormSq_homTensorRSApply
    (Ψ : Π x : M, TensorRSSpace r s I x →L[ℝ] TensorRSSpace r s I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z →L[ℝ] TensorRSSpace r s I z) x (Ψ x)))
    (W : SmoothSections.SmoothCcTensor g r s) :
    Integrable
      (fun x => riemannianFiberNormSq (I := I) (M := M) g r s x (Ψ x (W.toSection x)))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hmem := SmoothSections.SmoothCcTensor.memL2_toFun (I := I) (M := M)
    (g := g) (r := r) (s := s) (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSApply (I := I) (M := M) g r s s Ψ hΨ W)
  refine hmem.integrable_inner_self.congr (Filter.Eventually.of_forall (fun x => ?_))
  simp only [SmoothSections.SmoothCcTensor.toFun_apply, DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSApply_toSection (I := I) (M := M) g r s s Ψ hΨ W x]
  exact (riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x
    (Ψ x (W.toSection x))).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem integrable_riemannianFiberNormSq_toSection
    (W : SmoothSections.SmoothCcTensor g r s) :
    Integrable
      (fun x => riemannianFiberNormSq (I := I) (M := M) g r s x (W.toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hmem := SmoothSections.SmoothCcTensor.memL2_toFun (I := I) (M := M) (g := g) (r := r) (s := s) W
  refine hmem.integrable_inner_self.congr (Filter.Eventually.of_forall (fun x => ?_))
  simp only [SmoothSections.SmoothCcTensor.toFun_apply]
  exact (riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x
    (W.toSection x)).symm

private theorem le_sqrt_mul_of_integral_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f k : α → ℝ}
    {a b C : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (ha : a ^ 2 = ∫ x, f x ∂μ) (hb_sq : b ^ 2 = ∫ x, k x ∂μ)
    (hf : Integrable f μ) (hk : Integrable k μ)
    (hfk : ∀ x, f x ≤ C * k x) : a ≤ Real.sqrt C * b := by
  have hsq : a ^ 2 ≤ C * b ^ 2 :=
    ha.le.trans ((integral_mono hf (hk.const_mul C) hfk).trans_eq
      ((integral_const_mul C k).trans (congrArg (fun t : ℝ => C * t) hb_sq.symm)))
  have hrhs : (Real.sqrt C * b) ^ 2 = C * b ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]
  exact le_of_sq_le_sq (hsq.trans_eq hrhs.symm)
    (mul_nonneg (Real.sqrt_nonneg C) hb)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem norm_homTensorRSApply_le_sqrt_mul
    (Ψ : Π x : M, TensorRSSpace r s I x →L[ℝ] TensorRSSpace r s I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z →L[ℝ] TensorRSSpace r s I z) x (Ψ x)))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (x : M) (v : TensorRSSpace r s I x),
      riemannianFiberNormSq (I := I) (M := M) g r s x (Ψ x v) ≤
        C * riemannianFiberNormSq (I := I) (M := M) g r s x v)
    (W : SmoothSections.SmoothCcTensor g r s) :
    ‖DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSApply (I := I) (M := M) g r s s Ψ hΨ W‖ ≤ Real.sqrt C * ‖W‖ := by
  have hWsq :
      ‖W‖ ^ 2 = ∫ x, riemannianFiberNormSq (I := I) (M := M) g r s x (W.toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [SmoothSections.SmoothCcTensor.norm_def]
    exact tensorL2Norm_sq_eq_integral_riemannianFiberNormSq (I := I) (M := M) g r s
      (fun x => W.toSection x)
  exact le_sqrt_mul_of_integral_sq hC (norm_nonneg W)
    (norm_homTensorRSApply_sq_eq_integral (I := I) (M := M) (g := g) (r := r) (s := s)
      Ψ hΨ W)
    hWsq
    (integrable_riemannianFiberNormSq_homTensorRSApply (I := I) (M := M)
      (g := g) (r := r) (s := s) Ψ hΨ W)
    (integrable_riemannianFiberNormSq_toSection (I := I) (M := M)
      (g := g) (r := r) (s := s) W)
    (fun x => hbound x (W.toSection x))

def fibreFieldMulSmoothCLM
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Ψ : Π x : M, TensorRSSpace r s I x →L[ℝ] TensorRSSpace r s I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z →L[ℝ] TensorRSSpace r s I z) x (Ψ x)))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (x : M) (v : TensorRSSpace r s I x),
      riemannianFiberNormSq (I := I) (M := M) g r s x (Ψ x v) ≤
        C * riemannianFiberNormSq (I := I) (M := M) g r s x v) :
    SmoothSections.SmoothCcTensor g r s →L[ℝ] SmoothSections.SmoothCcTensor g r s :=
  LinearMap.mkContinuous
    { toFun := fun W => DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSApply (I := I) (M := M) g r s s Ψ hΨ W
      map_add' := fun W₁ W₂ => DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSApply_add_right (I := I) (M := M) g r s s Ψ hΨ W₁ W₂
      map_smul' := fun k W => DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSApply_smul_right (I := I) (M := M) g r s s k Ψ hΨ W }
    (Real.sqrt C)
    (fun W => norm_homTensorRSApply_le_sqrt_mul (I := I) (M := M) Ψ hΨ hC hbound W)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
@[simp] theorem fibreFieldMulSmoothCLM_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Ψ : Π x : M, TensorRSSpace r s I x →L[ℝ] TensorRSSpace r s I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z →L[ℝ] TensorRSSpace r s I z) x (Ψ x)))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (x : M) (v : TensorRSSpace r s I x),
      riemannianFiberNormSq (I := I) (M := M) g r s x (Ψ x v) ≤
        C * riemannianFiberNormSq (I := I) (M := M) g r s x v)
    (W : SmoothSections.SmoothCcTensor g r s) :
    fibreFieldMulSmoothCLM (I := I) (M := M) g r s Ψ hΨ hC hbound W =
      DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSApply (I := I) (M := M) g r s s Ψ hΨ W := rfl

end SmoothSide

section L2Operator

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

def fibreFieldMulL2
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Ψ : Π x : M, TensorRSSpace r s I x →L[ℝ] TensorRSSpace r s I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z →L[ℝ] TensorRSSpace r s I z) x (Ψ x)))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (x : M) (v : TensorRSSpace r s I x),
      riemannianFiberNormSq (I := I) (M := M) g r s x (Ψ x v) ≤
        C * riemannianFiberNormSq (I := I) (M := M) g r s x v) :
    Hilbert.TensorL2 r s g →L[ℝ] Hilbert.TensorL2 r s g :=
  SmoothSections.SmoothCcTensor.mapL2 (fibreFieldMulSmoothCLM (I := I) (M := M) g r s Ψ hΨ hC hbound)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem fibreFieldMulL2_apply_toL2
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Ψ : Π x : M, TensorRSSpace r s I x →L[ℝ] TensorRSSpace r s I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z →L[ℝ] TensorRSSpace r s I z) x (Ψ x)))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (x : M) (v : TensorRSSpace r s I x),
      riemannianFiberNormSq (I := I) (M := M) g r s x (Ψ x v) ≤
        C * riemannianFiberNormSq (I := I) (M := M) g r s x v)
    (S : SmoothSections.SmoothCcTensor g r s) :
    fibreFieldMulL2 (I := I) (M := M) g r s Ψ hΨ hC hbound
        ((SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r) (s := s)) S) =
      (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r) (s := s))
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSApply (I := I) (M := M) g r s s Ψ hΨ S) := by
  rw [fibreFieldMulL2, SmoothSections.SmoothCcTensor.mapL2_apply_toL2]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem fibreFieldMulL2_opNorm_le_sqrt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Ψ : Π x : M, TensorRSSpace r s I x →L[ℝ] TensorRSSpace r s I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z →L[ℝ] TensorRSSpace r s I z) x (Ψ x)))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (x : M) (v : TensorRSSpace r s I x),
      riemannianFiberNormSq (I := I) (M := M) g r s x (Ψ x v) ≤
        C * riemannianFiberNormSq (I := I) (M := M) g r s x v) :
    ‖fibreFieldMulL2 (I := I) (M := M) g r s Ψ hΨ hC hbound‖ ≤ Real.sqrt C := by
  let F : Hilbert.TensorL2 r s g →L[ℝ] Hilbert.TensorL2 r s g :=
    fibreFieldMulL2 (I := I) (M := M) g r s Ψ hΨ hC hbound
  change ‖F‖ ≤ Real.sqrt C
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C) ?_
  intro y
  refine UniformSpace.Completion.induction_on
    (α := SmoothSections.SmoothCcTensor g r s)
    (p := fun z => ‖F z‖ ≤ Real.sqrt C * ‖z‖) y ?_ ?_
  · exact isClosed_le F.continuous.norm (continuous_const.mul continuous_norm)
  · intro S
    have hcoe :
        (S : UniformSpace.Completion (SmoothSections.SmoothCcTensor g r s)) =
          (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r) (s := s)) S :=
      (SmoothSections.SmoothCcTensor.toL2_apply (g := g) (r := r) (s := s) S).symm
    rw [hcoe, fibreFieldMulL2_apply_toL2 (I := I) (M := M) g r s Ψ hΨ hC hbound S,
      SmoothSections.SmoothCcTensor.norm_toL2, SmoothSections.SmoothCcTensor.norm_toL2]
    exact norm_homTensorRSApply_le_sqrt_mul (I := I) (M := M) Ψ hΨ hC hbound S

end L2Operator



end DifferentialGeometry.Analysis.Integration.L2

end
