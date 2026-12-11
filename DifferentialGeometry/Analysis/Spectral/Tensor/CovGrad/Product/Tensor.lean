module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.ChartTensor0SCovariantDerivativeAgreementSucc
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Commutation.FirstOrder
public import DifferentialGeometry.Geometry.TensorField.Mixed.Field
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.ModelProduct
public import DifferentialGeometry.Geometry.TensorField.BundleTrivialization.Tensor0SBundleLocalityIdentities
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian

@[expose] public section

open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] in
private lemma modelProduct_compContinuousLinearMap_uniform (p q : ℕ)
    (f : Tensor0SModel p ℝ E) (h : Tensor0SModel q ℝ E) (φ : E →L[ℝ] E) :
    (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q f h).compContinuousLinearMap
        (fun _ : Fin (p + q) => φ) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
        (f.compContinuousLinearMap (fun _ : Fin p => φ))
        (h.compContinuousLinearMap (fun _ : Fin q => φ)) := by
  classical
  apply ContinuousMultilinearMap.ext
  intro v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    Bundle.continuousMultilinearMap.modelProduct_apply,
    Bundle.continuousMultilinearMap.modelProduct_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma chartE_section_repr_ofModel {n : ℕ} (α : M) (f : M → Tensor0SModel n ℝ E)
    {b : M} (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    tensor0SChartESectionRepr (I := I) n α (fun y => Tensor0SSpace.ofModel (f y)) b =
      (f b).compContinuousLinearMap (fun _ : Fin n =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) b).toContinuousLinearMap.comp
          (trivFromE (I := I) α b)) := by
  classical
  apply ContinuousMultilinearMap.ext
  intro v
  rw [tensor0SChartE_section_repr_apply_tuple (I := I) (n := n) α
    (fun y => Tensor0SSpace.ofModel (f y)) hb v]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change Tensor0SSpace.eval (Tensor0SSpace.ofModel (f b))
      (fun i => trivFromE (I := I) α b (v i)) = _
  calc
    Tensor0SSpace.eval (Tensor0SSpace.ofModel (f b))
        (fun i => trivFromE (I := I) α b (v i)) =
      Tensor0SSpace.toModel (Tensor0SSpace.ofModel (f b))
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) b
          (trivFromE (I := I) α b (v i))) := by
        rw [Tensor0SSpace.toModel_apply_model_vector (I := I) (M := M) (x := b),
          Tensor0SSpace.eval_eq]
        congr 1
    _ = _ := by
      rw [show Tensor0SSpace.toModel (Tensor0SSpace.ofModel (I := I) (x := b) (f b)) =
          f b from Tensor0SSpace.toModel_ofModel (I := I) (M := M) (x := b) (f b)]
      rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModelField_contMDiff (g : SmoothRiemannianMetric I M) {n : ℕ}
    (S : SmoothCcTensor g 0 n) : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel n ℝ E)) ∞
    (fun x : M => TotalSpace.mk' (Tensor0SModel n ℝ E)
      (E := fun z : M => Tensor0SSpace n I z) x
      (Tensor0SSpace.ofModel (UnitModel.unitModel (I := I) (M := M) g n S x))) := by
  convert contMDiff_unitEvalSection (I := I) (M := M) g n S using 1
  funext x
  congr 1

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma tensor0S_trivialization_ofModel {n : ℕ} (α : M)
    (f : M → Tensor0SModel n ℝ E) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    (trivializationAt (Tensor0SModel n ℝ E)
        (Bundle.continuousMultilinearMap ℝ n E (TangentSpace I)) α
        ⟨b, tensor0SSpaceFiberContinuousLinearEquiv (I := I) n b
          (Tensor0SSpace.ofModel (f b))⟩).2 =
      tensor0SChartESectionRepr (I := I) n α
        (fun y => Tensor0SSpace.ofModel (f y)) b := by
  let Traw := tensor0SSpaceFiberContinuousLinearEquiv (I := I) n b
    (Tensor0SSpace.ofModel (f b))
  have hcoe := congrFun ((trivializationAt (Tensor0SModel n ℝ E)
    (Bundle.continuousMultilinearMap ℝ n E (TangentSpace I)) α
    ).coe_linearMapAt_of_mem (R := ℝ) hb) Traw
  have hcomp := DifferentialGeometry.Geometry.TensorField.BundleTrivialization.triv_continuousLinearMapAt_eq_compContinuousLinearMap
    (I := I) (s := n) α b hb Traw
  calc
    _ = Traw.compContinuousLinearMap
        (fun _ : Fin n => (trivializationAt E (TangentSpace I) α).symmL ℝ b) :=
      hcoe.symm.trans hcomp
    _ = _ := by
      apply ContinuousMultilinearMap.ext
      intro v
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
        tensor0SChartE_section_repr_apply_tuple (I := I) (n := n) α
          (fun y => Tensor0SSpace.ofModel (f y)) hb v]
      rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma tensor0S_trivialization_modelProduct_apply (p q : ℕ) (α : M)
    (f : M → Tensor0SModel p ℝ E) (h : M → Tensor0SModel q ℝ E) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (v : Fin (p + q) → E) :
    (trivializationAt (Tensor0SModel (p + q) ℝ E)
        (Bundle.continuousMultilinearMap ℝ (p + q) E (TangentSpace I)) α
        ⟨b, tensor0SSpaceFiberContinuousLinearEquiv (I := I) (p + q) b
          (Tensor0SSpace.ofModel (Bundle.continuousMultilinearMap.modelProduct
            (𝕜 := ℝ) (F := E) p q (f b) (h b)))⟩).2 v =
      (trivializationAt (Tensor0SModel p ℝ E)
        (Bundle.continuousMultilinearMap ℝ p E (TangentSpace I)) α
        ⟨b, tensor0SSpaceFiberContinuousLinearEquiv (I := I) p b
          (Tensor0SSpace.ofModel (f b))⟩).2 (v ∘ Fin.castAdd q) *
      (trivializationAt (Tensor0SModel q ℝ E)
        (Bundle.continuousMultilinearMap ℝ q E (TangentSpace I)) α
        ⟨b, tensor0SSpaceFiberContinuousLinearEquiv (I := I) q b
          (Tensor0SSpace.ofModel (h b))⟩).2 (v ∘ Fin.natAdd p) := by
  rw [tensor0S_trivialization_ofModel (I := I) α (fun y =>
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q (f y) (h y)) hb,
    tensor0S_trivialization_ofModel (I := I) α f hb,
    tensor0S_trivialization_ofModel (I := I) α h hb]
  rw [chartE_section_repr_ofModel (I := I) α _ hb,
    chartE_section_repr_ofModel (I := I) α _ hb,
    chartE_section_repr_ofModel (I := I) α _ hb,
    modelProduct_compContinuousLinearMap_uniform (E := E) p q,
    Bundle.continuousMultilinearMap.modelProduct_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem unitModelProdField_contMDiff (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (p + q) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel (p + q) ℝ E)
        (E := fun z : M => Tensor0SSpace (p + q) I z) x
        ((Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
            (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
              (UnitModel.unitModel (I := I) (M := M) g p S x)
              (UnitModel.unitModel (I := I) (M := M) g q T x)) :
            Tensor0SSpace (p + q) I x))) := by
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (p + q)
  classical
  refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
    (fun x => (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (UnitModel.unitModel (I := I) (M := M) g p S x)
          (UnitModel.unitModel (I := I) (M := M) g q T x)) :
          Tensor0SSpace (p + q) I x))).mpr ?_
  have hS := (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
    (fun x => (Tensor0SSpace.ofModel (UnitModel.unitModel (I := I) (M := M) g p S x) :
      Tensor0SSpace p I x))).mp (unitModelField_contMDiff (I := I) g S)
  have hT := (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
    (fun x => (Tensor0SSpace.ofModel (UnitModel.unitModel (I := I) (M := M) g q T x) :
      Tensor0SSpace q I x))).mp (unitModelField_contMDiff (I := I) g T)
  intro τ x₀
  refine ((hS (τ ∘ Fin.castAdd q) x₀).mul
    (hT (τ ∘ Fin.natAdd p) x₀)).congr_of_eventuallyEq ?_
  have hx₀ : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x₀
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hx₀]
    with x hx
  dsimp only [Pi.mul_apply]
  rw [continuousMultilinearMap_basis_repr, continuousMultilinearMap_basis_repr,
    continuousMultilinearMap_basis_repr]
  exact tensor0S_trivialization_modelProduct_apply (I := I) p q x₀
    (fun y => UnitModel.unitModel (I := I) (M := M) g p S y)
    (fun y => UnitModel.unitModel (I := I) (M := M) g q T y) hx
    (fun j => (Module.finBasis ℝ E) (τ j))

noncomputable def unitModelProdField (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) :
    Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ (p + q) :=
  letI := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (p + q)
  letI := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := ∞)
  ⟨fun x => Tensor0SSpace.ofModel
      (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
        (UnitModel.unitModel (I := I) (M := M) g p S x) (UnitModel.unitModel (I := I) (M := M) g q T x)),
    unitModelProdField_contMDiff (I := I) g S T⟩

noncomputable def unitModelProdSection (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) :
    SmoothCcTensor g 0 (p + q) where
  toSection :=
    MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _)) ∞ (unitModelProdField (I := I) g S T)
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem unitModelProdSection_unitModel (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) (x : M) :
    UnitModel.unitModel (I := I) (M := M) g (p + q) (unitModelProdSection (I := I) g S T) x =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
        (UnitModel.unitModel (I := I) (M := M) g p S x) (UnitModel.unitModel (I := I) (M := M) g q T x) := by
  rw [UnitModel.unitModel]
  rw [show (unitModelProdSection (I := I) g S T).toSection x (UnitModel.unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (unitModelProdField (I := I) g S T x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  change Tensor0SSpace.toModel
      (Tensor0SSpace.ofModel
        (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (UnitModel.unitModel (I := I) (M := M) g p S x) (UnitModel.unitModel (I := I) (M := M) g q T x))) = _
  rw [Tensor0SSpace.toModel_ofModel]

private def prodUnitEval (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) :
    Π b : M, Tensor0SSpace (p + q) I b :=
  fun b => (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace (p + q) I b from
    (unitModelProdSection (I := I) g S T).toSection b) (UnitModel.unitTensor (I := I) (M := M) b)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma prodUnitEval_toModel (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) (b : M) :
    Tensor0SSpace.toModel (prodUnitEval (I := I) g S T b) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
        (UnitModel.unitModel (I := I) (M := M) g p S b) (UnitModel.unitModel (I := I) (M := M) g q T b) := by
  have := unitModelProdSection_unitModel (I := I) g S T b
  rw [UnitModel.unitModel] at this
  exact this

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma prodUnitEval_eq_ofModel (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) (b : M) :
    prodUnitEval (I := I) g S T b =
      Tensor0SSpace.ofModel
        (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (UnitModel.unitModel (I := I) (M := M) g p S b) (UnitModel.unitModel (I := I) (M := M) g q T b)) := by
  rw [← prodUnitEval_toModel (I := I) g S T b, Tensor0SSpace.ofModel_toModel]

def factorUnitEval (g : SmoothRiemannianMetric I M) {p : ℕ}
    (S : SmoothCcTensor g 0 p) : Π b : M, Tensor0SSpace p I b :=
  fun b => (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace p I b from S.toSection b)
    (UnitModel.unitTensor (I := I) (M := M) b)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma factorUnitEval_toModel (g : SmoothRiemannianMetric I M) {p : ℕ}
    (S : SmoothCcTensor g 0 p) (b : M) :
    Tensor0SSpace.toModel (factorUnitEval (I := I) g S b) =
      UnitModel.unitModel (I := I) (M := M) g p S b := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma chartE_section_repr_prodUnitEval (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    tensor0SChartESectionRepr (I := I) (p + q) α (prodUnitEval (I := I) g S T) b =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
        (tensor0SChartESectionRepr (I := I) p α (factorUnitEval (I := I) g S) b)
        (tensor0SChartESectionRepr (I := I) q α (factorUnitEval (I := I) g T) b) := by
  classical
  have hprod : (prodUnitEval (I := I) g S T) = fun y => Tensor0SSpace.ofModel
      (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
        (UnitModel.unitModel (I := I) (M := M) g p S y) (UnitModel.unitModel (I := I) (M := M) g q T y)) := by
    funext y; exact prodUnitEval_eq_ofModel (I := I) g S T y
  have hS : (factorUnitEval (I := I) g S) =
      fun y => Tensor0SSpace.ofModel (UnitModel.unitModel (I := I) (M := M) g p S y) := by
    funext y; rw [← factorUnitEval_toModel (I := I) g S y, Tensor0SSpace.ofModel_toModel]
  have hT : (factorUnitEval (I := I) g T) =
      fun y => Tensor0SSpace.ofModel (UnitModel.unitModel (I := I) (M := M) g q T y) := by
    funext y; rw [← factorUnitEval_toModel (I := I) g T y, Tensor0SSpace.ofModel_toModel]
  rw [hprod, hS, hT]
  rw [chartE_section_repr_ofModel (I := I) α _ hb,
    chartE_section_repr_ofModel (I := I) α _ hb,
    chartE_section_repr_ofModel (I := I) α _ hb]
  with_unfolding_all
    rw [modelProduct_compContinuousLinearMap_uniform (E := E) p q]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma prodUnitEval_chartPullback_eventuallyEq (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) (α : M) {b : M}
    (hb_source : b ∈ (extChartAt I α).source)
    (hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    (tensor0SChartESectionRepr (I := I) (p + q) α (prodUnitEval (I := I) g S T) ∘
        (extChartAt I α).symm) =ᶠ[𝓝 (extChartAt I α b)]
      (fun y : E => Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
        ((tensor0SChartESectionRepr (I := I) p α (factorUnitEval (I := I) g S) ∘
          (extChartAt I α).symm) y)
        ((tensor0SChartESectionRepr (I := I) q α (factorUnitEval (I := I) g T) ∘
          (extChartAt I α).symm) y)) := by
  classical
  set φ := extChartAt I α with hφ
  have hBase_open : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  have hb_inv : φ.symm (φ b) = b := φ.left_inv hb_source
  have hcont_symm : ContinuousAt φ.symm (φ b) :=
    continuousAt_extChartAt_symm' (I := I) (x := α) (x' := b) hb_source
  have hBase_pre : φ.symm ⁻¹' (trivializationAt E (TangentSpace I) α).baseSet ∈ 𝓝 (φ b) := by
    have hmem : (φ.symm (φ b)) ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [hb_inv]; exact hb_base
    exact hcont_symm.preimage_mem_nhds (hBase_open.mem_nhds hmem)
  filter_upwards [hBase_pre] with y hyBase
  exact chartE_section_repr_prodUnitEval (I := I) g S T α hyBase

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma fderiv_prodUnitEval_chartPullback (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) (α : M) {b : M}
    (hb_source : b ∈ (extChartAt I α).source)
    (hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hS : DifferentiableAt ℝ
      (tensor0SChartESectionRepr (I := I) p α (factorUnitEval (I := I) g S) ∘
        (extChartAt I α).symm) (extChartAt I α b))
    (hT : DifferentiableAt ℝ
      (tensor0SChartESectionRepr (I := I) q α (factorUnitEval (I := I) g T) ∘
        (extChartAt I α).symm) (extChartAt I α b)) :
    fderiv ℝ
        (tensor0SChartESectionRepr (I := I) (p + q) α (prodUnitEval (I := I) g S T) ∘
          (extChartAt I α).symm) (extChartAt I α b) =
      (Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) p q).precompR E
          ((tensor0SChartESectionRepr (I := I) p α (factorUnitEval (I := I) g S) ∘
            (extChartAt I α).symm) (extChartAt I α b))
          (fderiv ℝ (tensor0SChartESectionRepr (I := I) q α (factorUnitEval (I := I) g T) ∘
            (extChartAt I α).symm) (extChartAt I α b))
        + (Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) p q).precompL E
          (fderiv ℝ (tensor0SChartESectionRepr (I := I) p α (factorUnitEval (I := I) g S) ∘
            (extChartAt I α).symm) (extChartAt I α b))
          ((tensor0SChartESectionRepr (I := I) q α (factorUnitEval (I := I) g T) ∘
            (extChartAt I α).symm) (extChartAt I α b)) := by
  classical
  rw [Filter.EventuallyEq.fderiv_eq
    (prodUnitEval_chartPullback_eventuallyEq (I := I) g S T α hb_source hb_base)]
  exact (Bundle.continuousMultilinearMap.hasFDerivAt_modelProduct (𝕜 := ℝ) (F := E) p q
    hS.hasFDerivAt hT.hasFDerivAt).fderiv

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma toModel_tensor0SChartFiberFromModel_self (s : ℕ) (x : M)
    (m : Tensor0SModel s ℝ E) :
    Tensor0SSpace.toModel (tensor0SChartFiberFromModel (I := I) s x x m) = m := by
  classical
  have h := DifferentialGeometry.Geometry.TensorField.BundleTrivialization.tensor0S_trivAt_symmL_eq_one_on_locality
    (I := I) s x (b := x) rfl (mem_chart_source H x) m
  apply ContinuousMultilinearMap.ext
  intro v
  have hcoe := congrFun (congrArg DFunLike.coe h) v
  rw [show Tensor0SSpace.toModel (tensor0SChartFiberFromModel (I := I) s x x m) =
      tensor0SSpaceContinuousLinearEquiv s x (tensor0SChartFiberFromModel (I := I) s x x m)
      from rfl, tensor0SSpace_continuousLinearEquiv_apply]
  exact hcoe

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma factor_chartPullback_self (g : SmoothRiemannianMetric I M) {p : ℕ}
    (S : SmoothCcTensor g 0 p) (x : M) :
    (tensor0SChartESectionRepr (I := I) p x (factorUnitEval (I := I) g S) ∘
        (extChartAt I x).symm) (extChartAt I x x) =
      UnitModel.unitModel (I := I) (M := M) g p S x := by
  classical
  rw [Function.comp_apply]
  rw [show (extChartAt I x).symm (extChartAt I x x) = x from extChartAt_to_inv (I := I) x]
  rw [tensor0SChartESectionRepr]
  apply ContinuousMultilinearMap.ext
  intro v
  have h :=
    DifferentialGeometry.Geometry.TensorField.BundleTrivialization.multilinear_trivAt_continuousLinearMapAt_apply_eq_self_on_locality
    (I := I) p x (b := x) rfl (mem_chart_source H x)
    (show Bundle.continuousMultilinearMap ℝ p E (TangentSpace I) x from factorUnitEval (I := I) g S
      x)
  have hcoe := congrFun (congrArg DFunLike.coe h) v
  rw [← factorUnitEval_toModel (I := I) g S x]
  rw [show Tensor0SSpace.toModel (factorUnitEval (I := I) g S x) =
      tensor0SSpaceContinuousLinearEquiv p x (factorUnitEval (I := I) g S x) from rfl,
    tensor0SSpace_continuousLinearEquiv_apply]
  exact hcoe

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma toModel_tensor0SIntrinsicChartCLM_self (s : ℕ) (x : M)
    (T : Π b : M, Tensor0SSpace s I b) (v : TangentSpace I x) :
    Tensor0SSpace.toModel (tensor0SIntrinsicChartCLM (I := I) s x T x v) =
      fderiv ℝ (tensor0SChartESectionRepr (I := I) s x T ∘ (extChartAt I x).symm)
        (extChartAt I x x) v := by
  classical
  rw [tensor0SIntrinsicChartCLM_apply]
  rw [show trivToE (I := I) x x v = v from by
    rw [trivToE_self_apply, DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_apply,
      tangentSpaceModelContinuousLinearEquiv_apply]]
  rw [toModel_tensor0SChartFiberFromModel_self (I := I) s x]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma factorUnitEval_tensorSectionMDiffAt (g : SmoothRiemannianMetric I M) {p : ℕ}
    (S : SmoothCcTensor g 0 p) (x : M) :
    TensorSectionMDiffAt (I := I) p (factorUnitEval (I := I) g S) x := by
  classical
  have hHom : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel p ℝ E))
      (fun z : M => TotalSpace.mk' (Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel p ℝ E)
        (E := fun w : M => Tensor0SSpace 0 I w →L[ℝ] Tensor0SSpace p I w) z
        (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace p I z from S.toSection z)) x :=
    (S.toSection.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E))
      (fun z : M => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
        (E := fun w : M => Tensor0SSpace 0 I w) z (UnitModel.unitTensor (I := I) (M := M) z)) x :=
    (contMDiff_unitZeroSection (I := I) (M := M)).contMDiffAt.mdifferentiableAt (by simp)
  exact MDifferentiableAt.clm_bundle_apply (b := id) hHom hv

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma prodUnitEval_tensorSectionMDiffAt (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) (x : M) :
    TensorSectionMDiffAt (I := I) (p + q) (prodUnitEval (I := I) g S T) x := by
  classical
  have hHom : MDifferentiableAt I
      (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel (p + q) ℝ E))
      (fun z : M => TotalSpace.mk' (Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel (p + q) ℝ E)
        (E := fun w : M => Tensor0SSpace 0 I w →L[ℝ] Tensor0SSpace (p + q) I w) z
        (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace (p + q) I z from
          (unitModelProdSection (I := I) g S T).toSection z)) x :=
    ((unitModelProdSection (I := I) g S T).toSection.contMDiff.contMDiffAt).mdifferentiableAt
      (by simp)
  have hv : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E))
      (fun z : M => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
        (E := fun w : M => Tensor0SSpace 0 I w) z (UnitModel.unitTensor (I := I) (M := M) z)) x :=
    (contMDiff_unitZeroSection (I := I) (M := M)).contMDiffAt.mdifferentiableAt (by simp)
  exact MDifferentiableAt.clm_bundle_apply (b := id) hHom hv

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma toModel_tensor0SIntrinsicChartCLM_prodUnitEval_self (g : SmoothRiemannianMetric I M)
    {p q : ℕ} (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) (x : M) (v : TangentSpace I x) :
    Tensor0SSpace.toModel
        (tensor0SIntrinsicChartCLM (I := I) (p + q) x (prodUnitEval (I := I) g S T) x v) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (Tensor0SSpace.toModel
            (tensor0SIntrinsicChartCLM (I := I) p x (factorUnitEval (I := I) g S) x v))
          (UnitModel.unitModel (I := I) (M := M) g q T x) +
        Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (UnitModel.unitModel (I := I) (M := M) g p S x)
          (Tensor0SSpace.toModel
            (tensor0SIntrinsicChartCLM (I := I) q x (factorUnitEval (I := I) g T) x v)) := by
  classical
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x := self_mem_chartLeviCivitaGoodSet x
  have hx_source : x ∈ (extChartAt I x).source := mem_extChartAt_source (I := I) x
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx_good
  have hSdiff := differentiableAt_tensor0SChartE_pullback_of_mdifferentiableAt (I := I) p x
    (factorUnitEval (I := I) g S) hx_good (factorUnitEval_tensorSectionMDiffAt (I := I) g S x)
  have hTdiff := differentiableAt_tensor0SChartE_pullback_of_mdifferentiableAt (I := I) q x
    (factorUnitEval (I := I) g T) hx_good (factorUnitEval_tensorSectionMDiffAt (I := I) g T x)
  rw [toModel_tensor0SIntrinsicChartCLM_self (I := I) (p + q) x (prodUnitEval (I := I) g S T) v,
    toModel_tensor0SIntrinsicChartCLM_self (I := I) p x (factorUnitEval (I := I) g S) v,
    toModel_tensor0SIntrinsicChartCLM_self (I := I) q x (factorUnitEval (I := I) g T) v]
  rw [fderiv_prodUnitEval_chartPullback (I := I) g S T x hx_source hx_base hSdiff hTdiff]
  simp only [ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.compL_apply,
        factor_chartPullback_self (I := I) g S x, factor_chartPullback_self (I := I) g T x]
  exact add_comm _ _

private lemma fin_castAdd_ne_natAdd (p q : ℕ) (j : Fin p) (k : Fin q) :
    Fin.castAdd q j ≠ Fin.natAdd p k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.castAdd, Fin.castLE, Fin.natAdd] at hv
  omega

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma localSlotCLM_castAdd_castAdd {b : M} (p q : ℕ) (k₀ : Fin p)
    (Φ : TangentSpace I b →L[ℝ] TangentSpace I b) (j : Fin p) :
    Geometry.Connection.slotCLM (I := I) (p + q) (Fin.castAdd q k₀) Φ (Fin.castAdd q j) =
      Geometry.Connection.slotCLM (I := I) p k₀ Φ j := by
  by_cases hj : j = k₀
  · subst hj
    rw [localSlotCLM_self, localSlotCLM_self]
  · simp only [Geometry.Connection.slotCLM]
    rw [ite_eq_right (by intro h; exact hj (Fin.castAdd_injective p q h)),
      ite_eq_right hj]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma localSlotCLM_castAdd_natAdd {b : M} (p q : ℕ) (k₀ : Fin p)
    (Φ : TangentSpace I b →L[ℝ] TangentSpace I b) (j : Fin q) :
    Geometry.Connection.slotCLM (I := I) (p + q) (Fin.castAdd q k₀) Φ (Fin.natAdd p j) =
      ContinuousLinearMap.id ℝ (TangentSpace I b) := by
  rw [Geometry.Connection.slotCLM, ite_eq_right]
  intro h
  exact absurd h.symm (fin_castAdd_ne_natAdd p q k₀ j)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma localSlotCLM_natAdd_castAdd {b : M} (p q : ℕ) (k₀ : Fin q)
    (Φ : TangentSpace I b →L[ℝ] TangentSpace I b) (j : Fin p) :
    Geometry.Connection.slotCLM (I := I) (p + q) (Fin.natAdd p k₀) Φ (Fin.castAdd q j) =
      ContinuousLinearMap.id ℝ (TangentSpace I b) := by
  rw [Geometry.Connection.slotCLM, ite_eq_right]
  intro h
  exact absurd h (fin_castAdd_ne_natAdd p q j k₀)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma localSlotCLM_natAdd_natAdd {b : M} (p q : ℕ) (k₀ : Fin q)
    (Φ : TangentSpace I b →L[ℝ] TangentSpace I b) (j : Fin q) :
    Geometry.Connection.slotCLM (I := I) (p + q) (Fin.natAdd p k₀) Φ (Fin.natAdd p j) =
      Geometry.Connection.slotCLM (I := I) q k₀ Φ j := by
  by_cases hj : j = k₀
  · subst hj
    rw [localSlotCLM_self, localSlotCLM_self]
  · simp only [Geometry.Connection.slotCLM]
    rw [ite_eq_right (by intro h; exact hj (Fin.natAdd_injective q p h)),
      ite_eq_right hj]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma toModel_chartTensor0SSlotCorrection_prodUnitEval_apply
    (g : SmoothRiemannianMetric I M)
    {p q : ℕ} (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q)
    (X : Π b' : M, TangentSpace I b') (x : M) (k : Fin (p + q))
    (m : Fin (p + q) → E) :
    Tensor0SSpace.toModel
        (chartTensor0SSlotCorrection (I := I) (p + q) g x (prodUnitEval (I := I) g S T) X x k) m =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
        (UnitModel.unitModel (I := I) (M := M) g p S x) (UnitModel.unitModel (I := I) (M := M) g q T x)
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Geometry.Connection.slotCLM (I := I) (p + q) k
            (chartLeviCivitaParallelCLM (I := I) g x x X) i
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)))) := by
  classical
  have h2 := chartTensor0SSlotCorrection_apply (I := I) (p + q) g x
    (prodUnitEval (I := I) g S T) X x k
      (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i))
  calc Tensor0SSpace.toModel
        (chartTensor0SSlotCorrection (I := I) (p + q) g x (prodUnitEval (I := I) g S T) X x k) m
      = (chartTensor0SSlotCorrection (I := I) (p + q) g x (prodUnitEval (I := I) g S T) X x k :
          ContinuousMultilinearMap ℝ (fun _ : Fin (p + q) => TangentSpace I x) ℝ)
          (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)) := by
        exact Tensor0SSpace.toModel_apply_model_vector _ m
    _ = (prodUnitEval (I := I) g S T x :
          ContinuousMultilinearMap ℝ (fun _ : Fin (p + q) => TangentSpace I x) ℝ)
          (fun i => Geometry.Connection.slotCLM (I := I) (p + q) k
            (chartLeviCivitaParallelCLM (I := I) g x x X) i
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i))) := h2
    _ = Tensor0SSpace.toModel (prodUnitEval (I := I) g S T x)
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
            (Geometry.Connection.slotCLM (I := I) (p + q) k
              (chartLeviCivitaParallelCLM (I := I) g x x X) i
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)))) := by
        rw [Tensor0SSpace.toModel_apply_model_vector]
        simp only [ContinuousLinearEquiv.symm_apply_apply]
    _ = _ := by rw [prodUnitEval_toModel (I := I) g S T x]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma toModel_chartTensor0SSlotCorrection_factorUnitEval_apply
    (g : SmoothRiemannianMetric I M) {p : ℕ} (S : SmoothCcTensor g 0 p)
    (X : Π b' : M, TangentSpace I b') (x : M) (k : Fin p) (m : Fin p → E) :
    Tensor0SSpace.toModel
        (chartTensor0SSlotCorrection (I := I) p g x (factorUnitEval (I := I) g S) X x k) m =
      UnitModel.unitModel (I := I) (M := M) g p S x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Geometry.Connection.slotCLM (I := I) p k
            (chartLeviCivitaParallelCLM (I := I) g x x X) i
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)))) := by
  classical
  have h2 := chartTensor0SSlotCorrection_apply (I := I) p g x
    (factorUnitEval (I := I) g S) X x k
      (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i))
  calc Tensor0SSpace.toModel
        (chartTensor0SSlotCorrection (I := I) p g x (factorUnitEval (I := I) g S) X x k) m
      = (chartTensor0SSlotCorrection (I := I) p g x (factorUnitEval (I := I) g S) X x k :
          ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace I x) ℝ)
          (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)) := by
        exact Tensor0SSpace.toModel_apply_model_vector _ m
    _ = (factorUnitEval (I := I) g S x :
          ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace I x) ℝ)
          (fun i => Geometry.Connection.slotCLM (I := I) p k
            (chartLeviCivitaParallelCLM (I := I) g x x X) i
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i))) := h2
    _ = Tensor0SSpace.toModel (factorUnitEval (I := I) g S x)
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
            (Geometry.Connection.slotCLM (I := I) p k
              (chartLeviCivitaParallelCLM (I := I) g x x X) i
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)))) := by
        rw [Tensor0SSpace.toModel_apply_model_vector]
        simp only [ContinuousLinearEquiv.symm_apply_apply]
    _ = _ := by rw [factorUnitEval_toModel (I := I) g S x]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma toModel_chartTensor0SSlotCorrection_sum_prodUnitEval (g : SmoothRiemannianMetric I M)
    {p q : ℕ} (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q)
    (X : Π b' : M, TangentSpace I b') (x : M) :
    Tensor0SSpace.toModel
        (∑ k : Fin (p + q),
          chartTensor0SSlotCorrection (I := I) (p + q) g x (prodUnitEval (I := I) g S T) X x k) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (Tensor0SSpace.toModel
            (∑ k : Fin p,
              chartTensor0SSlotCorrection (I := I) p g x (factorUnitEval (I := I) g S) X x k))
          (UnitModel.unitModel (I := I) (M := M) g q T x) +
        Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (UnitModel.unitModel (I := I) (M := M) g p S x)
          (Tensor0SSpace.toModel
            (∑ k : Fin q,
              chartTensor0SSlotCorrection (I := I) q g x (factorUnitEval (I := I) g T) X x k)) := by
  classical
  set Φ : TangentSpace I x →L[ℝ] TangentSpace I x :=
    chartLeviCivitaParallelCLM (I := I) g x x X with hΦ
  apply ContinuousMultilinearMap.ext
  intro m
  rw [show Tensor0SSpace.toModel
        (∑ k : Fin (p + q),
          chartTensor0SSlotCorrection (I := I) (p + q) g x (prodUnitEval (I := I) g S T) X x k) =
      ∑ k : Fin (p + q),
        Tensor0SSpace.toModel
          (chartTensor0SSlotCorrection (I := I) (p + q) g x (prodUnitEval (I := I) g S T) X x k)
      from map_sum (tensor0SSpaceContinuousLinearEquiv (p + q) x) _ _]
  rw [show Tensor0SSpace.toModel
        (∑ k : Fin p,
          chartTensor0SSlotCorrection (I := I) p g x (factorUnitEval (I := I) g S) X x k) =
      ∑ k : Fin p,
        Tensor0SSpace.toModel
          (chartTensor0SSlotCorrection (I := I) p g x (factorUnitEval (I := I) g S) X x k)
      from map_sum (tensor0SSpaceContinuousLinearEquiv p x) _ _]
  rw [show Tensor0SSpace.toModel
        (∑ k : Fin q,
          chartTensor0SSlotCorrection (I := I) q g x (factorUnitEval (I := I) g T) X x k) =
      ∑ k : Fin q,
        Tensor0SSpace.toModel
          (chartTensor0SSlotCorrection (I := I) q g x (factorUnitEval (I := I) g T) X x k)
      from map_sum (tensor0SSpaceContinuousLinearEquiv q x) _ _]
  rw [add_apply]
  with_unfolding_all
    simp only [sum_apply,
      toModel_chartTensor0SSlotCorrection_prodUnitEval_apply (I := I) g S T X x,
      toModel_chartTensor0SSlotCorrection_factorUnitEval_apply (I := I) g S X x,
      toModel_chartTensor0SSlotCorrection_factorUnitEval_apply (I := I) g T X x,
      Bundle.continuousMultilinearMap.modelProduct_apply, ← hΦ]
  rw [Fin.sum_univ_add, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun k₀ _ => ?_)
    have hSarg : ((fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Geometry.Connection.slotCLM (I := I) (p + q) (Fin.castAdd q k₀) Φ i
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)))) ∘
          Fin.castAdd q) =
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Geometry.Connection.slotCLM (I := I) p k₀ Φ i
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              (m (Fin.castAdd q i))))) := by
      funext j
      rw [Function.comp_apply, localSlotCLM_castAdd_castAdd (I := I) p q k₀ Φ j]
    have hTarg : ((fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Geometry.Connection.slotCLM (I := I) (p + q) (Fin.castAdd q k₀) Φ i
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)))) ∘
          Fin.natAdd p) = (fun i => m (Fin.natAdd p i)) := by
      funext j
      rw [Function.comp_apply, localSlotCLM_castAdd_natAdd (I := I) p q k₀ Φ j]
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    rw [hSarg, hTarg]
    simp only [Function.comp_def]
  · refine Finset.sum_congr rfl (fun k₀ _ => ?_)
    have hSarg : ((fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Geometry.Connection.slotCLM (I := I) (p + q) (Fin.natAdd p k₀) Φ i
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)))) ∘
          Fin.castAdd q) = (fun i => m (Fin.castAdd q i)) := by
      funext j
      rw [Function.comp_apply, localSlotCLM_natAdd_castAdd (I := I) p q k₀ Φ j]
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    have hTarg : ((fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Geometry.Connection.slotCLM (I := I) (p + q) (Fin.natAdd p k₀) Φ i
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)))) ∘
          Fin.natAdd p) =
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Geometry.Connection.slotCLM (I := I) q k₀ Φ i
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              (m (Fin.natAdd p i))))) := by
      funext j
      rw [Function.comp_apply, localSlotCLM_natAdd_natAdd (I := I) p q k₀ Φ j]
    rw [hSarg, hTarg]
    simp only [Function.comp_def]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
private lemma toModel_chartTensor0SCovariantDerivative_eq_intrinsic_sub_slotSum
    (g : SmoothRiemannianMetric I M) {n : ℕ} (Y : Π b' : M, Tensor0SSpace n I b')
    (X : Π b' : M, TangentSpace I b') (x : M) (hY : TensorSectionMDiffAt (I := I) n Y x) :
    Tensor0SSpace.toModel
        (chartTensor0SCovariantDerivative (I := I) n g x Y X x) =
      Tensor0SSpace.toModel
          (tensor0SIntrinsicChartCLM (I := I) n x Y x (X x)) -
        Tensor0SSpace.toModel
          (∑ k : Fin n, chartTensor0SSlotCorrection (I := I) n g x Y X x k) := by
  classical
  cases n with
  | succ m =>
      rw [chartTensor0SCovariantDerivative_succ (I := I) m g x Y X x]
      exact map_sub (tensor0SSpaceContinuousLinearEquiv (m + 1) x) _ _
  | zero =>
      have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x := self_mem_chartLeviCivitaGoodSet x
      rw [Finset.univ_eq_empty, Finset.sum_empty, Tensor0SSpace.toModel_zero, sub_zero]
      apply ContinuousMultilinearMap.ext
      intro m
      have hm : m = (fun i : Fin 0 => Fin.elim0 i) := by funext i; exact i.elim0
      subst hm
      rw [Tensor0SSpace.toModel_apply_model_vector,
        Tensor0SSpace.toModel_apply_model_vector]
      have hempty :
          (fun i : Fin 0 => (tangentSpaceModelContinuousLinearEquiv
            (I := I) x).symm (Fin.elim0 i)) =
            (fun i : Fin 0 => Fin.elim0 i) := by
        funext i
        exact i.elim0
      rw [hempty]
      change Tensor0SSpace.eval
          (chartTensor0SCovariantDerivative (I := I) 0 g x Y X x)
            (fun i : Fin 0 => Fin.elim0 i) =
        Tensor0SSpace.eval
          (tensor0SIntrinsicChartCLM (I := I) 0 x Y x (X x))
            (fun i : Fin 0 => Fin.elim0 i)
      rw [chartTensor0SCovariantDerivative_zero_apply (I := I) g x Y X x
        (fun i : Fin 0 => Fin.elim0 i)]
      rw [tensor0SIntrinsicChartCLM_zero_apply_empty_eq_mfderiv (I := I) x Y hx_good hY (X x)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma toModel_chartTensor0SCovariantDerivative_factor_succ (g : SmoothRiemannianMetric I M)
    {s : ℕ} (S : SmoothCcTensor g 0 (s + 1)) (X : Π b' : M, TangentSpace I b') (x : M) :
    Tensor0SSpace.toModel
        (chartTensor0SCovariantDerivative (I := I) (s + 1) g x (factorUnitEval (I := I) g S) X x) =
      Tensor0SSpace.toModel
          (tensor0SIntrinsicChartCLM (I := I) (s + 1) x (factorUnitEval (I := I) g S) x (X x)) -
        Tensor0SSpace.toModel
          (∑ k : Fin (s + 1),
            chartTensor0SSlotCorrection (I := I) (s + 1) g x (factorUnitEval (I := I) g S) X x
              k) := by
  rw [chartTensor0SCovariantDerivative_succ (I := I) s g x (factorUnitEval (I := I) g S) X x]
  exact map_sub (tensor0SSpaceContinuousLinearEquiv (s + 1) x) _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma toModel_chartTensor0SCovariantDerivative_prodUnitEval_succ
    (g : SmoothRiemannianMetric I M) {p' q' : ℕ}
    (S : SmoothCcTensor g 0 (p' + 1)) (T : SmoothCcTensor g 0 (q' + 1))
    (X : Π b' : M, TangentSpace I b') (x : M) :
    Tensor0SSpace.toModel
        (chartTensor0SCovariantDerivative (I := I) ((p' + 1) + (q' + 1)) g x
          (prodUnitEval (I := I) g S T) X x) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (p' + 1) (q' + 1)
          (Tensor0SSpace.toModel
            (chartTensor0SCovariantDerivative (I := I) (p' + 1) g x (factorUnitEval (I := I) g S) X
              x))
          (UnitModel.unitModel (I := I) (M := M) g (q' + 1) T x) +
        Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (p' + 1) (q' + 1)
          (UnitModel.unitModel (I := I) (M := M) g (p' + 1) S x)
          (Tensor0SSpace.toModel
            (chartTensor0SCovariantDerivative (I := I) (q' + 1) g x
              (factorUnitEval (I := I) g T) X x)) := by
  classical
  rw [show chartTensor0SCovariantDerivative (I := I) ((p' + 1) + (q' + 1)) g x
        (prodUnitEval (I := I) g S T) X x =
      tensor0SIntrinsicChartCLM (I := I) ((p' + 1) + (q' + 1)) x
          (prodUnitEval (I := I) g S T) x (X x) -
        ∑ k : Fin ((p' + 1) + (q' + 1)),
          chartTensor0SSlotCorrection (I := I) ((p' + 1) + (q' + 1)) g x
            (prodUnitEval (I := I) g S T) X x k
      from rfl]
  rw [show Tensor0SSpace.toModel
        ((tensor0SIntrinsicChartCLM (I := I) ((p' + 1) + (q' + 1)) x
            (prodUnitEval (I := I) g S T) x) (X x) -
          ∑ k : Fin ((p' + 1) + (q' + 1)),
            chartTensor0SSlotCorrection (I := I) ((p' + 1) + (q' + 1)) g x
              (prodUnitEval (I := I) g S T) X x k) =
      Tensor0SSpace.toModel
          ((tensor0SIntrinsicChartCLM (I := I) ((p' + 1) + (q' + 1)) x
            (prodUnitEval (I := I) g S T) x) (X x)) -
        Tensor0SSpace.toModel
          (∑ k : Fin ((p' + 1) + (q' + 1)),
            chartTensor0SSlotCorrection (I := I) ((p' + 1) + (q' + 1)) g x
              (prodUnitEval (I := I) g S T) X x k)
      from map_sub (tensor0SSpaceContinuousLinearEquiv ((p' + 1) + (q' + 1)) x) _ _]
  rw [toModel_tensor0SIntrinsicChartCLM_prodUnitEval_self (I := I) g S T x (X x)]
  rw [toModel_chartTensor0SSlotCorrection_sum_prodUnitEval (I := I) g S T X x]
  rw [toModel_chartTensor0SCovariantDerivative_factor_succ (I := I) g S X x,
    toModel_chartTensor0SCovariantDerivative_factor_succ (I := I) g T X x]
  rw [show Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (p' + 1) (q' + 1)
        (Tensor0SSpace.toModel
            (tensor0SIntrinsicChartCLM (I := I) (p' + 1) x (factorUnitEval (I := I) g S) x (X x)) -
          Tensor0SSpace.toModel
            (∑ k : Fin (p' + 1),
              chartTensor0SSlotCorrection (I := I) (p' + 1) g x (factorUnitEval (I := I) g S) X x
                k))
        (UnitModel.unitModel (I := I) (M := M) g (q' + 1) T x) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (p' + 1) (q' + 1)
          (Tensor0SSpace.toModel
            (tensor0SIntrinsicChartCLM (I := I) (p' + 1) x (factorUnitEval (I := I) g S) x (X x)))
          (UnitModel.unitModel (I := I) (M := M) g (q' + 1) T x) -
        Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (p' + 1) (q' + 1)
          (Tensor0SSpace.toModel
            (∑ k : Fin (p' + 1),
              chartTensor0SSlotCorrection (I := I) (p' + 1) g x (factorUnitEval (I := I) g S) X x
                k))
          (UnitModel.unitModel (I := I) (M := M) g (q' + 1) T x) from by
    rw [← Bundle.continuousMultilinearMap.modelProductₗ_apply,
      ← Bundle.continuousMultilinearMap.modelProductₗ_apply,
      ← Bundle.continuousMultilinearMap.modelProductₗ_apply]
    rw [map_sub, LinearMap.sub_apply]]
  rw [show Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (p' + 1) (q' + 1)
        (UnitModel.unitModel (I := I) (M := M) g (p' + 1) S x)
        (Tensor0SSpace.toModel
            (tensor0SIntrinsicChartCLM (I := I) (q' + 1) x (factorUnitEval (I := I) g T) x (X x)) -
          Tensor0SSpace.toModel
            (∑ k : Fin (q' + 1),
              chartTensor0SSlotCorrection (I := I) (q' + 1) g x (factorUnitEval (I := I) g T) X x
                k)) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (p' + 1) (q' + 1)
          (UnitModel.unitModel (I := I) (M := M) g (p' + 1) S x)
          (Tensor0SSpace.toModel
            (tensor0SIntrinsicChartCLM (I := I) (q' + 1) x (factorUnitEval (I := I) g T) x (X x))) -
        Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (p' + 1) (q' + 1)
          (UnitModel.unitModel (I := I) (M := M) g (p' + 1) S x)
          (Tensor0SSpace.toModel
            (∑ k : Fin (q' + 1),
              chartTensor0SSlotCorrection (I := I) (q' + 1) g x (factorUnitEval (I := I) g T) X x
                k))
        from by
    rw [← Bundle.continuousMultilinearMap.modelProductₗ_apply,
      ← Bundle.continuousMultilinearMap.modelProductₗ_apply,
      ← Bundle.continuousMultilinearMap.modelProductₗ_apply]
    rw [map_sub]]
  abel

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma toModel_chartTensor0SCovariantDerivative_prodUnitEval
    (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q)
    (X : Π b' : M, TangentSpace I b') (x : M) :
    Tensor0SSpace.toModel
        (chartTensor0SCovariantDerivative (I := I) (p + q) g x
          (prodUnitEval (I := I) g S T) X x) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (Tensor0SSpace.toModel
            (chartTensor0SCovariantDerivative (I := I) p g x (factorUnitEval (I := I) g S) X x))
          (UnitModel.unitModel (I := I) (M := M) g q T x) +
        Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (UnitModel.unitModel (I := I) (M := M) g p S x)
          (Tensor0SSpace.toModel
            (chartTensor0SCovariantDerivative (I := I) q g x
              (factorUnitEval (I := I) g T) X x)) := by
  classical
  rw [toModel_chartTensor0SCovariantDerivative_eq_intrinsic_sub_slotSum (I := I) g
    (prodUnitEval (I := I) g S T) X x (prodUnitEval_tensorSectionMDiffAt (I := I) g S T x)]
  rw [toModel_tensor0SIntrinsicChartCLM_prodUnitEval_self (I := I) g S T x (X x)]
  rw [toModel_chartTensor0SSlotCorrection_sum_prodUnitEval (I := I) g S T X x]
  rw [toModel_chartTensor0SCovariantDerivative_eq_intrinsic_sub_slotSum (I := I) g
    (factorUnitEval (I := I) g S) X x (factorUnitEval_tensorSectionMDiffAt (I := I) g S x),
    toModel_chartTensor0SCovariantDerivative_eq_intrinsic_sub_slotSum (I := I) g
    (factorUnitEval (I := I) g T) X x (factorUnitEval_tensorSectionMDiffAt (I := I) g T x)]
  rw [show Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
        (Tensor0SSpace.toModel
            (tensor0SIntrinsicChartCLM (I := I) p x (factorUnitEval (I := I) g S) x (X x)) -
          Tensor0SSpace.toModel
            (∑ k : Fin p,
              chartTensor0SSlotCorrection (I := I) p g x (factorUnitEval (I := I) g S) X x k))
        (UnitModel.unitModel (I := I) (M := M) g q T x) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (Tensor0SSpace.toModel
            (tensor0SIntrinsicChartCLM (I := I) p x (factorUnitEval (I := I) g S) x (X x)))
          (UnitModel.unitModel (I := I) (M := M) g q T x) -
        Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (Tensor0SSpace.toModel
            (∑ k : Fin p,
              chartTensor0SSlotCorrection (I := I) p g x (factorUnitEval (I := I) g S) X x k))
          (UnitModel.unitModel (I := I) (M := M) g q T x) from by
    rw [← Bundle.continuousMultilinearMap.modelProductₗ_apply,
      ← Bundle.continuousMultilinearMap.modelProductₗ_apply,
      ← Bundle.continuousMultilinearMap.modelProductₗ_apply]
    rw [map_sub, LinearMap.sub_apply]]
  rw [show Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
        (UnitModel.unitModel (I := I) (M := M) g p S x)
        (Tensor0SSpace.toModel
            (tensor0SIntrinsicChartCLM (I := I) q x (factorUnitEval (I := I) g T) x (X x)) -
          Tensor0SSpace.toModel
            (∑ k : Fin q,
              chartTensor0SSlotCorrection (I := I) q g x (factorUnitEval (I := I) g T) X x k)) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (UnitModel.unitModel (I := I) (M := M) g p S x)
          (Tensor0SSpace.toModel
            (tensor0SIntrinsicChartCLM (I := I) q x (factorUnitEval (I := I) g T) x (X x))) -
        Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (UnitModel.unitModel (I := I) (M := M) g p S x)
          (Tensor0SSpace.toModel
            (∑ k : Fin q,
              chartTensor0SSlotCorrection (I := I) q g x (factorUnitEval (I := I) g T) X x k))
        from by
    rw [← Bundle.continuousMultilinearMap.modelProductₗ_apply,
      ← Bundle.continuousMultilinearMap.modelProductₗ_apply,
      ← Bundle.continuousMultilinearMap.modelProductₗ_apply]
    rw [map_sub]]
  abel

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma chartTensor0SCovariantDerivative_eq_abstract_gen
    (g : SmoothRiemannianMetric I M) {n : ℕ} (Y : Π b' : M, Tensor0SSpace n I b')
    (X : Π b' : M, TangentSpace I b') (x : M)
    (hY : TensorSectionMDiffAt (I := I) n Y x)
    (hX_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b' : M => TotalSpace.mk' E (E := fun y : M => TangentSpace I y) b' (X b')) x) :
    chartTensor0SCovariantDerivative (I := I) n g x Y X x =
      TensorNabla.Tensor0S.tensor0SCovariantDerivative I M n (leviCivitaConnection (I := I) g) Y x (X x) := by
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x := self_mem_chartLeviCivitaGoodSet x
  cases n with
  | succ m =>
      exact chartTensor0SCovariantDerivative_eq_abstract_succ_of_mdifferentiableAt
        (I := I) (M := M) g x m Y X
        hx_good hY hX_at
  | zero =>
      exact chartTensor0SCovariantDerivative_eq_abstract_zero (I := I) (M := M) g x Y X

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma toModel_tensor0SCovariantDerivative_factorUnitEval_frame
    (g : SmoothRiemannianMetric I M) {s : ℕ} (W : SmoothCcTensor g 0 (s + 1))
    (X : Π b' : M, TangentSpace I b') (x : M)
    (hX_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b' : M => TotalSpace.mk' E (E := fun y : M => TangentSpace I y) b' (X b')) x) :
    Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g)
          (factorUnitEval (I := I) g W) x (X x)) =
      Tensor0SSpace.toModel
        (chartTensor0SCovariantDerivative (I := I) (s + 1) g x (factorUnitEval (I := I) g W) X
          x) := by
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x := self_mem_chartLeviCivitaGoodSet x
  rw [chartTensor0SCovariantDerivative_eq_abstract_succ_of_mdifferentiableAt
    (I := I) (M := M) g x s
    (factorUnitEval (I := I) g W) X hx_good
    (factorUnitEval_tensorSectionMDiffAt (I := I) g W x) hX_at]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma covDerivUnitModel_prodUnitEval_frame (g : SmoothRiemannianMetric I M) {p' q' : ℕ}
    (S : SmoothCcTensor g 0 (p' + 1)) (T : SmoothCcTensor g 0 (q' + 1)) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M ((p' + 1) + (q' + 1)) (leviCivitaConnection (I := I) g)
          (prodUnitEval (I := I) g S T) x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (p' + 1) (q' + 1)
          (Tensor0SSpace.toModel
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (p' + 1) (leviCivitaConnection (I := I) g)
              (factorUnitEval (I := I) g S) x
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)))
          (UnitModel.unitModel (I := I) (M := M) g (q' + 1) T x) +
        Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (p' + 1) (q' + 1)
          (UnitModel.unitModel (I := I) (M := M) g (p' + 1) S x)
          (Tensor0SSpace.toModel
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (q' + 1) (leviCivitaConnection (I := I) g)
              (factorUnitEval (I := I) g T) x
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x))) := by
  classical
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x := self_mem_chartLeviCivitaGoodSet x
  have hX_at := chartBasisVec_alpha_mdifferentiableAt (I := I) x i hx_good
  set Xf : Π b' : M, TangentSpace I b' :=
    DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i with hXf
  set P : Π b' : M, Tensor0SSpace ((p' + 1) + (q' + 1)) I b' := prodUnitEval (I := I) g S T with hP
  have hP_mdiff : TensorSectionMDiffAt (I := I) ((p' + 1) + (q' + 1)) P x := by
    rw [hP]; exact prodUnitEval_tensorSectionMDiffAt (I := I) g S T x
  have hprodaux : chartTensor0SCovariantDerivative (I := I) ((p' + 1) + (q' + 1)) g x P Xf x =
      TensorNabla.Tensor0S.tensor0SCovariantDerivative I M ((p' + 1) + (q' + 1)) (leviCivitaConnection (I := I) g)
        P x (Xf x) :=
    chartTensor0SCovariantDerivative_eq_abstract_succ_of_mdifferentiableAt
      (I := I) (M := M) g x
      (p' + 1 + q') P Xf (b := x) hx_good hP_mdiff hX_at
  rw [hP] at hprodaux
  rw [← hprodaux]
  rw [toModel_chartTensor0SCovariantDerivative_prodUnitEval_succ (I := I) g S T Xf x]
  rw [toModel_tensor0SCovariantDerivative_factorUnitEval_frame (I := I) g S Xf x hX_at,
    toModel_tensor0SCovariantDerivative_factorUnitEval_frame (I := I) g T Xf x hX_at]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma toModel_tensor0SCovariantDerivative_factorUnitEval_frame_gen
    (g : SmoothRiemannianMetric I M) {s : ℕ} (W : SmoothCcTensor g 0 s)
    (X : Π b' : M, TangentSpace I b') (x : M)
    (hX_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b' : M => TotalSpace.mk' E (E := fun y : M => TangentSpace I y) b' (X b')) x) :
    Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)
          (factorUnitEval (I := I) g W) x (X x)) =
      Tensor0SSpace.toModel
        (chartTensor0SCovariantDerivative (I := I) s g x (factorUnitEval (I := I) g W) X x) := by
  rw [chartTensor0SCovariantDerivative_eq_abstract_gen (I := I) g
    (factorUnitEval (I := I) g W) X x (factorUnitEval_tensorSectionMDiffAt (I := I) g W x) hX_at]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma covDerivUnitModel_prodUnitEval_frame_gen (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (p + q) (leviCivitaConnection (I := I) g)
          (prodUnitEval (I := I) g S T) x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (Tensor0SSpace.toModel
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M p (leviCivitaConnection (I := I) g)
              (factorUnitEval (I := I) g S) x
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)))
          (UnitModel.unitModel (I := I) (M := M) g q T x) +
        Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (UnitModel.unitModel (I := I) (M := M) g p S x)
          (Tensor0SSpace.toModel
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M q (leviCivitaConnection (I := I) g)
              (factorUnitEval (I := I) g T) x
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x))) := by
  classical
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x := self_mem_chartLeviCivitaGoodSet x
  have hX_at := chartBasisVec_alpha_mdifferentiableAt (I := I) x i hx_good
  set Xf : Π b' : M, TangentSpace I b' :=
    DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i with hXf
  set P : Π b' : M, Tensor0SSpace (p + q) I b' := prodUnitEval (I := I) g S T with hP
  have hP_mdiff : TensorSectionMDiffAt (I := I) (p + q) P x := by
    rw [hP]; exact prodUnitEval_tensorSectionMDiffAt (I := I) g S T x
  have hprodaux : chartTensor0SCovariantDerivative (I := I) (p + q) g x P Xf x =
      TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (p + q) (leviCivitaConnection (I := I) g)
        P x (Xf x) :=
    chartTensor0SCovariantDerivative_eq_abstract_gen (I := I) g P Xf x hP_mdiff hX_at
  rw [hP] at hprodaux
  rw [← hprodaux]
  rw [toModel_chartTensor0SCovariantDerivative_prodUnitEval (I := I) g S T Xf x]
  rw [toModel_tensor0SCovariantDerivative_factorUnitEval_frame_gen (I := I) g S Xf x hX_at,
    toModel_tensor0SCovariantDerivative_factorUnitEval_frame_gen (I := I) g T Xf x hX_at]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma unitModel_covGrad_eq_tensor0SCovariantDerivative (g : SmoothRiemannianMetric I M)
    {s : ℕ} (W : SmoothCcTensor g 0 s) (x : M) (v : Fin (s + 1) → E) :
    UnitModel.unitModel (I := I) (M := M) g (s + 1) (CovariantGradient.covGrad (I := I) (M := M) g 0 s W) x v =
      Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)
          (factorUnitEval (I := I) g W) x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)))
        (Matrix.vecTail v) := by
  classical
  rw [UnitModel.unitModel]
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (CovariantGradient.covGrad (I := I) (M := M) g 0 s W).toSection x) (UnitModel.unitTensor (I := I) (M := M) x) =
      (CovariantGradient.covGrad (I := I) (M := M) g 0 s W).toSection x
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) from rfl]
  rw [CovariantGradient.covGrad_toSection_apply_eval (I := I) (M := M) g 0 s W x
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) v]
  with_unfolding_all
    rw [CovariantGradient.tensorCovDerivAt_def (I := I) (M := M) g 0 s W x (v 0)]
  rw [covDeriv_unit_eval_eq (I := I) (M := M) g s
    W.toSection x ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma modelProduct_finsum_smul_left {n m d : ℕ} (c : Fin d → ℝ)
    (A : Fin d → Tensor0SModel n ℝ E) (B : Tensor0SModel m ℝ E) :
    Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) n m (∑ i, c i • A i) B =
      ∑ i, c i • Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) n m (A i) B := by
  classical
  rw [← Bundle.continuousMultilinearMap.modelProductL_apply, map_sum]
  simp only [map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, Bundle.continuousMultilinearMap.modelProductL_apply]

omit [NeZero (Module.finrank ℝ E)] in
private lemma modelProduct_finsum_smul_right {n m d : ℕ} (c : Fin d → ℝ)
    (A : Tensor0SModel m ℝ E) (B : Fin d → Tensor0SModel n ℝ E) :
    Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m n A (∑ i, c i • B i) =
      ∑ i, c i • Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m n A (B i) := by
  classical
  rw [← Bundle.continuousMultilinearMap.modelProductL_apply, map_sum]
  simp only [map_smul, Bundle.continuousMultilinearMap.modelProductL_apply]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma covDerivUnitModel_prodUnitEval (g : SmoothRiemannianMetric I M) {p' q' : ℕ}
    (S : SmoothCcTensor g 0 (p' + 1)) (T : SmoothCcTensor g 0 (q' + 1)) (x : M)
    (w : TangentSpace I x) :
    Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M ((p' + 1) + (q' + 1)) (leviCivitaConnection (I := I) g)
          (prodUnitEval (I := I) g S T) x w) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (p' + 1) (q' + 1)
          (Tensor0SSpace.toModel
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (p' + 1) (leviCivitaConnection (I := I) g)
              (factorUnitEval (I := I) g S) x w))
          (UnitModel.unitModel (I := I) (M := M) g (q' + 1) T x) +
        Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (p' + 1) (q' + 1)
          (UnitModel.unitModel (I := I) (M := M) g (p' + 1) S x)
          (Tensor0SSpace.toModel
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (q' + 1) (leviCivitaConnection (I := I) g)
              (factorUnitEval (I := I) g T) x w)) := by
  classical
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x := self_mem_chartLeviCivitaGoodSet x
  have hxE : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx_good
  set c : Fin (Module.finrank ℝ E) → ℝ :=
    fun i => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
      ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x w)) i with hc
  have hdecomp : ∀ (n : ℕ) (Y : Π b' : M, Tensor0SSpace n I b'),
      Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M n (leviCivitaConnection (I := I) g) Y x w) =
      ∑ i, c i • Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M n (leviCivitaConnection (I := I) g) Y x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)) := by
    intro n Y
    conv_lhs => rw [chartBasisVecFiber_recompose (I := I) x hxE w]
    rw [map_sum (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M n (leviCivitaConnection (I := I) g) Y x)]
    rw [← Tensor0SSpace.toModelL_apply, map_sum]
    simp only [map_smul, Tensor0SSpace.toModelL_apply, hc]
  rw [hdecomp ((p' + 1) + (q' + 1)) (prodUnitEval (I := I) g S T),
    hdecomp (p' + 1) (factorUnitEval (I := I) g S),
    hdecomp (q' + 1) (factorUnitEval (I := I) g T)]
  rw [modelProduct_finsum_smul_left, modelProduct_finsum_smul_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← smul_add, covDerivUnitModel_prodUnitEval_frame (I := I) g S T x i]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma covDerivUnitModel_prodUnitEval_gen (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) (x : M)
    (w : TangentSpace I x) :
    Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (p + q) (leviCivitaConnection (I := I) g)
          (prodUnitEval (I := I) g S T) x w) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (Tensor0SSpace.toModel
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M p (leviCivitaConnection (I := I) g)
              (factorUnitEval (I := I) g S) x w))
          (UnitModel.unitModel (I := I) (M := M) g q T x) +
        Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (UnitModel.unitModel (I := I) (M := M) g p S x)
          (Tensor0SSpace.toModel
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M q (leviCivitaConnection (I := I) g)
              (factorUnitEval (I := I) g T) x w)) := by
  classical
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x := self_mem_chartLeviCivitaGoodSet x
  have hxE : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx_good
  set c : Fin (Module.finrank ℝ E) → ℝ :=
    fun i => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
      ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x w)) i with hc
  have hdecomp : ∀ (n : ℕ) (Y : Π b' : M, Tensor0SSpace n I b'),
      Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M n (leviCivitaConnection (I := I) g) Y x w) =
      ∑ i, c i • Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M n (leviCivitaConnection (I := I) g) Y x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)) := by
    intro n Y
    conv_lhs => rw [chartBasisVecFiber_recompose (I := I) x hxE w]
    rw [map_sum (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M n (leviCivitaConnection (I := I) g) Y x)]
    rw [← Tensor0SSpace.toModelL_apply, map_sum]
    simp only [map_smul, Tensor0SSpace.toModelL_apply, hc]
  rw [hdecomp (p + q) (prodUnitEval (I := I) g S T),
    hdecomp p (factorUnitEval (I := I) g S),
    hdecomp q (factorUnitEval (I := I) g T)]
  rw [modelProduct_finsum_smul_left, modelProduct_finsum_smul_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← smul_add, covDerivUnitModel_prodUnitEval_frame_gen (I := I) g S T x i]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem unitModelProdSection_covGrad_unitModel (g : SmoothRiemannianMetric I M) {p q : ℕ}
    (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) (x : M)
    (v : Fin ((p + q) + 1) → E) :
    UnitModel.unitModel (I := I) (M := M) g ((p + q) + 1)
        (CovariantGradient.covGrad (I := I) (M := M) g 0 (p + q) (unitModelProdSection (I := I) g S T))
        x v =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (Tensor0SSpace.toModel
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M p (leviCivitaConnection (I := I) g)
              (factorUnitEval (I := I) g S) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))))
          (UnitModel.unitModel (I := I) (M := M) g q T x)
          (Matrix.vecTail v) +
        Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (UnitModel.unitModel (I := I) (M := M) g p S x)
          (Tensor0SSpace.toModel
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M q (leviCivitaConnection (I := I) g)
              (factorUnitEval (I := I) g T) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))))
          (Matrix.vecTail v) := by
  classical
  rw [unitModel_covGrad_eq_tensor0SCovariantDerivative (I := I) g
    (unitModelProdSection (I := I) g S T) x v]
  rw [show (factorUnitEval (I := I) g (unitModelProdSection (I := I) g S T)) =
      prodUnitEval (I := I) g S T from rfl]
  rw [covDerivUnitModel_prodUnitEval_gen (I := I) g S T x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))]
  rw [add_apply]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem unitModelProdSection_covGrad_unitModel_of_pos (g : SmoothRiemannianMetric I M) {p' q' : ℕ}
    (S : SmoothCcTensor g 0 (p' + 1)) (T : SmoothCcTensor g 0 (q' + 1)) (x : M)
    (v : Fin ((p' + 1) + (q' + 1) + 1) → E) :
    UnitModel.unitModel (I := I) (M := M) g ((p' + 1) + (q' + 1) + 1)
        (CovariantGradient.covGrad (I := I) (M := M) g 0 ((p' + 1) + (q' + 1)) (unitModelProdSection (I := I) g S T))
        x v =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (p' + 1) (q' + 1)
          (Tensor0SSpace.toModel
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (p' + 1) (leviCivitaConnection (I := I) g)
              (factorUnitEval (I := I) g S) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))))
          (UnitModel.unitModel (I := I) (M := M) g (q' + 1) T x)
          (Matrix.vecTail v) +
        Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (p' + 1) (q' + 1)
          (UnitModel.unitModel (I := I) (M := M) g (p' + 1) S x)
          (Tensor0SSpace.toModel
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (q' + 1) (leviCivitaConnection (I := I) g)
              (factorUnitEval (I := I) g T) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))))
          (Matrix.vecTail v) := by
  exact unitModelProdSection_covGrad_unitModel (I := I) (M := M) g (p := p' + 1) (q := q' + 1) S T x v

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma unitModel_unitModelProdSection_covGrad_right (g : SmoothRiemannianMetric I M)
    {p q : ℕ} (S : SmoothCcTensor g 0 p) (T : SmoothCcTensor g 0 q) (x : M)
    (v : Fin (p + (q + 1)) → E) :
    UnitModel.unitModel (I := I) (M := M) g (p + (q + 1))
        (unitModelProdSection (I := I) g S (CovariantGradient.covGrad (I := I) (M := M) g 0 q T)) x v =
      UnitModel.unitModel (I := I) (M := M) g p S x (v ∘ Fin.castAdd (q + 1)) *
        Tensor0SSpace.toModel
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M q (leviCivitaConnection (I := I) g)
            (factorUnitEval (I := I) g T) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                (v (Fin.natAdd p 0))))
          (Matrix.vecTail (v ∘ Fin.natAdd p)) := by
  classical
  rw [unitModelProdSection_unitModel (I := I) g S (CovariantGradient.covGrad (I := I) (M := M) g 0 q T) x]
  with_unfolding_all
    rw [Bundle.continuousMultilinearMap.modelProduct_apply]
  congr 1
  rw [unitModel_covGrad_eq_tensor0SCovariantDerivative (I := I) g T x (v ∘ Fin.natAdd p)]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem unitModel_covGrad_unitForm (g : SmoothRiemannianMetric I M)
    {s : ℕ} (W : SmoothCcTensor g 0 s) (x : M) (v : Fin (s + 1) → E) :
    UnitModel.unitModel (I := I) (M := M) g (s + 1) (CovariantGradient.covGrad (I := I) (M := M) g 0 s W) x v =
      Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)
          (fun y : M => (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace s I y from
            W.toSection y) (UnitModel.unitTensor (I := I) (M := M) y)) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)))
        (Matrix.vecTail v) :=
  unitModel_covGrad_eq_tensor0SCovariantDerivative (I := I) g W x v




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product
