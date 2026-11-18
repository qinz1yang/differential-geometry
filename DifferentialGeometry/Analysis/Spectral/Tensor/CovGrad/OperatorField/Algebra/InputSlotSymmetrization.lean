module

public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.TensorMultilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma ofModel_add {s : ℕ} {x : M}
    (f g : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x) (f + g) : Tensor0SSpace s I x) =
      Tensor0SSpace.ofModel f + Tensor0SSpace.ofModel g :=
  map_add (tensor0SSpaceContinuousLinearEquiv s x).symm f g

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma ofModel_smul {s : ℕ} {x : M} (c : ℝ)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x) (c • f) : Tensor0SSpace s I x) =
      c • Tensor0SSpace.ofModel f :=
  map_smul (tensor0SSpaceContinuousLinearEquiv s x).symm c f

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
private lemma domDomCongr_swap_add
    (f g : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) :
    ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1) (f + g) =
      ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1) f +
        ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1) g := by
  ext m
  simp [ContinuousMultilinearMap.domDomCongr_apply]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
private lemma domDomCongr_swap_smul (c : ℝ)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) :
    ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1) (c • f) =
      c • ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1) f := by
  ext m
  simp [ContinuousMultilinearMap.domDomCongr_apply]

def inputSlotSwapFib (x : M) : Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace 2 I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun D => Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
          (Tensor0SSpace.toModel (𝕜 := ℝ) D))
      map_add' := fun D₁ D₂ => by
        rw [Tensor0SSpace.toModel_add, domDomCongr_swap_add, ofModel_add]
      map_smul' := fun c D => by
        rw [Tensor0SSpace.toModel_smul, domDomCongr_swap_smul, ofModel_smul]
        rfl }

abbrev slotSwapFib (x : M) : Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  inputSlotSwapFib (I := I) (M := M) x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
@[simp] lemma slotSwapFib_apply (x : M) (D : Tensor0SSpace 2 I x) :
    inputSlotSwapFib (I := I) (M := M) x D =
      Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
          (Tensor0SSpace.toModel (𝕜 := ℝ) D)) := rfl

def ccSlotSwapFib (x : M) : TensorRSSpace 2 2 I x :=
  inputSlotSwapFib (I := I) (M := M) x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem ccSlotSwapFib_contMDiff :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
        (E := fun z : M => TensorRSSpace 2 2 I z) x
        (ccSlotSwapFib (I := I) (M := M) x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun x => inputSlotSwapFib (I := I) (M := M) x)
  intro Y
  let := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  classical
  change ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
    (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
      (E := fun z : M => Tensor0SSpace 2 I z) x
      (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
          (Tensor0SSpace.toModel (𝕜 := ℝ) (Y x)))))
  have hYfield : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x
        (Tensor0SSpace.ofModel (Tensor0SSpace.toModel (𝕜 := ℝ) (Y x)))) := by
    simpa only [Tensor0SSpace.ofModel_toModel] using Y.contMDiff
  refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
    (fun x => (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
          (Tensor0SSpace.toModel (𝕜 := ℝ) (Y x))) :
          Tensor0SSpace 2 I x))).mpr ?_
  have hY := (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
    (fun x => (Tensor0SSpace.ofModel (Tensor0SSpace.toModel (𝕜 := ℝ) (Y x)) :
      Tensor0SSpace 2 I x))).mp hYfield
  intro τ x₀
  refine (hY (τ ∘ (Equiv.swap (0 : Fin 2) 1)) x₀).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [continuousMultilinearMap_basis_repr, continuousMultilinearMap_basis_repr]
    change (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
        (Tensor0SSpace.toModel (𝕜 := ℝ) (Y x)))
        (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((Bundle.Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x₀) x)
            ((Module.finBasis ℝ E) (τ j)))) = _
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rfl

def ccInputSlotSwapField (g : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 2 where
  toSection :=
    { toFun := fun x : M => ccSlotSwapFib (I := I) (M := M) x
      contMDiff_toFun := ccSlotSwapFib_contMDiff (I := I) (M := M) }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

abbrev ccSlotSwapField (g : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 2 :=
  ccInputSlotSwapField (I := I) (M := M) g

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
    [CompleteSpace E] in
@[simp] lemma ccSlotSwapField_toSection (g : SmoothRiemannianMetric I M) (x : M) :
    (ccInputSlotSwapField (I := I) (M := M) g).toSection x =
      ccSlotSwapFib (I := I) (M := M) x := rfl

def ccInputSlotSymm (g : SmoothRiemannianMetric I M) (C : SmoothCcTensor g 2 2) :
    SmoothCcTensor g 2 2 :=
  (1 / 2 : ℝ) • (C + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
    (ccInputSlotSwapField (I := I) (M := M) g))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
    [CompleteSpace E] in
lemma ccInputSlotSymm_toSection (g : SmoothRiemannianMetric I M) (C : SmoothCcTensor g 2 2)
    (x : M) :
    (ccInputSlotSymm (I := I) (M := M) g C).toSection x =
      (1 / 2 : ℝ) • (C.toSection x +
        (show TensorRSSpace 2 2 I x from
          (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from C.toSection x).comp
            (inputSlotSwapFib (I := I) (M := M) x))) := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E]
    [SigmaCompactSpace M] in
theorem ccInputSlotSymm_add (g : SmoothRiemannianMetric I M) (C D : SmoothCcTensor g 2 2) :
    ccInputSlotSymm (I := I) (M := M) g (C + D) =
      ccInputSlotSymm (I := I) (M := M) g C + ccInputSlotSymm (I := I) (M := M) g D := by
  simp only [ccInputSlotSymm]
  rw [operatorFieldComposition_add_left]
  rw [show C + D + (ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
    (ccInputSlotSwapField (I := I) (M := M) g)
      + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 D (ccInputSlotSwapField (I := I) (M := M) g))
        =
      (C + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
        (ccInputSlotSwapField (I := I) (M := M) g))
        + (D + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 D
          (ccInputSlotSwapField (I := I) (M := M) g)) from by
    abel]
  rw [smul_add]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [CompleteSpace E] [SigmaCompactSpace M] in
theorem ccInputSlotSymm_sub (g : SmoothRiemannianMetric I M)
    (C D : SmoothCcTensor g 2 2) :
    ccInputSlotSymm (I := I) (M := M) g C -
        ccInputSlotSymm (I := I) (M := M) g D =
      ccInputSlotSymm (I := I) (M := M) g (C - D) := by
  have hC : ccInputSlotSymm (I := I) (M := M) g C =
      (1 / 2 : ℝ) • (C + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
        (ccInputSlotSwapField (I := I) (M := M) g)) := rfl
  have hD : ccInputSlotSymm (I := I) (M := M) g D =
      (1 / 2 : ℝ) • (D + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 D
        (ccInputSlotSwapField (I := I) (M := M) g)) := rfl
  have hCD : ccInputSlotSymm (I := I) (M := M) g (C - D) =
      (1 / 2 : ℝ) • (C - D + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 (C - D)
        (ccInputSlotSwapField (I := I) (M := M) g)) := rfl
  rw [hC, hD, hCD]
  rw [operatorFieldComposition_sub_left]
  module

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E]
    [SigmaCompactSpace M] in
lemma sub_ccInputSlotSymm_eq_half_smul_sub_ccOperatorFieldComp (g : SmoothRiemannianMetric I M)
    (C : SmoothCcTensor g 2 2) :
    C - ccInputSlotSymm (I := I) (M := M) g C =
      (1 / 2 : ℝ) • (C - ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
        (ccInputSlotSwapField (I := I) (M := M) g)) := by
  rw [show ccInputSlotSymm (I := I) (M := M) g C =
      (1 / 2 : ℝ) • (C + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
        (ccInputSlotSwapField (I := I) (M := M) g)) from rfl,
    smul_add, smul_sub]
  nth_rewrite 1 [show C = (1 / 2 : ℝ) • C + (1 / 2 : ℝ) • C from by
    rw [← add_smul, show (1 / 2 + 1 / 2 : ℝ) = 1 from by norm_num, one_smul]]
  abel

omit [CompleteSpace E] in
theorem exists_ccInputSlotSymm_covariantJetNormSq_two_le
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ C : SmoothCcTensor g 2 2,
        covariantJetNormSq (I := I) (M := M) g 2
            (ccInputSlotSymm (I := I) (M := M) g C) ≤
          K * covariantJetNormSq (I := I) (M := M) g 2 C := by
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 2 2
  let Ks : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (ccSlotSwapField (I := I) (M := M) g)
  let K : ℝ := 2 * (1 + Ca * Ks)
  have hKs : 0 ≤ Ks := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hK : 0 ≤ K :=
    mul_nonneg (by norm_num) (add_nonneg (by norm_num) (mul_nonneg hCa hKs))
  refine ⟨K, hK, ?_⟩
  intro C
  have hC0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g C
  have happ' :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g)) ≤
        (Ca * Ks) * covariantJetNormSq (I := I) (M := M) g 2 C := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g)) ≤
        Ca * covariantJetNormSq (I := I) (M := M) g 2 C * Ks := by
        simpa only [Ks] using happ C
          (ccSlotSwapField (I := I) (M := M) g)
      _ = (Ca * Ks) * covariantJetNormSq (I := I) (M := M) g 2 C := by ring
  unfold ccInputSlotSymm
  rw [covariantJetNormSq_smul]
  have hsum0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (C + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
      (ccSlotSwapField (I := I) (M := M) g))
  calc
    ((1 : ℝ) / 2) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2
          (C + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g)) ≤
      covariantJetNormSq (I := I) (M := M) g 2
        (C + ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
          (ccSlotSwapField (I := I) (M := M) g)) := by
      nlinarith only [hsum0]
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 C +
        covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g))) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 C _
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 C +
        (Ca * Ks) * covariantJetNormSq (I := I) (M := M) g 2 C) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl happ') (by norm_num)
    _ = K * covariantJetNormSq (I := I) (M := M) g 2 C := by
      simp only [K]
      ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
private theorem ccSwap_app
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ccInputSlotSwapField (I := I) (M := M) g) W =
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) W := by
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  rw [domDomCongrSection_unitModel]
  refine ContinuousMultilinearMap.ext fun v => ?_
  rw [unitModel, operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
    ccSlotSwapField_toSection]
  change Tensor0SSpace.toModel
      (slotSwapFib (I := I) (M := M) x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x))) v =
    (ContinuousMultilinearMap.domDomCongr
      (Equiv.swap (0 : Fin 2) 1)
      (unitModel (I := I) (M := M) g 2 W x)) v
  rw [slotSwapFib_apply, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem operatorFieldApply_ccInputSlotSymm
    (g : SmoothRiemannianMetric I M) (C : SmoothCcTensor g 2 2)
    (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ccInputSlotSymm (I := I) (M := M) g C) W =
      operatorFieldApply (I := I) (M := M) g 2 2 C
        (ccTensor02Symm (I := I) (M := M) g W) := by
  unfold ccInputSlotSymm
  rw [operatorFieldApplication_smul_left, operatorFieldApplication_add_left, ← operatorFieldApply_assoc,
    ccSwap_app (I := I) (M := M) g W]
  unfold ccTensor02Symm
  rw [operatorFieldApplication_smul_right, operatorFieldApplication_add_right]

end Spectral
end Analysis
end DifferentialGeometry

end
