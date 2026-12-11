module

public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Evaluation
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
public import DifferentialGeometry.Geometry.Connection.Realization.SmoothSections

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Geometry
namespace Connection.OperatorField.Defs.Spectral


open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

def operatorFieldApplyPointwise (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) (x : M) :
    TensorRSSpace 0 s I x :=
  (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem operatorFieldApplyPointwise_contMDiff (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) x
        (operatorFieldApplyPointwise (I := I) (M := M) g r s Φ W x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 0 ℝ E) (V₁ := fun x : M => Tensor0SSpace 0 I x)
    (F₂ := Tensor0SModel s ℝ E) (V₂ := fun x : M => Tensor0SSpace s I x)
    (φ := fun x => operatorFieldApplyPointwise (I := I) (M := M) g r s Φ W x)
  intro Y
  have heq : (fun x : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
      (E := fun z : M => Tensor0SSpace s I z) x
      (operatorFieldApplyPointwise (I := I) (M := M) g r s Φ W x (Y x))) =
      (fun x : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
      (E := fun z : M => Tensor0SSpace s I z) x
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x) (Y x)))) := by
    funext x; rfl
  rw [heq]
  have hWY : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel r ℝ E)
        (E := fun z : M => Tensor0SSpace r I z) x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x) (Y x))) :=
    ContMDiff.clm_bundle_apply (b := id) W.toSection.contMDiff Y.contMDiff
  exact ContMDiff.clm_bundle_apply (b := id) Φ.toSection.contMDiff hWY

def operatorFieldApply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) : SmoothCcTensor g 0 s where
  toSection :=
    { toFun := fun x : M => operatorFieldApplyPointwise (I := I) (M := M) g r s Φ W x
      contMDiff_toFun := operatorFieldApplyPointwise_contMDiff (I := I) (M := M) g r s Φ W }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
    [CompleteSpace E] in
@[simp] lemma operatorFieldApplication_toSection (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) (x : M) :
    (operatorFieldApply (I := I) (M := M) g r s Φ W).toSection x =
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x) := rfl

def slotExtendPointwise (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) :
    Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace (r + 1) I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun D =>
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
          (A.comp ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) D))
      map_add' := fun D₁ D₂ => by
        rw [map_add (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x),
          ContinuousLinearMap.comp_add, map_add
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm]
      map_smul' := fun c D => by
        rw [map_smul (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x),
          ContinuousLinearMap.comp_smul, map_smul
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm]
        rfl }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
@[simp] lemma slotExtendFib_apply (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) (D : Tensor0SSpace (r + 1) I x) :
    slotExtendPointwise (I := I) (M := M) r s x A D =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
        (A.comp ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) D)) := by
  rw [slotExtendPointwise, LinearMap.coe_toContinuousLinearMap']
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem contMDiff_uncurriedSection_of_contMDiff_homSection {n : ℕ}
    (G : ∀ b : M, TangentSpace I b →L[ℝ] Tensor0SSpace n I b)
    (hG : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel n ℝ E)) ∞
      (fun b : M =>
        TotalSpace.mk' (E →L[ℝ] Tensor0SModel n ℝ E)
          (E := fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace n I y) b (G b))) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (n + 1) ℝ E)) ∞
      (fun b : M =>
        TotalSpace.mk' (Tensor0SModel (n + 1) ℝ E)
          (E := fun y : M => Tensor0SSpace (n + 1) I y) b
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) n b).symm (G b))) := by
  let : TopologicalSpace (TotalSpace (Tensor0SModel (n + 1) ℝ E)
      (fun y : M => Tensor0SSpace (n + 1) I y)) :=
    tensor0SBundleTopology (n + 1)
  intro x
  rw [Bundle.contMDiffAt_section_iff (F := Tensor0SModel (n + 1) ℝ E)
    (E := fun y : M => Tensor0SSpace (n + 1) I y)]
  have hG_at := (Bundle.contMDiffAt_section_iff (F := E →L[ℝ] Tensor0SModel n ℝ E)
    (E := fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace n I y) x).mp (hG x)
  have huncurry :
      ContMDiff 𝓘(ℝ, E →L[ℝ] Tensor0SModel n ℝ E) 𝓘(ℝ, Tensor0SModel (n + 1) ℝ E)
        (∞ : WithTop ℕ∞)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm :=
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ
      ).toContinuousLinearEquiv.symm.toContinuousLinearMap).contMDiff
  have hcomp := huncurry.contMDiffAt.comp x hG_at
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (Tensor0SModel n ℝ E)
    (fun y : M => Tensor0SSpace n I y) x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt _ _ _)] with b hb
  have hUcurry : curriedSection (I := I) (M := M)
      (fun y : M => (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) n y).symm (G y)) b = G b := by
    rw [curriedSection]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  have hfwd := trivializationAt_homBundle_curriedSection_eq (I := I) (M := M)
    (fun y : M => (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) n y).symm (G y)) x b hb
  rw [hUcurry] at hfwd
  change (trivializationAt (Tensor0SModel (n + 1) ℝ E)
      (fun y : M => Tensor0SSpace (n + 1) I y) x
      ⟨b, (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) n b).symm (G b)⟩).2 =
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm
      ((trivializationAt (E →L[ℝ] Tensor0SModel n ℝ E)
        (fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace n I y) x ⟨b, G b⟩).2)
  rw [hfwd]
  exact (LinearIsometryEquiv.symm_apply_apply
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ) _).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem slotExtendFib_contMDiff (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel (r + 1) (s + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel (r + 1) (s + 1) ℝ E)
        (E := fun z : M => TensorRSSpace (r + 1) (s + 1) I z) x
        (slotExtendPointwise (I := I) (M := M) r s x
          (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel (r + 1) ℝ E) (V₁ := fun x : M => Tensor0SSpace (r + 1) I x)
    (F₂ := Tensor0SModel (s + 1) ℝ E) (V₂ := fun x : M => Tensor0SSpace (s + 1) I x)
    (φ := fun x => slotExtendPointwise (I := I) (M := M) r s x
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x))
  intro Y
  have heq : (fun x : M => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
      (E := fun z : M => Tensor0SSpace (s + 1) I z) x
      (slotExtendPointwise (I := I) (M := M) r s x
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x) (Y x))) =
      (fun x : M => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
      (E := fun z : M => Tensor0SSpace (s + 1) I z) x
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) (Y x))))) := by
    funext x
    rw [slotExtendFib_apply]
  rw [heq]
  have hG : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SSpace s I z) x
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) (Y x)))) := by
    apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
      (F₁ := E) (V₁ := fun x : M => TangentSpace I x)
      (F₂ := Tensor0SModel s ℝ E) (V₂ := fun x : M => Tensor0SSpace s I x)
      (φ := fun x => (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) (Y x)))
    intro Z
    have heqZ : (fun x : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
        (E := fun z : M => Tensor0SSpace s I z) x
        (((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) (Y x))) (Z x))) =
        (fun x : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
        (E := fun z : M => Tensor0SSpace s I z) x
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x)
          ((curriedSection (I := I) (M := M) (fun y : M => Y y) x) (Z x)))) := by
      funext x; rfl
    rw [heqZ]
    have hcurriedY : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel r ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel r ℝ E)
          (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SSpace r I z) x
          (curriedSection (I := I) (M := M) (fun y : M => Y y) x)) :=
      fun x => contMDiffAt_curriedSection_of_contMDiffAt_section (I := I) (M := M)
        (fun y : M => Y y) x (Y.contMDiff x)
    have hinner : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SModel r ℝ E)
          (E := fun z : M => Tensor0SSpace r I z) x
          ((curriedSection (I := I) (M := M) (fun y : M => Y y) x) (Z x))) :=
      ContMDiff.clm_bundle_apply (b := id) hcurriedY Z.contMDiff
    exact ContMDiff.clm_bundle_apply (b := id) Φ.toSection.contMDiff hinner
  exact contMDiff_uncurriedSection_of_contMDiff_homSection (I := I) (M := M)
    (fun x : M => (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) (Y x))) hG

def slotExtend (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) : SmoothCcTensor g (r + 1) (s + 1) where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace (r + 1) (s + 1) I x from
          slotExtendPointwise (I := I) (M := M) r s x
            (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x))
      contMDiff_toFun := slotExtendFib_contMDiff (I := I) (M := M) g r s Φ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
    [CompleteSpace E] in
@[simp] lemma slotExtend_toSection (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (x : M) :
    (slotExtend (I := I) (M := M) g r s Φ).toSection x =
      (show TensorRSSpace (r + 1) (s + 1) I x from
        slotExtendPointwise (I := I) (M := M) r s x
          (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x)) := rfl


end Connection.OperatorField.Defs.Spectral
end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.OperatorField.Defs.Connection

open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

def slotExtendPointwise (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) :
    Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace (r + 1) I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun D =>
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
          (A.comp ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) D))
      map_add' := fun D₁ D₂ => by
        rw [map_add (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x),
          ContinuousLinearMap.comp_add, map_add
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm]
      map_smul' := fun c D => by
        rw [map_smul (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x),
          ContinuousLinearMap.comp_smul, map_smul
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm]
        rfl }

abbrev slotExtendFib (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) :
    Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x :=
  slotExtendPointwise r s x A

@[simp] lemma slotExtendFib_apply (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x)
    (D : Tensor0SSpace (r + 1) I x) :
    slotExtendPointwise (I := I) (M := M) r s x A D =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
        (A.comp ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) D)) := by
  rw [slotExtendPointwise, LinearMap.coe_toContinuousLinearMap']
  rfl

end DifferentialGeometry.Geometry.OperatorField.Defs.Connection

end
