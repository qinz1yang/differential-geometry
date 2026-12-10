module

public import DifferentialGeometry.Geometry.Operator.TensorHom.SectionCalculus
public import DifferentialGeometry.Geometry.TensorField.SlotSubstitution
public import DifferentialGeometry.Analysis.Multilinear.SlotDerivation

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] in
private lemma tensor0S_eq_of_eval_eq {s : ℕ} {x : M} {T T' : Tensor0SSpace s I x}
    (h : ∀ v : Fin s → TangentSpace I x,
      Tensor0SSpace.eval T v = Tensor0SSpace.eval T' v) : T = T' := by
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x).injective
  exact ContinuousMultilinearMap.ext h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] in
lemma slotInsertEndoFib_zero (s : ℕ) (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x) (A : Tensor0SSpace (s + 1) I x) :
    SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x Λ A =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
        (((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) A).comp Λ) := by
  have hcurry : tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
      (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x Λ A) =
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) A).comp Λ := by
    apply ContinuousLinearMap.ext
    intro v0
    apply tensor0S_eq_of_eval_eq (I := I) (M := M)
    intro vt
    rw [tensor0S_curry_apply_eval, slotInsertEndoFib_apply_natural,
      ContinuousLinearMap.comp_apply, tensor0S_curry_apply_eval]
    congr 1
    rw [Fin.cons_zero, Fin.update_cons_zero]
  rw [← hcurry, ContinuousLinearEquiv.symm_apply_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
lemma slotInsertEndoFib_succ (s : ℕ) (j : Fin s) (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x) :
    SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) j.succ x Λ =
      OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) s s x
        (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s j x Λ) := by
  apply ContinuousLinearMap.ext
  intro A
  have hcurry : tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
      (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) j.succ x Λ A) =
      (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s j x Λ).comp
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) A) := by
    apply ContinuousLinearMap.ext
    intro v0
    apply tensor0S_eq_of_eval_eq (I := I) (M := M)
    intro vt
    rw [tensor0S_curry_apply_eval, slotInsertEndoFib_apply_natural,
      ContinuousLinearMap.comp_apply, slotInsertEndoFib_apply_natural,
      tensor0S_curry_apply_eval]
    congr 1
    rw [Fin.cons_succ, ← Fin.cons_update]
  rw [OperatorField.Defs.Spectral.slotExtendFib_apply (I := I) (M := M) s s x, ← hcurry,
    ContinuousLinearEquiv.symm_apply_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    in
theorem slotInsertEndoFib_contMDiff (g : SmoothRiemannianMetric I M) :
    ∀ (s : ℕ) (k : Fin s) (φ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x : M => TotalSpace.mk' (E →L[ℝ] E)
          (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) x (φ x)) →
      ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel s s ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (TensorRSModel s s ℝ E)
          (E := fun z : M => TensorRSSpace s s I z) x
          (TensorRSSpace.ofCLM (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x (φ x)))) := by
  intro s
  induction s with
  | zero => exact fun k => k.elim0
  | succ s ih =>
      intro k φ hφ
      induction k using Fin.cases with
      | zero =>
          apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
            (F₁ := Tensor0SModel (s + 1) ℝ E) (V₁ := fun z : M => Tensor0SSpace (s + 1) I z)
            (F₂ := Tensor0SModel (s + 1) ℝ E) (V₂ := fun z : M => Tensor0SSpace (s + 1) I z)
            (φ := fun x => SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x (φ x))
          intro Y
          have heq : (fun x : M => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
              (E := fun z : M => Tensor0SSpace (s + 1) I z) x
              (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x (φ x) (Y x))) =
              (fun x : M => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
              (E := fun z : M => Tensor0SSpace (s + 1) I z) x
              ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
                (((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) (Y x)).comp (φ x)))) := by
            funext x
            rw [slotInsertEndoFib_zero]
          rw [heq]
          have hcurriedY : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E)) ∞
              (fun x : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
                (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SSpace s I z) x
                ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) (Y x))) :=
            fun x => contMDiffAt_curriedSection_of_contMDiffAt_section (I := I) (M := M)
              (fun y : M => Y y) x (Y.contMDiff x)
          have hG : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E)) ∞
              (fun x : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
                (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SSpace s I z) x
                (((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) (Y x)).comp (φ x))) := by
            apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
              (F₁ := E) (V₁ := fun z : M => TangentSpace I z)
              (F₂ := Tensor0SModel s ℝ E) (V₂ := fun z : M => Tensor0SSpace s I z)
              (φ := fun x => ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) (Y x)).comp (φ x))
            intro Z
            have heqZ : (fun x : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
                (E := fun z : M => Tensor0SSpace s I z) x
                ((((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) (Y x)).comp (φ x)) (Z x))) =
                (fun x : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
                (E := fun z : M => Tensor0SSpace s I z) x
                ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) (Y x) (φ x (Z x)))) := by
              funext x; rfl
            rw [heqZ]
            have hinner : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
                (fun x : M => TotalSpace.mk' E
                  (E := fun z : M => TangentSpace I z) x (φ x (Z x))) :=
              ContMDiff.clm_bundle_apply (b := id) hφ Z.contMDiff
            exact ContMDiff.clm_bundle_apply (b := id) hcurriedY hinner
          exact OperatorField.Defs.Spectral.contMDiff_uncurriedSection_of_contMDiff_homSection (I := I) (M := M)
            (fun x : M => ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) (Y x)).comp (φ x)) hG
      | succ j =>
          have hIH := ih j φ hφ
          set Φ : SmoothCcTensor g s s :=
            { toSection :=
                { toFun := fun x : M =>
                    TensorRSSpace.ofCLM (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s j x (φ x))
                  contMDiff_toFun := hIH }
              hasCompactSupport := HasCompactSupport.of_compactSpace _ } with hΦ_def
          have hext := OperatorField.Defs.Spectral.slotExtendFib_contMDiff (I := I) (M := M) g s s Φ
          refine hext.congr ?_
          intro x
          rw [show TensorRSSpace.ofCLM
                (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) (Fin.succ j) x (φ x)) =
              OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) s s x
                (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s j x (φ x)) from
            slotInsertEndoFib_succ (I := I) (M := M) s j x (φ x)]
          rfl

def curvatureTensorActionFib (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (u w : TangentSpace I x) :
    Tensor0SSpace s I x →L[ℝ] Tensor0SSpace s I x :=
  -(∑ k : Fin s, SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x
      (riemannOp (leviCivitaConnection (I := I) g) x u w))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem curvatureTensorActionFib_eq_slotDerivation
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (u w : TangentSpace I x) (A : Tensor0SSpace s I x) :
    curvatureTensorActionFib (I := I) (M := M) g s x u w A =
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x).symm
        (ContinuousMultilinearMap.slotDerivation
          (riemannOp (leviCivitaConnection (I := I) g) x u w)
          (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x A)) := by
  apply tensor0SSpace_ext s x
  intro m
  change Tensor0SSpace.eval
      (curvatureTensorActionFib (I := I) (M := M) g s x u w A) m =
    Tensor0SSpace.eval
      ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x).symm
        (ContinuousMultilinearMap.slotDerivation
          (riemannOp (leviCivitaConnection (I := I) g) x u w)
          (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x A))) m
  rw [curvatureTensorActionFib, neg_apply, sum_apply,
    Tensor0SSpace.eval_neg, Tensor0SSpace.eval_sum,
    Tensor0SSpace.eval_fiber_equiv_symm,
    ContinuousMultilinearMap.slotDerivation_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ =>
    slotInsertEndoFib_apply_natural (I := I) (M := M) s k x
      (riemannOp (leviCivitaConnection (I := I) g) x u w) A m

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma slotCurvSumFib_apply_eval (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (u w : TangentSpace I x) (A : Tensor0SSpace s I x)
    (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval (curvatureTensorActionFib (I := I) (M := M) g s x u w A) m =
      - ∑ k : Fin s, Tensor0SSpace.eval A
          (Function.update m k (riemannOp (leviCivitaConnection (I := I) g) x u w (m k))) := by
  rw [curvatureTensorActionFib_eq_slotDerivation (I := I) (M := M) (g := g)
    (s := s) (x := x) (u := u) (w := w)]
  rw [Tensor0SSpace.eval_fiber_equiv_symm,
    ContinuousMultilinearMap.slotDerivation_apply]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma slotCurvSumFib_add_left (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (u u' w : TangentSpace I x) :
    curvatureTensorActionFib (I := I) (M := M) g s x (u + u') w =
      curvatureTensorActionFib (I := I) (M := M) g s x u w +
        curvatureTensorActionFib (I := I) (M := M) g s x u' w := by
  have hR : riemannOp (leviCivitaConnection (I := I) g) x (u + u') w =
      riemannOp (leviCivitaConnection (I := I) g) x u w +
        riemannOp (leviCivitaConnection (I := I) g) x u' w := by
    rw [map_add (riemannOp (leviCivitaConnection (I := I) g) x), add_apply]
  rw [curvatureTensorActionFib, curvatureTensorActionFib, curvatureTensorActionFib, hR]
  rw [Finset.sum_congr rfl fun k _ =>
    slotInsertEndoFib_add_left (I := I) (M := M) s k x
      (riemannOp (leviCivitaConnection (I := I) g) x u w)
      (riemannOp (leviCivitaConnection (I := I) g) x u' w)]
  rw [Finset.sum_add_distrib, neg_add]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma slotCurvSumFib_smul_left (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (c : ℝ)
    (u w : TangentSpace I x) :
    curvatureTensorActionFib (I := I) (M := M) g s x (c • u) w =
      c • curvatureTensorActionFib (I := I) (M := M) g s x u w := by
  have hR : riemannOp (leviCivitaConnection (I := I) g) x (c • u) w =
      c • riemannOp (leviCivitaConnection (I := I) g) x u w := by
    rw [map_smul (riemannOp (leviCivitaConnection (I := I) g) x), smul_apply]
  rw [curvatureTensorActionFib, curvatureTensorActionFib, hR]
  rw [Finset.sum_congr rfl fun k _ =>
    slotInsertEndoFib_smul_left (I := I) (M := M) s k x c
      (riemannOp (leviCivitaConnection (I := I) g) x u w)]
  rw [← Finset.smul_sum, ← smul_neg]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma slotCurvSumFib_add_right (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (u w w' : TangentSpace I x) :
    curvatureTensorActionFib (I := I) (M := M) g s x u (w + w') =
      curvatureTensorActionFib (I := I) (M := M) g s x u w +
        curvatureTensorActionFib (I := I) (M := M) g s x u w' := by
  have hR : riemannOp (leviCivitaConnection (I := I) g) x u (w + w') =
      riemannOp (leviCivitaConnection (I := I) g) x u w +
        riemannOp (leviCivitaConnection (I := I) g) x u w' :=
    map_add (riemannOp (leviCivitaConnection (I := I) g) x u) w w'
  rw [curvatureTensorActionFib, curvatureTensorActionFib, curvatureTensorActionFib, hR]
  rw [Finset.sum_congr rfl fun k _ =>
    slotInsertEndoFib_add_left (I := I) (M := M) s k x
      (riemannOp (leviCivitaConnection (I := I) g) x u w)
      (riemannOp (leviCivitaConnection (I := I) g) x u w')]
  rw [Finset.sum_add_distrib, neg_add]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma slotCurvSumFib_smul_right (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (c : ℝ)
    (u w : TangentSpace I x) :
    curvatureTensorActionFib (I := I) (M := M) g s x u (c • w) =
      c • curvatureTensorActionFib (I := I) (M := M) g s x u w := by
  have hR : riemannOp (leviCivitaConnection (I := I) g) x u (c • w) =
      c • riemannOp (leviCivitaConnection (I := I) g) x u w :=
    map_smul (riemannOp (leviCivitaConnection (I := I) g) x u) c w
  rw [curvatureTensorActionFib, curvatureTensorActionFib, hR]
  rw [Finset.sum_congr rfl fun k _ =>
    slotInsertEndoFib_smul_left (I := I) (M := M) s k x c
      (riemannOp (leviCivitaConnection (I := I) g) x u w)]
  rw [← Finset.smul_sum, ← smul_neg]

def slotFreeCurvSecondCLM (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (A : Tensor0SSpace s I x) (u : TangentSpace I x) :
    TangentSpace I x →L[ℝ] Tensor0SSpace s I x :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  haveI : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
  LinearMap.toContinuousLinearMap
    { toFun := fun w => curvatureTensorActionFib (I := I) (M := M) g s x u w A
      map_add' := fun w w' => by
        rw [slotCurvSumFib_add_right (I := I) (M := M) g s x u w w',
          add_apply]
      map_smul' := fun c w => by
        rw [slotCurvSumFib_smul_right (I := I) (M := M) g s x c u w,
          smul_apply]
        rfl }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma slotFreeCurvSecondCLM_apply (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (A : Tensor0SSpace s I x) (u w : TangentSpace I x) :
    slotFreeCurvSecondCLM (I := I) (M := M) g s x A u w =
      curvatureTensorActionFib (I := I) (M := M) g s x u w A := by
  rw [slotFreeCurvSecondCLM, LinearMap.coe_toContinuousLinearMap']
  rfl

def slotFreeCurvFirstCLM (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (A : Tensor0SSpace s I x) :
    TangentSpace I x →L[ℝ] Tensor0SSpace (s + 1) I x :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  haveI : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
        (slotFreeCurvSecondCLM (I := I) (M := M) g s x A u)
      map_add' := fun u u' => by
        have hW : slotFreeCurvSecondCLM (I := I) (M := M) g s x A (u + u') =
            slotFreeCurvSecondCLM (I := I) (M := M) g s x A u +
              slotFreeCurvSecondCLM (I := I) (M := M) g s x A u' := by
          apply ContinuousLinearMap.ext
          intro w
          rw [add_apply, slotFreeCurvSecondCLM_apply, slotFreeCurvSecondCLM_apply,
            slotFreeCurvSecondCLM_apply, slotCurvSumFib_add_left (I := I) (M := M) g s x u u' w,
            add_apply]
        rw [hW, map_add ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm)]
      map_smul' := fun c u => by
        have hW : slotFreeCurvSecondCLM (I := I) (M := M) g s x A (c • u) =
            c • slotFreeCurvSecondCLM (I := I) (M := M) g s x A u := by
          apply ContinuousLinearMap.ext
          intro w
          rw [smul_apply, slotFreeCurvSecondCLM_apply, slotFreeCurvSecondCLM_apply,
            slotCurvSumFib_smul_left (I := I) (M := M) g s x c u w,
            smul_apply]
        rw [hW, map_smul ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm)]
        rfl }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma slotFreeCurvFirstCLM_apply (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (A : Tensor0SSpace s I x) (u : TangentSpace I x) :
    slotFreeCurvFirstCLM (I := I) (M := M) g s x A u =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
        (slotFreeCurvSecondCLM (I := I) (M := M) g s x A u) := by
  rw [slotFreeCurvFirstCLM, LinearMap.coe_toContinuousLinearMap']
  rfl

def curvatureOperatorOnTensorFib (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) :
    Tensor0SSpace s I x →L[ℝ] Tensor0SSpace (s + 2) I x :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace s I x) := inferInstance
  letI : Module ℝ (Tensor0SSpace (s + 1) I x) := tensor0SSpaceModule (s + 1) x
  letI : Module ℝ (TangentSpace I x →L[ℝ] Tensor0SSpace (s + 1) I x) :=
    ContinuousLinearMap.module
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm
        (slotFreeCurvFirstCLM (I := I) (M := M) g s x A)
      map_add' := fun A A' => by
        have hU : slotFreeCurvFirstCLM (I := I) (M := M) g s x (A + A') =
            slotFreeCurvFirstCLM (I := I) (M := M) g s x A +
              slotFreeCurvFirstCLM (I := I) (M := M) g s x A' := by
          apply ContinuousLinearMap.ext
          intro u
          have hW : slotFreeCurvSecondCLM (I := I) (M := M) g s x (A + A') u =
              slotFreeCurvSecondCLM (I := I) (M := M) g s x A u +
                slotFreeCurvSecondCLM (I := I) (M := M) g s x A' u := by
            apply ContinuousLinearMap.ext
            intro w
            rw [add_apply, slotFreeCurvSecondCLM_apply, slotFreeCurvSecondCLM_apply,
              slotFreeCurvSecondCLM_apply]
            exact (curvatureTensorActionFib (I := I) (M := M) g s x u w).map_add A A'
          rw [add_apply, slotFreeCurvFirstCLM_apply, slotFreeCurvFirstCLM_apply,
            slotFreeCurvFirstCLM_apply, hW]
          exact ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm).map_add _ _
        rw [hU]
        exact ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm).map_add _ _
      map_smul' := fun c A => by
        have hU : slotFreeCurvFirstCLM (I := I) (M := M) g s x (c • A) =
            c • slotFreeCurvFirstCLM (I := I) (M := M) g s x A := by
          apply ContinuousLinearMap.ext
          intro u
          have hW : slotFreeCurvSecondCLM (I := I) (M := M) g s x (c • A) u =
              c • slotFreeCurvSecondCLM (I := I) (M := M) g s x A u := by
            apply ContinuousLinearMap.ext
            intro w
            rw [smul_apply, slotFreeCurvSecondCLM_apply, slotFreeCurvSecondCLM_apply,
              (curvatureTensorActionFib (I := I) (M := M) g s x u w).map_smul]
          rw [smul_apply, slotFreeCurvFirstCLM_apply, slotFreeCurvFirstCLM_apply,
            hW, ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm).map_smul]
        rw [hU, ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm).map_smul]
        rfl }

abbrev slotFreeCurvOpFib (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) :
    Tensor0SSpace s I x →L[ℝ] Tensor0SSpace (s + 2) I x :=
  curvatureOperatorOnTensorFib (I := I) (M := M) g s x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma slotFreeCurvOpFib_apply (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (A : Tensor0SSpace s I x) :
    curvatureOperatorOnTensorFib (I := I) (M := M) g s x A =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm
        (slotFreeCurvFirstCLM (I := I) (M := M) g s x A) := by
  rw [curvatureOperatorOnTensorFib, LinearMap.coe_toContinuousLinearMap']
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma slotFreeCurvOpFib_apply_eval (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (A : Tensor0SSpace s I x) (u w : TangentSpace I x) (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval (curvatureOperatorOnTensorFib (I := I) (M := M) g s x A)
        (Fin.cons u (Fin.cons w m)) =
      - ∑ k : Fin s, Tensor0SSpace.eval A
          (Function.update m k (riemannOp (leviCivitaConnection (I := I) g) x u w (m k))) := by
  rw [← tensor0S_curry_apply_eval (I := I) (M := M) (n := s + 1)
    (T := curvatureOperatorOnTensorFib (I := I) (M := M) g s x A) (v0 := u)
    (vs := Fin.cons w m)]
  have hcurry1 : tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x
      (curvatureOperatorOnTensorFib (I := I) (M := M) g s x A) =
      slotFreeCurvFirstCLM (I := I) (M := M) g s x A := by
    rw [slotFreeCurvOpFib_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hcurry1, slotFreeCurvFirstCLM_apply]
  rw [← tensor0S_curry_apply_eval (I := I) (M := M) (n := s)
    (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
      (slotFreeCurvSecondCLM (I := I) (M := M) g s x A u)) (v0 := w) (vs := m)]
  rw [ContinuousLinearEquiv.apply_symm_apply, slotFreeCurvSecondCLM_apply]
  exact slotCurvSumFib_apply_eval (I := I) (M := M) g s x u w A m

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem curvatureTensorActionFib_contMDiff_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Y : Cₛ^∞⟮I; Tensor0SModel s ℝ E, (fun z : M => Tensor0SSpace s I z)⟯)
    (U W : Cₛ^∞⟮I; E, (fun z : M => TangentSpace I z)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
        (E := fun z : M => Tensor0SSpace s I z) x
        (curvatureTensorActionFib (I := I) (M := M) g s x (U x) (W x) (Y x))) := by
  have hR1 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun z : M =>
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z) x
        (riemannOp (leviCivitaConnection (I := I) g) x (U x))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (riemannOp_section_contMDiff (I := I) (M := M) g) U.contMDiff
  have hR2 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) x
        (riemannOp (leviCivitaConnection (I := I) g) x (U x) (W x))) :=
    ContMDiff.clm_bundle_apply (b := id) hR1 W.contMDiff
  let T : Fin s → Cₛ^∞⟮I; Tensor0SModel s ℝ E, (fun z : M => Tensor0SSpace s I z)⟯ :=
    fun k =>
      { toFun := fun x : M => SlotSubstitution.slotInsertEndoFib (I := I) (M := M) s k x
          (riemannOp (leviCivitaConnection (I := I) g) x (U x) (W x)) (Y x)
        contMDiff_toFun := ContMDiff.clm_bundle_apply (b := id)
          (slotInsertEndoFib_contMDiff (I := I) (M := M) g s k
            (fun x => riemannOp (leviCivitaConnection (I := I) g) x (U x) (W x)) hR2)
          Y.contMDiff }
  refine (-(∑ k : Fin s, T k) :
    Cₛ^∞⟮I; Tensor0SModel s ℝ E, (fun z : M => Tensor0SSpace s I z)⟯).contMDiff.congr ?_
  intro x
  apply congrArg (TotalSpace.mk' (Tensor0SModel s ℝ E)
    (E := fun z : M => Tensor0SSpace s I z) x)
  rw [ContMDiffSection.coe_neg, Pi.neg_apply, ContMDiffSection.finset_sum_apply,
    curvatureTensorActionFib, neg_apply, sum_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem slotFreeCurvWCLM_contMDiff
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Y : Cₛ^∞⟮I; Tensor0SModel s ℝ E, (fun z : M => Tensor0SSpace s I z)⟯)
    (U : Cₛ^∞⟮I; E, (fun z : M => TangentSpace I z)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SSpace s I z) x
        (slotFreeCurvSecondCLM (I := I) (M := M) g s x (Y x) (U x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := E) (V₁ := fun z : M => TangentSpace I z)
    (F₂ := Tensor0SModel s ℝ E) (V₂ := fun z : M => Tensor0SSpace s I z)
    (φ := fun x => slotFreeCurvSecondCLM (I := I) (M := M) g s x (Y x) (U x))
  intro W
  refine (curvatureTensorActionFib_contMDiff_apply (I := I) (M := M) g s Y U W).congr ?_
  intro x
  exact congrArg (TotalSpace.mk' (Tensor0SModel s ℝ E)
    (E := fun z : M => Tensor0SSpace s I z) x)
    (slotFreeCurvSecondCLM_apply (I := I) (M := M) g s x (Y x) (U x) (W x)).symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem slotFreeCurvUCLM_contMDiff
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Y : Cₛ^∞⟮I; Tensor0SModel s ℝ E, (fun z : M => Tensor0SSpace s I z)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel (s + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SSpace (s + 1) I z) x
        (slotFreeCurvFirstCLM (I := I) (M := M) g s x (Y x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := E) (V₁ := fun z : M => TangentSpace I z)
    (F₂ := Tensor0SModel (s + 1) ℝ E) (V₂ := fun z : M => Tensor0SSpace (s + 1) I z)
    (φ := fun x => slotFreeCurvFirstCLM (I := I) (M := M) g s x (Y x))
  intro U
  refine (OperatorField.Defs.Spectral.contMDiff_uncurriedSection_of_contMDiff_homSection (I := I) (M := M)
    (fun x : M => slotFreeCurvSecondCLM (I := I) (M := M) g s x (Y x) (U x))
    (slotFreeCurvWCLM_contMDiff (I := I) (M := M) g s Y U)).congr ?_
  intro x
  exact congrArg (TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
    (E := fun z : M => Tensor0SSpace (s + 1) I z) x)
    (slotFreeCurvFirstCLM_apply (I := I) (M := M) g s x (Y x) (U x)).symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem slotFreeCurvOpFib_contMDiff (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel s (s + 2) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel s (s + 2) ℝ E)
        (E := fun z : M => TensorRSSpace s (s + 2) I z) x
        (TensorRSSpace.ofCLM (curvatureOperatorOnTensorFib (I := I) (M := M) g s x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel s ℝ E) (V₁ := fun z : M => Tensor0SSpace s I z)
    (F₂ := Tensor0SModel (s + 2) ℝ E) (V₂ := fun z : M => Tensor0SSpace (s + 2) I z)
    (φ := fun x => curvatureOperatorOnTensorFib (I := I) (M := M) g s x)
  intro Y
  refine (OperatorField.Defs.Spectral.contMDiff_uncurriedSection_of_contMDiff_homSection (I := I) (M := M)
    (fun x : M => slotFreeCurvFirstCLM (I := I) (M := M) g s x (Y x))
    (slotFreeCurvUCLM_contMDiff (I := I) (M := M) g s Y)).congr ?_
  intro x
  exact congrArg (TotalSpace.mk' (Tensor0SModel (s + 2) ℝ E)
    (E := fun z : M => Tensor0SSpace (s + 2) I z) x)
    (slotFreeCurvOpFib_apply (I := I) (M := M) g s x (Y x)).symm

def curvatureOperatorOnTensorHomFib (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) :
    TensorRSSpace 0 s I x →L[ℝ] TensorRSSpace 0 (s + 2) I x :=
  haveI : FiniteDimensional ℝ (TensorRSSpace 0 s I x) :=
    inferInstanceAs (FiniteDimensional ℝ (Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x))
  haveI : T2Space (TensorRSSpace 0 s I x) :=
    inferInstanceAs (T2Space (Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x))
  LinearMap.toContinuousLinearMap
    { toFun := fun T => (curvatureOperatorOnTensorFib (I := I) (M := M) g s x).comp
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T)
      map_add' := fun T T' => by
        rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T + T') =
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T) +
              (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T') from rfl,
          ContinuousLinearMap.comp_add]
      map_smul' := fun c T => by
        rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from c • T) =
            c • (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T) from rfl,
          ContinuousLinearMap.comp_smul]
        rfl }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma slotFreeCurvHomFib_apply (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (T : TensorRSSpace 0 s I x) :
    curvatureOperatorOnTensorHomFib (I := I) (M := M) g s x T =
      (curvatureOperatorOnTensorFib (I := I) (M := M) g s x).comp
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T) := by
  have : FiniteDimensional ℝ (TensorRSSpace 0 s I x) :=
    inferInstanceAs (FiniteDimensional ℝ (Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x))
  have : T2Space (TensorRSSpace 0 s I x) :=
    inferInstanceAs (T2Space (Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x))
  rw [curvatureOperatorOnTensorHomFib, LinearMap.coe_toContinuousLinearMap']
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem slotFreeCurvHomFib_contMDiff (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E →L[ℝ] TensorRSModel 0 (s + 2) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E →L[ℝ] TensorRSModel 0 (s + 2) ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z →L[ℝ] TensorRSSpace 0 (s + 2) I z) x
        (curvatureOperatorOnTensorHomFib (I := I) (M := M) g s x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := TensorRSModel 0 s ℝ E) (V₁ := fun z : M => TensorRSSpace 0 s I z)
    (F₂ := TensorRSModel 0 (s + 2) ℝ E) (V₂ := fun z : M => TensorRSSpace 0 (s + 2) I z)
    (φ := fun x => curvatureOperatorOnTensorHomFib (I := I) (M := M) g s x)
  intro Z
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 0 ℝ E) (V₁ := fun z : M => Tensor0SSpace 0 I z)
    (F₂ := Tensor0SModel (s + 2) ℝ E) (V₂ := fun z : M => Tensor0SSpace (s + 2) I z)
    (φ := fun x => (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
      curvatureOperatorOnTensorHomFib (I := I) (M := M) g s x (Z x)))
  intro ζ
  have hZζ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
        (E := fun z : M => Tensor0SSpace s I z) x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Z x) (ζ x))) :=
    ContMDiff.clm_bundle_apply (b := id) Z.contMDiff ζ.contMDiff
  have happ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 2) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel (s + 2) ℝ E)
        (E := fun z : M => Tensor0SSpace (s + 2) I z) x
        (curvatureOperatorOnTensorFib (I := I) (M := M) g s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Z x) (ζ x)))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (slotFreeCurvOpFib_contMDiff (I := I) (M := M) g s) hZζ
  refine happ.congr ?_
  intro x
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
      curvatureOperatorOnTensorHomFib (I := I) (M := M) g s x (Z x)) (ζ x) =
    curvatureOperatorOnTensorFib (I := I) (M := M) g s x
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Z x) (ζ x)) from by
    rw [slotFreeCurvHomFib_apply, ContinuousLinearMap.comp_apply]]

def curvatureOperatorOnTensorHomField (g : SmoothRiemannianMetric I M) (s : ℕ) :
    Operator.TensorHom.HomTensorRSField (E := E) (M := M) 0 s (s + 2) I where
  toFun := fun x : M => curvatureOperatorOnTensorHomFib (I := I) (M := M) g s x
  contMDiff_toFun := slotFreeCurvHomFib_contMDiff (I := I) (M := M) g s

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] lemma slotFreeCurvHomField_apply (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) :
    (show TensorRSSpace 0 s I x →L[ℝ] TensorRSSpace 0 (s + 2) I x from
        curvatureOperatorOnTensorHomField (I := I) (M := M) g s x) =
      curvatureOperatorOnTensorHomFib (I := I) (M := M) g s x := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_slotFreeCurvOpField_baseSlot_eval (g : SmoothRiemannianMetric I M) :
    ∃ Θ : ∀ s : ℕ, Operator.TensorHom.HomTensorRSField (E := E) (M := M) 0 s (s + 2) I,
      ∀ (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M) (u w : TangentSpace I x)
        (m : Fin s → TangentSpace I x),
        Tensor0SSpace.eval ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
            (Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 s (s + 2) (Θ s) S).toSection x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
          (Fin.cons u (Fin.cons w m)) =
        - ∑ k : Fin s, Tensor0SSpace.eval
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
              S.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
          (Function.update m k (riemannOp (leviCivitaConnection (I := I) g) x u w (m k))) := by
  refine ⟨fun s => curvatureOperatorOnTensorHomField (I := I) (M := M) g s, fun s S x u w m => ?_⟩
  have hval : (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
      (Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 s (s + 2)
        (curvatureOperatorOnTensorHomField (I := I) (M := M) g s) S).toSection x)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      curvatureOperatorOnTensorFib (I := I) (M := M) g s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from S.toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) := by
    rw [show (Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 s (s + 2)
        (curvatureOperatorOnTensorHomField (I := I) (M := M) g s) S).toSection x =
      (show TensorRSSpace 0 s I x →L[ℝ] TensorRSSpace 0 (s + 2) I x from
        curvatureOperatorOnTensorHomField (I := I) (M := M) g s x) (S.toSection x) from
      Operator.TensorHom.homTensorRSFieldApply_toSection (I := I) (M := M) g 0 s (s + 2)
        (curvatureOperatorOnTensorHomField (I := I) (M := M) g s) S x]
    rw [slotFreeCurvHomField_apply, slotFreeCurvHomFib_apply]
    rfl
  rw [hval, slotFreeCurvOpFib_apply_eval (I := I) (M := M) g s x _ u w m]

end Curvature
end Geometry
end DifferentialGeometry

end
