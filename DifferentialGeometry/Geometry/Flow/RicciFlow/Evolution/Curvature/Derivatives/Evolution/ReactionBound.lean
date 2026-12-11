module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.SecondTermBound
public import DifferentialGeometry.Geometry.Operator.Gradient.CotangentSharpSmoothness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.FrozenSlot
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.ComponentBounds
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Curvature.Bounds.Reaction
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section

open DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S
open DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Coordinates.Frame

open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem rmFrozenSlot_chartBasis_contMDiffOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (α : M) (j : Fin (Module.finrank Real E)) :
    ContMDiffOn I 𝓘(Real) ∞
      (fun b : M =>
        rmFrozenSlotField (I := I) S t q Y b
          (fun _ : Fin 1 => chartBasisVecFiber (I := I) α j b))
      (chartAt H α).source := by
  have hval : ∀ b : M,
      rmFrozenSlotField (I := I) S t q Y b
          (fun _ : Fin 1 => chartBasisVecFiber (I := I) α j b) =
        (tensor0SFieldOneFormAtSlot (I := I) (M := M) (S.rm04 t) q Y) b
          (fun _ : Fin 1 => chartBasisVecFiber (I := I) α j b) := by
    intro b; rfl
  simp only [hval]
  intro x₀ hx₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hv_at :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
        (fun b : M =>
          TotalSpace.mk' E (E := fun y : M => TangentSpace I y) b
            (chartBasisVecFiber (I := I) α j b)) x₀ :=
    (chartBasisVec_contMDiffOn (I := I) α j).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds
        (by
          rw [trivializationAt_baseSet_eq_chartAt_source (I := I) (M := M)]
          exact hx₀))
  have h_eval := DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.contMDiffAt_section_apply
    (𝕜 := Real) (I := I) (M := M) (n := 1) (x₀ := x₀)
    (T := fun b : M => (tensor0SFieldOneFormAtSlot (I := I) (M := M) (S.rm04 t) q Y) b)
    ((tensor0SFieldOneFormAtSlot (I := I) (M := M) (S.rm04 t) q Y).contMDiff x₀)
    (v := fun _ : Fin 1 => fun b : M => chartBasisVecFiber (I := I) α j b)
    (fun _ => hv_at)
  change ContMDiffAt I 𝓘(Real, Real) ∞
    (fun b : M =>
      ((tensor0SFieldOneFormAtSlot (I := I) (M := M) (S.rm04 t) q Y) b).toModel
        (fun _ : Fin 1 => chartBasisVecFiber (I := I) α j b)) x₀
  exact h_eval

omit [Module.Finite ℝ E] in
omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem rmFrozenSlotSharp_mdiffAt
    [FiniteDimensional Real E]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x : M) :
    MDiffAt
      (T% (fun y : M =>
        cotangentSharp (I := I) (S.metric t) y
          (rmFrozenSlotField (I := I) S t q Y y))) x :=
  cotangentSharp_gen_mdiffAt (I := I) (S.metric t)
    (β := fun y : M => rmFrozenSlotField (I := I) S t q Y y)
    (fun α j => rmFrozenSlot_chartBasis_contMDiffOn (I := I) S t q Y α j) x

def rmFrozenSlotSharpSection
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
  ContMDiffSection.mk
    (fun y : M =>
      cotangentSharp (I := I) (S.metric t) y
        (rmFrozenSlotField (I := I) S t q Y y))
    (cotangentSharp_gen_contMDiff_total (I := I) (S.metric t)
      (β := fun y : M => rmFrozenSlotField (I := I) S t q Y y)
      (fun α j => rmFrozenSlot_chartBasis_contMDiffOn (I := I) S t q Y α j))

omit [Module.Finite ℝ E] in
omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] theorem rmFrozenSlotSharpSection_apply [FiniteDimensional Real E]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (y : M) :
    rmFrozenSlotSharpSection (I := I) S t q Y y =
      cotangentSharp (I := I) (S.metric t) y
        (rmFrozenSlotField (I := I) S t q Y y) :=
  rfl

def rmRaiseSlotSections
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (q : Fin 4)
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
  ![Vb, Vc, Vm q, rmFrozenSlotSharpSection (I := I) S t q Vm]

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem rmRaise_summand_covDeriv
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x₀ : M) (q : Fin 4)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (hVb : ((S.connection (t : Real) (fun p : M => Vb p) x₀) (X x₀)) = 0)
    (hVc : ((S.connection (t : Real) (fun p : M => Vc p) x₀) (X x₀)) = 0)
    (hVm : ∀ i : Fin 4,
      ((S.connection (t : Real) (fun p : M => Vm i p) x₀) (X x₀)) = 0) :
    mvfderiv (I := I)
        (fun y : M =>
          S.rm04 (t : Real) y
            (vec4 (I := I) (Vb y) (Vc y) (Vm q y)
              (cotangentSharp (I := I) (S.metric (t : Real)) y
                (rmFrozenSlotField (I := I) S (t : Real) q Vm y))))
        x₀ (X x₀) =
      nablaRm04Field (I := I) S (t : Real) x₀
          (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
            (cotangentSharp (I := I) (S.metric (t : Real)) x₀
              (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀))) +
        S.rm04 (t : Real) x₀
          (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
            (cotangentSharp (I := I) (S.metric (t : Real)) x₀
              (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀)))) := by
  classical
  set cov := S.connection (t : Real) with hcov_def
  set W : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    rmRaiseSlotSections (I := I) S (t : Real) q Vb Vc Vm with hW_def
  have hW0 : W 0 = Vb := rfl
  have hW1 : W 1 = Vc := rfl
  have hW2 : W 2 = Vm q := rfl
  have hW3 : W 3 = rmFrozenSlotSharpSection (I := I) S (t : Real) q Vm := rfl
  have heval :=
    (nablaRm04Field_realizes (I := I) S (t : Real)).eval_smooth_slots X W x₀
  have hscalar :
      (fun y : M => S.rm04 (t : Real) y (fun a : Fin 4 => W a y)) =
        fun y : M =>
          S.rm04 (t : Real) y
            (vec4 (I := I) (Vb y) (Vc y) (Vm q y)
              (cotangentSharp (I := I) (S.metric (t : Real)) y
                (rmFrozenSlotField (I := I) S (t : Real) q Vm y))) := by
    funext y
    congr 1
    funext a
    fin_cases a <;>
      simp [hW_def, rmRaiseSlotSections, vec4, rmFrozenSlotSharpSection_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcons :
      (Fin.cons (X x₀) (fun a : Fin 4 => W a x₀) : Fin 5 → TangentSpace I x₀) =
        vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
          (cotangentSharp (I := I) (S.metric (t : Real)) x₀
            (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀)) := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rfl
    · rw [Fin.cons_succ]
      fin_cases j <;>
        simp [hW_def, rmRaiseSlotSections, vec5, rmFrozenSlotSharpSection_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcorr :
      (∑ a : Fin 4,
          S.rm04 (t : Real) x₀
            (Function.update (fun b : Fin 4 => W b x₀) a
              ((cov (fun p : M => W a p) x₀) (X x₀)))) =
        S.rm04 (t : Real) x₀
          (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
            (cotangentSharp (I := I) (S.metric (t : Real)) x₀
              (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀)))) := by
    rw [Fin.sum_univ_four]
    have hc0 : (cov (fun p : M => W 0 p) x₀) (X x₀) = 0 := by rw [hW0]; exact hVb
    have hc1 : (cov (fun p : M => W 1 p) x₀) (X x₀) = 0 := by rw [hW1]; exact hVc
    have hc2 : (cov (fun p : M => W 2 p) x₀) (X x₀) = 0 := by rw [hW2]; exact hVm q
    have hc3 :
        (cov (fun p : M => W 3 p) x₀) (X x₀) =
          cotangentSharp (I := I) (S.metric (t : Real)) x₀
            (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
              (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀)) := by
      have hsharp :=
        DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Calculus.cotangentSharp_cov_eq_sharp_curry_of_mdiffAt (I := I)
          cov (S.metric (t : Real))
          (DifferentialGeometry.Geometry.Metric.Family.solution_isMetricCompatible (I := I) S (t : Real))
          (rmFrozenSlotField (I := I) S (t : Real) q Vm)
          (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm)
          (nablaRmFrozenSlotField_realizes (I := I) S (t : Real) q Vm)
          X x₀
          (rmFrozenSlotSharp_mdiffAt (I := I) S (t : Real) q Vm x₀)
      rw [hW3]
      simpa [rmFrozenSlotSharpSection_apply] using hsharp
    rw [hc0, hc1, hc2, hc3]
    rw [show
        S.rm04 (t : Real) x₀
            (Function.update (fun b : Fin 4 => W b x₀) 0 (0 : TangentSpace I x₀)) = 0 from
      (S.rm04 (t : Real) x₀).map_update_zero _ 0]
    rw [show
        S.rm04 (t : Real) x₀
            (Function.update (fun b : Fin 4 => W b x₀) 1 (0 : TangentSpace I x₀)) = 0 from
      (S.rm04 (t : Real) x₀).map_update_zero _ 1]
    rw [show
        S.rm04 (t : Real) x₀
            (Function.update (fun b : Fin 4 => W b x₀) 2 (0 : TangentSpace I x₀)) = 0 from
      (S.rm04 (t : Real) x₀).map_update_zero _ 2]
    simp only [zero_add, add_zero]
    congr 1
    funext b
    fin_cases b <;>
      simp [hW_def, rmRaiseSlotSections, vec4, Function.update]
  rw [← hscalar]
  rw [hcons] at heval
  rw [hcorr] at heval
  linarith [heval]

def nabla2SlotSections
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    Fin 6 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
  Fin.cons Vb (Fin.cons Vc Vm)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem nabla2SlotSections_apply
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) (y : M) :
    (fun a : Fin 6 => nabla2SlotSections (I := I) Vb Vc Vm a y) =
      metricTraceInput (I := I) (Vb y) (Vc y)
        (fun i : Fin 4 => Vm i y) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · rfl

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nabla3_antisym_eq_covDeriv_curvatureAction_covConst
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (hVb : ((S.connection (t : Real) (fun p : M => Vb p) x₀) (X x₀)) = 0)
    (hVc : ((S.connection (t : Real) (fun p : M => Vc p) x₀) (X x₀)) = 0)
    (hVm : ∀ i : Fin 4,
      ((S.connection (t : Real) (fun p : M => Vm i p) x₀) (X x₀)) = 0) :
    nabla3Rm04Field (I := I) S (t : Real) x₀
        (Fin.cons (X x₀)
          (metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin 4 => Vm i x₀))) -
      nabla3Rm04Field (I := I) S (t : Real) x₀
        (Fin.cons (X x₀)
          (metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin 4 => Vm i x₀))) =
      mvfderiv (I := I)
        (fun y : M =>
          curvatureAction0SAt (I := I) (S.rm13 (t : Real))
            (S.rm04 (t : Real) y) (Vb y) (Vc y) (fun i : Fin 4 => Vm i y))
        x₀ (X x₀) := by
  classical
  set cov := S.connection (t : Real) with hcov_def
  set Wbc := nabla2SlotSections (I := I) Vb Vc Vm with hWbc_def
  set Wcb := nabla2SlotSections (I := I) Vc Vb Vm with hWcb_def
  have hWbc_cov : ∀ a : Fin 6, (cov (fun p : M => Wbc a p) x₀) (X x₀) = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa [hWbc_def, nabla2SlotSections] using hVb
    · refine Fin.cases ?_ (fun k => ?_) j
      · simpa [hWbc_def, nabla2SlotSections] using hVc
      · simpa [hWbc_def, nabla2SlotSections] using hVm k
  have hWcb_cov : ∀ a : Fin 6, (cov (fun p : M => Wcb a p) x₀) (X x₀) = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa [hWcb_def, nabla2SlotSections] using hVc
    · refine Fin.cases ?_ (fun k => ?_) j
      · simpa [hWcb_def, nabla2SlotSections] using hVb
      · simpa [hWcb_def, nabla2SlotSections] using hVm k
  have hbc :=
    (nabla3Rm04Field_realizes (I := I) S (t : Real)).eval_smooth_slots X Wbc x₀
  have hcb :=
    (nabla3Rm04Field_realizes (I := I) S (t : Real)).eval_smooth_slots X Wcb x₀
  have hbc_correction :
      (∑ a : Fin 6,
          nabla2Rm04Field (I := I) S (t : Real) x₀
            (Function.update (fun b : Fin 6 => Wbc b x₀) a
              ((cov (fun p : M => Wbc a p) x₀) (X x₀)))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hWbc_cov a]
    exact (nabla2Rm04Field (I := I) S (t : Real) x₀).map_update_zero _ a
  have hcb_correction :
      (∑ a : Fin 6,
          nabla2Rm04Field (I := I) S (t : Real) x₀
            (Function.update (fun b : Fin 6 => Wcb b x₀) a
              ((cov (fun p : M => Wcb a p) x₀) (X x₀)))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hWcb_cov a]
    exact (nabla2Rm04Field (I := I) S (t : Real) x₀).map_update_zero _ a
  have hWbc_x : (fun a : Fin 6 => Wbc a x₀) =
      metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin 4 => Vm i x₀) :=
    nabla2SlotSections_apply (I := I) Vb Vc Vm x₀
  have hWcb_x : (fun a : Fin 6 => Wcb a x₀) =
      metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin 4 => Vm i x₀) :=
    nabla2SlotSections_apply (I := I) Vc Vb Vm x₀
  rw [hbc_correction, sub_zero] at hbc
  rw [hcb_correction, sub_zero] at hcb
  rw [hWbc_x] at hbc
  rw [hWcb_x] at hcb
  rw [hbc, hcb]
  have hmdiff_bc :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M =>
          nabla2Rm04Field (I := I) S (t : Real) p (fun a : Fin 6 => Wbc a p)) x₀ :=
    (TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (nabla2Rm04Field (I := I) S (t : Real)) Wbc x₀).mdifferentiableAt (by simp)
  have hmdiff_cb :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M =>
          nabla2Rm04Field (I := I) S (t : Real) p (fun a : Fin 6 => Wcb a p)) x₀ :=
    (TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (nabla2Rm04Field (I := I) S (t : Real)) Wcb x₀).mdifferentiableAt (by simp)
  rw [← mvfderiv_sub_at (I := I) (X x₀) hmdiff_bc hmdiff_cb]
  have hfield :
      (fun y : M =>
          nabla2Rm04Field (I := I) S (t : Real) y (fun a : Fin 6 => Wbc a y) -
            nabla2Rm04Field (I := I) S (t : Real) y (fun a : Fin 6 => Wcb a y)) =
        fun y : M =>
          curvatureAction0SAt (I := I) (S.rm13 (t : Real))
            (S.rm04 (t : Real) y) (Vb y) (Vc y) (fun i : Fin 4 => Vm i y) := by
    funext y
    rw [nabla2SlotSections_apply (I := I) Vb Vc Vm y,
      nabla2SlotSections_apply (I := I) Vc Vb Vm y]
    exact ricciIdentityAt (I := I) S t y
      (Vb y) (Vc y) (fun i : Fin 4 => Vm i y)
  rw [hfield]

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem nabla3Rm04Field_antisym_eq_sum_nablaRm04_metricRm04
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (hVb : ((S.connection (t : Real) (fun p : M => Vb p) x₀) (X x₀)) = 0)
    (hVc : ((S.connection (t : Real) (fun p : M => Vc p) x₀) (X x₀)) = 0)
    (hVm : ∀ i : Fin 4,
      ((S.connection (t : Real) (fun p : M => Vm i p) x₀) (X x₀)) = 0) :
    nabla3Rm04Field (I := I) S (t : Real) x₀
        (Fin.cons (X x₀)
          (metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin 4 => Vm i x₀))) -
      nabla3Rm04Field (I := I) S (t : Real) x₀
        (Fin.cons (X x₀)
          (metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin 4 => Vm i x₀))) =
      -∑ q : Fin 4,
        (nablaRm04Field (I := I) S (t : Real) x₀
            (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) (S.metric (t : Real)) x₀
                (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀))) +
          S.rm04 (t : Real) x₀
            (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) (S.metric (t : Real)) x₀
                (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                  (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀))))) := by
  classical
  rw [nabla3_antisym_eq_covDeriv_curvatureAction_covConst (I := I) S t x₀
    X Vb Vc Vm hVb hVc hVm]
  have hKfield :
      (fun y : M =>
          curvatureAction0SAt (I := I) (S.rm13 (t : Real))
            (S.rm04 (t : Real) y) (Vb y) (Vc y) (fun i : Fin 4 => Vm i y)) =
        fun y : M =>
          -∑ q : Fin 4,
            S.rm04 (t : Real) y
              (vec4 (I := I) (Vb y) (Vc y) (Vm q y)
                (cotangentSharp (I := I) (S.metric (t : Real)) y
                  (rmFrozenSlotField (I := I) S (t : Real) q Vm y))) := by
    funext y
    rw [curvatureAction0SAt_eq_neg_sum_riemann04_raise (I := I) (S.metric (t : Real))
      (S.rm13 (t : Real)) (S.rm04 (t : Real) y)
      (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04LowersRm13At (I := I) S (t : Real) y)
      (S.rm04 (t : Real) y) (Vb y) (Vc y) (fun i : Fin 4 => Vm i y)]
    rfl
  rw [hKfield]
  set g : Fin 4 → M → Real := fun q y =>
    S.rm04 (t : Real) y
      (vec4 (I := I) (Vb y) (Vc y) (Vm q y)
        (cotangentSharp (I := I) (S.metric (t : Real)) y
          (rmFrozenSlotField (I := I) S (t : Real) q Vm y))) with hg_def
  have hmdiff_q : ∀ q : Fin 4,
      MDifferentiableAt I 𝓘(Real, Real) (g q) x₀ := by
    intro q
    have h := (TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (S.rm04 (t : Real))
      (rmRaiseSlotSections (I := I) S (t : Real) q Vb Vc Vm) x₀).mdifferentiableAt (by simp)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards with y
    rw [hg_def]
    dsimp only
    congr 1
    funext a
    fin_cases a <;>
      simp [rmRaiseSlotSections, vec4, rmFrozenSlotSharpSection_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
  have hstep3 :
      mvfderiv (I := I) (fun y : M => -∑ q : Fin 4, g q y) x₀ (X x₀) =
        -∑ q : Fin 4, mvfderiv (I := I) (g q) x₀ (X x₀) := by
    have hsumfun : (fun y : M => ∑ q : Fin 4, g q y) =
        (Finset.univ : Finset (Fin 4)).sum g := by
      funext y; simp [Finset.sum_apply]
    have hneg :
        mvfderiv (I := I) (fun y : M => -∑ q : Fin 4, g q y) x₀ (X x₀) =
          -mvfderiv (I := I) (fun y : M => ∑ q : Fin 4, g q y) x₀ (X x₀) :=
      mvfderiv_neg_at (I := I) (f := fun y : M => ∑ q : Fin 4, g q y) (X x₀)
    rw [hneg, hsumfun]
    rw [DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.mvfderiv_finset_sum_real (I := I)
      (t := (Finset.univ : Finset (Fin 4))) g (X x₀) (fun q _ => hmdiff_q q)]
  rw [hstep3]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hg_def]
  exact rmRaise_summand_covDeriv (I := I) S t x₀ q X Vb Vc Vm hVb hVc (fun i => hVm i)

section T1Bound

variable {n : ℕ}

end T1Bound

section SolutionT1Bound

variable {n : ℕ}

open DifferentialGeometry.Geometry.Connection.TensorNabla in
omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem abs_nablaLapComm_T1_covConst_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (horth : ∀ i j : Fin n,
      (S.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (a b c : Fin n) (m : Fin 4 → Fin n)
    (hXa : X x₀ = basis a) (hVb : Vb x₀ = basis b) (hVc : Vc x₀ = basis c)
    (hVm : ∀ i : Fin 4, Vm i x₀ = basis (m i))
    (hVbcov : ((S.connection (t : Real) (fun p : M => Vb p) x₀) (X x₀)) = 0)
    (hVccov : ((S.connection (t : Real) (fun p : M => Vc p) x₀) (X x₀)) = 0)
    (hVmcov : ∀ i : Fin 4,
      ((S.connection (t : Real) (fun p : M => Vm i p) x₀) (X x₀)) = 0) :
    |nabla3Rm04Field (I := I) S (t : Real) x₀
          (Fin.cons (X x₀)
            (metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin 4 => Vm i x₀))) -
        nabla3Rm04Field (I := I) S (t : Real) x₀
          (Fin.cons (X x₀)
            (metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin 4 => Vm i x₀)))| ≤
      (8 : Real) * (Fintype.card (Fin n) : Real) *
        (Real.sqrt (DifferentialGeometry.Geometry.TensorField.Coordinates.compNormSqMulti (fun idx : Fin 5 → Fin n =>
            nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))) *
          Real.sqrt (DifferentialGeometry.Geometry.TensorField.Coordinates.compNormSqMulti (fun idx : Fin 4 → Fin n =>
            S.rm04 (t : Real) x₀ (fun p => basis (idx p))))) := by
  classical
  set g := S.metric (t : Real) with hg_def
  set Nnab : Real := Real.sqrt (DifferentialGeometry.Geometry.TensorField.Coordinates.compNormSqMulti (fun idx : Fin 5 → Fin n =>
      nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))) with hNnab
  set NRm : Real := Real.sqrt (DifferentialGeometry.Geometry.TensorField.Coordinates.compNormSqMulti (fun idx : Fin 4 → Fin n =>
      S.rm04 (t : Real) x₀ (fun p => basis (idx p)))) with hNRm
  have hNnabnn : 0 ≤ Nnab := Real.sqrt_nonneg _
  have hNRmnn : 0 ≤ NRm := Real.sqrt_nonneg _
  have hcardnn : (0 : Real) ≤ (Fintype.card (Fin n) : Real) := by positivity
  rw [nabla3Rm04Field_antisym_eq_sum_nablaRm04_metricRm04 (I := I) S t x₀ X Vb Vc Vm
    hVbcov hVccov hVmcov]
  rw [abs_neg]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hper : ∀ q : Fin 4,
      |nablaRm04Field (I := I) S (t : Real) x₀
            (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀))) +
          S.rm04 (t : Real) x₀
            (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                  (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀))))| ≤
        (2 : Real) * (Fintype.card (Fin n) : Real) * (Nnab * NRm) := by
    intro q
    refine le_trans (abs_add_le _ _) ?_
    have hT1a :
        |nablaRm04Field (I := I) S (t : Real) x₀
            (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀)))| ≤
          (Fintype.card (Fin n) : Real) * (Nnab * NRm) := by
      have hCS :
          |nablaRm04Field (I := I) S (t : Real) x₀
              (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
                (cotangentSharp (I := I) g x₀
                  (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀)))| ≤
            (Fintype.card (Fin n) : Real) *
              (Real.sqrt (∑ e : Fin n,
                  (nablaRm04Field (I := I) S (t : Real) x₀
                    (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
                      (basis e))) ^ 2) *
                Real.sqrt (∑ e : Fin n,
                  ((rmFrozenSlotField (I := I) S (t : Real) q Vm x₀)
                    (fun _ : Fin 1 => basis e)) ^ 2)) := by
        have hbase := DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.abs_tensor_sharp_last_le (I := I) (r := 4) g basis horth
          (nablaRm04Field (I := I) S (t : Real) x₀)
          (vec4 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀))
          (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀)
        have hvec : ∀ Z : TangentSpace I x₀,
            vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀) Z =
              Fin.snoc (vec4 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)) Z := by
          intro Z; funext i; fin_cases i <;> rfl
        simpa only [hvec, Fintype.card_fin] using hbase
      refine le_trans hCS ?_
      have hf1 :
          Real.sqrt (∑ e : Fin n,
              (nablaRm04Field (I := I) S (t : Real) x₀
                (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀) (basis e))) ^ 2) ≤ Nnab := by
        rw [hNnab]
        refine Real.sqrt_le_sqrt ?_
        rw [hXa, hVb, hVc, hVm q]
        have hidx : ∀ e : Fin n,
            vec5 (I := I) (basis a) (basis b) (basis c) (basis (m q)) (basis e) =
              fun p : Fin 5 => basis ((Function.update ![a, b, c, m q, a] 4 e) p) := by
          intro e; funext p; fin_cases p <;> simp [vec5, Function.update]
        simp only [hidx]
        exact DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.sum_sq_update_le_compNormSqMulti (I := I)
          (nablaRm04Field (I := I) S (t : Real) x₀) basis ![a, b, c, m q, a] 4
      have hf2 :
          Real.sqrt (∑ e : Fin n,
              (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀
                (fun _ : Fin 1 => basis e)) ^ 2) ≤ NRm := by
        rw [hNRm]
        refine Real.sqrt_le_sqrt ?_
        have hβ : ∀ e : Fin n,
            (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀
                (fun _ : Fin 1 => basis e)) ^ 2 =
              (S.rm04 (t : Real) x₀
                (fun p : Fin 4 => basis ((Function.update m q e) p))) ^ 2 := by
          intro e
          rw [rmFrozenSlotField_apply_vec (I := I) S (t : Real) q Vm x₀ (basis e)]
          congr 2
          funext p
          by_cases hp : p = q
          · subst hp; simp [Function.update]
          · simp [Function.update, hp, hVm p]
        rw [Finset.sum_congr rfl (fun e _ => hβ e)]
        exact DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.sum_sq_update_le_compNormSqMulti (I := I)
          (S.rm04 (t : Real) x₀) basis m q
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hf1 hf2 (Real.sqrt_nonneg _) hNnabnn) hcardnn
    have hT1b :
        |S.rm04 (t : Real) x₀
            (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                  (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀))))| ≤
          (Fintype.card (Fin n) : Real) * (Nnab * NRm) := by
      have hCS :
          |S.rm04 (t : Real) x₀
              (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
                (cotangentSharp (I := I) g x₀
                  (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                    (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀)
                    (X x₀))))| ≤
            (Fintype.card (Fin n) : Real) *
              (Real.sqrt (∑ e : Fin n,
                  (S.rm04 (t : Real) x₀
                    (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
                      (basis e))) ^ 2) *
                Real.sqrt (∑ e : Fin n,
                  ((DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                    (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀)
                    (X x₀)) (fun _ : Fin 1 => basis e)) ^ 2)) := by
        have hbase := DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.abs_tensor_sharp_last_le (I := I) (r := 3) g basis horth
          (S.rm04 (t : Real) x₀)
          (vec3 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀))
          (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
            (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀))
        have hvec : ∀ Z : TangentSpace I x₀,
            vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀) Z =
              Fin.snoc (vec3 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)) Z := by
          intro Z; funext i; fin_cases i <;> rfl
        simpa only [hvec, Fintype.card_fin] using hbase
      refine le_trans hCS ?_
      have hf1 :
          Real.sqrt (∑ e : Fin n,
              (S.rm04 (t : Real) x₀
                (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀) (basis e))) ^ 2) ≤ NRm := by
        rw [hNRm]
        refine Real.sqrt_le_sqrt ?_
        rw [hVb, hVc, hVm q]
        have hidx : ∀ e : Fin n,
            vec4 (I := I) (basis b) (basis c) (basis (m q)) (basis e) =
              fun p : Fin 4 => basis ((Function.update ![b, c, m q, b] 3 e) p) := by
          intro e; funext p; fin_cases p <;> simp [vec4, Function.update]
        simp only [hidx]
        exact DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.sum_sq_update_le_compNormSqMulti (I := I)
          (S.rm04 (t : Real) x₀) basis ![b, c, m q, b] 3
      have hf2 :
          Real.sqrt (∑ e : Fin n,
              (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀)
                (fun _ : Fin 1 => basis e)) ^ 2) ≤ Nnab := by
        have hcomb : ∀ e : Fin n,
            (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀)
                (fun _ : Fin 1 => basis e)) ^ 2 =
              (nablaRm04Field (I := I) S (t : Real) x₀
                (fun p : Fin 5 =>
                  basis ((Function.update (Fin.cons a m : Fin 5 → Fin n) q.succ e) p))) ^ 2 := by
          intro e
          rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons]
          have hcons2 :
              (Fin.cons (X x₀) (fun _ : Fin 1 => basis e) : Fin 2 → TangentSpace I x₀) =
                vec2 (I := I) (X x₀) (basis e) := by
            funext p; fin_cases p <;> rfl
          rw [hcons2, nablaRmFrozenSlot_eval (I := I) S t q X Vm x₀
            (fun i _ => hVmcov i) (basis e)]
          have htuple :
              (Fin.cons (X x₀)
                  (Function.update (fun i : Fin 4 => Vm i x₀) q (basis e)) :
                    Fin 5 → TangentSpace I x₀) =
                fun p : Fin 5 =>
                  basis ((Function.update (Fin.cons a m : Fin 5 → Fin n) q.succ e) p) := by
            funext p
            refine Fin.cases ?_ (fun j => ?_) p
            · simp only [Fin.cons_zero]
              rw [Function.update_of_ne (Fin.succ_ne_zero q).symm, Fin.cons_zero, hXa]
            · simp only [Fin.cons_succ]
              by_cases hj : j = q
              · subst hj; rw [Function.update_self, Function.update_self]
              · rw [Function.update_of_ne hj,
                  Function.update_of_ne (fun h => hj (Fin.succ_injective _ h)),
                  Fin.cons_succ, hVm j]
          rw [htuple]
        rw [hNnab]
        refine Real.sqrt_le_sqrt ?_
        rw [Finset.sum_congr rfl (fun e (_ : e ∈ (Finset.univ : Finset (Fin n))) => hcomb e)]
        exact DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.sum_sq_update_le_compNormSqMulti (I := I)
          (nablaRm04Field (I := I) S (t : Real) x₀) basis (Fin.cons a m) q.succ
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hf1 hf2 (Real.sqrt_nonneg _) hNRmnn) hcardnn) ?_
      rw [mul_comm NRm Nnab]
    calc
      |nablaRm04Field (I := I) S (t : Real) x₀
            (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀)))| +
          |S.rm04 (t : Real) x₀
            (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                  (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀))))|
          ≤ (Fintype.card (Fin n) : Real) * (Nnab * NRm) +
              (Fintype.card (Fin n) : Real) * (Nnab * NRm) := add_le_add hT1a hT1b
      _ = (2 : Real) * (Fintype.card (Fin n) : Real) * (Nnab * NRm) := by ring
  refine le_trans (Finset.sum_le_sum fun q _ => hper q) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring_nf
  rfl

open DifferentialGeometry.Geometry.Connection.TensorNabla in
omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem abs_nablaLapComm_T1_orthoBasis_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (frame : Fin n → (x : M) → TangentSpace I x)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (hframe : ∀ i : Fin n, frame i x₀ = basis i)
    (horth : ∀ i j : Fin n,
      (S.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b c : Fin n) (m : Fin 4 → Fin n) :
    |nabla3Rm04Field (I := I) S (t : Real) x₀
          (nabla3FrameTupleF (I := I) frame x₀ a b c m) -
        nabla3Rm04Field (I := I) S (t : Real) x₀
          (nabla3FrameTupleF (I := I) frame x₀ a c b m)| ≤
      (8 : Real) * (Fintype.card (Fin n) : Real) *
        (Real.sqrt (DifferentialGeometry.Geometry.TensorField.Coordinates.compNormSqMulti (fun idx : Fin 5 → Fin n =>
            nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))) *
          Real.sqrt (DifferentialGeometry.Geometry.TensorField.Coordinates.compNormSqMulti (fun idx : Fin 4 → Fin n =>
            S.rm04 (t : Real) x₀ (fun p => basis (idx p))))) := by
  classical
  obtain ⟨Xa, hXa, _⟩ := exists_cov_zero_at_apply (I := I)
    (S.connection (t : Real)) x₀ (basis a)
  obtain ⟨Vb, hVb, hVbcov⟩ := exists_cov_zero_at_apply (I := I)
    (S.connection (t : Real)) x₀ (basis b)
  obtain ⟨Vc, hVc, hVccov⟩ := exists_cov_zero_at_apply (I := I)
    (S.connection (t : Real)) x₀ (basis c)
  choose Vm hVm hVmcov using fun i : Fin 4 =>
    exists_cov_zero_at_apply (I := I)
      (S.connection (t : Real)) x₀ (basis (m i))
  have hmtail : frameTuple (I := I) frame x₀ m = (fun i : Fin 4 => Vm i x₀) := by
    funext i
    change frame (m i) x₀ = Vm i x₀
    rw [hframe (m i), hVm i]
  have htuple_a :
      nabla3FrameTupleF (I := I) frame x₀ a b c m =
        Fin.cons (Xa x₀)
          (metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin 4 => Vm i x₀)) := by
    simp only [nabla3FrameTupleF, nabla3InnerSlotsF]
    rw [hframe a, hframe b, hframe c, hXa, hVb, hVc, hmtail]
    rfl
  have htuple_acb :
      nabla3FrameTupleF (I := I) frame x₀ a c b m =
        Fin.cons (Xa x₀)
          (metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin 4 => Vm i x₀)) := by
    simp only [nabla3FrameTupleF, nabla3InnerSlotsF]
    rw [hframe a, hframe c, hframe b, hXa, hVc, hVb, hmtail]
    rfl
  rw [htuple_a, htuple_acb]
  exact abs_nablaLapComm_T1_covConst_le (I := I) S t x₀ basis horth Xa Vb Vc Vm
    a b c m hXa hVb hVc hVm
    (hVbcov Xa) (hVccov Xa) (fun i => hVmcov i Xa)

end SolutionT1Bound

section ReactionBound

variable {n : ℕ}

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem abs_nablaLapCommReactionTermF_orthoBasis_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (frame : Fin n → (x : M) → TangentSpace I x)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (hframe : ∀ i : Fin n, frame i x₀ = basis i)
    (horth : ∀ i j : Fin n,
      (S.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b c : Fin n) (m : Fin 4 → Fin n) :
    |nablaLapCommReactionTermF (I := I) S (t : Real) x₀ frame a b c m| ≤
      (13 : Real) * (Fintype.card (Fin n) : Real) *
        (Real.sqrt (compNormSq4 (fun i j k l : Fin n =>
            S.rm04 (t : Real) x₀ (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))) *
          Real.sqrt (DifferentialGeometry.Geometry.TensorField.Coordinates.compNormSqMulti (fun idx : Fin 5 → Fin n =>
            nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p))))) := by
  classical
  have horth' : ∀ i j : Fin n,
      (S.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0 := horth
  rw [nablaLapCommReactionTermF]
  refine le_trans (abs_add_le _ _) ?_
  have hT1 := abs_nablaLapComm_T1_orthoBasis_le (I := I) S t x₀ frame basis hframe
    horth a b c m
  rw [compNormSqMulti_eq_compNormSq4 (I := I) (S.rm04 (t : Real) x₀) basis] at hT1
  have hT2 := abs_nablaLapComm_T2_orthoBasis_le (I := I) S (t : Real) x₀ frame basis
    hframe horth' a b c m
  have hsum := add_le_add hT1 hT2
  refine le_trans hsum (le_of_eq ?_)
  ring

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem abs_nablaLapCommReactionTerm_diag_orthoBasis_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (frame : Fin n → (x : M) → TangentSpace I x)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (hframe : ∀ i : Fin n, frame i x₀ = basis i)
    (horth : ∀ i j : Fin n,
      (S.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (c : Fin n) (m : Fin 4 → Fin n) :
    |∑ a : Fin n, nablaLapCommReactionTermF (I := I) S (t : Real) x₀ frame a a c m| ≤
      (13 : Real) * (Fintype.card (Fin n) : Real) ^ 2 *
        (Real.sqrt (compNormSq4 (fun i j k l : Fin n =>
            S.rm04 (t : Real) x₀ (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))) *
          Real.sqrt (DifferentialGeometry.Geometry.TensorField.Coordinates.compNormSqMulti (fun idx : Fin 5 → Fin n =>
            nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p))))) := by
  classical
  set NRm : Real := Real.sqrt (compNormSq4 (fun i j k l : Fin n =>
      S.rm04 (t : Real) x₀ (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))))
    with hNRm
  set Nnab : Real := Real.sqrt (DifferentialGeometry.Geometry.TensorField.Coordinates.compNormSqMulti (fun idx : Fin 5 → Fin n =>
      nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))) with hNnab
  have hper : ∀ a : Fin n,
      |nablaLapCommReactionTermF (I := I) S (t : Real) x₀ frame a a c m| ≤
        (13 : Real) * (Fintype.card (Fin n) : Real) * (NRm * Nnab) := by
    intro a
    have h := abs_nablaLapCommReactionTermF_orthoBasis_le (I := I) S t x₀
      frame basis hframe horth a a c m
    rw [← hNRm, ← hNnab] at h
    exact h
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun a _ => hper a) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq
  ring

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem abs_spatialCommNablaRm_orthoFrame_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x₀ : M) :
    ∃ (n : ℕ) (frame : Fin n → (x : M) → TangentSpace I x),
      (∀ i j : Fin n,
        (S.metric (t : Real)).inner x₀ (frame i x₀) (frame j x₀) =
          if i = j then (1 : Real) else 0) ∧
      InverseMetricOrthonormalAt (M := M) (Idx := Fin n)
        (deltaInvMetric (M := M)) (t : Real) x₀ ∧
      ∀ (c : Fin n) (m : Fin 4 → Fin n),
        |roughLapNablaRmCompF (I := I) S (t : Real) x₀ frame
            (deltaInvMetric (M := M) (Idx := Fin n) (t : Real) x₀) c m -
          nablaRoughLapRmCompF (I := I) S (t : Real) x₀ frame
            (deltaInvMetric (M := M) (Idx := Fin n) (t : Real) x₀) c m| ≤
          (13 : Real) * (Fintype.card (Fin n) : Real) ^ 2 *
            (Real.sqrt (rm04NormSqInFrame (I := I) (fun s => S.rm04 s)
                (deltaInvMetric (M := M)) frame (t : Real) x₀) *
              Real.sqrt (nablaRm04NormSqInFrame (M := M)
                (fun s y i j k l p =>
                  nablaRm04Field (I := I) S s y (vec5 (I := I)
                    (frame i y) (frame j y) (frame k y) (frame l y) (frame p y)))
                (deltaInvMetric (M := M)) (t : Real) x₀)) := by
  classical
  obtain ⟨n, frame, basis, hframe, horth⟩ := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.exists_orthonormal_basis_at (I := I) S (t : Real) x₀
  refine ⟨n, frame, ?_, deltaInvMetric_orthonormal (M := M) (t : Real) x₀, ?_⟩
  · intro i j; rw [hframe i, hframe j]; exact horth i j
  intro c m
  rw [nablaLapCommF_orthonormalTrace (I := I) S t x₀ frame
    (deltaInvMetric (M := M) (Idx := Fin n) (t : Real) x₀) (fun i j => rfl) c m]
  have hbnd := abs_nablaLapCommReactionTerm_diag_orthoBasis_le (I := I) S t x₀
    frame basis hframe horth c m
  have hRm :
      compNormSq4 (fun i j k l : Fin n =>
          S.rm04 (t : Real) x₀ (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))) =
        rm04NormSqInFrame (I := I) (fun s => S.rm04 s)
          (deltaInvMetric (M := M)) frame (t : Real) x₀ := by
    rw [rm04NormSqInFrame_eq_compNormSq4 (I := I) (fun s => S.rm04 s)
      (deltaInvMetric (M := M)) frame (t : Real) x₀
      (deltaInvMetric_orthonormal (M := M) (t : Real) x₀)]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [DifferentialGeometry.Geometry.Curvature.rm04Comp]
    rw [hframe i, hframe j, hframe k, hframe l]
  have hNab :
      DifferentialGeometry.Geometry.TensorField.Coordinates.compNormSqMulti (fun idx : Fin 5 → Fin n =>
          nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p))) =
        nablaRm04NormSqInFrame (M := M)
          (fun s y i j k l p =>
            nablaRm04Field (I := I) S s y (vec5 (I := I)
              (frame i y) (frame j y) (frame k y) (frame l y) (frame p y)))
          (deltaInvMetric (M := M)) (t : Real) x₀ := by
    rw [nablaRm04NormSqInFrame_eq_compNormSq5 (M := M) _
      (deltaInvMetric (M := M)) (t : Real) x₀
      (deltaInvMetric_orthonormal (M := M) (t : Real) x₀)]
    rw [compNormSqMulti_eq_compNormSq5
      (fun idx : Fin 5 → Fin n =>
        nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))]
    refine Finset.sum_congr rfl fun mi _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c' _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only
    have htup : (fun p : Fin 5 => basis ((![mi, a, b, c', d] : Fin 5 → Fin n) p)) =
        vec5 (I := I) (frame mi x₀) (frame a x₀) (frame b x₀) (frame c' x₀) (frame d x₀) := by
      funext p; fin_cases p <;> simp [vec5, hframe]
    rw [htup]
  rw [hRm, hNab] at hbnd
  exact hbnd

end ReactionBound

end DifferentialGeometry.RicciFlow
