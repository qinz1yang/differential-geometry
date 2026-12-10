module

public import DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
public import DifferentialGeometry.Geometry.Operator.Tensor.CoefficientReindexing
public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm
public import DifferentialGeometry.Geometry.Connection.ConnectionDifference.Basic

@[expose] public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg riemannianFiberNormSq_zero)

noncomputable section
set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Contraction

open DifferentialGeometry.Geometry.OperatorField.Defs.Connection
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient (covGrad covGrad_zero)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel (unitTensor unitModel)
open DifferentialGeometry.Geometry.Operator.Tensor (reindexCoefficientInputSlots reindexCoefficientInputSlots_toSection reindexCoefficientInputSlotsFiber reindexCoefficientInputSlotsFiber_apply)
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]


def interiorProductTracePerm : Equiv.Perm (Fin 3) := Equiv.swap 1 2

noncomputable def interiorProductCoefficient (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 3 1 :=
  reindexCoefficientInputSlots (I := I) (M := M) g 3 1
    (cometricDoubleTraceField (I := I) g 1) interiorProductTracePerm

noncomputable def interiorProductCoefficientTensor (g : SmoothRiemannianMetric I M) (om : SmoothCcTensor g 0 1) :
    SmoothCcTensor g 2 1 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 1
    (interiorProductCoefficient (I := I) (M := M) g)
    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om))

section Eval

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma ipjb_rank0_smul_unit (x : M) (c : Tensor0SSpace 0 I x) :
    c = Tensor0SSpace.toModel c (fun i : Fin 0 => i.elim0) •
      unitTensor (I := I) (M := M) x := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  have h1 : Tensor0SSpace.toModel (unitTensor (I := I) (M := M) x) v = (1 : ℝ) := rfl
  rw [h1, mul_one]
  congr 1
  funext i
  exact i.elim0

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem ipjb_orthoFrame_basis (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
      ∀ i, bse i = smoothOrthoFrame (I := I) g x i x := by
  classical
  have horth : ∀ a b : Fin (Module.finrank ℝ E),
      g.inner x (smoothOrthoFrame (I := I) g x a x)
        (smoothOrthoFrame (I := I) g x b x) = if a = b then 1 else 0 :=
    fun a b => smoothOrthoFrame_orthonormal_at_center (I := I) g x a b
  have he_li : LinearIndependent ℝ
      (fun i => smoothOrthoFrame (I := I) g x i x) := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk_mem
    have h_zero : g.inner x (smoothOrthoFrame (I := I) g x k x)
        (∑ j ∈ fs, c j • smoothOrthoFrame (I := I) g x j x) = 0 := by
      rw [hsum]; simp
    rw [map_sum] at h_zero
    have h_pull : ∀ j ∈ fs, g.inner x (smoothOrthoFrame (I := I) g x k x)
        (c j • smoothOrthoFrame (I := I) g x j x) =
        c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [(g.inner x (smoothOrthoFrame (I := I) g x k x)).map_smul (c j),
        smul_eq_mul, horth k j]
    rw [Finset.sum_congr rfl h_pull, Finset.sum_eq_single_of_mem k hk_mem] at h_zero
    · rwa [ite_eq_left rfl, mul_one] at h_zero
    · intro j _ hjk
      rw [ite_eq_right (fun h => hjk h.symm), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ E :=
    Fintype.card_fin _
  exact ⟨basisOfLinearIndependentOfCardEqFinrank he_li hcard,
    fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank he_li hcard) i⟩

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem ipjb_orthoFrame_expansion (g : SmoothRiemannianMetric I M) (x : M)
    (u : TangentSpace I x) :
    u = ∑ i : Fin (Module.finrank ℝ E),
      g.inner x u (smoothOrthoFrame (I := I) g x i x) •
        smoothOrthoFrame (I := I) g x i x := by
  classical
  obtain ⟨bse, hbse⟩ := ipjb_orthoFrame_basis (I := I) (M := M) g x
  have horth : ∀ a b : Fin (Module.finrank ℝ E),
      g.inner x (smoothOrthoFrame (I := I) g x a x)
        (smoothOrthoFrame (I := I) g x b x) = if a = b then 1 else 0 :=
    fun a b => smoothOrthoFrame_orthonormal_at_center (I := I) g x a b
  have hcoeff : ∀ j : Fin (Module.finrank ℝ E),
      g.inner x u (smoothOrthoFrame (I := I) g x j x) = bse.repr u j := by
    intro j
    rw [g.symm x u (smoothOrthoFrame (I := I) g x j x)]
    conv_lhs => rw [← bse.sum_repr u]
    rw [map_sum]
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => by
      rw [(g.inner x (smoothOrthoFrame (I := I) g x j x)).map_smul (bse.repr u i),
        smul_eq_mul, hbse i, horth j i])]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [ite_eq_left rfl, mul_one]
    · intro i _ hij
      rw [ite_eq_right (fun h => hij h.symm), mul_zero]
  calc u = ∑ i : Fin (Module.finrank ℝ E), bse.repr u i • bse i := (bse.sum_repr u).symm
    _ = ∑ i : Fin (Module.finrank ℝ E),
        g.inner x u (smoothOrthoFrame (I := I) g x i x) •
          smoothOrthoFrame (I := I) g x i x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoeff i, hbse i]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma ipjb_trace_center (g : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 1 → E) :
    Tensor0SSpace.toModel (cometricDoubleTraceFib (I := I) g 1 x D) m =
      ∑ c : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x c x))
            (Fin.cons
              (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g x c x)) m)) := by
  rw [show Tensor0SSpace.toModel (cometricDoubleTraceFib (I := I) g 1 x D) m =
      modelDoubleTrace (E := E) 1 (cometricLmodel (I := I) g x)
        (Tensor0SSpace.toModel D) m from by
    rw [cometricDoubleTraceFib_toModel (I := I) g 1 x D]]
  rw [modelDoubleTrace_apply (E := E) 1 (cometricLmodel (I := I) g x)
    (Tensor0SSpace.toModel D) m]
  exact cometric_dualTrace_eq_orthoFrame_diag (I := I) g (s := 1) x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel D) m

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma ipjb_slotExt2_toModel (g : SmoothRiemannianMetric I M)
    (om : SmoothCcTensor g 0 1) (x : M) (A : Tensor0SSpace 2 I x) (u0 u1 u2 : E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om)).toSection x) A)
        ![u0, u1, u2] =
      Tensor0SSpace.toModel A ![u0, u1] *
        unitModel (I := I) (M := M) g 1 om x ![u2] := by
  have h0 : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om)).toSection x) A) ![u0, u1, u2] =
      Tensor0SSpace.toModel
        (slotExtendFib (I := I) (M := M) 1 2 x
          (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om).toSection x) A)
        (Fin.cons u0 ![u1, u2]) := rfl
  rw [h0]
  rw [DifferentialGeometry.Geometry.OperatorField.Basic.Connection.slotExtendFib_apply_eval (I := I) (M := M) 1 2 x
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om).toSection x) A u0 ![u1, u2]]
  have h1 : Tensor0SSpace.toModel
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om).toSection x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x A
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u0))) ![u1, u2] =
      Tensor0SSpace.toModel
        (slotExtendFib (I := I) (M := M) 0 1 x
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from om.toSection x)
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x A
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u0)))
        (Fin.cons u1 ![u2]) := rfl
  rw [h1]
  rw [DifferentialGeometry.Geometry.OperatorField.Basic.Connection.slotExtendFib_apply_eval (I := I) (M := M) 0 1 x
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from om.toSection x)
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x A
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u0)) u1 ![u2]]
  have hc : tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x A
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u0))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u1) =
      Tensor0SSpace.toModel A ![u0, u1] • unitTensor (I := I) (M := M) x := by
    have h2 := ipjb_rank0_smul_unit (I := I) (M := M) x
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x A
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u1))
    rw [h2]
    congr 1
  rw [hc, ContinuousLinearMap.map_smul, Tensor0SSpace.toModel_smul,
    smul_apply, smul_eq_mul]
  rw [unitModel]

omit [NeZero (Module.finrank ℝ E)] in
private lemma ipjb_cons_sum_smul {n : ℕ}
    (Zm : Tensor0SModel (n + 1) ℝ E) (d : ℕ) (t : Fin d → ℝ)
    (u : Fin d → E) (rest : Fin n → E) :
    Zm (Fin.cons (∑ c, t c • u c) rest) =
      ∑ c, t c * Zm (Fin.cons (u c) rest) := by
  classical
  have h1 : ∀ v : E, (Fin.cons v rest : Fin (n + 1) → E) =
      Function.update (Fin.cons (0 : E) rest) 0 v := by
    intro v
    rw [Fin.update_cons_zero]
  have hgen : ∀ ss : Finset (Fin d),
      Zm (Function.update (Fin.cons (0 : E) rest) 0 (∑ c ∈ ss, t c • u c)) =
        ∑ c ∈ ss, t c * Zm (Function.update (Fin.cons (0 : E) rest) 0 (u c)) := by
    intro ss
    induction ss using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        rw [show (0 : E) = ((0 : ℝ) • (0 : E)) from (zero_smul ℝ (0 : E)).symm]
        rw [ContinuousMultilinearMap.map_update_smul]
        rw [zero_smul]
    | @insert a ss ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        rw [ContinuousMultilinearMap.map_update_add]
        rw [ih]
        congr 1
        rw [ContinuousMultilinearMap.map_update_smul]
        rw [smul_eq_mul]
  have h2 := hgen Finset.univ
  rw [h1, h2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← h1 (u c)]

end Eval

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem interiorProduct_eq_cometricDoubleTrace_slotExtend (g : SmoothRiemannianMetric I M) (om : SmoothCcTensor g 0 1)
    (x : M) (V : TangentSpace I x)
    (hflat : ∀ z : TangentSpace I x,
      unitModel (I := I) (M := M) g 1 om x
          (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z) =
        g.inner x V z) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 1 I x from
        (interiorProductCoefficientTensor (I := I) (M := M) g om).toSection x) =
      TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 x V := by
  classical
  apply ContinuousLinearMap.ext
  intro A
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  have hRHS : Tensor0SSpace.toModel
      (TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 x V A) m =
      Tensor0SSpace.toModel A
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x V) (fun k => m k)) := by
    have h1 : Tensor0SSpace.toModel
        (TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 x V A) =
        TensorField.Algebra.modelInteriorProduct (𝕜 := ℝ) (E := E) 1
          (tangentSpaceModelContinuousLinearEquiv (I := I) x V)
          (Tensor0SSpace.toModel A) := rfl
    rw [h1]
    rfl
  rw [hRHS]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 1 I x from
      (interiorProductCoefficientTensor (I := I) (M := M) g om).toSection x) A) =
      reindexCoefficientInputSlotsFiber (I := I) 3 1 interiorProductTracePerm x
        (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 1 I x from
          (cometricDoubleTraceField (I := I) g 1).toSection x)
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om)).toSection x) A) from rfl]
  set S : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 1 om)).toSection x) A with hS_def
  rw [reindexCoefficientInputSlotsFiber_apply (I := I) 3 1 interiorProductTracePerm x
    (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 1 I x from
      (cometricDoubleTraceField (I := I) g 1).toSection x) S]
  rw [show ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 1 I x from
      (cometricDoubleTraceField (I := I) g 1).toSection x)
        (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
          (ContinuousMultilinearMap.domDomCongr interiorProductTracePerm
            (Tensor0SSpace.toModel S)))) =
      cometricDoubleTraceFib (I := I) g 1 x
        (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
          (ContinuousMultilinearMap.domDomCongr interiorProductTracePerm
            (Tensor0SSpace.toModel S))) from by
    rw [cometricDoubleTraceField_toSection]]
  rw [ipjb_trace_center (I := I) (M := M) g x _ m]
  have hterm : ∀ c : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel
          (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
            (ContinuousMultilinearMap.domDomCongr interiorProductTracePerm
              (Tensor0SSpace.toModel S)))
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x c x))
            (Fin.cons
              (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g x c x)) m)) =
      g.inner x V (smoothOrthoFrame (I := I) g x c x) *
        Tensor0SSpace.toModel A
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x c x)) (fun k => m k)) := by
    intro c
    rw [Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
    have htuple : (fun i : Fin 3 =>
        ((Fin.cons
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g x c x))
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x c x)) m) :
            Fin 3 → E))
          (interiorProductTracePerm i)) =
        (![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g x c x), m 0,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g x c x)] : Fin 3 → E) := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · rfl
    rw [htuple]
    rw [hS_def, ipjb_slotExt2_toModel (I := I) (M := M) g om x A _ _ _]
    have hω : unitModel (I := I) (M := M) g 1 om x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g x c x)] =
        g.inner x V (smoothOrthoFrame (I := I) g x c x) := by
      rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g x c x)] :
          Fin 1 → E) =
          (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g x c x))
          from by funext k; fin_cases k; rfl]
      exact hflat (smoothOrthoFrame (I := I) g x c x)
    rw [hω]
    rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g x c x), m 0] :
        Fin 2 → E) =
        Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g x c x))
          (fun k : Fin 1 => m k) from by
      funext k
      fin_cases k <;> rfl]
    ring
  rw [Finset.sum_congr rfl (fun c _ => hterm c)]
  have hVexp : tangentSpaceModelContinuousLinearEquiv (I := I) x V =
      ∑ c : Fin (Module.finrank ℝ E),
        g.inner x V (smoothOrthoFrame (I := I) g x c x) •
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g x c x) := by
    have h := congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) x)
      (_root_.DifferentialGeometry.Geometry.Metric.Contraction.ipjb_orthoFrame_expansion (I := I) (M := M) g x V)
    simpa only [map_sum, map_smul] using h
  rw [show Tensor0SSpace.toModel A
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x V) (fun k => m k)) =
      Tensor0SSpace.toModel A
        (Fin.cons (∑ c : Fin (Module.finrank ℝ E),
          g.inner x V (smoothOrthoFrame (I := I) g x c x) •
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x c x))
          (fun k => m k)) from by rw [← hVexp]]
  exact (_root_.DifferentialGeometry.Geometry.Metric.Contraction.ipjb_cons_sum_smul (Tensor0SSpace.toModel A)
    (Module.finrank ℝ E)
    (fun c => g.inner x V (smoothOrthoFrame (I := I) g x c x))
    (fun c => tangentSpaceModelContinuousLinearEquiv (I := I) x
      (smoothOrthoFrame (I := I) g x c x))
    (fun k => m k)).symm

end Contraction
end Metric
end Geometry
end DifferentialGeometry

end
