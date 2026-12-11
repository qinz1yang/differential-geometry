module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Commutation.OperatorFieldApplication
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.SobolevScaleSummability

public section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tangentSpaceModel_cons_cons (x : M) {s : ℕ}
    (a b : TangentSpace I x) (m : Fin s → TangentSpace I x) :
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((Fin.cons a (Fin.cons b m) : Fin (s + 2) → TangentSpace I x) i)) =
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x a)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x b)
          (fun i : Fin s => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i))) :
            Fin (s + 2) → E) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> rfl

section BalLadder

variable (g₀ : SmoothRiemannianMetric I M)

open DifferentialGeometry.Geometry.TensorField in
omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma rawTensorConnLap_frame_sum_apply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (x : M) (D : Tensor0SSpace r I x)
    (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s Φ).toSection x) D) m =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 2) I x from
            (iteratedCovGrad (I := I) g r s 2 Φ).toSection x) D)
          (Fin.cons (smoothOrthoFrame (I := I) g x i x)
            (Fin.cons (smoothOrthoFrame (I := I) g x i x) m)) := by
  classical
  have hsec : (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s Φ).toSection x =
      ∑ i : Fin (Module.finrank ℝ E),
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorSecondCovDeriv (I := I) g r s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (fun z : M => Φ.toSection z) x) := by
    rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth_toSection_apply (I := I) g r s Φ x,
      rawTensorConnLap_eq_frame_trace_secondCovDeriv (I := I) g r s
        (fun z : M => Φ.toSection z) x]
  have happ : (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s Φ).toSection x) D =
      ∑ i : Fin (Module.finrank ℝ E),
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorSecondCovDeriv (I := I) g r s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (fun z : M => Φ.toSection z) x) D := by
    rw [hsec, sum_apply]
  rw [happ, Tensor0SSpace.eval_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show (iteratedCovGrad (I := I) g r s 2 Φ).toSection x =
      (covGrad (I := I) (M := M) g r (s + 1)
        (covGrad (I := I) (M := M) g r s Φ)).toSection x from rfl]
  exact (secondCovGrad_eval_eq_tensorSecondCovDeriv (I := I) g r s Φ
    (smoothOrthoFrame_smooth (I := I) g x i) (smoothOrthoFrame_smooth (I := I) g x i)
    x D m).symm

open DifferentialGeometry.Geometry.TensorField in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma operatorFieldComposition_cometricDoubleTrace_apply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (K : SmoothCcTensor g r (s + 2)) (x : M) (D : Tensor0SSpace r I x)
    (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g r (s + 2) s
            (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g s) K).toSection x) D) m =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 2) I x from
            K.toSection x) D)
          (Fin.cons ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              (DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace.cometricLmodel (I := I) g x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k))))
            (Fin.cons ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              ((Module.finBasis ℝ E) k)) m)) := by
  rw [show (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g r (s + 2) s
          (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g s) K).toSection x) D =
      DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace.cometricDoubleTraceFib (I := I) g s x
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          K.toSection x) D) from rfl]
  rw [← Tensor0SSpace.toModel_apply_tangent]
  rw [DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel]
  simp only [← Tensor0SSpace.toModel_apply_tangent]
  simpa only [tangentSpaceModel_cons_cons, Fin.cons_zero, Fin.cons_succ,
    ContinuousLinearEquiv.apply_symm_apply] using
    DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply (E := E) s (DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace.cometricLmodel (I := I) g x)
      (Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          K.toSection x) D))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i))

omit [BoundarylessManifold I M] in
open DifferentialGeometry.Geometry.TensorField in
omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma rawTensorConnLap_toSection_eq_cometricDoubleTrace (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (x : M) :
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s Φ).toSection x =
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g r (s + 2) s
        (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g s)
        (iteratedCovGrad (I := I) g r s 2 Φ)).toSection x := by
  classical
  apply tensorRS_eq_of_eval_eq
  intro D m
  refine (rawTensorConnLap_frame_sum_apply (I := I) g r s Φ x D m).trans ?_
  refine Eq.trans ?_ (operatorFieldComposition_cometricDoubleTrace_apply (I := I) g r s
    (iteratedCovGrad (I := I) g r s 2 Φ) x D m).symm
  simp only [← Tensor0SSpace.toModel_apply_tangent]
  simpa only [tangentSpaceModel_cons_cons, Fin.cons_zero, Fin.cons_succ,
    ContinuousLinearEquiv.apply_symm_apply] using
    (DifferentialGeometry.Geometry.Metric.Contraction.cometric_dualTrace_eq_orthoFrame_diag (I := I) g (s := s) x
      (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
      (Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          (iteratedCovGrad (I := I) g r s 2 Φ).toSection x) D))
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i))).symm

omit [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem rawTensorConnLapSmooth_eq_operatorFieldComposition_cometricDoubleTrace_rs
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (Φ : SmoothCcTensor g r s) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s Φ =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g r (s + 2) s
        (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g s)
        (iteratedCovGrad (I := I) g r s 2 Φ) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  exact rawTensorConnLap_toSection_eq_cometricDoubleTrace (I := I) g r s Φ x

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma operatorFieldApplication_connLap_commutator (Φ : SmoothCcTensor g₀ 2 2) (W : SmoothCcTensor g₀ 0 2) :
    oneMinusConnLapSmooth (I := I) g₀ 0 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ W) =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 (oneMinusConnLapSmooth (I := I) g₀ 2 2 Φ) W +
        (-(OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 W))
          - OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2
            (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2)
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 2)
                (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 (2 + 1) (covGrad (I := I) (M := M) g₀ 2 2 Φ))
                (covGrad (I := I) (M := M) g₀ 0 2 W))
          - OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2
            (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2)
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 2)
                (covGrad (I := I) (M := M) g₀ (2 + 1) (2 + 1)
                  (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 2 Φ))
                (covGrad (I := I) (M := M) g₀ 0 2 W))) := by
  have hlap : OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 2 2 Φ)
    W =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2
        (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2)
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 (2 + 2)
          (covGrad (I := I) (M := M) g₀ 2 (2 + 1) (covGrad (I := I) (M := M) g₀ 2 2 Φ)) W) := by
    rw [rawTensorConnLapSmooth_eq_operatorFieldComposition_cometricDoubleTrace_rs (I := I) (M := M) g₀ 2 2 Φ]
    rw [show iteratedCovGrad (I := I) g₀ 2 2 2 Φ =
        covGrad (I := I) (M := M) g₀ 2 (2 + 1) (covGrad (I := I) (M := M) g₀ 2 2 Φ) from rfl]
    exact (SmoothCcTensor.ext_iff.mpr rfl).symm
  have hpeel := rawTensorConnLap_operatorFieldApplication_comm_of_rank (I := I) g₀ 2 2 Φ W
  unfold oneMinusConnLapSmooth
  rw [hpeel, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left (I := I) (M := M) g₀ 2 2 Φ
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 2 2 Φ) W, hlap]
  abel

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
lemma Intrinsic.DeTurck.Remainder.PrincipalTerm.connLapIterate_operatorFieldApplication_decomposition (Φ : SmoothCcTensor g₀ 2 2) (W : SmoothCcTensor g₀ 0 2) (p : ℕ) :
    oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ W) =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 p Φ) W
        +
        ∑ q ∈ Finset.range p, oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p - 1 - q)
          (-(OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
            (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q Φ)
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 W))
            - OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2
              (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2)
                (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 2)
                  (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 (2 + 1)
                    (covGrad (I := I) (M := M) g₀ 2 2
                      (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q Φ)))
                  (covGrad (I := I) (M := M) g₀ 0 2 W))
            - OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2
              (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2)
                (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 2)
                  (covGrad (I := I) (M := M) g₀ (2 + 1) (2 + 1)
                    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 2
                      (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q Φ)))
                  (covGrad (I := I) (M := M) g₀ 0 2 W))) := by
  classical
  set Efun : ℕ → SmoothCcTensor g₀ 0 2 := fun q =>
    -(OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q Φ)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 W))
      - OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2
        (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2)
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 2)
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 (2 + 1)
              (covGrad (I := I) (M := M) g₀ 2 2
                (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q Φ)))
            (covGrad (I := I) (M := M) g₀ 0 2 W))
      - OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2
        (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2)
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 2)
            (covGrad (I := I) (M := M) g₀ (2 + 1) (2 + 1)
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 2
                (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q Φ)))
            (covGrad (I := I) (M := M) g₀ 0 2 W)) with hEfun
  induction p with
  | zero =>
    simp only [oneMinusConnLapSmoothIter_zero, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ p ih =>
    have hPhom : ∀ (A B : SmoothCcTensor g₀ 0 2),
        oneMinusConnLapSmooth (I := I) g₀ 0 2 (A + B) =
          oneMinusConnLapSmooth (I := I) g₀ 0 2 A +
            oneMinusConnLapSmooth (I := I) g₀ 0 2 B :=
      fun A B => oneMinusConn_add (I := I) (M := M) g₀ 0 2 A B
    have hpeelp := operatorFieldApplication_connLap_commutator (I := I) (M := M) g₀
      (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 p Φ) W
    calc oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p + 1)
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ W) = oneMinusConnLapSmooth (I := I) g₀ 0 2
            (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ W)) := by
          rw [oneMinusConnLapSmoothIter_succ]
      _ = oneMinusConnLapSmooth (I := I) g₀ 0 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
              (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 p Φ) W +
              ∑ q ∈ Finset.range p,
                oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p - 1 - q) (Efun q)) := by
          rw [ih]
      _ = oneMinusConnLapSmooth (I := I) g₀ 0 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
              (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 p Φ) W) +
            ∑ q ∈ Finset.range p,
              oneMinusConnLapSmooth (I := I) g₀ 0 2
                (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p - 1 - q) (Efun q)) := by
          rw [hPhom]
          congr 1
          exact map_sum (AddMonoidHom.mk' (oneMinusConnLapSmooth (I := I) g₀ 0 2)
            (fun A B => hPhom A B)) (fun q => oneMinusConnLapSmoothIter (I := I) g₀ 0 2
              (p - 1 - q) (Efun q)) (Finset.range p)
      _ = (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
              (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 (p + 1) Φ) W + Efun p) +
            ∑ q ∈ Finset.range p,
              oneMinusConnLapSmooth (I := I) g₀ 0 2
                (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p - 1 - q) (Efun q)) := by
          rw [hpeelp, ← oneMinusConnLapSmoothIter_succ (I := I) g₀ 2 2 p Φ]
      _ = (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
              (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 (p + 1) Φ) W + Efun p) +
            ∑ q ∈ Finset.range p,
              oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p + 1 - 1 - q) (Efun q) := by
          congr 1
          refine Finset.sum_congr rfl (fun q hq => ?_)
          have hqlt : q < p := Finset.mem_range.mp hq
          rw [← oneMinusConnLapSmoothIter_succ (I := I) g₀ 0 2 (p - 1 - q) (Efun q),
            show p - 1 - q + 1 = p + 1 - 1 - q from by omega]
      _ = OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
              (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 (p + 1) Φ) W +
            ∑ q ∈ Finset.range (p + 1),
              oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p + 1 - 1 - q) (Efun q) := by
          rw [Finset.sum_range_succ,
            show p + 1 - 1 - p = 0 from by omega, oneMinusConnLapSmoothIter_zero]
          abel

end BalLadder

end Spectral
end Analysis
end DifferentialGeometry

end
