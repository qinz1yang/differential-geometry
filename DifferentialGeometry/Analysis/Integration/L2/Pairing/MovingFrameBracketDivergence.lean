module

public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Pointwise.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise)
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Integration.L2.Pairing



open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
open DifferentialGeometry.Geometry.Connection.CovariantGradient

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

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem tensorL2Inner_eq_zero_of_pointwise_inner_eq_divergence
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (W Y : SmoothSections.SmoothCcTensor g 0 (s + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hdiv : (fun x : M => tensorInnerPointwise (I := I) (M := M) g 0 (s + 1) x
              (W.toFun x) (Y.toFun x))
        =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => divergenceG (I := I) g X x)) :
    tensorL2Inner (I := I) (M := M) g 0 (s + 1) W.toFun Y.toFun = 0 := by
  classical
  unfold tensorL2Inner
  rw [MeasureTheory.integral_congr_ae hdiv]
  exact DivergenceTheorem.Global.integral_divergence_eq_zero_of_hasCompactSupport (I := I) g X
    (HasCompactSupport.of_compactSpace _)

omit [CompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem tensorL2Inner_movingFrameRemainder_eq_zero_of_bracketFreePairing
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothSections.SmoothCcTensor g 0 s)
    (Gcurv GcurvDeriv : SmoothSections.SmoothCcTensor g 0 (s + 1))
    (hpair : tensorL2Inner (I := I) (M := M) g 0 (s + 1) (Gcurv + GcurvDeriv).toFun
        (covGrad (I := I) (M := M) g 0 s S).toFun =
      tensorL2Inner (I := I) (M := M) g 0 (s + 1)
        (pointwiseTensorCurv (I := I) (M := M) g s S).toFun
        (covGrad (I := I) (M := M) g 0 s S).toFun) :
    tensorL2Inner (I := I) (M := M) g 0 (s + 1)
        (pointwiseTensorCurv (I := I) (M := M) g s S - Gcurv - GcurvDeriv).toFun
        (covGrad (I := I) (M := M) g 0 s S).toFun = 0 := by
  classical
  set Curv : SmoothSections.SmoothCcTensor g 0 (s + 1) := pointwiseTensorCurv (I := I) (M := M) g s S with hCurv
  set gradS : SmoothSections.SmoothCcTensor g 0 (s + 1) := covGrad (I := I) (M := M) g 0 s S with hgrad
  have hCurv_eq : Curv = (Gcurv + GcurvDeriv) + (Curv - Gcurv - GcurvDeriv) := by abel
  have hfun : ((Gcurv + GcurvDeriv) + (Curv - Gcurv - GcurvDeriv)).toFun =
      (Gcurv + GcurvDeriv).toFun + (Curv - Gcurv - GcurvDeriv).toFun :=
    SmoothSections.SmoothCcTensor.toFun_add _ _
  have hint₁ := SmoothSections.SmoothCcTensor.integrable_inner_cross (I := I) (M := M) (Gcurv + GcurvDeriv) gradS
  have hint₂ :=
    SmoothSections.SmoothCcTensor.integrable_inner_cross (I := I) (M := M) (Curv - Gcurv - GcurvDeriv) gradS
  have hsplit :
      tensorL2Inner (I := I) (M := M) g 0 (s + 1) Curv.toFun gradS.toFun =
        tensorL2Inner (I := I) (M := M) g 0 (s + 1) (Gcurv + GcurvDeriv).toFun gradS.toFun +
          tensorL2Inner (I := I) (M := M) g 0 (s + 1)
            (Curv - Gcurv - GcurvDeriv).toFun gradS.toFun := by
    nth_rewrite 1 [hCurv_eq]
    rw [hfun]
    exact tensorL2Inner_add_left (I := I) (M := M) g 0 (s + 1)
      (Gcurv + GcurvDeriv).toFun (Curv - Gcurv - GcurvDeriv).toFun gradS.toFun hint₁ hint₂
  rw [hpair] at hsplit
  linarith [hsplit]



end DifferentialGeometry.Analysis.Integration.L2.Pairing

end
