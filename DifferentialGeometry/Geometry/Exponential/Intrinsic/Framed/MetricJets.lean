module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Jacobi
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.JacobiJets
public import DifferentialGeometry.Geometry.Comparison.Variation.Jets

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Bundle Manifold ContDiff ENNReal Topology BigOperators

namespace DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed




open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
noncomputable def intrinsicMetricJet
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : forall x : M, forall v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (u a b : E) (n : Nat) (r : Real) : Real :=
  Finset.sum (Finset.range (n + 1)) fun i =>
    (n.choose i : Real) *
      g.inner
        (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), 1))
        (intrinsicLaunchJet (I := I) g hEnorm p u a b i (r, 1))
        (intrinsicLaunchJet (I := I) g hEnorm p u a b (n - i) (r, 1))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
@[simp]
theorem intrinsicMetricJet_zero
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : forall x : M, forall v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (u a b : E) (r : Real) :
    intrinsicMetricJet (I := I) g hEnorm p u a b 0 r =
      g.inner
        (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), 1))
        (intrinsicLaunchJ (I := I) g hEnorm p u a b (r, 1))
        (intrinsicLaunchJ (I := I) g hEnorm p u a b (r, 1)) := by
  simp only [intrinsicMetricJet, Nat.zero_add, Finset.sum_range_one,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.zero_sub]
  let hMetric : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g := by
    unfold DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm
    exact hEnorm
  have hzero : intrinsicLaunchJet (I := I) g hEnorm p u a b 0 (r, 1) =
      intrinsicLaunchJ (I := I) g hEnorm p u a b (r, 1) := by
    exact intrinsicLaunchJet_zero (I := I) g hMetric p u a b (r, 1)
  rw [hzero]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
theorem intrinsicMetric_line
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (z a b : E) (r : Real) :
    Coordinates.intrinsicFrameMetric (I := I) g hEnorm p (z + r • a) b b =
      intrinsicMetricJet (I := I) g hEnorm p
        (tangentSpaceModelContinuousLinearEquiv (I := I) p
          (NormalCoordinates.normalFrame (I := I) g p z))
        (tangentSpaceModelContinuousLinearEquiv (I := I) p
          (NormalCoordinates.normalFrame (I := I) g p a))
        (tangentSpaceModelContinuousLinearEquiv (I := I) p
          (NormalCoordinates.normalFrame (I := I) g p b)) 0 r := by
  let hMetric : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g := by
    unfold DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm
    exact hEnorm
  have hJ :
      intrinsicLaunchJ (I := I) g hEnorm p
          (tangentSpaceModelContinuousLinearEquiv (I := I) p
            (NormalCoordinates.normalFrame (I := I) g p z))
          (tangentSpaceModelContinuousLinearEquiv (I := I) p
            (NormalCoordinates.normalFrame (I := I) g p a))
          (tangentSpaceModelContinuousLinearEquiv (I := I) p
            (NormalCoordinates.normalFrame (I := I) g p b)) (r, 1) =
        Variation.intrinsicJacobi (I := I) g hEnorm p
          (show TangentSpace I p from
            tangentSpaceModelContinuousLinearEquiv (I := I) p
                (NormalCoordinates.normalFrame (I := I) g p z) +
              r • tangentSpaceModelContinuousLinearEquiv (I := I) p
                (NormalCoordinates.normalFrame (I := I) g p a))
          (show TangentSpace I p from
            tangentSpaceModelContinuousLinearEquiv (I := I) p
              (NormalCoordinates.normalFrame (I := I) g p b)) 1 := by
    convert intrinsicLaunchJ_at (I := I) g hMetric p
      (tangentSpaceModelContinuousLinearEquiv (I := I) p
        (NormalCoordinates.normalFrame (I := I) g p z))
      (tangentSpaceModelContinuousLinearEquiv (I := I) p
        (NormalCoordinates.normalFrame (I := I) g p a))
      (tangentSpaceModelContinuousLinearEquiv (I := I) p
        (NormalCoordinates.normalFrame (I := I) g p b)) r 1 using 1
  have hu :
      (show TangentSpace I p from
        tangentSpaceModelContinuousLinearEquiv (I := I) p
            (NormalCoordinates.normalFrame (I := I) g p z) +
          r • tangentSpaceModelContinuousLinearEquiv (I := I) p
            (NormalCoordinates.normalFrame (I := I) g p a)) =
        NormalCoordinates.normalFrame (I := I) g p z + r • NormalCoordinates.normalFrame (I := I) g p a := by
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective
    exact tangentSpaceModelContinuousLinearEquiv_apply (I := I) p
      (NormalCoordinates.normalFrame (I := I) g p z + r • NormalCoordinates.normalFrame (I := I) g p a)
  have hb :
      (show TangentSpace I p from
        tangentSpaceModelContinuousLinearEquiv (I := I) p
          (NormalCoordinates.normalFrame (I := I) g p b)) = NormalCoordinates.normalFrame (I := I) g p b := by
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective
    rfl
  have hbase :
      (show TangentSpace I p from
        tangentSpaceModelContinuousLinearEquiv (I := I) p
              (NormalCoordinates.normalFrame (I := I) g p z) +
            r • tangentSpaceModelContinuousLinearEquiv (I := I) p
              (NormalCoordinates.normalFrame (I := I) g p a) +
          (0 : Real) • tangentSpaceModelContinuousLinearEquiv (I := I) p
            (NormalCoordinates.normalFrame (I := I) g p b)) =
        NormalCoordinates.normalFrame (I := I) g p z + r • NormalCoordinates.normalFrame (I := I) g p a := by
    have hmodel :
        tangentSpaceModelContinuousLinearEquiv (I := I) p
              (NormalCoordinates.normalFrame (I := I) g p z) +
            r • tangentSpaceModelContinuousLinearEquiv (I := I) p
              (NormalCoordinates.normalFrame (I := I) g p a) +
          (0 : Real) • tangentSpaceModelContinuousLinearEquiv (I := I) p
            (NormalCoordinates.normalFrame (I := I) g p b) =
          tangentSpaceModelContinuousLinearEquiv (I := I) p
              (NormalCoordinates.normalFrame (I := I) g p z) +
            r • tangentSpaceModelContinuousLinearEquiv (I := I) p
              (NormalCoordinates.normalFrame (I := I) g p a) := by
      rw [zero_smul, add_zero]
    have ht := congrArg
      (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm hmodel
    convert ht.trans hu using 1
    rfl
  rw [intrinsicMetricJet_zero, intrinsic_metric_jacobi, hJ,
    intrinsicFrame_apply,
    (NormalCoordinates.normalFrame (I := I) g p).map_add,
    (NormalCoordinates.normalFrame (I := I) g p).map_smul]
  unfold expMapIntrinsic intrinsicLaunch3
  rw [hu, hb]
  congr 3
  convert congrArg
    (fun v : TangentSpace I p => intrinsicGeodesic (I := I) g hMetric p v 1)
    hbase.symm using 1

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
theorem intrinsicMetricJet_deriv
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : forall x : M, forall v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (u a b : E) (n : Nat) (r : Real) :
    HasDerivAt
      (intrinsicMetricJet (I := I) g hEnorm p u a b n)
      (intrinsicMetricJet (I := I) g hEnorm p u a b (n + 1) r) r := by
  let f : Real → Real → M := fun s t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), t)
  let V : ∀ s t : Real, TangentSpace I (f s t) := fun s t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (s, t)
  have hV :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun z : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f z.1 z.2) (V z.1 z.2) : TangentBundle I M)) := by
    simpa only [f, V] using
      intrinsicLaunchJ_smooth (I := I) g hEnorm p u a b
  have hfun :
      (fun s : Real => ∑ i ∈ Finset.range (n + 1),
        (n.choose i : Real) *
          g.inner (f s 1)
            (Comparison.Variation.Covariant.covFstIter (I := I) g f i V s 1)
            (Comparison.Variation.Covariant.covFstIter (I := I) g f (n - i) V s 1)) =
        intrinsicMetricJet (I := I) g hEnorm p u a b n := by
    funext s
    simp only [intrinsicMetricJet, intrinsicLaunchJet, f, V]
  have hsum :
      (∑ i ∈ Finset.range (n + 2),
        ((n + 1).choose i : Real) *
          g.inner (f r 1)
            (Comparison.Variation.Covariant.covFstIter (I := I) g f i V r 1)
            (Comparison.Variation.Covariant.covFstIter (I := I) g f (n + 1 - i) V r 1)) =
        intrinsicMetricJet (I := I) g hEnorm p u a b (n + 1) r := by
    simp only [intrinsicMetricJet, intrinsicLaunchJet, f, V]
  simpa only [hfun, hsum] using
    Comparison.Variation.hasDerivAt_binomial_inner_covFstIter (I := I) (f := f) g V hV n r 1

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
theorem intrinsicMetricJet_iter
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : forall x : M, forall v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (u a b : E) (n : Nat) :
    iteratedDeriv n (intrinsicMetricJet (I := I) g hEnorm p u a b 0) =
      intrinsicMetricJet (I := I) g hEnorm p u a b n := by
  induction n with
  | zero =>
      simp only [iteratedDeriv_zero]
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      exact deriv_eq fun r =>
        intrinsicMetricJet_deriv (I := I) g hEnorm p u a b n r

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
theorem intrinsicMetric_diag_jet
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (z a b : E) (n : Nat)
    (hsmooth :
      ContDiffAt Real ∞ (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) z) :
    iteratedFDeriv Real n (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) z
        (fun _ => a) b b =
      intrinsicMetricJet (I := I) g hEnorm p
        (tangentSpaceModelContinuousLinearEquiv (I := I) p
          (NormalCoordinates.normalFrame (I := I) g p z))
        (tangentSpaceModelContinuousLinearEquiv (I := I) p
          (NormalCoordinates.normalFrame (I := I) g p a))
        (tangentSpaceModelContinuousLinearEquiv (I := I) p
          (NormalCoordinates.normalFrame (I := I) g p b)) n 0 := by
  have haff :
      ContDiffAt Real ∞ (fun r : Real => z + r • a) 0 :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hline :
      ContDiffAt Real ∞
        (fun r : Real =>
          Coordinates.intrinsicFrameMetric (I := I) g hEnorm p (z + r • a)) 0 := by
    have hsmooth0 :
        ContDiffAt Real ∞ (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p)
          (z + (0 : Real) • a) := by
      simpa only [zero_smul, add_zero] using hsmooth
    change ContDiffAt Real ∞
      (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p ∘ fun r : Real => z + r • a) 0
    exact hsmooth0.comp 0 haff
  have hdiag :
      iteratedDeriv n
          (fun r : Real =>
            Coordinates.intrinsicFrameMetric (I := I) g hEnorm p (z + r • a) b b) 0 =
        iteratedFDeriv Real n
          (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) z
          (fun _ => a) b b := by
    calc
      iteratedDeriv n
          (fun r : Real =>
            Coordinates.intrinsicFrameMetric (I := I) g hEnorm p (z + r • a) b b) 0 =
          iteratedDeriv n
            (fun r : Real =>
              Coordinates.intrinsicFrameMetric (I := I) g hEnorm p (z + r • a)) 0 b b :=
        iteratedDeriv_apply₂ hline n b b
      _ = iteratedFDeriv Real n
            (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) z
            (fun _ => a) b b := by
        exact congrArg
          (fun B : E →L[Real] E →L[Real] Real => B b b)
          (iteratedDeriv_line hsmooth n)
  have hfun :
      (fun r : Real =>
        Coordinates.intrinsicFrameMetric (I := I) g hEnorm p (z + r • a) b b) =
        intrinsicMetricJet (I := I) g hEnorm p
          (tangentSpaceModelContinuousLinearEquiv (I := I) p
            (NormalCoordinates.normalFrame (I := I) g p z))
          (tangentSpaceModelContinuousLinearEquiv (I := I) p
            (NormalCoordinates.normalFrame (I := I) g p a))
          (tangentSpaceModelContinuousLinearEquiv (I := I) p
            (NormalCoordinates.normalFrame (I := I) g p b)) 0 := by
    funext r
    exact intrinsicMetric_line (I := I) g hEnorm p z a b r
  rw [hfun, intrinsicMetricJet_iter] at hdiag
  exact hdiag.symm




end DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed

end
