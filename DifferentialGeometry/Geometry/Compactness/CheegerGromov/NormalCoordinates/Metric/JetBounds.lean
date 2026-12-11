module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.JetBounds
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.MetricJets
public import DifferentialGeometry.Analysis.Multilinear.Polarization
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.SeminormCalculus
public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric


open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]

local instance formNormedAdd :
    NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance formNormedSpace :
    NormedSpace Real (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
theorem intrinsic_metric_jet_abs_le
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : forall x : M, forall v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (u a b : E) (n : Nat) (r B : Real) (hB : 0 ≤ B)
    (hjet : forall k, k ≤ n ->
      Real.sqrt
        (g.inner
          (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), 1))
          (intrinsicLaunchJet (I := I) g hEnorm p u a b k (r, 1))
          (intrinsicLaunchJet (I := I) g hEnorm p u a b k (r, 1))) ≤ B) :
    |intrinsicMetricJet (I := I) g hEnorm p u a b n r| ≤
      2 ^ n * B ^ 2 := by
  classical
  let x := intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), 1)
  have hnorm : ∀ v : TangentSpace I x, ‖v‖ = Real.sqrt (g.inner x v v) := by
    intro v
    have hv := hEnorm x v
    rw [← ofReal_norm] at hv
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg v) (Real.sqrt_nonneg _)).mp hv
  have hform : ∀ v w : TangentSpace I x, |g.inner x v w| ≤ ‖v‖ * ‖w‖ := by
    intro v w
    calc
      |g.inner x v w| ≤
          Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) :=
        SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
          (I := I) (M := M) g x v w
      _ = ‖v‖ * ‖w‖ := by rw [← hnorm v, ← hnorm w]
  unfold intrinsicMetricJet
  exact DifferentialGeometry.Analysis.abs_sum_choose_bilin_le (g.inner x) hform
    (fun k => intrinsicLaunchJet (I := I) g hEnorm p u a b k (r, 1))
    (C := B) (hC := hB) (hv := fun k hk => by rw [hnorm]; exact hjet k hk)


attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsic_metric_jet_le_of_bounded_geometry
    (P : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    (hP : CheegerGromov.Pointed.Bounds.BoundedGeometry (I := I) P)
    (p : P.M) (u a b : E) (n : Nat) {U D : Real} (hD : 0 ≤ D) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      CheegerGromov.Pointed.MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal
          (Real.sqrt (P.metric.inner x v v)) := by
      intro x v
      with_unfolding_all
        exact
          DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    Real.sqrt (P.metric.inner p u u) ≤ U →
    Real.sqrt (P.metric.inner p a a) ≤ D →
    Real.sqrt (P.metric.inner p b b) ≤ D →
    |intrinsicMetricJet (I := I) P.metric hEnorm p u a b n 0| ≤
      2 ^ n * NormalCoordinates.Jacobi.jacobiJetBound hP.C U D n ^ 2 := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    CheegerGromov.Pointed.MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal
        (Real.sqrt (P.metric.inner x v v)) := by
    intro x v
    with_unfolding_all
      exact
        DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  dsimp only
  intro hu ha hb
  have hjets :=
    NormalCoordinates.Jacobi.intrinsic_jacobi_jets_le (I := I) P hcomplete hconn hP p u
      (R := 0) (U := U) (D := D) hD (by simpa using hu)
      n a b ha hb 0 (by simp)
  apply intrinsic_metric_jet_abs_le (I := I) P.metric hEnorm p u a b n 0
    (NormalCoordinates.Jacobi.jacobiJetBound hP.C U D n) (NormalCoordinates.Jacobi.jacobi_jet_bound_nonneg hP.C hD n)
  intro k hk
  simpa only [NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.eval, intrinsicLaunchJet] using
    hjets.1 k hk 1 (by constructor <;> norm_num)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsic_frame_metric_iterated_fderiv_norm_le
    (P : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    (hP : CheegerGromov.Pointed.Bounds.BoundedGeometry (I := I) P)
    (p : P.M) (z : E) (n : Nat) (U : Real)
    (hzU : ‖z‖ ≤ U) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      CheegerGromov.Pointed.MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal
          (Real.sqrt (P.metric.inner x v v)) := by
      intro x v
      with_unfolding_all
        exact
          DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    ContDiffAt Real ∞
        (Coordinates.intrinsicFrameMetric (I := I) P.metric hEnorm p) z →
      ‖iteratedFDeriv Real n
          (Coordinates.intrinsicFrameMetric (I := I) P.metric hEnorm p) z‖ ≤
        ContinuousMultilinearMap.polarConst n *
          (2 * (2 ^ n * NormalCoordinates.Jacobi.jacobiJetBound hP.C U 1 n ^ 2)) := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    CheegerGromov.Pointed.MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal
        (Real.sqrt (P.metric.inner x v v)) := by
    intro x v
    with_unfolding_all
      exact
        DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  dsimp only
  intro hsmooth
  let A :=
    iteratedFDeriv Real n
      (Coordinates.intrinsicFrameMetric (I := I) P.metric hEnorm p) z
  let S : Real := 2 ^ n * NormalCoordinates.Jacobi.jacobiJetBound hP.C U 1 n ^ 2
  have hS : 0 ≤ S := by
    exact mul_nonneg (by positivity) (sq_nonneg _)
  have htwoS : 0 ≤ 2 * S := mul_nonneg (by norm_num) hS
  have hAsymm : A.IsSymmetric := by
    intro σ
    exact iterFDeriv_perm hsmooth σ
  have hdiag :
      ∀ a : E, ‖a‖ ≤ 1 → ‖A (fun _ => a)‖ ≤ 2 * S := by
    intro a ha
    let B : E →L[Real] E →L[Real] Real := A (fun _ => a)
    have hBsymm : ∀ v w : E, B v w = B w v := by
      intro v w
      have hmetric :
          (fun y : E =>
              Coordinates.intrinsicFrameMetric (I := I) P.metric hEnorm p y v w) =
            fun y : E =>
              Coordinates.intrinsicFrameMetric (I := I) P.metric hEnorm p y w v := by
        funext y
        rw [intrinsicFrameMetric_apply, intrinsicFrameMetric_apply]
        exact P.metric.symm _ _ _
      calc
        B v w =
            iteratedFDeriv Real n
              (fun y : E =>
                Coordinates.intrinsicFrameMetric (I := I) P.metric hEnorm p y v w) z
              (fun _ => a) := by
          exact (iterFDeriv_apply₂ hsmooth n v w (fun _ => a)).symm
        _ = iteratedFDeriv Real n
              (fun y : E =>
                Coordinates.intrinsicFrameMetric (I := I) P.metric hEnorm p y w v) z
              (fun _ => a) := by rw [hmetric]
        _ = B w v :=
          iterFDeriv_apply₂ hsmooth n w v (fun _ => a)
    have hBdiag : ∀ b : E, ‖b‖ ≤ 1 → |B b b| ≤ S := by
      intro b hb
      have hzu :
          Real.sqrt
              (P.metric.inner p
                (normalFrame (I := I) P.metric p z)
                (normalFrame (I := I) P.metric p z)) ≤ U := by
        simpa only [normalFrame_sqrt] using hzU
      have hau :
          Real.sqrt
              (P.metric.inner p
                (normalFrame (I := I) P.metric p a)
                (normalFrame (I := I) P.metric p a)) ≤ 1 := by
        simpa only [normalFrame_sqrt] using ha
      have hbu :
          Real.sqrt
              (P.metric.inner p
                (normalFrame (I := I) P.metric p b)
                (normalFrame (I := I) P.metric p b)) ≤ 1 := by
        simpa only [normalFrame_sqrt] using hb
      have hjet :=
        intrinsic_metric_jet_le_of_bounded_geometry (I := I) P hcomplete hconn hP p
          (normalFrame (I := I) P.metric p z)
          (normalFrame (I := I) P.metric p a)
          (normalFrame (I := I) P.metric p b) n
          (U := U) (D := 1) (by norm_num) hzu hau hbu
      change
        |iteratedFDeriv Real n
            (Coordinates.intrinsicFrameMetric (I := I) P.metric hEnorm p) z
            (fun _ => a) b b| ≤ S
      rw [intrinsicMetric_diag_jet (I := I) P.metric hEnorm p z a b n
        hsmooth]
      exact hjet
    have hB :=
      ContinuousLinearMap.opNorm_le_diag2 B hBsymm hS hBdiag
    simpa only [B] using hB
  have hbound :=
    ContinuousMultilinearMap.opNorm_le_diag_unit
      hAsymm htwoS hdiag
  simpa only [A, S] using hbound


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric

end
