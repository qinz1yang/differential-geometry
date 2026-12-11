module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.NonnegativeCurvatureOperator

@[expose] public section

open DifferentialGeometry.Analysis.Parabolic

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open _root_.Bundle DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem ricciUpperBoundReact_add_smul_metric
    (t : Real) (g : SmoothRiemannianMetric I M)
    {A : RawTwoTensorField (I := I) (M := M)} {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (hsym : TwoTensorSymmetricAt (I := I) (M := M) A x)
    (hbilin : TwoTensorBilinearAt (I := I) (M := M) A x)
    (c : Real) (v : TangentSpace I x) :
    ricciUpperBoundReact t g (fun y a b => A y a b + c * g.inner y a b) x v v =
      ricciUpperBoundReact t g A x v v := by
  let Ash : RawTwoTensorField (I := I) (M := M) := fun y a b => A y a b + c * g.inner y a b
  have hg := metricInner_bilinAt (I := I) (M := M) (fun _ : Real => g) 0 x
  have hbilinSh : TwoTensorBilinearAt (I := I) (M := M) Ash x := by
    constructor
    · intro X Y Z
      simp only [Ash, hbilin.add_left X Y Z, hg.add_left X Y Z]
      ring
    · intro a X Z
      simp only [Ash, hbilin.smul_left a X Z, hg.smul_left a X Z]
      ring
    · intro X Y Z
      simp only [Ash, hbilin.add_right X Y Z, hg.add_right X Y Z]
      ring
    · intro a X Z
      simp only [Ash, hbilin.smul_right a X Z, hg.smul_right a X Z]
      ring
  let TA : Tensor02At (I := I) (M := M) x :=
    tensor02OfRawAt (I := I) (M := M) (rawSym2 (I := I) (M := M) A) x
      (rawSym2_bilin (I := I) (M := M) hbilin)
  have hrealA : Tensor02RealizesRawAt (I := I) (M := M) A x TA := by
    intro X Y
    change tensor02OfRawAt (I := I) (M := M) (rawSym2 (I := I) (M := M) A) x
        (rawSym2_bilin (I := I) (M := M) hbilin) (vec2 (I := I) X Y) = A x X Y
    rw [tensor02OfRawAt_realizes (I := I) (M := M)]
    exact rawSym2_eq_of_symm (I := I) (M := M) hsym X Y
  have hrealSh :
      Tensor02RealizesRawAt (I := I) (M := M) (rawSym2 (I := I) (M := M) Ash) x
        (TA + c • metricTensorField (I := I) g x) := by
    intro X Y
    have hsymSh : TwoTensorSymmetricAt (I := I) (M := M) Ash x := by
      intro a b
      simp only [Ash, hsym a b, g.symm x a b]
    rw [rawSym2_eq_of_symm (I := I) (M := M) hsymSh X Y]
    rw [show (TA + c • metricTensorField (I := I) g x) (vec2 (I := I) X Y) =
        TA (vec2 (I := I) X Y) + (c • metricTensorField (I := I) g x) (vec2 (I := I) X Y) from
      add_apply TA (c • metricTensorField (I := I) g x) (vec2 (I := I) X Y)]
    rw [show (c • metricTensorField (I := I) g x) (vec2 (I := I) X Y) =
        c * metricTensorField (I := I) g x (vec2 (I := I) X Y) from
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply 2 x c (metricTensorField (I := I) g x) (vec2 (I := I) X Y)]
    rw [hrealA X Y, metricTensorField_apply]
    have h0 : vec2 (I := I) X Y 0 = X := by
      unfold DifferentialGeometry.Geometry.Curvature.vec2
      simp
    have h1 : vec2 (I := I) X Y 1 = Y := by
      unfold DifferentialGeometry.Geometry.Curvature.vec2
      norm_num
    rw [h0, h1]
  have hT : tensor02OfRawAt (I := I) (M := M) (rawSym2 (I := I) (M := M) Ash) x
        (rawSym2_bilin (I := I) (M := M) hbilinSh) =
      TA + c • metricTensorField (I := I) g x :=
    tensor02_realizes_ext (I := I) (M := M)
      (tensor02OfRawAt_realizes (I := I) (M := M) (rawSym2 (I := I) (M := M) Ash) x
        (rawSym2_bilin (I := I) (M := M) hbilinSh)) hrealSh
  change ricciUpperBoundReact t g Ash x v v = ricciUpperBoundReact t g A x v v
  rw [ricciUpperBoundReact, DifferentialGeometry.Analysis.Parabolic.Tensor02ReactionAt.toRawSymm_eval_of_bilin
      (I := I) (M := M) (fun _ g _ A => ricciUpperBoundReactAt (I := I) g A)
      t g Ash x hbilinSh,
    DifferentialGeometry.Analysis.Parabolic.Tensor02ReactionAt.toRawSymm_eval_of_bilin
      (I := I) (M := M) (fun _ g _ A => ricciUpperBoundReactAt (I := I) g A)
      t g A x hbilin]
  rw [hT]
  exact ricciUpperBoundReactAt_add_smul_metric (I := I) g hdim TA c v

private noncomputable def shiftSec
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (f : Real → Real) :
    TwoTensorSecFamily (I := I) (M := M) :=
  fun t =>
    letI := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2
    ricciUpperBoundSec S t + f t • DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)

private theorem shiftSec_apply
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (f : Real → Real)
    (t : Real) (x : M) (v w : TangentSpace I x) :
    twoTensorSecToFamily (I := I) (M := M) (shiftSec S f) t x v w =
      twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t x v w +
        f t * (S.metric t).inner x v w := by
  simp only [twoTensorSecToFamily, shiftSec, ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply]
  change
    ((ricciUpperBoundSec S) t x (vec2 (I := I) v w) +
        f t * (DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t) x)
          (vec2 (I := I) v w)) =
      (ricciUpperBoundSec S) t x (vec2 (I := I) v w) + f t * (S.metric t).inner x v w
  rw [DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply]
  have h0 : vec2 (I := I) v w 0 = v := by
    simp [DifferentialGeometry.Geometry.Curvature.vec2]
  have h1 : vec2 (I := I) v w 1 = w := by
    simp [DifferentialGeometry.Geometry.Curvature.vec2]
  rw [h0, h1]

private theorem shiftSec_raw
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (f : Real → Real) (t : Real) :
    twoTensorSecToFamily (I := I) (M := M) (shiftSec S f) t =
      fun y a b => twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t y a b +
        f t * (S.metric t).inner y a b := by
  funext y a b
  exact shiftSec_apply (I := I) S f t y a b

private noncomputable def shiftReact (f : Real → Real) : TwoTensorReaction (I := I) (M := M) :=
  fun t g A x v w =>
    ricciUpperBoundReact t g A x v w +
      (deriv f t * g.inner x v w -
        2 * f t * metricRicciAt (I := I) (M := M) g x (vec2 (I := I) v w))

private theorem shiftReact_shiftSec
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {x : M} (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (t c : Real) (v : TangentSpace I x) :
    ricciUpperBoundReact t (S.metric t)
        (fun y a b => twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t y a b +
          c * (S.metric t).inner y a b) x v v =
      ricciUpperBoundReact t (S.metric t)
        (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t) x v v :=
  ricciUpperBoundReact_add_smul_metric (I := I) t (S.metric t) hdim
    ((ricci_upper_bound_sec_symm (I := I) S Set.univ) t (Set.mem_univ t) x)
    (twoTensorSecToFamily_bilin (I := I) (M := M) (ricciUpperBoundSec S) t x) c v

private theorem shiftSec_symm
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (f : Real → Real) (U : Set Real) :
    TwoTensorFamilySymmetricOn (I := I) (M := M)
      (twoTensorSecToFamily (I := I) (M := M) (shiftSec S f)) U := by
  intro t _ x v w
  rw [shiftSec_apply (I := I) S f t x v w, shiftSec_apply (I := I) S f t x w v,
    (ricci_upper_bound_sec_symm (I := I) S Set.univ) t (Set.mem_univ t) x v w,
    (S.metric t).symm x v w]

private theorem shiftSec_familyCont
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {f : Real → Real} (hf : Continuous f) {T : Real}
    (hTsub : Set.Icc 0 T ⊆ D.carrier) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 (Set.Icc 0 T)
      (fun t x => (shiftSec S f) t x) := by
  have hP := pinchSecFamilyContinuousOnSet (I := I) (M := M) S hS (1 / 2)
  have hneg := DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.const_smul (I := I) (M := M)
    (s := 2) (K := D.carrier)
    (A := fun t x => (pinchSec (I := I) S (1 / 2)) t x) (-1 : Real) hP
  have hA : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 (Set.Icc 0 T)
      (fun t x => (ricciUpperBoundSec S) t x) := by
    have hmono := DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.mono (I := I) (M := M) hneg hTsub
    simpa [ricciUpperBoundSec] using hmono
  have hG : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 (Set.Icc 0 T)
      (fun t x => metricTensorField (I := I) (S.metric t) x) :=
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.mono (I := I) (M := M)
      (by simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using hS.smoothMetric.metricTensor_cont) hTsub
  have hfc : Continuous (fun q : {t : Real // t ∈ Set.Icc 0 T} × M => f q.1.1) :=
    hf.comp (continuous_subtype_val.comp continuous_fst)
  have hsum := hA.add (DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.smul (I := I) (M := M) (f := fun t _ => f t) hfc hG)
  simpa [shiftSec] using hsum

private theorem shiftSec_barrierRegularity
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompactSpace M] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {T : Real}
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hTreg : Set.Ioc 0 T ⊆ D.regular)
    {f : Real → Real} (hf : Continuous f) :
    TensorBarrierRegularityOn (I := I) (M := M)
      (fun t : Real => S.metric t)
      (twoTensorSecToFamily (I := I) (M := M) (shiftSec S f))
      (shiftReact f) T where
  tensor_eval_continuous := by
    intro x v w
    have h := DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.continuousOn_eval_vec2 (I := I) (M := M)
      (shiftSec_familyCont (I := I) S hS hf hTsub) x v w
    simpa [twoTensorSecToFamily] using h
  metric_eval_continuous := by
    intro x v w
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
      ((hS.smoothMetric.coeff_cont x v w).mono hTsub)
  barrier_eval_continuous := by
    intro epsilon d t0 hsub x v w
    have hScont :
        ContinuousOn
          (fun t : Real => twoTensorSecToFamily (I := I) (M := M) (shiftSec S f) t x v w)
          (Set.Icc t0 (t0 + d)) := by
      have h := DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.continuousOn_eval_vec2 (I := I) (M := M)
        (shiftSec_familyCont (I := I) S hS hf hTsub) x v w
      exact (by simpa [twoTensorSecToFamily] using h :
        ContinuousOn
          (fun t : Real => twoTensorSecToFamily (I := I) (M := M) (shiftSec S f) t x v w)
          (Set.Icc 0 T)).mono hsub
    have hGcont :
        ContinuousOn
          (fun t : Real => (S.metric t).inner x v w)
          (Set.Icc t0 (t0 + d)) := by
      exact
        (by
          simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
            ((hS.smoothMetric.coeff_cont x v w).mono hTsub) :
          ContinuousOn
            (fun t : Real => (S.metric t).inner x v w)
            (Set.Icc 0 T)).mono hsub
    have hcoef :
        ContinuousOn (fun t : Real => epsilon * (d + t - t0))
          (Set.Icc t0 (t0 + d)) := by
      have hlin : Continuous (fun t : Real => d + t - t0) :=
        (continuous_const.add continuous_id).sub continuous_const
      exact (continuous_const.mul hlin).continuousOn
    have hadd := hScont.add (hcoef.mul hGcont)
    have hfun :
        (fun t : Real => twoTensorSecToFamily (I := I) (M := M) (shiftSec S f) t x v w) +
          (fun t : Real => epsilon * (d + t - t0)) *
            (fun t : Real => (S.metric t).inner x v w) =
          fun t => tensorBarrierFamily (I := I) (M := M) S.metric
            (twoTensorSecToFamily (I := I) (M := M) (shiftSec S f))
            epsilon d t0 t x v w := by
      funext t
      rw [Pi.add_apply, Pi.mul_apply, tensorBarrierFamily_apply]
    rw [hfun] at hadd
    exact hadd
  metricGainControl :=
    pinchMetricGain (I := I) (M := M) S hS hTsub hTreg
  smallBarrierLip := by
    intro delta0 t0 _ _
    refine ⟨0, le_rfl, ?_⟩
    intro epsilon d _ _ _ t _ x v
    have hbar :
        tensorBarrierFamily (I := I) (M := M) (fun s : Real => S.metric s)
            (twoTensorSecToFamily (I := I) (M := M) (shiftSec S f)) epsilon d t0 t =
          fun y a b => twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t y a b +
            (f t + epsilon * (d + t - t0)) * (S.metric t).inner y a b := by
      funext y a b
      rw [tensorBarrierFamily_apply, shiftSec_apply (I := I) S f t y a b]
      ring
    have hS1 := shiftReact_shiftSec (I := I) S (hdim x) t (f t) v
    have hS2 := shiftReact_shiftSec (I := I) S (hdim x) t (f t + epsilon * (d + t - t0)) v
    simp only [shiftReact]
    rw [hbar, shiftSec_raw (I := I) S f t, hS1, hS2]
    simp

private theorem shiftSec_parabolic
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSmoothSolutionOn (I := I) (M := M) S D)
    {T : Real}
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hTreg : Set.Ioc 0 T ⊆ D.regular)
    {f : Real → Real} (hf : Differentiable Real f) :
    TensorParabolicSupersolutionWithDriftOn (I := I) (M := M)
      (fun t : Real => S.metric t)
      (twoTensorSecToFamily (I := I) (M := M) (shiftSec S f))
      (fun _ x => (0 : TangentSpace I x))
      (shiftReact f)
      (fun t x => ricciUpperBoundNab2ModelSec S t x)
      (fun t x => ricciUpperBoundNablaModel S t x) T := by
  obtain ⟨⟨timeDerivA, hderivA, hineqA⟩⟩ :=
    ricci_upper_bound_parabolic (I := I) S hS hdim hTsub hTreg
  refine ⟨⟨fun t x v => timeDerivA t x v +
    (deriv f t * (S.metric t).inner x v v +
      f t * ((-2 : Real) * S.ricciAt t x (vec2 (I := I) v v))), ?_, ?_⟩⟩
  · intro t ht x v
    have h1 := hderivA t ht x v
    have h2 : HasDerivWithinAt f (deriv f t) (Set.Icc 0 T) t :=
      (hf t).hasDerivAt.hasDerivWithinAt
    have h3 : HasDerivWithinAt (fun s : Real => (S.metric s).inner x v v)
        ((-2 : Real) * S.ricciAt t x (vec2 (I := I) v v)) (Set.Icc 0 T) t := by
      have h := metric_derivWithin_eq_neg_two_ricci (I := I) S hS.isSolution
        ⟨t, hTreg ht⟩ x v v
      simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using h.mono hTsub
    have hsum := h1.add (h2.mul h3)
    have hfun :
        (fun s : Real => twoTensorSecToFamily (I := I) (M := M) (shiftSec S f) s x v v) =
          fun s : Real => twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) s x v v +
            f s * (S.metric s).inner x v v := by
      funext s
      exact shiftSec_apply (I := I) S f s x v v
    rw [hfun]
    exact hsum
  · intro t ht x v
    have hA := hineqA t ht x v
    have hN : shiftReact f t (S.metric t)
        (twoTensorSecToFamily (I := I) (M := M) (shiftSec S f) t) x v v =
          ricciUpperBoundReact t (S.metric t)
            (twoTensorSecToFamily (I := I) (M := M) (ricciUpperBoundSec S) t) x v v +
          (deriv f t * (S.metric t).inner x v v -
            2 * f t * S.ricciAt t x (vec2 (I := I) v v)) := by
      simp only [shiftReact]
      rw [shiftSec_raw (I := I) S f t, shiftReact_shiftSec (I := I) S (hdim x) t (f t) v]
      rfl
    rw [hN]
    linarith

private theorem shiftReact_null
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {T : Real}
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    {f : Real → Real}
    (hgain : ∀ t ∈ Set.Icc 0 T, ∀ (x : M) (v : TangentSpace I x),
      2 * f t * S.ricciAt t x (vec2 (I := I) v v) ≤ deriv f t * (S.metric t).inner x v v) :
    TensorNullEigenvectorCondition (I := I) (M := M) (fun t : Real => S.metric t)
      (shiftReact f) (Set.Icc 0 T) := by
  intro t ht A x hsym hbilin hA v hv
  have h1 := ricci_upper_bound_reaction_null (I := I) (fun t : Real => S.metric t)
    (Set.Icc 0 T) hdim t ht A x hsym hbilin hA v hv
  have h2 := hgain t ht x v
  change 0 ≤ ricciUpperBoundReact t (S.metric t) A x v v +
    (deriv f t * (S.metric t).inner x v v -
      2 * f t * S.ricciAt t x (vec2 (I := I) v v))
  linarith

private theorem shiftSpatial
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (f : Real → Real) :
    TensorSpatialDerivs (I := I) (M := M)
      (fun t : Real => S.connection t) (shiftSec S f)
      (ricciUpperBoundNablaModel S) (ricciUpperBoundNab2ModelSec S) := by
  have hA := ricciUpperBoundSec_tensorSpatialDerivs (I := I) S
  constructor
  · intro t
    let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2
    let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3
    have hmetric :
        DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 (S.connection t) (DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t))
          (0 : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (n := (∞ : WithTop ℕ∞)) 3) :=
      DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.zero_realizes_metric (I := I) (S.connection t) (S.metric t)
        (DifferentialGeometry.Geometry.Metric.Family.solution_isMetricCompatible (I := I) S t)
    have hscaled :
        DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 (S.connection t)
          (f t • DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t))
          (f t • (0 : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (n := (∞ : WithTop ℕ∞)) 3)) :=
      DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.TotalNabla0SRealizes.smul (I := I) (M := M) (f t) hmetric
    have hadd := DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.TotalNabla0SRealizes.add (I := I) (M := M) (hA.first t) hscaled
    simpa [shiftSec] using hadd
  · intro t
    exact hA.second t

theorem ricci_upper_bound_add_smul_metric_preserved
    [I.Boundaryless] [T2Space M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M -> Type _) I]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [CompactSpace M]
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSmoothSolutionOn (I := I) (M := M) S D)
    {T : Real}
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hTreg : Set.Ioc 0 T ⊆ D.regular)
    {f : Real → Real} (hf : Differentiable Real f)
    (hgain : ∀ t ∈ Set.Icc 0 T, ∀ (x : M) (v : TangentSpace I x),
      2 * f t * S.ricciAt t x (vec2 (I := I) v v) ≤ deriv f t * (S.metric t).inner x v v)
    (hinit : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (ricciUpperBoundSec S) 0 x (vec2 (I := I) v v) +
        f 0 * (S.metric 0).inner x v v) :
    ∀ t ∈ Set.Icc 0 T, ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (ricciUpperBoundSec S) t x (vec2 (I := I) v v) +
        f t * (S.metric t).inner x v v := by
  intro t ht x v
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hbar := shiftSec_barrierRegularity (I := I) S hS.isSolution hdim hTsub hTreg hf.continuous
  have hreg :
      TensorWeakMaximumPrincipleSectionCompactness (I := I) (M := M)
        (fun t : Real => S.metric t) (shiftSec S f) (shiftReact f) T :=
    DifferentialGeometry.Analysis.Parabolic.TensorWeakMaximumPrincipleSectionCompactness.ofSmoothMetric (I := I) (M := M)
      (G := (S.family D)) (S := shiftSec S f)
      (N := shiftReact f) (T := T)
      hTsub hS.isSolution.smoothMetric
      (shiftSec_symm (I := I) S f (Set.Icc 0 T))
      (by simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using hbar)
      (fun _ _ _ hsub =>
        DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.tangentBundle (I := I) (M := M)
          (DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.mono (I := I) (M := M)
            (shiftSec_familyCont (I := I) S hS.isSolution hf.continuous hTsub) hsub))
      (fun epsilon d t0 _ _ hsub x v =>
        hbar.barrier_eval_continuous epsilon d t0 hsub x v v)
  have hinit' : TwoTensorFamilyNonnegativeAtTime (I := I) (M := M)
      (twoTensorSecToFamily (I := I) (M := M) (shiftSec S f)) 0 := by
    intro y w
    rw [shiftSec_apply (I := I) S f 0 y w w, twoTensorSecToFamily_apply]
    exact hinit y w
  have hnonneg := tensor_weak_maximum_principle (I := I) (M := M)
    { time_nonneg := hT
      regularity := hreg
      parabolic := shiftSec_parabolic (I := I) S hS hdim hTsub hTreg hf
      null := shiftReact_null (I := I) S hdim hgain
      initial := hinit'
      connection_contMDiff_one := fun t => S.contMDiffCovariantDerivativeLocally_one t
      connection_contMDiff_infty := fun t => S.connection_contMDiffLocally t
      metricCompatible := fun t => DifferentialGeometry.Geometry.Metric.Family.solution_isMetricCompatible (I := I) S t
      spatial := shiftSpatial (I := I) S f }
  have h := hnonneg t ht x v
  rw [shiftSec_apply (I := I) S f t x v v, twoTensorSecToFamily_apply] at h
  exact h

end DifferentialGeometry.RicciFlow
