module

public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.Jets
public import DifferentialGeometry.Geometry.Exponential.Variation.BranchHessian

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Bundle Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed




universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
noncomputable def intrinsicLaunch3
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (q : (Real × Real) × Real) : M :=
  Geodesic.intrinsicGeodesic (I := I) g hEnorm p
    (show TangentSpace I p from u + q.1.1 • a + q.1.2 • b) q.2

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunch3_smooth
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) :
    ContMDiff
      (((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real)).prod
          (modelWithCornersSelf Real Real))
      I ∞
      (intrinsicLaunch3 (I := I) g hEnorm p u a b) := by
  let launch : (Real × Real) × Real → E := fun q =>
    q.2 • (u + q.1.1 • a + q.1.2 • b)
  have hbase : ContMDiff
      (((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real)).prod
          (modelWithCornersSelf Real Real))
      (modelWithCornersSelf Real E) ∞
      (fun q : (Real × Real) × Real =>
        u + q.1.1 • a + q.1.2 • b) :=
    (contMDiff_const.add (contMDiff_fst.fst.smul contMDiff_const)).add
      (contMDiff_fst.snd.smul contMDiff_const)
  have hlaunch : ContMDiff
      (((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real)).prod
          (modelWithCornersSelf Real Real))
      (modelWithCornersSelf Real E) ∞ launch :=
    contMDiff_snd.smul hbase
  have hcomp :=
    (intrinsicFiber_smooth (I := I) g hEnorm p).comp hlaunch
  have heq :
      ((fun v : E => Geodesic.expMapIntrinsic (I := I) g hEnorm p
          (show TangentSpace I p from v)) ∘ launch) =
        intrinsicLaunch3 (I := I) g hEnorm p u a b := by
    funext q
    change Geodesic.intrinsicGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from launch q) 1 =
      Geodesic.intrinsicGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from u + q.1.1 • a + q.1.2 • b) q.2
    unfold launch
    convert Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p
      (show TangentSpace I p from u + q.1.1 • a + q.1.2 • b) q.2 using 1
    rfl
  rw [heq] at hcomp
  exact hcomp

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
noncomputable def intrinsicLaunchJ
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (q : Real × Real) :
    TangentSpace I
      (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)) :=
  mfderiv
    (modelWithCornersSelf Real ((Real × Real) × Real))
    I (intrinsicLaunch3 (I := I) g hEnorm p u a b)
    ((q.1, 0), q.2) ((0, 1), 0)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunchJ_smooth
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) :
    ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      (I.prod (modelWithCornersSelf Real E)) ∞
      (fun q : Real × Real =>
        TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _))
          (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
          (intrinsicLaunchJ (I := I) g hEnorm p u a b q)) := by
  let D := modelWithCornersSelf Real ((Real × Real) × Real)
  let Q := modelWithCornersSelf Real (Real × Real)
  let F := intrinsicLaunch3 (I := I) g hEnorm p u a b
  let ι : Real × Real → (Real × Real) × Real := fun q => ((q.1, 0), q.2)
  let v : (Real × Real) × Real := ((0, 1), 0)
  have hF : ContMDiff D I ∞ F := by
    dsimp only [D, F]
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
      modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact intrinsicLaunch3_smooth (I := I) g hEnorm p u a b
  have hconst :
      ContMDiff D D.tangent ∞
        (fun z : (Real × Real) × Real =>
          (TotalSpace.mk' ((Real × Real) × Real) z v :
            TangentBundle D ((Real × Real) × Real))) := by
    exact
      (contMDiff_vectorSpace_iff_contDiff (V := fun _ => v)).mpr
        contDiff_const
  have hι :
      ContMDiff Q D ∞ ι := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hsection :
      ContMDiff Q D.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' ((Real × Real) × Real) (ι q) v :
            TangentBundle D ((Real × Real) × Real))) :=
    hconst.comp hι
  have htan :
      ContMDiff D.tangent I.tangent ∞ (tangentMap D I F) :=
    hF.contMDiff_tangentMap (le_refl _)
  have hcomp := htan.comp hsection
  dsimp only [Q] at hcomp
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hcomp
  have hfun :
      (fun q : Real × Real =>
        TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _))
          (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
          (intrinsicLaunchJ (I := I) g hEnorm p u a b q)) =
        (tangentMap D I F) ∘
          (fun q : Real × Real =>
            (TotalSpace.mk' ((Real × Real) × Real) (ι q) v :
              TangentBundle D ((Real × Real) × Real))) := by
    funext q
    rfl
  rw [hfun]
  exact hcomp

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
noncomputable def intrinsicLaunchJet
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (q : Real × Real) :
    TangentSpace I
      (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)) :=
  let f : Real -> Real -> M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
  let V : forall r t : Real, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t)
  Comparison.Variation.Covariant.covFstIter (I := I) g f n V q.1 q.2

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
@[simp]
theorem intrinsicLaunchJet_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (q : Real × Real) :
    intrinsicLaunchJet (I := I) g hEnorm p u a b 0 q =
      intrinsicLaunchJ (I := I) g hEnorm p u a b q :=
  rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
@[simp]
theorem intrinsicLaunchJet_succ
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (r t : Real) :
    intrinsicLaunchJet (I := I) g hEnorm p u a b (Nat.succ n) (r, t) =
      Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g
        (fun s v =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v))
        (fun s v =>
          intrinsicLaunchJet (I := I) g hEnorm p u a b n (s, v))
        r t :=
  rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunchJet_smooth
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) :
    ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
          (intrinsicLaunchJet (I := I) g hEnorm p u a b n q) :
            TangentBundle I M)) := by
  let f : Real -> Real -> M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
  let V : forall r t : Real, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t)
  have hV :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, V] using
      intrinsicLaunchJ_smooth (I := I) g hEnorm p u a b
  have hjet :=
    Comparison.Variation.Covariant.covFstIter_smooth (I := I) g f V hV n
  simpa only [f, V, intrinsicLaunchJet] using hjet

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunchMix_smooth
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) :
    let f : Real → Real → M := fun r t =>
      intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
    let V : ∀ r t : Real, TangentSpace I (f r t) := fun r t =>
      intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t)
    ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2)
          (Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f V q.1 q.2) :
            TangentBundle I M)) := by
  dsimp only
  let f : Real → Real → M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
  let V : ∀ r t : Real, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t)
  have hV :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, V] using
      intrinsicLaunchJ_smooth (I := I) g hEnorm p u a b
  exact Comparison.Variation.Covariant.cov_fst_smooth (I := I) g f V hV

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicMixDeriv_smooth
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) :
    let f : Real → Real → M := fun r t =>
      intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
    let V : ∀ r t : Real, TangentSpace I (f r t) := fun r t =>
      intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t)
    let W : ∀ r t : Real, TangentSpace I (f r t) := fun r t =>
      Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f V r t
    ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2)
          (Comparison.Variation.Covariant.TwoParameterFields.covSnd (I := I) g f W q.1 q.2) :
            TangentBundle I M)) := by
  dsimp only
  let f : Real → Real → M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
  let V : ∀ r t : Real, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t)
  let W : ∀ r t : Real, TangentSpace I (f r t) := fun r t =>
    Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f V r t
  have hW :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f q.1 q.2) (W q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, V, W] using
      intrinsicLaunchMix_smooth (I := I) g hEnorm p u a b
  exact Comparison.Variation.Covariant.cov_snd_smooth (I := I) g f W hW

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunchDir_smooth
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (v : (Real × Real) × Real) :
    ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      (I.prod (modelWithCornersSelf Real E)) ∞
      (fun q : Real × Real =>
        TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _))
          (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
          (mfderiv
            (modelWithCornersSelf Real ((Real × Real) × Real))
            I (intrinsicLaunch3 (I := I) g hEnorm p u a b)
            ((q.1, 0), q.2) v)) := by
  let D := modelWithCornersSelf Real ((Real × Real) × Real)
  let Q := modelWithCornersSelf Real (Real × Real)
  let F := intrinsicLaunch3 (I := I) g hEnorm p u a b
  let ι : Real × Real → (Real × Real) × Real := fun q => ((q.1, 0), q.2)
  have hF : ContMDiff D I ∞ F := by
    dsimp only [D, F]
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
      modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact intrinsicLaunch3_smooth (I := I) g hEnorm p u a b
  have hconst :
      ContMDiff D D.tangent ∞
        (fun z : (Real × Real) × Real =>
          (TotalSpace.mk' ((Real × Real) × Real) z v :
            TangentBundle D ((Real × Real) × Real))) := by
    exact
      (contMDiff_vectorSpace_iff_contDiff (V := fun _ => v)).mpr
        contDiff_const
  have hι : ContMDiff Q D ∞ ι := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hsection :
      ContMDiff Q D.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' ((Real × Real) × Real) (ι q) v :
            TangentBundle D ((Real × Real) × Real))) :=
    hconst.comp hι
  have htan :
      ContMDiff D.tangent I.tangent ∞ (tangentMap D I F) :=
    hF.contMDiff_tangentMap (le_refl _)
  have hcomp := htan.comp hsection
  dsimp only [Q] at hcomp
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hcomp
  have hfun :
      (fun q : Real × Real =>
        TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _))
          (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
          (mfderiv
            (modelWithCornersSelf Real ((Real × Real) × Real))
            I (intrinsicLaunch3 (I := I) g hEnorm p u a b)
            ((q.1, 0), q.2) v)) =
        (tangentMap D I F) ∘
          (fun q : Real × Real =>
            (TotalSpace.mk' ((Real × Real) × Real) (ι q) v :
              TangentBundle D ((Real × Real) × Real))) := by
    funext q
    rfl
  rw [hfun]
  exact hcomp

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunchA_eq
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (q : Real × Real) :
    mfderiv
        (modelWithCornersSelf Real ((Real × Real) × Real))
        I (intrinsicLaunch3 (I := I) g hEnorm p u a b)
        ((q.1, 0), q.2) ((1, 0), 0) =
      Comparison.Variation.Covariant.TwoParameterFields.varFst (I := I)
        (fun s t : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), t))
        q.1 q.2 := by
  let D := modelWithCornersSelf Real ((Real × Real) × Real)
  let F := intrinsicLaunch3 (I := I) g hEnorm p u a b
  let ι : Real → (Real × Real) × Real := fun s => ((s, 0), q.2)
  have hFsmooth : ContMDiff D I ∞ F := by
    dsimp only [D, F]
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
      modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact intrinsicLaunch3_smooth (I := I) g hEnorm p u a b
  have hF : MDifferentiableAt D I F (ι q.1) :=
    hFsmooth.mdifferentiableAt (by simp)
  have hι :
      MDifferentiableAt (modelWithCornersSelf Real Real) D ι q.1 :=
    mdifferentiableAt_iff_differentiableAt.mpr (by fun_prop)
  have hιHas :
      HasFDerivAt ι
        (((ContinuousLinearMap.id Real Real).prod
          (0 : Real →L[Real] Real)).prod
            (0 : Real →L[Real] Real)) q.1 :=
    ((hasFDerivAt_id q.1).prodMk
      (hasFDerivAt_const (x := q.1) (c := (0 : Real)))).prodMk
        (hasFDerivAt_const (x := q.1) (c := q.2))
  have hι' :
      mfderiv (modelWithCornersSelf Real Real) D ι q.1 (1 : Real) =
        ((1, 0), 0) := by
    rw [mfderiv_eq_fderiv, hιHas.fderiv]
    rfl
  have hcomp :=
    mfderiv_comp_apply (I := modelWithCornersSelf Real Real)
      (I' := D) (I'' := I) (f := ι) (g := F) q.1
        hF hι (1 : Real)
  rw [hι'] at hcomp
  rw [show F ∘ ι = fun r : Real ↦
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), q.2) by rfl] at hcomp
  simpa only [D, F, ι, Function.comp_apply, Comparison.Variation.Covariant.TwoParameterFields.varFst] using hcomp.symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunchA_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (t : Real) :
    Comparison.Variation.Covariant.TwoParameterFields.varFst (I := I)
        (fun s v : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)) 0 t =
      Variation.intrinsicJacobi (I := I) g hEnorm p u a t := by
  unfold Comparison.Variation.Covariant.TwoParameterFields.varFst Variation.intrinsicJacobi
  have hfun :
      (fun r : Real =>
        Geodesic.intrinsicGeodesic (I := I) g hEnorm p
          (show TangentSpace I p from u + r • a + (0 : Real) • b) t) =
        fun r : Real =>
          Geodesic.intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from u + r • a) t := by
    funext r
    simp
  have h := congrArg
    (fun F : Real → M => mfderiv (modelWithCornersSelf Real Real) I F 0 1) hfun
  unfold intrinsicLaunch3
  convert h using 1
  rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunchT_eq
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (q : Real × Real) :
    mfderiv
        (modelWithCornersSelf Real ((Real × Real) × Real))
        I (intrinsicLaunch3 (I := I) g hEnorm p u a b)
        ((q.1, 0), q.2) ((0, 0), 1) =
      Comparison.Variation.Covariant.TwoParameterFields.varSnd (I := I)
        (fun s t : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), t))
        q.1 q.2 := by
  let D := modelWithCornersSelf Real ((Real × Real) × Real)
  let F := intrinsicLaunch3 (I := I) g hEnorm p u a b
  let ι : Real → (Real × Real) × Real := fun t => ((q.1, 0), t)
  have hFsmooth : ContMDiff D I ∞ F := by
    dsimp only [D, F]
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
      modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact intrinsicLaunch3_smooth (I := I) g hEnorm p u a b
  have hF : MDifferentiableAt D I F (ι q.2) :=
    hFsmooth.mdifferentiableAt (by simp)
  have hι :
      MDifferentiableAt (modelWithCornersSelf Real Real) D ι q.2 :=
    mdifferentiableAt_iff_differentiableAt.mpr (by fun_prop)
  have hιHas :
      HasFDerivAt ι
        (((0 : Real →L[Real] Real).prod
          (0 : Real →L[Real] Real)).prod
            (ContinuousLinearMap.id Real Real)) q.2 :=
    ((hasFDerivAt_const (x := q.2) (c := q.1)).prodMk
      (hasFDerivAt_const (x := q.2) (c := (0 : Real)))).prodMk
        (hasFDerivAt_id q.2)
  have hι' :
      mfderiv (modelWithCornersSelf Real Real) D ι q.2 (1 : Real) =
        ((0, 0), 1) := by
    rw [mfderiv_eq_fderiv, hιHas.fderiv]
    rfl
  have hcomp :=
    mfderiv_comp_apply (I := modelWithCornersSelf Real Real)
      (I' := D) (I'' := I) (f := ι) (g := F) q.2
        hF hι (1 : Real)
  rw [hι'] at hcomp
  rw [show F ∘ ι = fun v : Real ↦
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), v) by rfl] at hcomp
  simpa only [D, F, ι, Function.comp_apply, Comparison.Variation.Covariant.TwoParameterFields.varSnd] using hcomp.symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunchJ_eq
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (q : Real × Real) :
    intrinsicLaunchJ (I := I) g hEnorm p u a b q =
      mfderiv (modelWithCornersSelf Real Real) I
        (fun s : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, s), q.2))
        0 (1 : Real) := by
  let D := modelWithCornersSelf Real ((Real × Real) × Real)
  let F := intrinsicLaunch3 (I := I) g hEnorm p u a b
  let ι : Real → (Real × Real) × Real := fun s => ((q.1, s), q.2)
  have hFsmooth : ContMDiff D I ∞ F := by
    dsimp only [D, F]
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
      modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact intrinsicLaunch3_smooth (I := I) g hEnorm p u a b
  have hF : MDifferentiableAt D I F (ι 0) :=
    hFsmooth.mdifferentiableAt (by simp)
  have hι : MDifferentiableAt (modelWithCornersSelf Real Real) D ι 0 :=
    mdifferentiableAt_iff_differentiableAt.mpr (by fun_prop)
  have hιHas :
      HasFDerivAt ι
        (((0 : Real →L[Real] Real).prod
          (ContinuousLinearMap.id Real Real)).prod
            (0 : Real →L[Real] Real)) 0 :=
    ((hasFDerivAt_const (x := (0 : Real)) (c := q.1)).prodMk
      (hasFDerivAt_id (0 : Real))).prodMk
        (hasFDerivAt_const (x := (0 : Real)) (c := q.2))
  have hι' :
      mfderiv (modelWithCornersSelf Real Real) D ι 0 (1 : Real) =
        ((0, 1), 0) := by
    rw [mfderiv_eq_fderiv, hιHas.fderiv]
    rfl
  have hcomp :=
    mfderiv_comp_apply (I := modelWithCornersSelf Real Real)
      (I' := D) (I'' := I) (f := ι) (g := F) (0 : Real)
        hF hι (1 : Real)
  rw [hι'] at hcomp
  rw [show F ∘ ι = fun s : Real ↦
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, s), q.2) by rfl] at hcomp
  simpa only [D, F, ι, Function.comp_apply, intrinsicLaunchJ] using hcomp.symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunchA_self
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a : E) (r t : Real) :
    let f : Real → Real → M := fun s v =>
      intrinsicLaunch3 (I := I) g hEnorm p u a a ((s, 0), v)
    Comparison.Variation.Covariant.TwoParameterFields.varFst (I := I) f r t =
      intrinsicLaunchJ (I := I) g hEnorm p u a a (r, t) := by
  dsimp only
  let f : Real → Real → M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a a ((s, 0), v)
  have hfSmooth :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I ∞ (fun q : Real × Real => f q.1 q.2) := by
    have hincl :
        ContMDiff
          ((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real))
          (((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real)).prod
              (modelWithCornersSelf Real Real))
          ∞ (fun q : Real × Real => ((q.1, (0 : Real)), q.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    exact (intrinsicLaunch3_smooth (I := I) g hEnorm p u a a).comp hincl
  have hf : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) f :=
    hfSmooth.of_le ENat.LEInfty.out
  have hshift :=
    Comparison.Variation.Covariant.varFst_shift (I := I) f hf r t
  have hfamily :
      (fun s v : Real => f (r + s) v) =
        fun s v : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a a ((r, s), v) := by
    funext s v
    simp only [f, intrinsicLaunch3, zero_smul, add_zero, add_smul]
    rw [add_assoc]
  rw [hfamily] at hshift
  calc
    Comparison.Variation.Covariant.TwoParameterFields.varFst (I := I) f r t =
        Comparison.Variation.Covariant.TwoParameterFields.varFst (I := I)
          (fun s v : Real =>
            intrinsicLaunch3 (I := I) g hEnorm p u a a ((r, s), v))
          0 t := hshift.symm
    _ = mfderiv (modelWithCornersSelf Real Real) I
          (fun s : Real =>
            intrinsicLaunch3 (I := I) g hEnorm p u a a ((r, s), t))
          0 (1 : Real) := rfl
    _ = intrinsicLaunchJ (I := I) g hEnorm p u a a (r, t) :=
      (intrinsicLaunchJ_eq (I := I) g hEnorm p u a a (r, t)).symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicAJet_self
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a : E) (n : Nat) (q : Real × Real) :
    let f : Real → Real → M := fun r t =>
      intrinsicLaunch3 (I := I) g hEnorm p u a a ((r, 0), t)
    let A : ∀ r t : Real, TangentSpace I (f r t) := fun r t =>
      Comparison.Variation.Covariant.TwoParameterFields.varFst (I := I) f r t
    Comparison.Variation.Covariant.covFstIter (I := I) g f n A q.1 q.2 =
      intrinsicLaunchJet (I := I) g hEnorm p u a a n q := by
  dsimp only
  let f : Real → Real → M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a a ((r, 0), t)
  let A : ∀ r t : Real, TangentSpace I (f r t) := fun r t =>
    Comparison.Variation.Covariant.TwoParameterFields.varFst (I := I) f r t
  let B : ∀ r t : Real, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a a (r, t)
  have hAB : A = B := by
    funext r t
    exact intrinsicLaunchA_self (I := I) g hEnorm p u a r t
  change Comparison.Variation.Covariant.covFstIter (I := I) g f n A q.1 q.2 =
    Comparison.Variation.Covariant.covFstIter (I := I) g f n B q.1 q.2
  rw [hAB]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunchJ_time0
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (r : Real) :
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, 0) = 0 := by
  rw [intrinsicLaunchJ_eq]
  have hconst :
      (fun s : Real =>
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, s), 0)) =
        fun _ : Real => p := by
    funext s
    exact Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p _
  rw [hconst, mfderiv_const]
  rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunchJet_time0
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (r : Real) :
    intrinsicLaunchJet (I := I) g hEnorm p u a b n (r, 0) = 0 := by
  let f : Real → Real → M := fun s t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), t)
  let V : ∀ s t : Real, TangentSpace I (f s t) := fun s t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (s, t)
  change Comparison.Variation.Covariant.covFstIter (I := I) g f n V r 0 = 0
  exact Comparison.Variation.Covariant.covFstIter_zero_of (I := I) g f V 0
    (fun s => intrinsicLaunchJ_time0 (I := I) g hEnorm p u a b s) n r

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsic_varSnd_initial_covariant_derivative
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (r : Real) :
    let f : Real → Real → M := fun s t =>
      intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), t)
    let V : ∀ s t : Real, TangentSpace I (f s t) := fun s t =>
      intrinsicLaunchJ (I := I) g hEnorm p u a b (s, t)
    Comparison.Variation.Covariant.TwoParameterFields.covSnd (I := I) g f V r 0 = b := by
  dsimp only
  let f : Real → Real → M := fun s t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), t)
  let V : ∀ s t : Real, TangentSpace I (f s t) := fun s t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (s, t)
  let γ : Real → M := fun t => f r t
  let γ' : Real → M := fun t =>
    Geodesic.intrinsicGeodesic (I := I) g hEnorm p
      (show TangentSpace I p from u + r • a) t
  let J' : ∀ t : Real, TangentSpace I (γ' t) := fun t =>
    mfderiv (modelWithCornersSelf Real Real) I
      (fun s : Real =>
        Geodesic.intrinsicGeodesic (I := I) g hEnorm p
          (show TangentSpace I p from u + r • a + s • b) t)
      0 (1 : Real)
  have hcurve : γ =ᶠ[𝓝 (0 : Real)] γ' := by
    filter_upwards with t
    simp only [γ, γ', f, intrinsicLaunch3, zero_smul, add_zero]
  have hfield : ∀ᶠ t in 𝓝 (0 : Real), (V r t : E) = (J' t : E) := by
    filter_upwards with t
    unfold V J' f
    convert intrinsicLaunchJ_eq (I := I) g hEnorm p u a b (r, t) using 1
    rfl
  have hcongr :=
    Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g
      (γ := γ) (γ' := γ') (fun t => V r t) J' hcurve hfield
  have hd0 :=
    Variation.intrinsic_jacobi_d0 (I := I) g hEnorm p (u + r • a) b
  simpa only [Comparison.Variation.Covariant.TwoParameterFields.covSnd, f, V, γ, γ', J'] using hcongr.trans hd0

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunchJ_at
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (r t : Real) :
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t) =
      Variation.intrinsicJacobi (I := I) g hEnorm p (u + r • a) b t := by
  rw [intrinsicLaunchJ_eq]
  unfold Variation.intrinsicJacobi
  rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunchJ_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (t : Real) :
    intrinsicLaunchJ (I := I) g hEnorm p u a b (0, t) =
      Variation.intrinsicJacobi (I := I) g hEnorm p u b t := by
  rw [intrinsicLaunchJ_eq]
  unfold Variation.intrinsicJacobi
  have hfun :
      (fun s : Real =>
        Geodesic.intrinsicGeodesic (I := I) g hEnorm p
          (show TangentSpace I p from u + (0 : Real) • a + s • b) t) =
        fun s : Real =>
          Geodesic.intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from u + s • b) t := by
    funext s
    simp
  have h := congrArg
    (fun F : Real → M => mfderiv (modelWithCornersSelf Real Real) I F 0 1) hfun
  unfold intrinsicLaunch3
  convert h using 1
  rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsic_varFst_covariant_derivative_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (t : Real) :
    let f : Real → Real → M := fun r s =>
      intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), s)
    Comparison.Variation.Covariant.TwoParameterFields.covSnd (I := I) g f
        (fun r s => Comparison.Variation.Covariant.TwoParameterFields.varFst (I := I) f r s) 0 t =
      DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong.covDerivAlong
        (I := I) g
        (Geodesic.intrinsicGeodesic (I := I) g hEnorm p u)
        (Variation.intrinsicJacobi (I := I) g hEnorm p u a) t := by
  dsimp only
  let f : Real → Real → M := fun r s =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), s)
  let A : ∀ s : Real, TangentSpace I (f 0 s) := fun s =>
    Comparison.Variation.Covariant.TwoParameterFields.varFst (I := I) f 0 s
  let γ : Real → M := Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
  let J : ∀ s : Real, TangentSpace I (γ s) :=
    Variation.intrinsicJacobi (I := I) g hEnorm p u a
  have hγ : (fun s : Real => f 0 s) =ᶠ[𝓝 t] γ := by
    filter_upwards with s
    simp [f, γ, intrinsicLaunch3]
  have hA : ∀ᶠ s in 𝓝 t, (A s : E) = (J s : E) := by
    filter_upwards with s
    unfold A J f
    convert congrArg (fun z => (z : E))
      (intrinsicLaunchA_zero (I := I) g hEnorm p u a b s) using 1
    rfl
  simpa only [Comparison.Variation.Covariant.TwoParameterFields.covSnd, f, A, γ, J] using
    Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g A J hγ hA

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsic_varSnd_covariant_derivative_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (t : Real) :
    let f : Real → Real → M := fun r s =>
      intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), s)
    let V : ∀ r s : Real, TangentSpace I (f r s) := fun r s =>
      intrinsicLaunchJ (I := I) g hEnorm p u a b (r, s)
    Comparison.Variation.Covariant.TwoParameterFields.covSnd (I := I) g f V 0 t =
      DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong.covDerivAlong
        (I := I) g
        (Geodesic.intrinsicGeodesic (I := I) g hEnorm p u)
        (Variation.intrinsicJacobi (I := I) g hEnorm p u b) t := by
  dsimp only
  let f : Real → Real → M := fun r s =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), s)
  let V : ∀ r s : Real, TangentSpace I (f r s) := fun r s =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, s)
  let γ : Real → M := Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
  let J : ∀ s : Real, TangentSpace I (γ s) :=
    Variation.intrinsicJacobi (I := I) g hEnorm p u b
  have hγ : (fun s : Real => f 0 s) =ᶠ[𝓝 t] γ := by
    filter_upwards with s
    simp [f, γ, intrinsicLaunch3]
  have hV : ∀ᶠ s in 𝓝 t, (V 0 s : E) = (J s : E) := by
    filter_upwards with s
    unfold V J f
    convert congrArg (fun z => (z : E))
      (intrinsicLaunchJ_zero (I := I) g hEnorm p u a b s) using 1
    rfl
  simpa only [Comparison.Variation.Covariant.TwoParameterFields.covSnd, f, V, γ, J] using
    Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g (fun s => V 0 s) J hγ hV

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunch_jacobi
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (r : Real) :
    let γ : Real → M := fun t =>
      intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
    let J : ∀ t : Real, TangentSpace I (γ t) := fun t =>
      mfderiv (modelWithCornersSelf Real Real) I
        (fun s : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, s), t))
        0 (1 : Real)
    DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.IsJacobiAlong
      (I := I) g γ J := by
  dsimp only
  let x : E := u + r • a
  have hγ :
      (fun t : Real =>
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)) =
        fun t : Real =>
          Geodesic.intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from x) t := by
    funext t
    simp [intrinsicLaunch3, x]
  rw [hγ]
  unfold x
  convert Variation.intrinsic_jacobi (I := I) g hEnorm p (u + r • a) b using 1
  rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunch_mix_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) :
    let γ : Real → M := fun r =>
      intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), 0)
    let J : ∀ r : Real, TangentSpace I (γ r) := fun r =>
      mfderiv (modelWithCornersSelf Real Real) I
        (fun s : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, s), 0))
        0 (1 : Real)
    DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong.covDerivAlong
      (I := I) g γ J 0 = 0 := by
  dsimp only
  let γ : Real → M := fun r =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), 0)
  let J : ∀ r : Real, TangentSpace I (γ r) := fun r =>
    mfderiv (modelWithCornersSelf Real Real) I
      (fun s : Real =>
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, s), 0))
      0 (1 : Real)
  change
    DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong.covDerivAlong
      (I := I) g γ J 0 = 0
  have hJ : J = fun r : Real => (0 : TangentSpace I (γ r)) := by
    funext r
    have hconst :
        (fun s : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, s), 0)) =
          fun _ : Real => p := by
      funext s
      exact Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p _
    change
      mfderiv (modelWithCornersSelf Real Real) I
        (fun s : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, s), 0))
        0 (1 : Real) = 0
    rw [hconst, mfderiv_const]
    rfl
  rw [hJ]
  exact
    DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.covDerivAlong_zero
      (I := I) g γ 0

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunch_commute
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (t : Real) :
    let f : Real → Real → M := fun r s =>
      intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, s), t)
    DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong.covDerivAlong
        (I := I) g (fun r : Real => f r 0)
        (fun r : Real =>
          mfderiv (modelWithCornersSelf Real Real) I
            (fun s : Real => f r s) 0 1) 0 =
      DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong.covDerivAlong
        (I := I) g (fun s : Real => f 0 s)
        (fun s : Real =>
          mfderiv (modelWithCornersSelf Real Real) I
            (fun r : Real => f r s) 0 1) 0 := by
  let f : Real → Real → M := fun r s =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, s), t)
  have hfSmooth :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I ∞ (fun q : Real × Real => f q.1 q.2) := by
    have hincl : ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        (((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real)).prod
            (modelWithCornersSelf Real Real))
        ∞ (fun q : Real × Real => ((q.1, q.2), t)) :=
      (contMDiff_fst.prodMk contMDiff_snd).prodMk contMDiff_const
    exact (intrinsicLaunch3_smooth (I := I) g hEnorm p u a b).comp hincl
  have hf :
      DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.IsSmoothVariation
        (I := I) f := by
    exact hfSmooth.of_le ENat.LEInfty.out
  exact
    DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.commute_ds_dt_intrinsic
      (I := I) g f hf 0

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunch_dmix0
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) :
    let f : Real → Real → M := fun r t =>
      intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
    let V : ∀ r t : Real, TangentSpace I (f r t) := fun r t =>
      intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t)
    Comparison.Variation.Covariant.TwoParameterFields.covSnd (I := I) g f
      (fun r t => Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f V r t) 0 0 = 0 := by
  dsimp only
  let f : Real → Real → M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
  let V : ∀ r t : Real, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t)
  change Comparison.Variation.Covariant.TwoParameterFields.covSnd (I := I) g f
    (fun r t => Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f V r t) 0 0 = 0
  have hfSmooth :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I ∞ (fun q : Real × Real => f q.1 q.2) := by
    have hincl :
        ContMDiff
          ((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real))
          (((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real)).prod
              (modelWithCornersSelf Real Real))
          ∞ (fun q : Real × Real => ((q.1, (0 : Real)), q.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    exact (intrinsicLaunch3_smooth (I := I) g hEnorm p u a b).comp hincl
  have hf : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) f :=
    hfSmooth.of_le ENat.LEInfty.out
  have hV :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, V] using
      intrinsicLaunchJ_smooth (I := I) g hEnorm p u a b
  have hcomm :=
    Comparison.Variation.Covariant.cov_commute_smooth (I := I) g f hf V 0 hV
  let A : ∀ r : Real, TangentSpace I (f r 0) := fun r =>
    Comparison.Variation.Covariant.TwoParameterFields.covSnd (I := I) g f V r 0
  have hf0 : (fun r : Real => f r 0) =ᶠ[𝓝 (0 : Real)]
      (fun _ : Real => p) := by
    filter_upwards with r
    exact Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p _
  have hA0 : ∀ᶠ r in 𝓝 (0 : Real), (A r : E) = b := by
    filter_upwards with r
    exact intrinsic_varSnd_initial_covariant_derivative (I := I) g hEnorm p u a b r
  have hleftCongr :=
    Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g A
      (fun _ : Real => (show TangentSpace I p from b)) hf0 hA0
  have hconst :=
    Connection.ParallelTransport.Derivative.covDerivAlong_const (I := I) g p
      (fun _ : Real => (show TangentSpace I p from b)) 0 (by fun_prop)
  have hconst' :
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong.covDerivAlong
          (I := I) g (fun _ : Real => p)
          (fun _ : Real => (show TangentSpace I p from b)) 0 : E) =
        deriv (fun _ : Real => (b : E)) 0 := by
    convert hconst using 1
    rfl
  have hleftCongr' :
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong.covDerivAlong
          (I := I) g (fun r : Real => f r 0) A 0 : E) =
        (DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong.covDerivAlong
          (I := I) g (fun _ : Real => p)
          (fun _ : Real => (show TangentSpace I p from b)) 0 : E) := by
    convert congrArg (fun z => (z : E)) hleftCongr using 1
    rfl
  have hderiv : deriv (fun _ : Real => (b : E)) 0 = 0 := deriv_const _ _
  have hleft :
      (Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f
        (fun r t => Comparison.Variation.Covariant.TwoParameterFields.covSnd (I := I) g f V r t) 0 0 : E) = 0 := by
    change
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong.covDerivAlong
        (I := I) g (fun r : Real => f r 0) A 0 : E) = 0
    exact hleftCongr'.trans (hconst'.trans hderiv)
  have hV00 : V 0 0 = 0 :=
    intrinsicLaunchJ_time0 (I := I) g hEnorm p u a b 0
  have hcurv :
      ((DifferentialGeometry.Geometry.Curvature.riemannOp
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
        (f 0 0))
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun r : Real => f r 0) 0 (1 : Real))
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun t : Real => f 0 t) 0 (1 : Real))
        (V 0 0) : E) = 0 := by
    rw [hV00]
    exact map_zero _
  change
    (Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f
        (fun r t => Comparison.Variation.Covariant.TwoParameterFields.covSnd (I := I) g f V r t) 0 0 : E) -
      (Comparison.Variation.Covariant.TwoParameterFields.covSnd (I := I) g f
        (fun r t => Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f V r t) 0 0 : E) =
      _ at hcomm
  have hcomm_new := hcomm
  change
    (Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f
        (fun r t => Comparison.Variation.Covariant.TwoParameterFields.covSnd (I := I) g f V r t) 0 0 : E) -
      (Comparison.Variation.Covariant.TwoParameterFields.covSnd (I := I) g f
        (fun r t => Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f V r t) 0 0 : E) =
      (((Curvature.riemannOp (Connection.leviCivitaConnection g) (f 0 0))
          (((mfderiv% fun r ↦ f r 0) 0) 1))
        (((mfderiv% fun t ↦ f 0 t) 0) 1)) (V 0 0) at hcomm_new
  rw [hleft] at hcomm_new
  have hzero := hcomm_new.trans hcurv
  simpa only [zero_sub, neg_eq_zero] using hzero

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicLaunch_var_eq
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (t : Real) :
    let f : Real → Real → M := fun r v =>
      intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), v)
    let V : ∀ r v : Real, TangentSpace I (f r v) := fun r v =>
      intrinsicLaunchJ (I := I) g hEnorm p u a b (r, v)
    Comparison.Variation.Covariant.TwoParameterFields.covSnd2 (I := I) g f
          (fun r v => Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f V r v) 0 t +
        Comparison.Variation.Covariant.TwoParameterFields.jacobianCurv (I := I) g f
          (fun r v => Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f V r v) 0 t =
      Comparison.Variation.Covariant.TwoParameterFields.jacobianVarForce (I := I) g f V t := by
  let f : Real → Real → M := fun r v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), v)
  let V : ∀ r v : Real, TangentSpace I (f r v) := fun r v =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, v)
  change
    Comparison.Variation.Covariant.TwoParameterFields.covSnd2 (I := I) g f
          (fun r v => Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f V r v) 0 t +
        Comparison.Variation.Covariant.TwoParameterFields.jacobianCurv (I := I) g f
          (fun r v => Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f V r v) 0 t =
      Comparison.Variation.Covariant.TwoParameterFields.jacobianVarForce (I := I) g f V t
  have hfSmooth :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I ∞ (fun q : Real × Real => f q.1 q.2) := by
    have hincl :
        ContMDiff
          ((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real))
          (((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real)).prod
              (modelWithCornersSelf Real Real))
          ∞ (fun q : Real × Real => ((q.1, (0 : Real)), q.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    exact (intrinsicLaunch3_smooth (I := I) g hEnorm p u a b).comp hincl
  have hf : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) f :=
    hfSmooth.of_le ENat.LEInfty.out
  have hV :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, V] using
      intrinsicLaunchJ_smooth (I := I) g hEnorm p u a b
  have hJacobian : ∀ r : Real,
      Comparison.Variation.Jacobi.IsJacobiAlong (I := I) g (fun v : Real => f r v)
        (fun v : Real => V r v) := by
    intro r
    simpa only [f, V, intrinsicLaunchJ_eq] using
      intrinsicLaunch_jacobi (I := I) g hEnorm p u a b r
  have hGeo : ∀ r : Real,
      DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesic
        (I := I) g (fun v : Real => f r v) := by
    intro r
    simpa only [f, intrinsicLaunch3, zero_smul, add_zero] using
      Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from u + r • a)
  exact Comparison.Variation.Covariant.jacobi_var_eq (I := I) g f hf V hV hJacobian hGeo t

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
noncomputable def intrinsicJetResidual
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (q : Real × Real) :
    TangentSpace I
      (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)) :=
  let f : Real -> Real -> M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
  let V : ∀ r t : Real, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t)
  Comparison.Variation.Covariant.jacobianJetResidual (I := I) g f V n q.1 q.2

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
noncomputable def intrinsicJetCorrection
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (q : Real × Real) :
    TangentSpace I
      (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)) :=
  let f : Real -> Real -> M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
  let V : ∀ r t : Real, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t)
  Comparison.Variation.Covariant.jacobianJetCorrection (I := I) g f V n q.1 q.2

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
@[simp]
theorem intrinsicJetResidual_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (r t : Real) :
    intrinsicJetResidual (I := I) g hEnorm p u a b 0 (r, t) = 0 := by
  let γ : Real -> M := fun v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), v)
  let J : ∀ v : Real, TangentSpace I (γ v) := fun v =>
    mfderiv (modelWithCornersSelf Real Real) I
      (fun s : Real =>
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, s), v))
      0 (1 : Real)
  have hfield :
      (fun v : Real => intrinsicLaunchJ (I := I) g hEnorm p u a b (r, v)) =
        J := by
    funext v
    exact intrinsicLaunchJ_eq (I := I) g hEnorm p u a b (r, v)
  change Comparison.Variation.Jacobi.IsJacobiAt (I := I) g γ
    (fun v : Real => intrinsicLaunchJ (I := I) g hEnorm p u a b (r, v)) t
  rw [hfield]
  exact intrinsicLaunch_jacobi (I := I) g hEnorm p u a b r t

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicJetCurv_smooth
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) :
    let f : Real -> Real -> M := fun r t =>
      intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
    ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f q.1 q.2)
          (Comparison.Variation.Covariant.TwoParameterFields.jacobianCurv (I := I) g f
            (fun r t =>
              intrinsicLaunchJet (I := I) g hEnorm p u a b n (r, t))
            q.1 q.2) : TangentBundle I M)) := by
  dsimp only
  let f : Real -> Real -> M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
  let W : ∀ r t : Real, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJet (I := I) g hEnorm p u a b n (r, t)
  have hW :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (W q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, W] using
      intrinsicLaunchJet_smooth (I := I) g hEnorm p u a b n
  have hT :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2)
            (Comparison.Variation.Covariant.TwoParameterFields.varSnd (I := I) f q.1 q.2) :
              TangentBundle I M)) := by
    have hdir :=
      intrinsicLaunchDir_smooth (I := I) g hEnorm p u a b
        (((0 : Real), (0 : Real)), (1 : Real))
    simpa only [f, intrinsicLaunchT_eq] using hdir
  have hcurv :=
    Comparison.Variation.Covariant.jacobianCurv_smooth (I := I) g f W hW hT
  simpa only [f, W] using hcurv

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem intrinsicJetResidual_succ
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (r t : Real) :
    let f : Real -> Real -> M := fun s v =>
      intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)
    intrinsicJetResidual (I := I) g hEnorm p u a b (Nat.succ n) (r, t) =
      Comparison.Variation.Covariant.TwoParameterFields.covFst (I := I) g f
          (fun s v =>
            intrinsicJetResidual (I := I) g hEnorm p u a b n (s, v))
          r t -
        intrinsicJetCorrection (I := I) g hEnorm p u a b n (r, t) := by
  dsimp only
  let f : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)
  let V : ∀ s v : Real, TangentSpace I (f s v) := fun s v =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (s, v)
  have hfSmooth :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I ∞ (fun q : Real × Real => f q.1 q.2) := by
    have hincl :
        ContMDiff
          ((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real))
          (((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real)).prod
              (modelWithCornersSelf Real Real))
          ∞ (fun q : Real × Real => ((q.1, (0 : Real)), q.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    exact (intrinsicLaunch3_smooth (I := I) g hEnorm p u a b).comp hincl
  have hf : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) f :=
    hfSmooth.of_le ENat.LEInfty.out
  have hV :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, V] using
      intrinsicLaunchJ_smooth (I := I) g hEnorm p u a b
  have hJn := intrinsicJetCurv_smooth (I := I) g hEnorm p u a b n
  have hrec :=
    Comparison.Variation.Covariant.jacobianJetResidual_succ (I := I) g f hf V hV n hJn r t
  simpa only [intrinsicJetResidual, intrinsicJetCorrection, f, V] using hrec




end DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
