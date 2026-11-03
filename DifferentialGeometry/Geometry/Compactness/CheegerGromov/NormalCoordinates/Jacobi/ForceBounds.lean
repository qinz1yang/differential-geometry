module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Instances
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.JacobiJets
public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ForceBounds
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.BoundedGeometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
theorem jacobi_variation_force_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    {C0 C1 : Real}
    (h0 : HasCurvDerivBound (I := I) P 0 C0)
    (h1 : HasCurvDerivBound (I := I) P 1 C1) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    ∀ (f : Real -> Real -> P.M)
      (V : ∀ s t : Real, TangentSpace I (f s t)) (t : Real),
      ContMDiff 𝓘(Real, Real) I ∞ (fun v : Real => f 0 v) ->
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun v : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f 0 v) (Geometry.Riemannian.Variation.varFst (I := I) f 0 v) :
              TangentBundle I P.M)) ->
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun v : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f 0 v) (Geometry.Riemannian.Variation.varSnd (I := I) f 0 v) :
              TangentBundle I P.M)) ->
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun v : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f 0 v) (V 0 v) : TangentBundle I P.M)) ->
      ContMDiff 𝓘(Real, Real) I ∞ (fun s : Real => f s t) ->
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f s t) (V s t) : TangentBundle I P.M)) ->
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f s t) (Geometry.Riemannian.Variation.varSnd (I := I) f s t) :
              TangentBundle I P.M)) ->
      let A := Geometry.Riemannian.Variation.varFst (I := I) f 0 t
      let T := Geometry.Riemannian.Variation.varSnd (I := I) f 0 t
      let J := V 0 t
      let K :=
        Geometry.Riemannian.Variation.covSnd (I := I) P.metric f
          (fun s v => Geometry.Riemannian.Variation.varFst (I := I) f s v)
          0 t
      let DJ :=
        Geometry.Riemannian.Variation.covSnd (I := I) P.metric f V 0 t
      let F :=
        Geometry.Riemannian.Variation.jacobianVarForce (I := I) P.metric f V t
      let L : TangentSpace I (f 0 t) -> Real :=
        fun z => Real.sqrt (P.metric.inner (f 0 t) z z)
      L F <=
        C1 * L T * L A * L T * L J +
          C0 * L K * L T * L J +
          2 * (C0 * L A * L T * L DJ) +
          C1 * L A * L J * L T * L T +
          C0 * L J * L K * L T +
          C0 * L J * L T * L K := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : T2Space P.M := P.t2
  intro f V t hγt hAt hTt hJt hγs hJs hTs
  exact Geometry.Riemannian.Variation.jacobi_variation_force_le
    (I := I) P.metric (C0 := C0) (C1 := C1)
    (fun x => h0 x) (fun x => h1 x) f V t
    hγt hAt hTt hJt hγs hJs hTs

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem intrinsic_jacobi_force_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    {C0 C1 : Real}
    (h0 : HasCurvDerivBound (I := I) P 0 C0)
    (h1 : HasCurvDerivBound (I := I) P 1 C1)
    (p : P.M) (u a b : E) (t : Real) :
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
      MetricComplete.complete (I := I) P hcomplete
    let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (P.metric.inner x v v)) := by
      intro x v
      exact Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) P.metric x v
    let f : Real → Real → P.M := fun s v =>
      Geometry.Riemannian.Exponential.intrinsicLaunch3
        (I := I) P.metric hEnorm p u a b ((s, 0), v)
    let V : ∀ s v : Real, TangentSpace I (f s v) := fun s v =>
      Geometry.Riemannian.Exponential.intrinsicLaunchJ
        (I := I) P.metric hEnorm p u a b (s, v)
    let A := Geometry.Riemannian.Variation.varFst (I := I) f 0 t
    let T := Geometry.Riemannian.Variation.varSnd (I := I) f 0 t
    let J := V 0 t
    let K :=
      Geometry.Riemannian.Variation.covSnd (I := I) P.metric f
        (fun s v => Geometry.Riemannian.Variation.varFst (I := I) f s v)
        0 t
    let DJ :=
      Geometry.Riemannian.Variation.covSnd (I := I) P.metric f V 0 t
    let F :=
      Geometry.Riemannian.Variation.jacobianVarForce (I := I) P.metric f V t
    let L : TangentSpace I (f 0 t) → Real :=
      fun z => Real.sqrt (P.metric.inner (f 0 t) z z)
    L F <=
      C1 * L T * L A * L T * L J +
        C0 * L K * L T * L J +
        2 * (C0 * L A * L T * L DJ) +
        C1 * L A * L J * L T * L T +
        C0 * L J * L K * L T +
        C0 * L J * L T * L K := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : T2Space P.M := P.t2
  let : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let : EMetricSpace P.M := P.emetricSpace (I := I)
  let : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (P.metric.inner x v v)) := by
    intro x v
    exact Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
      (I := I) P.metric x v
  let f : Real → Real → P.M := fun s v =>
    Geometry.Riemannian.Exponential.intrinsicLaunch3
      (I := I) P.metric hEnorm p u a b ((s, 0), v)
  let V : ∀ s v : Real, TangentSpace I (f s v) := fun s v =>
    Geometry.Riemannian.Exponential.intrinsicLaunchJ
      (I := I) P.metric hEnorm p u a b (s, v)
  let Q := (modelWithCornersSelf Real Real).prod
    (modelWithCornersSelf Real Real)
  have hf :
      ContMDiff Q I ∞ (fun q : Real × Real => f q.1 q.2) := by
    have hincl :
        ContMDiff Q
          (((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real)).prod
              (modelWithCornersSelf Real Real))
          ∞ (fun q : Real × Real => ((q.1, (0 : Real)), q.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    exact
      (Geometry.Riemannian.Exponential.intrinsicLaunch3_smooth
        (I := I) P.metric hEnorm p u a b).comp hincl
  have hV :
      ContMDiff Q I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f q.1 q.2) (V q.1 q.2) : TangentBundle I P.M)) := by
    simpa only [f, V] using
      Geometry.Riemannian.Exponential.intrinsicLaunchJ_smooth
        (I := I) P.metric hEnorm p u a b
  have hA :
      ContMDiff Q I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f q.1 q.2)
            (Geometry.Riemannian.Variation.varFst
              (I := I) f q.1 q.2) : TangentBundle I P.M)) := by
    change ContMDiff Q (I.prod 𝓘(Real, E)) ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
          (f q.1 q.2)
          (Geometry.Riemannian.Variation.varFst
            (I := I) f q.1 q.2) : TangentBundle I P.M))
    refine ContMDiff.congr
      (Geometry.Riemannian.Exponential.intrinsicLaunchDir_smooth
        (I := I) P.metric hEnorm p u a b ((1, 0), 0)) ?_
    intro q
    apply TotalSpace.ext
    · rfl
    · exact heq_of_eq
        (Geometry.Riemannian.Exponential.intrinsicLaunchA_eq
          (I := I) P.metric hEnorm p u a b q).symm
  have hT :
      ContMDiff Q I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f q.1 q.2)
            (Geometry.Riemannian.Variation.varSnd
              (I := I) f q.1 q.2) : TangentBundle I P.M)) := by
    change ContMDiff Q (I.prod 𝓘(Real, E)) ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
          (f q.1 q.2)
          (Geometry.Riemannian.Variation.varSnd
            (I := I) f q.1 q.2) : TangentBundle I P.M))
    refine ContMDiff.congr
      (Geometry.Riemannian.Exponential.intrinsicLaunchDir_smooth
        (I := I) P.metric hEnorm p u a b ((0, 0), 1)) ?_
    intro q
    apply TotalSpace.ext
    · rfl
    · exact heq_of_eq
        (Geometry.Riemannian.Exponential.intrinsicLaunchT_eq
          (I := I) P.metric hEnorm p u a b q).symm
  have hzero :
      ContMDiff (modelWithCornersSelf Real Real) Q ∞
        (fun v : Real => ((0 : Real), v)) :=
    contMDiff_const.prodMk contMDiff_id
  have ht :
      ContMDiff (modelWithCornersSelf Real Real) Q ∞
        (fun s : Real => (s, t)) :=
    contMDiff_id.prodMk contMDiff_const
  have hγt :
      ContMDiff (modelWithCornersSelf Real Real) I ∞
        (fun v : Real => f 0 v) :=
    hf.comp hzero
  have hAt :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun v : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f 0 v)
            (Geometry.Riemannian.Variation.varFst
              (I := I) f 0 v) : TangentBundle I P.M)) :=
    hA.comp hzero
  have hTt :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun v : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f 0 v)
            (Geometry.Riemannian.Variation.varSnd
              (I := I) f 0 v) : TangentBundle I P.M)) :=
    hT.comp hzero
  have hJt :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun v : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f 0 v) (V 0 v) : TangentBundle I P.M)) :=
    hV.comp hzero
  have hγs :
      ContMDiff (modelWithCornersSelf Real Real) I ∞
        (fun s : Real => f s t) :=
    hf.comp ht
  have hJs :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f s t) (V s t) : TangentBundle I P.M)) :=
    hV.comp ht
  have hTs :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f s t)
            (Geometry.Riemannian.Variation.varSnd
              (I := I) f s t) : TangentBundle I P.M)) :=
    hT.comp ht
  exact Geometry.Riemannian.Variation.jacobi_variation_force_le
    (I := I) P.metric (C0 := C0) (C1 := C1)
    (fun x => h0 x) (fun x => h1 x) f V t
    hγt hAt hTt hJt hγs hJs hTs

end CheegerGromovCompactness
end DifferentialGeometry

end
