module

public import DifferentialGeometry.Geometry.Metric.Construction.Existence
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H}
variable {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners Real F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N]

theorem Local.infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by decide

noncomputable def localPullInner
    (g : SmoothRiemannianMetric J N) (f : M → N) (x : M) :
    TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real :=
  let D : TangentSpace I x →L[Real] TangentSpace J (f x) :=
    mfderiv I J f x
  (ContinuousLinearMap.precomp Real D).comp ((g.inner (f x)).comp D)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] in
theorem localPullInner_apply
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (x : M) (v w : TangentSpace I x) :
    localPullInner (I := I) (J := J) g f x v w =
      g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  simp only [localPullInner, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] in
theorem localPullInner_symm
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (x : M) (v w : TangentSpace I x) :
    localPullInner (I := I) (J := J) g f x v w =
      localPullInner (I := I) (J := J) g f x w v := by
  rw [localPullInner_apply, localPullInner_apply]
  exact g.symm (f x) _ _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] in
theorem localPullInner_pos
    (g : SmoothRiemannianMetric J N) {f : M → N}
    (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < localPullInner (I := I) (J := J) g f x v v := by
  rw [localPullInner_apply]
  have hD :
      mfderiv I J f x v ≠ 0 := by
    intro hzero
    apply hv
    exact hinj x (by simpa only [map_zero] using hzero)
  exact g.pos (f x) _ hD

omit [FiniteDimensional ℝ F] [IsManifold I ∞ M] in
theorem localPullInner_bdd
    (g : SmoothRiemannianMetric J N) {f : M → N}
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    ∀ x : M, Bornology.IsVonNBounded Real
      {v : TangentSpace I x |
        localPullInner (I := I) (J := J) g f x v v < 1} := by
  intro x
  exact Geometry.posDef_isVonNBounded (E := E)
    (localPullInner (I := I) (J := J) g f x)
    (localPullInner_pos (I := I) (J := J) g hinj x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem push_smooth
    {f : M → N} (hf : ContMDiff I J ∞ f)
    (Y : ∀ x : M, TangentSpace I x)
    (hY : ContMDiff I (I.prod 𝓘(Real, E)) ∞
      (fun x : M => TotalSpace.mk' E
        (E := TangentSpace I) x (Y x))) :
    ContMDiff I (J.prod 𝓘(Real, F)) ∞
      (fun x : M => TotalSpace.mk' F
        (E := (TangentSpace J : N → Type _))
        (f x) (mfderiv I J f x (Y x))) := by
  exact (hf.contMDiff_tangentMap (le_refl _)).comp hY

omit [FiniteDimensional ℝ F] in
theorem contMDiff_localPullInner
    [T2Space M]
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : ContMDiff I J ∞ f) :
    ContMDiff I (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) ∞
      (fun x : M => TotalSpace.mk' (E →L[Real] E →L[Real] Real) x
        (localPullInner (I := I) (J := J) g f x)) := by
  classical
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun x : M => TangentSpace I x →L[Real] Real)
    (φ := fun x : M => localPullInner (I := I) (J := J) g f x)
  intro Y
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun _ : M => Real)
    (φ := fun x : M =>
      localPullInner (I := I) (J := J) g f x (Y x))
  intro W
  have hY := push_smooth (I := I) (J := J)
    hf (fun x => Y x) Y.contMDiff
  have hW := push_smooth (I := I) (J := J)
    hf (fun x => W x) W.contMDiff
  have hg :
      ContMDiff I (J.prod 𝓘(Real, F →L[Real] F →L[Real] Real)) ∞
        (fun x : M => TotalSpace.mk'
          (F →L[Real] F →L[Real] Real)
          (E := fun y : N =>
            TangentSpace J y →L[Real] TangentSpace J y →L[Real] Real)
          (f x) (g.inner (f x))) :=
    g.contMDiff.comp hf
  have htotal :
      ContMDiff I (J.prod 𝓘(Real, Real)) ∞
        (fun x : M => TotalSpace.mk' Real
          (E := Bundle.Trivial N Real) (f x)
          (g.inner (f x)
            (mfderiv I J f x (Y x))
            (mfderiv I J f x (W x)))) :=
    ContMDiff.clm_bundle_apply₂
      (E₁ := fun y : N => TangentSpace J y)
      (E₂ := fun y : N => TangentSpace J y)
      (E₃ := fun _ : N => Real)
      (b := f)
      (ψ := fun x => g.inner (f x))
      (v := fun x => mfderiv I J f x (Y x))
      (w := fun x => mfderiv I J f x (W x))
      hg hY hW
  have hscalar :
      ContMDiff I 𝓘(Real, Real) ∞
        (fun x : M =>
          g.inner (f x)
            (mfderiv I J f x (Y x))
            (mfderiv I J f x (W x))) := by
    intro x
    have hx := htotal x
    rw [contMDiffAt_totalSpace_iff] at hx
    exact hx.2
  have hpull :
      ContMDiff I 𝓘(Real, Real) ∞
        (fun x : M =>
          localPullInner (I := I) (J := J) g f x (Y x) (W x)) := by
    simpa only [localPullInner_apply] using hscalar
  intro x
  rw [contMDiffAt_section_iff]
  refine hpull.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards with y
  rfl

noncomputable def SmoothRiemannianMetric.pullbackOfImmersion
    [T2Space M]
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : ContMDiff I J ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    SmoothRiemannianMetric I M where
  inner x := localPullInner (I := I) (J := J) g f x
  symm x v w := localPullInner_symm (I := I) (J := J) g f x v w
  pos x v hv := localPullInner_pos (I := I) (J := J) g hinj x v hv
  isVonNBounded := localPullInner_bdd (I := I) (J := J) g hinj
  contMDiff := contMDiff_localPullInner (I := I) (J := J) g f hf

noncomputable def localPullMetric
    [T2Space M]
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) :
    SmoothRiemannianMetric I M :=
  g.pullbackOfImmersion (I := I) f hf.contMDiff fun x => by
    rw [← hf.mfderivToContinuousLinearEquiv_coe Local.infty_ne_zero]
    exact (hf.mfderivToContinuousLinearEquiv Local.infty_ne_zero x).injective

omit [FiniteDimensional ℝ F] in
theorem SmoothRiemannianMetric.pullbackOfImmersion_inner
    [T2Space M]
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : ContMDiff I J ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (x : M) (v w : TangentSpace I x) :
    (g.pullbackOfImmersion (I := I) f hf hinj).inner x v w =
      g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) :=
  localPullInner_apply (I := I) (J := J) g f x v w

omit [FiniteDimensional ℝ F] in
theorem localPullMetric_inner
    [T2Space M]
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f)
    (x : M) (v w : TangentSpace I x) :
    (localPullMetric (I := I) (J := J) g f hf).inner x v w =
      g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) :=
  localPullInner_apply (I := I) (J := J) g f x v w

end DifferentialGeometry
