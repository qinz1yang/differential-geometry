module

public import DifferentialGeometry.Geometry.Metric.Pullback.Local.Defs
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross

public section

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold
open DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric

variable {E F H G Q N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [TopologicalSpace P] [ChartedSpace G P]

theorem pullbackMetricCross_symm_comp_inner (g : SmoothRiemannianMetric I Q)
    (e : Q ≃ₘ⟮I, I⟯ N) (f : P → Q) (hf : ContMDiff J I ∞ f)
    (x : P) (V W : TangentSpace J x) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e.symm).inner (e (f x))
      (mfderiv J I (e ∘ f) x V) (mfderiv J I (e ∘ f) x W) =
        g.inner (f x) (mfderiv J I f x V) (mfderiv J I f x W) := by
  let : T2Space Q := e.toHomeomorph.symm.t2Space
  have he : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e.symm) e = g :=
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_symm_eq_iff.mpr rfl
  conv_rhs => rw [← he]
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
    mfderiv_comp x (e.contMDiff.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  rfl


omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
theorem localPullInner_comp [IsManifold J ∞ P]
    {ER HR : Type*} [NormedAddCommGroup ER] [NormedSpace ℝ ER]
    [TopologicalSpace HR] {IR : ModelWithCorners ℝ ER HR}
    {R : Type*} [TopologicalSpace R] [ChartedSpace HR R] [IsManifold IR ∞ R]
    (g : SmoothRiemannianMetric IR R) (c : P → R) (hc : ContMDiff J IR ∞ c)
    (h : SmoothRiemannianMetric J P)
    (hind : ∀ (x : P) (v w : TangentSpace J x), h.inner x v w =
      g.inner (c x) (mfderiv J IR c x v) (mfderiv J IR c x w))
    (L : Q → P) (phi : Q → R) (U : Set Q)
    (hL : ContMDiffOn I J ∞ L U) (hU : IsOpen U)
    (hb : ∀ p ∈ U, c (L p) = phi p) {p : Q} (hp : p ∈ U) :
    localPullInner (I := I) (J := J) h L p =
      localPullInner (I := I) (J := IR) g phi p := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hnhds : U ∈ nhds p := hU.mem_nhds hp
  have hLd : MDifferentiableAt I J L p :=
    (hL.contMDiffAt hnhds).mdifferentiableAt hn
  have hcd : MDifferentiableAt J IR c (L p) := (hc (L p)).mdifferentiableAt hn
  have hev : phi =ᶠ[nhds p] c ∘ L :=
    Filter.eventuallyEq_of_mem hnhds (fun q hq => (hb q hq).symm)
  have hder : mfderiv I IR phi p =
      (mfderiv J IR c (L p)).comp (mfderiv I J L p) := by
    rw [hev.mfderiv_eq]
    exact mfderiv_comp p hcd hLd
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [localPullInner_apply (I := I) (J := J),
    localPullInner_apply (I := I) (J := IR), hind, hder, ← hb p hp]
  rfl

end DifferentialGeometry.Geometry.Metric
