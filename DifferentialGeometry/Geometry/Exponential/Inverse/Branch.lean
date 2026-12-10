module

public import DifferentialGeometry.Geometry.Exponential.ConjugatePoint.Basic
public import DifferentialGeometry.Geometry.Exponential.Inverse.Branch.Defs
public import DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.IntrinsicDerivative
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section


set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Exponential.Inverse




section ChartDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem hasFDerivAt_chart
    {f : E → M} {u : E}
    (hf : MDifferentiableAt 𝓘(Real, E) I f u) :
    HasFDerivAt
      ((extChartAt I (f u)) ∘ f)
      (Branch.modelMFDerivAt (I := I) f u)
      u := by
  have hf' : HasMFDerivAt 𝓘(Real, E) I f u
      (mfderiv 𝓘(Real, E) I f u) :=
    hf.hasMFDerivAt
  have hchart : HasMFDerivAt I 𝓘(Real, E) (extChartAt I (f u)) (f u)
      (ContinuousLinearMap.id Real E) := by
    have h :=
      (mdifferentiableAt_extChartAt (I := I)
        (mem_chart_source H (f u))).hasMFDerivAt
    rw [mfderiv_extChartAt_self (I := I) (x := f u)] at h
    exact h
  have hcomp : HasMFDerivAt 𝓘(Real, E) 𝓘(Real, E)
      ((extChartAt I (f u)) ∘ f) u
      ((ContinuousLinearMap.id Real E).comp
        (mfderiv 𝓘(Real, E) I f u)) :=
    hchart.comp u hf'
  have hcomp' := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  exact hcomp'.congr_fderiv (by
    ext v
    with_unfolding_all rfl)

end ChartDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [Module.Finite Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

namespace Branch.ExponentialInverseBranch

theorem right_inv
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M} (B : ExponentialInverseBranch (I := I) g hEnorm p)
    {y : M} (hy : y ∈ B.dom) :
    Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv y)) = y := by
  have hu : B.inv y ∈ B.hom.source := B.hom.map_target hy
  calc
    Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv y)) =
      B.hom (B.inv y) := B.hom_eq hu
    _ = y := B.hom.right_inv hy

theorem left_inv
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M} (B : ExponentialInverseBranch (I := I) g hEnorm p)
    {u : E} (hu : u ∈ B.hom.source) :
    B.inv
        (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
          ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm u)) = u := by
  calc
    B.inv
        (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
          ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm u)) =
      B.inv (B.hom u) := congrArg B.inv (B.hom_eq hu)
    _ = u := B.hom.left_inv hu

theorem inv_contMDiffOn
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M} (B : ExponentialInverseBranch (I := I) g hEnorm p) :
    ContMDiffOn I 𝓘(Real, E) ∞ B.inv B.dom := by
  exact B.hom.contMDiffOn_invFun

end Branch.ExponentialInverseBranch

private theorem branch_of_inj
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {p : M} {u : E}
    (hu : Function.Injective
      (Branch.modelMFDerivAt (I := I)
        (fun z : E =>
          Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
            ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm z))
        u)) :
    ∃ B : Branch.ExponentialInverseBranch (I := I) g hEnorm p, u ∈ B.hom.source := by
  classical
  let f : E → M := fun z : E =>
    Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
      ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm z)
  have hf : ContMDiff 𝓘(Real, E) I ∞ f :=
    Intrinsic.intrinsicFiber_smooth (I := I) g hEnorm p
  let A := Branch.modelMFDerivAt (I := I) f u
  have hAinj : Function.Injective A := by
    simpa only [f, A] using hu
  have hAsurj : Function.Surjective A :=
    LinearMap.surjective_of_injective hAinj
  let D : E ≃L[Real] E :=
    ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hAinj)
      (LinearMap.range_eq_top.mpr hAsurj)
  have hAinv : A.IsInvertible := by
    refine ⟨D, ?_⟩
    rfl
  have hDinv : (mfderiv 𝓘(Real, E) I f u).IsInvertible := by
    simpa only [A, Branch.modelMFDerivAt, ContinuousLinearMap.isInvertible_comp_equiv,
      ContinuousLinearMap.isInvertible_equiv_comp] using hAinv
  have hfu : MDifferentiableAt 𝓘(Real, E) I f u :=
    hf.contMDiffAt.mdifferentiableAt (by simp)
  have hfd_u : (fderiv Real
      (writtenInExtChartAt 𝓘(Real, E) I u f)
      (extChartAt 𝓘(Real, E) u u)).IsInvertible :=
    hfu.isInvertible_mfderiv_iff.mp hDinv
  have hf1 : ContMDiffAt 𝓘(Real, E) I 1 f u :=
    hf.contMDiffAt.of_le (by exact_mod_cast le_top)
  obtain ⟨Ψ, huΨ, hEqΨ⟩ :=
    DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.contMDiffAt_isLocalDiffeomorphAt
      (I := 𝓘(Real, E)) (J := I)
      (n := 1) le_rfl
      (by exact_mod_cast (WithTop.one_ne_top : (1 : ℕ∞) ≠ ⊤))
      hf1 hfd_u
  have hinv_source : ∀ z ∈ Ψ.source,
      (fderiv Real
        (writtenInExtChartAt 𝓘(Real, E) I z f)
        (extChartAt 𝓘(Real, E) z z)).IsInvertible := by
    intro z hz
    have hloc : IsLocalDiffeomorphAt 𝓘(Real, E) I 1 f z :=
      ⟨Ψ, hz, hEqΨ⟩
    have hDzinv : (mfderiv 𝓘(Real, E) I f z).IsInvertible :=
      ⟨hloc.mfderivToContinuousLinearEquiv one_ne_zero,
        hloc.mfderivToContinuousLinearEquiv_coe one_ne_zero⟩
    exact (hf.contMDiffAt.mdifferentiableAt (by simp)).isInvertible_mfderiv_iff.mp hDzinv
  obtain ⟨Φ, huΦ, -, hEqΦ⟩ :=
    DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.exists_partialDiffeomorph_of_contMDiffOn_infty (I := 𝓘(Real, E)) (J := I)
      Ψ.open_source huΨ hf.contMDiffOn hinv_source
  exact ⟨⟨Φ, hEqΦ⟩, huΦ⟩

theorem branch_of_not_conj
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {p : M} {u : TangentSpace I p}
    (hu : ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
      (tangentSpaceModelContinuousLinearEquiv (I := I) p u)) :
    ∃ B : Branch.ExponentialInverseBranch (I := I) g hEnorm p,
      tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source := by
  classical
  apply branch_of_inj (I := I) g hEnorm
  have hu' : Function.Injective fun w : E =>
      mfderiv 𝓘(Real, E) I
        (fun z : E => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
          ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm z))
            (tangentSpaceModelContinuousLinearEquiv (I := I) p u)
        ((tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(Real, E))
            (tangentSpaceModelContinuousLinearEquiv (I := I) p u)).symm w) :=
    Classical.not_not.mp (by
      with_unfolding_all exact hu)
  intro v w hvw
  apply hu'
  exact (tangentSpaceModelContinuousLinearEquiv (I := I)
    (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
      ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm
        (tangentSpaceModelContinuousLinearEquiv (I := I) p u)))).injective hvw

namespace Branch.ExponentialInverseBranch

theorem not_conj
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M} (B : ExponentialInverseBranch (I := I) g hEnorm p)
    {u : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source) :
    ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
      (tangentSpaceModelContinuousLinearEquiv (I := I) p u) := by
  classical
  let f : E → M := fun z : E =>
    Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
      ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm z)
  have hloc : IsLocalDiffeomorphAt 𝓘(Real, E) I ∞ f
      (tangentSpaceModelContinuousLinearEquiv (I := I) p u) :=
    ⟨B.hom, hu, B.hom_eq⟩
  let D := hloc.mfderivToContinuousLinearEquiv (by simp)
  have hinj := D.injective
  intro hconj
  have hnotinj : ¬ Function.Injective fun w : E =>
      mfderiv 𝓘(Real, E) I f (tangentSpaceModelContinuousLinearEquiv (I := I) p u)
        ((tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(Real, E))
            (tangentSpaceModelContinuousLinearEquiv (I := I) p u)).symm w) := by
    with_unfolding_all exact hconj
  apply hnotinj
  intro v w hvw
  apply (tangentSpaceModelContinuousLinearEquiv
    (I := 𝓘(Real, E))
      (tangentSpaceModelContinuousLinearEquiv (I := I) p u)).symm.injective
  exact hinj hvw

end Branch.ExponentialInverseBranch

theorem exists_exponentialInverseBranch_zero_mem
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) (p : M) :
    ∃ B : Branch.ExponentialInverseBranch g hEnorm p, (0 : E) ∈ B.hom.source := by
  have hzero : ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p (0 : E) := by
    unfold ConjugatePoint.IsConjVec
    simp only [not_not]
    have hfun : (fun b : E => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm b)) =
        fun b : E => Intrinsic.Geodesic.expMapIntrinsic g hEnorm p (show TangentSpace I p from b) := by
      funext b
      rw [tangentSpaceModelContinuousLinearEquiv_symm_apply]
    rw [hfun, Smoothness.AtZero.mfderiv_expMapIntrinsic_at_zero g hEnorm p]
    intro a b hab
    have habModel := congrArg (tangentSpaceModelContinuousLinearEquiv (I := I)
      (Intrinsic.Geodesic.expMapIntrinsic g hEnorm p
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (0 : E)))) hab
    change a = b at habModel
    exact habModel
  obtain ⟨B, hB⟩ := branch_of_not_conj g hEnorm (u := (0 : TangentSpace I p))
    (by simpa only [map_zero] using hzero)
  exact ⟨B, by simpa only [map_zero] using hB⟩




end DifferentialGeometry.Geometry.Exponential.Inverse
