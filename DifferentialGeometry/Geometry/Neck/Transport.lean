module

public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Geometry.Neck.NormalizedDatum.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Geometry.Neck.NormalizedDatum

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Neck.normalizedDatum
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 3)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Fact (Module.finrank ℝ F = 3)]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

omit [Fact (Module.finrank ℝ E = 3)] [Fact (Module.finrank ℝ F = 3)] in
theorem transported_scalar (D : M ≃ₘ⟮I, J⟯ N) (x : M) :
    metricScalarAt (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g D.symm) (D x) = metricScalarAt g x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  rw [metricScalar_cross (E := F) (F := E) (H := H') (G := H) (M := N) (N := M)
      (I := J) (J := I) g D.symm (D x),
    D.symm_apply_apply]

omit [Fact (Module.finrank ℝ F = 3)] [J.Boundaryless] in
theorem transported_tensor (d : normalizedDatum g x₀ δ k)
    (D : M ≃ₘ⟮I, J⟯ N) (q : bufferedCylinder δ) (v w : TangentSpace DifferentialGeometry.Geometry.Neck.CylinderModel q) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g D.symm).inner ((D ∘ d.map) q)
      (mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel J (D ∘ d.map) q v) (mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel J (D ∘ d.map) q w) =
      g.inner (d.map q) (mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel I d.map q v) (mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel I d.map q w) := by
  have hcomp : (D.symm ∘ (D ∘ d.map) : bufferedCylinder δ → M) = d.map := by
    funext p; exact D.symm_apply_apply (d.map p)
  have hd := mfderiv_comp q
    (D.symm.contMDiff.mdifferentiable (by decide : (∞ : WithTop ℕ∞) ≠ 0) ((D ∘ d.map) q))
    ((D.contMDiff.comp d.smooth).mdifferentiable (by decide : (∞ : WithTop ℕ∞) ≠ 0) q)
  rw [hcomp] at hd
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (E := F) (F := E) (H := H') (G := H)
      (M := N) (N := M) (I := J) (J := I) g D.symm ((D ∘ d.map) q)
      (mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel J (D ∘ d.map) q v) (mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel J (D ∘ d.map) q w)]
  have hv := congrArg (fun A => A v) hd
  have hw := congrArg (fun A => A w) hd
  exact (congrArg₂ (fun a b => g.inner (D.symm (D (d.map q))) a b) hv.symm hw.symm).trans
    (by rw [D.symm_apply_apply])

def transported (d : normalizedDatum g x₀ δ k) (D : M ≃ₘ⟮I, J⟯ N) :
    normalizedDatum (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g D.symm) (D x₀) δ k := by
  let φ : bufferedCylinder δ → N := D ∘ d.map
  have hs : ContMDiff DifferentialGeometry.Geometry.Neck.CylinderModel J ∞ φ := D.contMDiff.comp d.smooth
  have hi : Injective φ := D.injective.comp d.injective
  have hm : ∀ q, Injective (mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel J φ q) := by
    intro q
    rw [show φ = D ∘ d.map from rfl,
      mfderiv_comp q (D.contMDiff.mdifferentiable (by decide : (∞ : WithTop ℕ∞) ≠ 0) (d.map q))
        (d.smooth.mdifferentiable (by decide : (∞ : WithTop ℕ∞) ≠ 0) q)]
    rw [← D.mfderivToContinuousLinearEquiv_coe (by simp)]
    simpa only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe] using
      (D.mfderivToContinuousLinearEquiv (by simp) (d.map q)).injective.comp (d.immersion q)
  have hp : 0 < metricScalarAt (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g D.symm) (D x₀) := by
    rw [transported_scalar]; exact d.scalar_pos
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = Module.finrank ℝ F := by
    rw [show Module.finrank ℝ F = 3 from Fact.out]; simp
  let hloc := isLocalDiffeomorph_of_injective_mfderiv φ hs hm hdim
  have he : pullbackMetricOfInjectiveLocalDiffeomorph
      (scaleMetric _ hp (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g D.symm)) φ hloc hi = d.normalizedMetric := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v w
    rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner, scaleMetric_inner,
      normalizedMetric_inner, transported_scalar]
    exact congrArg (fun t => metricScalarAt g x₀ * t) (transported_tensor d D q v w)
  refine
    { precision_pos := d.precision_pos
      precision_lt_one := d.precision_lt_one
      map := φ
      smooth := hs
      injective := hi
      immersion := hm
      center_eq := congrArg D d.center_eq
      scalar_pos := hp
      retainedSide := d.retainedSide
      error_lt := ?_ }
  change metricDerivENormSupOn (controlledCylinder δ) k
    (pullbackMetricOfInjectiveLocalDiffeomorph
      (scaleMetric _ hp (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g D.symm)) φ hloc hi)
      (referenceMetric δ) (referenceMetric δ) < _
  rw [he]
  exact d.error_lt

theorem transported_map (d : normalizedDatum g x₀ δ k) (D : M ≃ₘ⟮I, J⟯ N) :
    (d.transported D).map = D ∘ d.map := rfl

theorem transported_retainedSide (d : normalizedDatum g x₀ δ k) (D : M ≃ₘ⟮I, J⟯ N) :
    (d.transported D).retainedSide = d.retainedSide := rfl

theorem transported_normalizedMetric (d : normalizedDatum g x₀ δ k) (D : M ≃ₘ⟮I, J⟯ N) :
    (d.transported D).normalizedMetric = d.normalizedMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro q v w
  rw [normalizedMetric_inner, normalizedMetric_inner, transported_map, transported_scalar]
  exact congrArg (fun t => metricScalarAt g x₀ * t) (transported_tensor d D q v w)
end DifferentialGeometry.Geometry.Neck.normalizedDatum
