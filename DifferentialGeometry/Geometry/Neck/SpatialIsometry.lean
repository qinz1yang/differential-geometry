import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.LinearEquiv
import DifferentialGeometry.Geometry.Curvature.EmbeddingIsometry
import DifferentialGeometry.Analysis.InnerProductSpace.KernelSecondDerivative
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceForm
import DifferentialGeometry.Geometry.Metric.Variation.TimeDerivative
import DifferentialGeometry.Geometry.Neck.SpatialRestriction
import DifferentialGeometry.Geometry.TensorField.Alternating.Bundle.Defs
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonComposition
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Neck.Spatial
import DifferentialGeometry.Topology.Homotopy.LoopModel

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeSpaceModel ∞ N] [T2Space N]

theorem SpatialNeck.pushforwardOfInjectiveLocalIsometry
    {g : SmoothRiemannianMetric ThreeSpaceModel M} {h : SmoothRiemannianMetric ThreeSpaceModel N}
    {eps : ℝ} {p : M} (nk : SpatialNeck g eps p)
    (f : M → N) (hf : IsLocalDiffeomorph ThreeSpaceModel ThreeSpaceModel ∞ f) (hinj : Injective f)
    (hmetric : ∀ (x : M) (v w : TangentSpace ThreeSpaceModel x),
      g.inner x v w = h.inner (f x) (mfderiv ThreeSpaceModel ThreeSpaceModel f x v) (mfderiv ThreeSpaceModel ThreeSpaceModel f x w)) :
    ∃ out : SpatialNeck h eps (f p), out.center = nk.center ∧
      (∀ z, out.map z = f (nk.map z)) ∧ out.map.source = nk.map.source := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hne : (univ : Set M).Nonempty := ⟨p, mem_univ _⟩
  obtain ⟨F, hsource, _, hmap⟩ := IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    (fun x : (univ : Set M) => hf x.val) isOpen_univ hne hinj.injOn
  let Φ := partialDiffeomorphTransMixed nk.map F
  have hΦ (z : Cylinder) : Φ z = f (nk.map z) := by
    change F (nk.map z) = _
    exact congrFun hmap _
  have hsrc : Φ.source = nk.map.source := by
    ext z
    change (z ∈ nk.map.source ∧ nk.map z ∈ F.source) ↔ z ∈ nk.map.source
    rw [hsource]
    simp only [mem_univ, and_true]
  have hscalar : metricScalarAt g p = metricScalarAt h (f p) :=
    (curvature_of_injective_local_isometry g h f hf hinj hmetric p).1
  have hQ : 0 < metricScalarAt h (f p) := hscalar ▸ nk.Q_pos
  have hder (z : Cylinder) (hz : z ∈ nk.map.source) (v : TangentSpace CylinderModel z) :
      mfderiv CylinderModel ThreeSpaceModel Φ z v = mfderiv ThreeSpaceModel ThreeSpaceModel f (nk.map z) (mfderiv CylinderModel ThreeSpaceModel nk.map z v) := by
    have he : (Φ : Cylinder → N) = f ∘ nk.map := funext hΦ
    rw [he, mfderiv_comp z ((hf _).mdifferentiableAt (by simp))
      (nk.map.mdifferentiableAt (by simp) hz)]
    rfl
  let cmp : MetricComparisonOn (fun _ => nk.cylinder.metric 0)
      (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt h (f p)) hQ h) Φ
      (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) {0} ⌈eps⁻¹⌉₊ eps :=
    { pullback := nk.comparison.pullback
      pullback_eq := by
        intro s z hz v
        rw [nk.comparison.pullback_eq s z hz v]
        simp only [scaleMetric_inner]
        have hd0 := hder z (nk.domain hz) (v 0)
        have hd1 := hder z (nk.domain hz) (v 1)
        change metricScalarAt g p * g.inner (nk.map z)
            (show ThreeSpace from mfderiv CylinderModel ThreeSpaceModel nk.map z (v 0))
            (show ThreeSpace from mfderiv CylinderModel ThreeSpaceModel nk.map z (v 1)) =
          metricScalarAt h (f p) * h.inner (Φ z)
            (show ThreeSpace from mfderiv CylinderModel ThreeSpaceModel Φ z (v 0))
            (show ThreeSpace from mfderiv CylinderModel ThreeSpaceModel Φ z (v 1))
        rw [hd0, hd1, hmetric, hscalar, hΦ]
      jet := nk.comparison.jet
      jet_zero := nk.comparison.jet_zero
      jet_succ := nk.comparison.jet_succ
      equivalence := nk.comparison.equivalence
      close := nk.comparison.close }
  refine ⟨{
    eps_pos := nk.eps_pos
    eps_small := nk.eps_small
    Q_pos := hQ
    cylinder := nk.cylinder
    map := Φ
    center := nk.center
    center_eq := ?_
    domain := fun z hz => hsrc.symm ▸ nk.domain hz
    comparison := cmp }, rfl, hΦ, hsrc⟩
  rw [hΦ, nk.center_eq]

theorem SpatialNeck.exists_image_of_local_isometry
    {g : SmoothRiemannianMetric ThreeSpaceModel M} {h : SmoothRiemannianMetric ThreeSpaceModel N}
    {eps : ℝ} {p : M} (nk : SpatialNeck g eps p)
    (f : M → N) (hf : IsLocalDiffeomorph ThreeSpaceModel ThreeSpaceModel ∞ f) (hinj : Injective f)
    (hmetric : ∀ (x : M) (v w : TangentSpace ThreeSpaceModel x),
      g.inner x v w = h.inner (f x) (mfderiv ThreeSpaceModel ThreeSpaceModel f x v) (mfderiv ThreeSpaceModel ThreeSpaceModel f x w)) :
    ∃ out : SpatialNeck h eps (f p), out.center = nk.center ∧
      (∀ z, out.map z = f (nk.map z)) ∧ out.map.source = nk.map.source := by
  exact SpatialNeck.pushforwardOfInjectiveLocalIsometry nk f hf hinj hmetric

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
