import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Analysis.Sobolev.AntidiagonalTupleProductGrid
import DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.OrderDropping
import DifferentialGeometry.Analysis.Sobolev.Embedding.Reverse.HebeyToHilbertSobolev
import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.Basic
import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.TensorRS
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChartParallelTransportOpNorm.ChristoffelCkBound
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.NablaTensor.NablaTensorFormula
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.CovariantDerivative
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.CovariantDerivativeQuadraticBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.EndpointInverse
import DifferentialGeometry.Geometry.Comparison.Variation.Field.ChartConstruction
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.DifferentiatedBasisIdentityOffCenter
import DifferentialGeometry.Geometry.Coordinates.RadialPairing
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Estimates.RankRaisingBilinearGrid
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import DifferentialGeometry.Analysis.InnerProductSpace.KernelSecondDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredSourceInputs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.Properties
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.LaplacianDifference
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Coordinates
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.TensorError
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorCovariantDerivative
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.OpenTensorJets
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceForm
import DifferentialGeometry.Geometry.Neck.LeastRicciField
import DifferentialGeometry.Geometry.Neck.OverlapOrientation
import DifferentialGeometry.Geometry.Neck.ScaleComparison
import DifferentialGeometry.Geometry.Neck.Spatial
import DifferentialGeometry.Topology.Equicontinuity
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.Manifold.ProductOrientation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound
import DifferentialGeometry.Geometry.Neck.SpatialChart
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

noncomputable section

open Set Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M]
  {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps : ℝ} {p : M}

def SpatialNeck.cylindricalChart (nk : SpatialNeck g eps p) :
    Geometry.Neck.cylindricalChart ThreeSpaceModel (M := M) :=
  let U : TopologicalSpace.Opens Cylinder :=
    ⟨univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, isOpen_univ.prod isOpen_Ioo⟩
  { domain := U
    target := ⟨nk.map '' (U : Set Cylinder), image_opens_isOpen nk.map nk.domain⟩
    chart := PartialDiffeomorph.toOpensDiffeo nk.map nk.domain
    scale := metricScalarAt g p
    scale_pos := nk.Q_pos }

@[simp] theorem SpatialNeck.cylindricalChart_domain (nk : SpatialNeck g eps p) :
    (nk.cylindricalChart.domain : Set Cylinder) = univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := rfl

@[simp] theorem SpatialNeck.cylindricalChart_target (nk : SpatialNeck g eps p) :
    (nk.cylindricalChart.target : Set M) = nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := rfl

@[simp] theorem SpatialNeck.cylindricalChart_scale (nk : SpatialNeck g eps p) :
    nk.cylindricalChart.scale = metricScalarAt g p := rfl

@[simp] theorem SpatialNeck.cylindricalChart_apply (nk : SpatialNeck g eps p)
    (z : nk.cylindricalChart.domain) :
    (nk.cylindricalChart.chart z : M) = nk.map z := rfl

@[simp] theorem SpatialNeck.cylindricalChart_symm_apply (nk : SpatialNeck g eps p)
    (z : nk.cylindricalChart.target) :
    (nk.cylindricalChart.chart.symm z : Cylinder) = nk.map.symm z := rfl

private theorem cylinderReference_zero_eq_round (C : CylinderReference) :
    C.metric 0 = Geometry.Metric.roundCylinderMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  have hC := C.inner_eq 0 le_rfl z v w
  apply hC.trans
  rw [Geometry.Metric.roundCylinderMetric_inner]
  simp only [sub_zero, mul_one]
  rfl

variable [T2Space M]

theorem SpatialNeck.cylindricalChart_metricCloseOn (nk : SpatialNeck g eps p) :
    nk.cylindricalChart.metricCloseOn g eps univ := by
  let C := nk.cylindricalChart
  let G := Diffeomorph.pullbackMetricCross
    (DifferentialGeometry.scaleMetric C.scale C.scale_pos (g.restrictOpen C.target)) C.chart
  let h := nk.cylinder.metric 0
  have herror : metricTensorField (I := CylinderModel) G - metricTensorField (I := CylinderModel) (h.restrictOpen C.domain) =
      restrictOpen0S 2 (I := CylinderModel) (V := C.domain) (nk.comparison.jet 0 0) := by
    apply DFunLike.ext
    intro z
    apply DFunLike.ext
    intro v
    change (metricTensorField (I := CylinderModel) G - metricTensorField (I := CylinderModel) (h.restrictOpen C.domain)) z v =
      nk.comparison.jet 0 0 z.val v
    erw [nk.comparison.jet_zero, nk.comparison.pullback_eq 0 z.val z.property]
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
      metricTensorField_apply, G, Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    dsimp only [C, SpatialNeck.cylindricalChart]
    erw [PartialDiffeomorph.mfderiv_toOpensDiffeo, PartialDiffeomorph.mfderiv_toOpensDiffeo]
    rfl
  intro z _ a ha
  have href : Geometry.Metric.roundCylinderMetric = h :=
    (cylinderReference_zero_eq_round nk.cylinder).symm
  change metricDerivNorm a G _ _ z ≤ eps
  rw [href, ← tensor02CovDerivNormWith_metricTensorField_sub_eq_metricDerivNorm,
    herror, KappaSolutions.tensor02CovDerivNormWith_restrictOpen0S]
  apply nk.comparison.close a 0 _ 0 (by simp) z.val z.property
  have hinv : (2 : ℝ) ≤ eps⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ nk.eps_pos).2
    linarith only [nk.eps_small]
  have hceil : 2 ≤ Nat.ceil eps⁻¹ := by exact_mod_cast hinv.trans (Nat.le_ceil eps⁻¹)
  simpa only [add_zero, mul_zero] using ha.trans hceil

omit [T2Space M] in
@[simp] theorem SpatialNeck.cylindricalChart_region_univ (nk : SpatialNeck g eps p) :
    nk.cylindricalChart.region univ = nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, _, rfl⟩, rfl⟩
    exact ⟨z.val, z.property, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨nk.cylindricalChart.chart ⟨z, hz⟩, ⟨⟨z, hz⟩, mem_univ _, rfl⟩, rfl⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

noncomputable section
open Set Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature Surgery.Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps : ℝ} {p : M}

theorem SpatialNeck.exists_sign_axial_gradient_bound_on_preconnected
    {eps₀ eps₁ : ℝ} {p₀ p₁ : M}
    (nk₀ : SpatialNeck g eps₀ p₀) (nk₁ : SpatialNeck g eps₁ p₁)
    (hε₀ : eps₀ < 1 / 200000) (hε₁ : eps₁ < 1 / 200000)
    {S : Set M} (hS : IsPreconnected S)
    (hS₀ : S ⊆ nk₀.map '' (univ ×ˢ Ioo (-eps₀⁻¹) eps₀⁻¹))
    (hS₁ : S ⊆ nk₁.map '' (univ ×ˢ Ioo (-eps₁⁻¹) eps₁⁻¹)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ S,
      Real.sqrt (g.inner x
        (Geometry.Operator.gradFun g nk₀.cylindricalChart.axial x -
          σ • Geometry.Operator.gradFun g nk₁.cylindricalChart.axial x)
        (Geometry.Operator.gradFun g nk₀.cylindricalChart.axial x -
          σ • Geometry.Operator.gradFun g nk₁.cylindricalChart.axial x)) ≤
        184712 * (eps₀ + eps₁) := by
  apply nk₀.cylindricalChart.exists_sign_axial_gradient_bound_on_preconnected
    nk₁.cylindricalChart g isOpen_univ isOpen_univ eps₀ eps₁ hε₀ hε₁
    nk₀.cylindricalChart_metricCloseOn nk₁.cylindricalChart_metricCloseOn hS
  · simpa only [nk₀.cylindricalChart_region_univ] using hS₀
  · simpa only [nk₁.cylindricalChart_region_univ] using hS₁

theorem SpatialNeck.scalar_ratio_of_common_point {p₀ p₁ : M}
    (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁)
    (hε : eps < 1 / 200000) {x : M}
    (hx₀ : x ∈ nk₀.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    (hx₁ : x ∈ nk₁.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) :
    |metricScalarAt g p₀ / metricScalarAt g p₁ - 1| ≤ 17292 * eps := by
  apply nk₀.cylindricalChart.scale_ratio_of_metricCloseOn nk₁.cylindricalChart g eps hε
    nk₀.cylindricalChart_metricCloseOn nk₁.cylindricalChart_metricCloseOn x
  · simpa only [nk₀.cylindricalChart_region_univ] using hx₀
  · simpa only [nk₁.cylindricalChart_region_univ] using hx₁

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps : ℝ} {x : M}

theorem SpatialNeck.cylindricalChart_region (nk : SpatialNeck g eps x)
    (A : Set nk.cylindricalChart.domain) :
    nk.cylindricalChart.region A = nk.map '' (Subtype.val '' A) := by
  ext y
  constructor
  · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨nk.cylindricalChart.chart w, ⟨w, hw, rfl⟩, rfl⟩

variable [T2Space M]

theorem SpatialNeck.abs_scalar_ratio_sub_one_le (nk : SpatialNeck g eps x)
    {y : Cylinder} (hy : y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) :
    |metricScalarAt g (nk.map y) / metricScalarAt g x - 1| ≤ 4323 * eps := by
  apply nk.cylindricalChart.scalar_comparison_of_metricCloseOn g eps
    (by linarith [nk.eps_small]) nk.cylindricalChart_metricCloseOn
  rw [nk.cylindricalChart_region]
  exact ⟨y, ⟨⟨y, hy⟩, mem_univ _, rfl⟩, rfl⟩

theorem SpatialNeck.scalar_bounds_on_image_window (nk : SpatialNeck g eps x)
    {y : M} (hy : y ∈ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) :
    (1 - 4323 * eps) * metricScalarAt g x ≤ metricScalarAt g y ∧
      metricScalarAt g y ≤ (1 + 4323 * eps) * metricScalarAt g x := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨hl, hu⟩ := abs_le.mp (nk.abs_scalar_ratio_sub_one_le hz)
  constructor
  · apply (le_div_iff₀ nk.Q_pos).mp
    linarith
  · apply (div_le_iff₀ nk.Q_pos).mp
    linarith

variable {p : M}

theorem SpatialNeck.not_mem_image_window_of_ricci_lower_bound
    (nk : SpatialNeck g eps p) {x : M} {κ : ℝ}
    (hRic : ∀ v : TangentSpace ThreeSpaceModel x, κ * g.inner x v v ≤ ricciTensor g x v v)
    (hκ : 5772 * metricScalarAt g p * eps < κ) :
    x ∉ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
  rw [← nk.cylindricalChart_region_univ]
  exact nk.cylindricalChart.not_mem_region_of_ricci_lower_bound g (nk.eps_small.le.trans (by norm_num))
    nk.cylindricalChart_metricCloseOn hRic hκ

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
