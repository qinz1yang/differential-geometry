module

public import DifferentialGeometry.Geometry.Geodesic.Ray
public import DifferentialGeometry.Topology.ThreeManifold.TransverseGeometry
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.BasisPoints
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Metric.Approximation.CoarseBorderNearestDirections

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Geodesic
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.HopfRinow
open DifferentialGeometry.Topology.Homotopy.LoopModel

section General

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Soul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_unit_geodesic_eq
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (x z : M) (hxz : x ≠ z) :
    ∃ w : TangentSpace I x, g.inner x w w = 1 ∧ intrinsicGeodesic g hEnorm x w (dist x z) = z := by
  obtain ⟨v, hv, hlen⟩ := Exponential.minExp_of_ne_top g hEnorm x z (by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_ne_top x z)
  rw [← IsRiemannianManifold.out (I := I), edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hlen
  have hdpos : 0 < dist x z := dist_pos.mpr hxz
  have hvv : g.inner x v v = dist x z ^ 2 := by
    rw [← hlen, Real.sq_sqrt (metric_inner_self_nonneg g x v)]
  refine ⟨(dist x z)⁻¹ • v, ?_, ?_⟩
  · have h1 : g.inner x ((dist x z)⁻¹ • v) ((dist x z)⁻¹ • v) =
        (dist x z)⁻¹ * ((dist x z)⁻¹ * g.inner x v v) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
    rw [h1, hvv]
    field_simp
  · rw [← intrinsicGeodesic_smul g hEnorm x ((dist x z)⁻¹ • v) (dist x z), smul_smul,
      mul_inv_cancel₀ hdpos.ne', one_smul]
    exact hv

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem minimizing_directions_close
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {Q : M → WithLp 2 (ℝ × ℝ)} {p : M} {A : Set M} {Δ τ κ : ℝ}
    (hΔ : 0 < Δ) (hτ : 0 < τ) (hτsmall : τ < 1 / 10000) (hQp : Q p = 0)
    (hdist : ∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
      |dist (Q x) (Q y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ x ∈ ball p (200 * Δ), 0 ≤ (Q x).snd)
    (hcover : ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ x ∈ ball p (200 * Δ), dist (Q x) z ≤ τ * Δ)
    (hpA : p ∈ A)
    (hborder : ∀ a ∈ A ∩ ball p (190 * Δ), (Q a).snd ≤ τ * Δ)
    (hbordercover : ∀ t : ℝ, |t| ≤ 100 * Δ →
      ∃ a ∈ A ∩ ball p (190 * Δ), dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)
    (hκ : 0 ≤ κ) (hκΔ : κ * Δ ≤ 1 / 100)
    (hsec : ∀ z ∈ ball p (1000 * Δ), Comparison.SectionalBoundedBelowAt g z (-κ ^ 2))
    {x : M} (hx : x ∈ ball p (30 * Δ)) (hlo : Δ / 2 ≤ infDist x A)
    (hhi : infDist x A ≤ 12 * Δ) {v v' : TangentSpace I x}
    (hv : v ∈ minimizingDirectionsTo g hEnorm A x) (hv' : v' ∈ minimizingDirectionsTo g hEnorm A x) :
    Real.sqrt (g.inner x (v - v') (v - v')) < 30 * Real.sqrt τ := by
  obtain ⟨-, hdiam, hlt⟩ :=
    DifferentialGeometry.Geometry.Metric.Approximation.coarseBorder_nearest_directions g hEnorm hΔ hτ hτsmall
      hQp hdist hheight hcover hpA hborder hbordercover hκ hκΔ hsec hx hlo hhi
  exact (hdiam v hv v' hv').trans_lt hlt

end General

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_minimizingArm_of_complete
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (hcomplete : RiemannianMetricComplete g)
    (x y : M) (hxy : x ≠ y) :
    ∃ a : Topology.ThreeManifold.MinimizingArm g x, a.length = Neck.metricDistance g x y ∧ a.point a.length = y := by
  let : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (fun x : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
  let : CompleteSpace M := hcomplete.complete
  let : MetricSpace M := riemMetricSpace (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)
  have hEnorm : IsMetricNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hd (p q : M) : Neck.metricDistance g p q = dist p q := by
    rw [Neck.metricDistance, riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← riemMetric_dist_eq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)]
  obtain ⟨γ, hγ, hstart, hend, _, _⟩ :=
    exists_unitSpeed_minimizing_riemannian_geodesic g hEnorm x y hxy
  refine ⟨{ length := dist x y
            length_pos := dist_pos.mpr hxy
            point := γ
            start := hstart
            minimizing := ?_ }, (hd x y).symm, hend⟩
  intro s hs t ht
  rw [hd]
  exact (hγ.dist_eq ⟨s, hs⟩ ⟨t, ht⟩).trans (by rfl)

end DifferentialGeometry.Geometry.Geodesic
