module

public import DifferentialGeometry.Geometry.Neck.StaticCap.Defs
public import Mathlib.Topology.Constructions
public import DifferentialGeometry.Geometry.Neck.StandardCap.Distance
public import DifferentialGeometry.Geometry.Metric.Comparison.RadialLipschitz
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Topology.Manifold.ImmersionRange
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.SmoothOrientation
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Topology.Manifold.Orientation

public section

noncomputable section

open Bundle Manifold Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck

theorem standardCapMetric_eq_metric :
    DifferentialGeometry.Geometry.Neck.standardCapMetric = DifferentialGeometry.Geometry.Neck.metric := by
  have hstd : ∀ (x v w : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace),
      (DifferentialGeometry.Geometry.Neck.metric).inner x v w =
        DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapInner x v w := by
    intro x v w
    by_cases hx : x = 0
    · subst x
      rw [DifferentialGeometry.Geometry.Neck.metric_inner_zero, DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapInner,
        ite_eq_left rfl]
    · rw [DifferentialGeometry.Geometry.Neck.metric_inner_of_ne_zero hx,
        DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapInner, ite_eq_right hx]
      rw [DifferentialGeometry.Geometry.Metric.radialBilinearField_apply]
      simp only [DifferentialGeometry.Geometry.Neck.standardCapWarp_eq_warpingFunction]
      field_simp
  refine SmoothRiemannianMetric.ext_inner fun x v w => ?_
  exact (DifferentialGeometry.Geometry.Neck.standardCapMetric_inner x v w).trans (hstd x v w).symm

theorem standardCap_edist_zero (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    riemannianEDistOf DifferentialGeometry.Geometry.Neck.standardCapMetric 0 x = ENNReal.ofReal ‖x‖ := by
  rw [standardCapMetric_eq_metric]
  apply le_antisymm
  · simpa only [edist_dist, dist_zero_left] using
      DifferentialGeometry.Geometry.Metric.riemannianEDistOf_le_edist_of_inner_le
        (DifferentialGeometry.Geometry.Neck.metric)
        (fun x v => DifferentialGeometry.Geometry.Neck.metric_inner_le x v) 0 x
  · simpa only [norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] using
      DifferentialGeometry.Geometry.Metric.abs_norm_sub_le_riemannianEDistOf_of_radial_inner
        (DifferentialGeometry.Geometry.Neck.metric)
        (fun x => by
          rw [DifferentialGeometry.Geometry.Neck.metric_inner_radial,
            real_inner_self_eq_norm_sq])
        (fun x v => DifferentialGeometry.Geometry.Neck.metric_inner_radial x v)
        (fun x v => SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq
          (DifferentialGeometry.Geometry.Neck.metric) x x v) 0 x

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

namespace StaticCap.StaticCapScaffold

@[simp] theorem ofCollarLength_collarLength (A : ℝ) (hA : 0 < A) :
    (ofCollarLength A hA).collarLength = A := rfl

end StaticCap.StaticCapScaffold
end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck


theorem norm_le_add_of_quad_edist
    (g : SmoothRiemannianMetric (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    {c : ℝ} (hc : 0 < c)
    (hu : ∀ (x : EuclideanSpace ℝ (Fin 3)) (v : TangentSpace (𝓡 3) x),
      metric.inner x v v ≤ c * g.inner x v v)
    {z y : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 ≤ a)
    (hzy : riemannianEDistOf (I := 𝓡 3) g z y ≤ ENNReal.ofReal a) :
    ‖y‖ ≤ ‖z‖ + Real.sqrt c * a := by
  have hf : ∀ y z : EuclideanSpace ℝ (Fin 3),
      ‖y‖ ≤ ‖z‖ +
        (riemannianEDistOf (I := 𝓡 3) metric y z).toReal := by
    intro y z
    have hfin : riemannianEDistOf (I := 𝓡 3) metric z y ≠ ⊤ :=
      riemannianEDistOf_ne_top (I := 𝓡 3) metric z y
    have hrad := ENNReal.toReal_mono hfin (StandardCap.radial_difference_le_edist z y)
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hrad
    have h1 : ‖y‖ - ‖z‖ ≤ |‖y‖ - ‖z‖| := le_abs_self _
    rw [riemannianEDistOf_comm]
    linarith
  exact DifferentialGeometry.Geometry.Metric.le_add_of_quad_le_of_edist_le
    (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
    metric g hc hu hf ha hzy

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Neck.StaticCap

theorem isPreconnected_neckCentralDomain (δ : ℝ) : IsPreconnected (neckCentralDomain δ) := by
  apply (_root_.Topology.IsInducing.subtypeVal.isPreconnected_image).mp
  have himage : (Subtype.val : neckBuffer δ → NeckCylinder) '' neckCentralDomain δ =
      (univ : Set (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) ×ˢ Ioo (-δ⁻¹) δ⁻¹ := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_univ _, hq⟩
    · rintro ⟨_, hp⟩
      refine ⟨⟨p, ?_⟩, hp, rfl⟩
      change -δ⁻¹ - 1 < p.2 ∧ p.2 < δ⁻¹ + 1
      constructor <;> linarith [hp.1, hp.2]
  erw [himage]
  exact isPreconnected_univ.prod isPreconnected_Ioo

theorem isCompact_standardCapWindow_norm_le (D : ℝ) :
    IsCompact {y : standardCapWindow D | ‖y.val‖ ≤ D} := by
  rw [Subtype.isCompact_iff]
  have himage : Subtype.val '' {y : standardCapWindow D | ‖y.val‖ ≤ D} =
      Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) D := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hz
      have hz' : ‖z‖ ≤ D := by simpa using hz
      exact ⟨⟨z, show ‖z‖ < D + 1 by linarith⟩, hz', rfl⟩
  rw [himage]
  exact isCompact_closedBall 0 D

variable (δ : ℝ) (ζ a : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₜ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (B : Topology.Manifold.ThreeBall ≃ₜ Topology.Manifold.ThreeBall)
  (hboundary : ∀ y, B (Topology.Manifold.sphereToThreeBall y) = Topology.Manifold.sphereToThreeBall (a y))

include hboundary in
theorem staticCapGluingRel_reparametrize_iff
    (x y : neckRetainedCollar δ ⊕ Topology.Manifold.ThreeBall) :
    staticCapGluingRel δ (a.trans ζ) x y ↔
      staticCapGluingRel δ ζ
        (Homeomorph.sumCongr (Homeomorph.refl (neckRetainedCollar δ)) B x)
        (Homeomorph.sumCongr (Homeomorph.refl (neckRetainedCollar δ)) B y) := by
  let e := Homeomorph.sumCongr (Homeomorph.refl (neckRetainedCollar δ)) B
  constructor
  · rintro ⟨z, hz, rfl, rfl⟩
    refine ⟨a z, hz, ?_, rfl⟩
    exact congrArg Sum.inr (hboundary z)
  · rintro ⟨z, hz, hx, hy⟩
    refine ⟨a.symm z, hz, ?_, ?_⟩
    · apply e.injective
      change e x = Sum.inr (B (Topology.Manifold.sphereToThreeBall (a.symm z)))
      rw [hboundary, a.apply_symm_apply]
      exact hx
    · apply e.injective
      change e y = Sum.inl (⟨(ζ (a (a.symm z)), 0), le_rfl, hz⟩ : neckRetainedCollar δ)
      rw [a.apply_symm_apply]
      exact hy

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.isOpenEmbedding_chart {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {δ : ℝ} {k : ℕ}
    (N : NormalizedNeck h δ k) : Topology.IsOpenEmbedding N.chart :=
  ⟨N.chart_smooth.isEmbedding, Manifold.isOpen_range_of_isSmoothEmbedding
    (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) N.chart_smooth⟩

theorem nonempty_tangentOrientationSection_standardCapWindow (D : ℝ) :
    Nonempty (DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (StaticCap.standardCapWindow D)) := by
  let e := (finCongr (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)).symm
  let o := DifferentialGeometry.Topology.Manifold.euclideanSmoothOrientation
    (EuclideanSpace ℝ (Fin 3))
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) e
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation))
  obtain ⟨O, _⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
      (𝓡 3) o
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  let O₃ : DifferentialGeometry.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 :=
    cast (congrArg (fun n =>
      DifferentialGeometry.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) hdim) O
  let oE : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (EuclideanSpace ℝ (Fin 3)) :=
    { orientation := O₃.orientation, locally_constant := O₃.locally_constant }
  exact ⟨oE.restrictOpen (StaticCap.standardCapWindow D)⟩

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

theorem mem_neckBuffer_iff {δ : ℝ}
    {z : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder} :
    z ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ ↔
      -δ⁻¹ - 1 < z.2 ∧ z.2 < δ⁻¹ + 1 :=
  Iff.rfl

end DifferentialGeometry.Geometry.Neck
