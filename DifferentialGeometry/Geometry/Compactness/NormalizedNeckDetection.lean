module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.DomainMetric
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import Mathlib.Geometry.Manifold.Sheaf.Basic

public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Compactness


open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Neck.StaticCap
open DifferentialGeometry.Geometry.Curvature

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private theorem isCompact_neckClosedTest (δ : ℝ) : IsCompact (neckClosedTest δ) := by
  have h : IsCompact (Set.univ ×ˢ Icc (-δ⁻¹) δ⁻¹ : Set NeckCylinder) :=
    isCompact_univ.prod isCompact_Icc
  rw [Subtype.isCompact_iff]
  convert h using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [neckClosedTest] using hy
  · intro hx
    have hx' : x.2 ∈ Icc (-δ⁻¹) δ⁻¹ := hx.2
    have hmem : x ∈ neckBuffer δ := by
      constructor
      · exact (show -δ⁻¹ - 1 < -δ⁻¹ by linarith).trans_le hx'.1
      · exact hx'.2.trans_lt (show δ⁻¹ < δ⁻¹ + 1 by linarith)
    exact ⟨⟨x, hmem⟩, by simpa [neckClosedTest] using hx', rfl⟩

theorem eventually_normalized_neck_of_pointed_cylinder_limit
    {X : PointedRiemannianSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)}
    {L : PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)} {subseq : ℕ → ℕ}
    (Phi : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) X L subseq)
    (C : Convergence.MetricConvergenceData (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (g : ∀ i, SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (X.obj i).M)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
    (hmetric : ∀ i, (X.obj i).metric = scaleMetric (Q i) (hQ i) (g i))
    (hscalar : ∀ i, Q i = metricScalarAt (g i) (X.obj i).basepoint)
    (mark : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (e : NeckCylinder ≃ₘ⟮NeckCylinderModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ L.M)
    (hmark : e (mark, 0) = L.basepoint)
    (hcylinder : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric e = roundCylinderMetric)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (k : ℕ) :
    ∀ᶠ i in atTop, ∃ N : NormalizedNeck (g (subseq i)) δ k,
      N.center = (X.obj (subseq i)).basepoint ∧ N.scale = Q (subseq i) ∧
      N.sphereMark = mark ∧
      ∀ z : neckBuffer δ, N.chart z = Phi.map i (e z.val) := by
  let Kbuffer : Set NeckCylinder := univ ×ˢ Icc (-δ⁻¹ - 1) (δ⁻¹ + 1)
  have hbuffer : IsCompact Kbuffer := isCompact_univ.prod isCompact_Icc
  have hUbuffer : (neckBuffer δ : Set NeckCylinder) ⊆ Kbuffer := by
    intro z hz
    exact ⟨mem_univ _, hz.1.le, hz.2.le⟩
  obtain ⟨i0, hi0⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedMaps_eventually_fixedDomain_metric_close
      Phi C hcanonical e (neckBuffer δ) Kbuffer hbuffer hUbuffer
      (neckClosedTest δ) (isCompact_neckClosedTest δ) k δ hδ
  filter_upwards [eventually_ge_atTop i0] with i hi
  obtain ⟨f, hf, hfmap, hclose⟩ := hi0 i hi
  have hmarked : f ⟨(mark, 0), by
      have h : 0 < δ⁻¹ := inv_pos.mpr hδ
      constructor <;> linarith only [h]⟩ = (X.obj (subseq i)).basepoint := by
    rw [hfmap]
    change Phi.map i (e (mark, 0)) = _
    rw [hmark]
    exact Phi.basepoint_map i
  let N : NormalizedNeck (g (subseq i)) δ k := {
    delta_pos := hδ
    delta_lt_one := hδ1
    sphereMark := mark
    center := (X.obj (subseq i)).basepoint
    chart := f
    chart_smooth := hf
    marked := hmarked
    scale := Q (subseq i)
    scale_pos := hQ (subseq i)
    scale_scalar := hscalar (subseq i)
    normalizedMetric :=
      Metric.immersionInducedMetric
        (X.obj (subseq i)).metric hf.isImmersion
    normalized_inner := by
      intro x v w
      rw [hmetric]
      rfl
    closeness := by simpa only [hcylinder] using hclose }
  exact ⟨N, rfl, rfl, rfl, hfmap⟩


end DifferentialGeometry.Geometry.Compactness
