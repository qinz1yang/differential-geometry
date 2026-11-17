module

public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.RiemannianBallVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Topology.Manifold.ClosedOriented
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Riemannian

universe u

section Closed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [CompactSpace M]

theorem curvatureScale_ballVolume_bounds (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) (hneg : ¬ SectionalBoundedBelow g 0) {w : ℝ}
    (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) (p : M) :
    curvatureRadius g p ≠ ⊤ ∧ 0 < (curvatureRadius g p).toReal ∧ 0 < firstVolumeScale g p w ∧
      (ballVolume g p (curvatureRadius g p).toReal).toReal / (curvatureRadius g p).toReal ^ 3 ≤
        4 * Real.pi * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 ∧
      ((curvatureRadius g p).toReal < firstVolumeScale g p w →
        w < (ballVolume g p (curvatureRadius g p).toReal).toReal /
          (curvatureRadius g p).toReal ^ 3) ∧
      (firstVolumeScale g p w ≤ (curvatureRadius g p).toReal →
        (ballVolume g p (curvatureRadius g p).toReal).toReal / (curvatureRadius g p).toReal ^ 3 ≤
          (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w) ∧
      (firstVolumeScale g p w ≤ (curvatureRadius g p).toReal →
        (curvatureRadius g p).toReal ≤ 2 * firstVolumeScale g p w →
        w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
          (ballVolume g p (curvatureRadius g p).toReal).toReal /
            (curvatureRadius g p).toReal ^ 3) := by
  have hfin : curvatureRadius g p ≠ ⊤ :=
    fun htop => hneg ((curvatureRadius_eq_top_iff p).mp htop)
  have hR : 0 < (curvatureRadius g p).toReal :=
    ENNReal.toReal_pos (curvatureRadius_pos g p).ne' hfin
  have hRp : ENNReal.ofReal (curvatureRadius g p).toReal ≤ curvatureRadius g p :=
    (ENNReal.ofReal_toReal hfin).le
  have hg := RiemannianMetricComplete.of_compact (I := I) g
  obtain ⟨hr, -, hbefore⟩ := firstVolumeScale_spec g hdim p hw hwc
  have hvol := ballVolume_firstVolumeScale g hdim p hw hwc
  refine ⟨hfin, hR, hr,
    DifferentialGeometry.Geometry.Riemannian.VolumeComparison.ballVolume_div_cube_le_of_le_curvatureRadius (R := (curvatureRadius g p).toReal) g hg hdim p hR
      hRp,
    fun hlt => (lt_div_iff₀ (pow_pos hR 3)).mpr (hbefore _ hR hlt), fun hle => ?_,
    fun hle hle2 => ?_⟩
  · have htwo : 2 * ((curvatureRadius g p).toReal / 2) = (curvatureRadius g p).toReal := by ring
    have hle' : firstVolumeScale g p w ≤ 2 * ((curvatureRadius g p).toReal / 2) := by
      rw [htwo]
      exact hle
    have hRp' : ENNReal.ofReal (2 * ((curvatureRadius g p).toReal / 2)) ≤ curvatureRadius g p := by
      rw [htwo]
      exact hRp
    have h := DifferentialGeometry.Geometry.Comparison.Volume.ballVolume_twice_scale_le_of_le_curvatureRadius (w := w) (r := firstVolumeScale g p w)
      (ρ := (curvatureRadius g p).toReal / 2) g hg hdim p hw hr (half_pos hR) hle' hvol hRp'
    rwa [htwo] at h
  · exact (DifferentialGeometry.Geometry.Comparison.Volume.ballVolume_scale_lower_of_le_curvatureRadius (w := w) (u := firstVolumeScale g p w)
      (ρ := (curvatureRadius g p).toReal) g hg hdim p hw hr hR hle2 hvol
      ((ENNReal.ofReal_le_ofReal hle).trans hRp)).2

omit [ConnectedSpace M] in
theorem firstVolumeScale_le_of_volumeCollapsedAtCurvatureScale (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) {p : M}
    (hfin : curvatureRadius g p ≠ ⊤) (hcol : volumeCollapsedAtCurvatureScale g w p) :
    firstVolumeScale g p w ≤ (curvatureRadius g p).toReal := by
  have hR : 0 < (curvatureRadius g p).toReal :=
    ENNReal.toReal_pos (curvatureRadius_pos g p).ne' hfin
  by_contra hlt
  have hbefore := (firstVolumeScale_spec g hdim p hw hwc).2.2 _ hR (not_le.mp hlt)
  have hupper := ENNReal.toReal_le_of_le_ofReal (mul_pos hw (pow_pos hR 3)).le
    (hcol _ hR (ENNReal.ofReal_toReal hfin).symm)
  linarith

theorem volumeCollapsedAtCurvatureScale_of_firstVolumeScale_le (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) {p : M}
    (hle : firstVolumeScale g p w ≤ (curvatureRadius g p).toReal) :
    volumeCollapsedAtCurvatureScale g ((3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w) p := by
  intro R hR hRp
  have hreal : (curvatureRadius g p).toReal = R := by
    rw [hRp, ENNReal.toReal_ofReal hR.le]
  have hg := RiemannianMetricComplete.of_compact (I := I) g
  have htwo : 2 * (R / 2) = R := by ring
  have hle' : firstVolumeScale g p w ≤ 2 * (R / 2) := by
    rw [htwo, ← hreal]
    exact hle
  have hRp' : ENNReal.ofReal (2 * (R / 2)) ≤ curvatureRadius g p := by
    rw [htwo]
    exact hRp.ge
  have h := DifferentialGeometry.Geometry.Comparison.Volume.ballVolume_twice_scale_le_of_le_curvatureRadius (w := w) (r := firstVolumeScale g p w)
    (ρ := R / 2) g hg hdim p hw (firstVolumeScale_spec g hdim p hw hwc).1 (half_pos hR) hle'
    (ballVolume_firstVolumeScale g hdim p hw hwc) hRp'
  rw [htwo, div_le_iff₀ (pow_pos hR 3)] at h
  rw [← ENNReal.ofReal_toReal (ballVolume_ne_top g p R)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [h])

end Closed

theorem closedManifold_curvatureScale_ballVolume_bounds
    (N : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N.Carrier)
    (hneg : ¬ SectionalBoundedBelow g 0) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3)
    (p : N.Carrier) :
    curvatureRadius g p ≠ ⊤ ∧ 0 < (curvatureRadius g p).toReal ∧ 0 < firstVolumeScale g p w ∧
      (ballVolume g p (curvatureRadius g p).toReal).toReal / (curvatureRadius g p).toReal ^ 3 ≤
        4 * Real.pi * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 ∧
      ((curvatureRadius g p).toReal < firstVolumeScale g p w →
        w < (ballVolume g p (curvatureRadius g p).toReal).toReal /
          (curvatureRadius g p).toReal ^ 3) ∧
      (firstVolumeScale g p w ≤ (curvatureRadius g p).toReal →
        (ballVolume g p (curvatureRadius g p).toReal).toReal / (curvatureRadius g p).toReal ^ 3 ≤
          (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w) ∧
      (firstVolumeScale g p w ≤ (curvatureRadius g p).toReal →
        (curvatureRadius g p).toReal ≤ 2 * firstVolumeScale g p w →
        w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
          (ballVolume g p (curvatureRadius g p).toReal).toReal /
            (curvatureRadius g p).toReal ^ 3) :=
  curvatureScale_ballVolume_bounds g (by simp) hneg hw hwc p

theorem compactCarrier_curvatureScale_ballVolume_bounds (W : DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.{u})
    [W.model.Boundaryless] [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (hneg : ¬ SectionalBoundedBelow g 0) {w : ℝ} (hw : 0 < w) (hwc : w < 4 * Real.pi / 3)
    (p : W.Carrier) :
    curvatureRadius g p ≠ ⊤ ∧ 0 < (curvatureRadius g p).toReal ∧ 0 < firstVolumeScale g p w ∧
      (ballVolume g p (curvatureRadius g p).toReal).toReal / (curvatureRadius g p).toReal ^ 3 ≤
        4 * Real.pi * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 ∧
      ((curvatureRadius g p).toReal < firstVolumeScale g p w →
        w < (ballVolume g p (curvatureRadius g p).toReal).toReal /
          (curvatureRadius g p).toReal ^ 3) ∧
      (firstVolumeScale g p w ≤ (curvatureRadius g p).toReal →
        (ballVolume g p (curvatureRadius g p).toReal).toReal / (curvatureRadius g p).toReal ^ 3 ≤
          (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w) ∧
      (firstVolumeScale g p w ≤ (curvatureRadius g p).toReal →
        (curvatureRadius g p).toReal ≤ 2 * firstVolumeScale g p w →
        w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
          (ballVolume g p (curvatureRadius g p).toReal).toReal /
            (curvatureRadius g p).toReal ^ 3) :=
  curvatureScale_ballVolume_bounds g (by simp) hneg hw hwc p

end DifferentialGeometry.Geometry.Collapse
