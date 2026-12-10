module

public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.DiskAreaMetricFirstVariation
public import DifferentialGeometry.Geometry.Metric.Family.Stationary
public import DifferentialGeometry.Geometry.Metric.ParameterPullbackFamily
public import DifferentialGeometry.Geometry.Metric.Family.Pullback
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauDiskSmoothness
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskTransport

open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Analysis.TimeInterval

public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [T2Space Q]

theorem transportedArea_eq_diskArea_pullbackMetric
    (u : SmoothDisk (I := I) (Q := Q)) (G : ℝ → SmoothRiemannianMetric I Q)
    (Φ : ℝ → Q ≃ₘ⟮I, I⟯ Q) (t : ℝ) :
    u.transportedArea G Φ t = diskArea (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (G t) (Φ t)) u.map := by
  rw [SmoothDisk.transportedArea, ← DifferentialGeometry.Geometry.diskArea_pullbackMetricCross (G t) (Φ t) u.map,
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric]



end DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [T2Space Q]

theorem exists_metricFamilySmoothOn_parameterPullback :
    ∃ (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
      (Φ : ℝ → ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ),
      MetricFamilySmoothOn (RealTimeInterval.openInterval (-1) 1 0 (by norm_num))
        (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (G t) (Φ t)) := by
  refine ⟨fun _ => DifferentialGeometry.euclideanMetric (E := ℂ),
    fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞, ?_⟩
  let D' := RealTimeInterval.openInterval (-1) 1 0 (by norm_num)
  have hG : MetricFamilySmoothOn (I := 𝓘(ℝ, ℂ)) (M := ℂ) D'
      (fun _ => DifferentialGeometry.euclideanMetric (E := ℂ)) :=
    DifferentialGeometry.Geometry.Metric.Family.metricFamilySmoothOn_stationary
      (DifferentialGeometry.euclideanMetric (E := ℂ)) D'
  have hΦ : ContMDiffOn ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × ℂ => (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞) p.2) (Set.univ ×ˢ Set.univ) :=
    contMDiffOn_snd
  have hsub : D'.carrier ⊆ Set.univ ∩ D'.regular := fun t ht => ⟨trivial, ht⟩
  exact MetricFamilySmoothOn.parameterPullback
    (DifferentialGeometry.Topology.Manifold.ModelChange.standardModelCopy (I := 𝓘(ℝ, ℂ)) (M := ℂ)
      (ContinuousLinearEquiv.refl ℝ ℂ))
    hG isOpen_univ hΦ D' rfl hsub

end DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [T2Space Q] [CompactSpace Q] [SigmaCompactSpace Q] [I.Boundaryless]

omit [SigmaCompactSpace Q] in
theorem hasDerivAt_transportedArea_metricFamily
    (c : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy I Q E) [CompactSpace c.Q]
    (u : SmoothDisk (I := I) (Q := Q)) (G : ℝ → SmoothRiemannianMetric I Q)
    {D : RealTimeInterval} {t₀ : ℝ} {hG : MetricFamilySmoothOn D G} (ht₀ : D.regular ∈ 𝓝 t₀)
    {Φ : ℝ → Q ≃ₘ⟮I, I⟯ Q} {T : Set ℝ} (hT : IsOpen T) (hTt : t₀ ∈ T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × Q => Φ p.1 p.2) (T ×ˢ univ))
    (hΦt : Φ t₀ = Diffeomorph.refl I Q ∞)
    {J : Set ℝ} (hJ : J ∈ 𝓝 t₀) (hconf : u.IsConformal (G t₀)) :
    IntegrableOn (DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity
        (fun r => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (G r) (Φ r)) J t₀))
        (Metric.closedBall (0 : ℂ) 1) ∧
      HasDerivAt (fun t => u.transportedArea G Φ t)
        ((1 / 2) * ∫ z in Metric.closedBall (0 : ℂ) 1,
          DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity
            (fun r => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (G r) (Φ r)) J t₀) z) t₀ := by
  obtain ⟨r, _hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hT.mem_nhds hTt) ht₀)
  have hi : t₀ ∈ Set.Ioo (t₀ - r) (t₀ + r) := ⟨by linarith, by linarith⟩
  let D' := RealTimeInterval.openInterval (t₀ - r) (t₀ + r) t₀ hi
  have hsub : D'.carrier ⊆ T ∩ D.regular := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change t₀ - r < t ∧ t < t₀ + r at ht
    constructor <;> linarith [ht.1, ht.2]
  have hG' : MetricFamilySmoothOn D'
      (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (G t) (Φ t)) :=
    DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.parameterPullback
      c hG hT hΦ D' rfl hsub
  have hconf' : u.IsConformal (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (G t₀) (Φ t₀)) := by
    rw [hΦt, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_refl]
    exact hconf
  obtain ⟨hint, hderiv⟩ := SmoothDisk.hasDerivAt_diskArea_metricFamily (c := c) u
    (fun r => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (G r) (Φ r)) J (hG := hG')
    (isOpen_Ioo.mem_nhds hi) hJ hconf'
  refine ⟨hint, ?_⟩
  rw [show (fun t => diskArea (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (G t) (Φ t)) u.map) =
      (fun t => u.transportedArea G Φ t) from
    funext fun t => (SmoothDisk.transportedArea_eq_diskArea_pullbackMetric u G Φ t).symm]
    at hderiv
  exact hderiv

end DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk
