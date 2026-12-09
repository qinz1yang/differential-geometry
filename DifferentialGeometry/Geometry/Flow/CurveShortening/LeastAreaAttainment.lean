module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk

public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  {D : RealTimeInterval} {a b : ℝ}

theorem diskArea_eq_leastArea_of_minimizingSmoothDisk
    (g : SmoothRiemannianMetric I M) (γ : Width.RegularLoop I M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (Width.loopLift γ.toContinuousLoop))
    (hctr : IsContractibleLoop γ.toContinuousLoop)
    (u : Width.SmoothDisk (I := I) (Q := M)) (σ : Width.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ θ : Surgery.Topology.Circle,
      u.map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ.toContinuousLoop (σ.map θ))
    (hmin : ∀ v : Width.SmoothDisk (I := I) (Q := M),
      (∀ θ : Surgery.Topology.Circle, v.map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ.toContinuousLoop θ) →
        DifferentialGeometry.Geometry.Measure.diskArea g u.map ≤ DifferentialGeometry.Geometry.Measure.diskArea g v.map)
    (hdensity : ∀ v : DifferentialGeometry.Geometry.Measure.DiskCompetitor g γ.toContinuousLoop,
      ∃ w : ℕ → Width.SmoothDisk (I := I) (Q := M),
        (∀ j θ, (w j).map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ.toContinuousLoop θ) ∧
          Tendsto (fun j => DifferentialGeometry.Geometry.Measure.diskArea g (w j).map) atTop
            (𝓝 (DifferentialGeometry.Geometry.Measure.diskArea g v.1.map))) :
    DifferentialGeometry.Geometry.Measure.diskArea g u.map =
      Geometry.Measure.Area.FreeLoop.leastArea g γ.toContinuousLoop := by
  apply le_antisymm
  · apply le_csInf (Geometry.Measure.Area.FreeLoop.competitorAreas_nonempty g γ.toContinuousLoop hctr (γ.isLipschitz g))
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, htracew, hlim⟩ := hdensity v
    exact ge_of_tendsto' hlim (fun j => hmin (w j) (htracew j))
  · obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
    have htracelip : ∀ θ, ulip.map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) =
        γ.toContinuousLoop (σ.map θ) := by
      simpa only [hulip] using htrace
    obtain ⟨v, hv⟩ := Width.zero_area_trace_annulus g γ hγ σ ulip htracelip
    have hle := Geometry.Measure.Area.FreeLoop.leastArea_le_competitor g γ.toContinuousLoop v
    simpa only [hv, hulip] using hle

theorem exists_diskCompetitor_diskArea_eq_leastArea_of_minimizingSmoothDisk
    (g : SmoothRiemannianMetric I M) (γ : Width.RegularLoop I M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (Width.loopLift γ.toContinuousLoop))
    (hctr : IsContractibleLoop γ.toContinuousLoop)
    (u : Width.SmoothDisk (I := I) (Q := M)) (σ : Width.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ θ : Surgery.Topology.Circle,
      u.map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ.toContinuousLoop (σ.map θ))
    (hmin : ∀ v : Width.SmoothDisk (I := I) (Q := M),
      (∀ θ : Surgery.Topology.Circle, v.map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ.toContinuousLoop θ) →
        DifferentialGeometry.Geometry.Measure.diskArea g u.map ≤ DifferentialGeometry.Geometry.Measure.diskArea g v.map)
    (hdensity : ∀ v : DifferentialGeometry.Geometry.Measure.DiskCompetitor g γ.toContinuousLoop,
      ∃ w : ℕ → Width.SmoothDisk (I := I) (Q := M),
        (∀ j θ, (w j).map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ.toContinuousLoop θ) ∧
          Tendsto (fun j => DifferentialGeometry.Geometry.Measure.diskArea g (w j).map) atTop
            (𝓝 (DifferentialGeometry.Geometry.Measure.diskArea g v.1.map))) :
    ∃ w : DifferentialGeometry.Geometry.Measure.DiskCompetitor g γ.toContinuousLoop,
      DifferentialGeometry.Geometry.Measure.diskArea g w.1.map =
        Geometry.Measure.Area.FreeLoop.leastArea g γ.toContinuousLoop := by
  have hA := diskArea_eq_leastArea_of_minimizingSmoothDisk g γ hγ hctr u σ htrace hmin hdensity
  obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
  have htracelip : ∀ θ, ulip.map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) =
      γ.toContinuousLoop (σ.map θ) := by
    simpa only [hulip] using htrace
  obtain ⟨v, hv⟩ := Width.zero_area_trace_annulus g γ hγ σ ulip htracelip
  exact ⟨v, by rw [hv, hulip]; exact hA⟩

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
