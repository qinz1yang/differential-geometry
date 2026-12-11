module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.LeastAreaAttainment
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution.Basic
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk

public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

theorem exists_diskCompetitor_diskArea_eq_loopFamilyLeastArea
    (B : RicciBackground (I := I) (M := M) D a b)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t))
    (hslice : ∀ t ∈ Ico a b, ∃ (u : DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk (I := I) (Q := M))
        (σ : DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap),
      (∀ θ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, u.map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ t (σ.map θ)) ∧
      ∀ v : DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk (I := I) (Q := M),
        (∀ θ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, v.map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ t θ) →
          DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) u.map ≤
            DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) v.map)
    (hdensity : ∀ t ∈ Ico a b, ∀ v : DifferentialGeometry.Geometry.Measure.DiskCompetitor (B.family.metric t) (γ t),
      ∃ w : ℕ → DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk (I := I) (Q := M),
        (∀ j θ, (w j).map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ t θ) ∧
          Tendsto (fun j => DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) (w j).map) atTop
            (𝓝 (DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) v.1.map))) :
    ∀ t ∈ Ico a b, ∃ u : DifferentialGeometry.Geometry.Measure.DiskCompetitor (B.family.metric t) (γ t),
      DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) u.1.map = DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t := by
  intro t ht
  have htIcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  obtain ⟨u, σ, htrace, hmin⟩ := hslice t ht
  have hγt := (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).smooth_slice hγ htIcc
  obtain ⟨w, hw⟩ := DifferentialGeometry.Topology.ThreeManifold.Surgery.exists_diskCompetitor_diskArea_eq_leastArea_of_minimizingSmoothDisk
    (g := B.family.metric t) (γ := DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.regularLoopSlice γ hγ t htIcc) hγt
    (hctr t htIcc) u σ htrace hmin (hdensity t ht)
  refine ⟨w, ?_⟩
  rw [DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.loopFamilyLeastArea_eq_regularLeastAreaSlice B.family.metric γ hγ hctr t htIcc]
  exact hw

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
