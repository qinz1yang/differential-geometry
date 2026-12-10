module

public import DifferentialGeometry.Analysis.Calculus.Derivative.UpperContact
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauDiskSmoothness
public import DifferentialGeometry.Analysis.Order.Approximation
public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.Measure.Area.FreeLoopLeastArea
public import DifferentialGeometry.Geometry.Measure.Area.SpanningArea
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauUpperComparisonReduction
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDiskTrace
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.LoopSpace.Loops

public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau

open DifferentialGeometry.Topology.Homotopy.LoopModel

section SmoothDiskTrace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

omit [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem contMDiff_of_exists_smoothDisk_trace
    (u : SmoothDisk (I := 𝓘(ℝ, F)) (Q := N)) (γ : ContinuousFreeLoop N)
    (htrace : ∀ θ, u.map (diskBoundary θ) = γ θ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ (fun t : ℝ => γ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
  have h := (SmoothDisk.diskSmoothUpToBoundary u).trace
  exact h.congr (fun t => (htrace (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)).symm)

end SmoothDiskTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [hT2 : T2Space Q] [hCompact : CompactSpace Q]
  [hBoundary : I.Boundaryless] [hSigma : SigmaCompactSpace Q]

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem diskArea_le_of_minimizingSmoothDisk_of_density
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (u : SmoothDisk (I := I) (Q := Q))
    (hmin : ∀ v : SmoothDisk (I := I) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = γ theta) →
        diskArea g u.map ≤ diskArea g v.map)
    (hdensity : ∀ v : DiskCompetitor g γ.toContinuousLoop,
      ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
        (∀ j theta, (w j).map (diskBoundary theta) = γ theta) ∧
          Tendsto (fun j => diskArea g (w j).map) atTop (𝓝 (diskArea g v.1.map))) :
    ∀ v : DiskCompetitor g γ.toContinuousLoop, diskArea g u.map ≤ diskArea g v.1.map := by
  classical
  refine DifferentialGeometry.Analysis.Order.le_of_forall_epsilon_le_of_dense
    (fun v : DiskCompetitor g γ.toContinuousLoop => diskArea g v.1.map)
    (fun w : SmoothDisk (I := I) (Q := Q) => diskArea g w.map)
    {w | ∀ theta, w.map (diskBoundary theta) = γ theta} (diskArea g u.map) ?_ ?_
  · intro w hw
    exact hmin w hw
  · intro v ε hε
    obtain ⟨w, htracew, hlim⟩ := hdensity v
    have hball : ∀ᶠ j in atTop,
        dist (diskArea g (w j).map) (diskArea g v.1.map) < ε :=
      hlim.eventually (Metric.ball_mem_nhds _ hε)
    obtain ⟨j, hj⟩ := hball.exists
    refine ⟨w j, htracew j, ?_⟩
    rw [Real.dist_eq] at hj
    linarith [(abs_le.mp hj.le).2]

omit hSigma in
theorem diskArea_eq_leastArea_of_minimizingDiskCompetitor
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ.toContinuousLoop))
    (hctr : IsContractibleLoop γ.toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (σ : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (σ.map theta))
    (hmin : ∀ v : DiskCompetitor g γ.toContinuousLoop,
      diskArea g u.map ≤ diskArea g v.1.map) :
    diskArea g u.map = DifferentialGeometry.Geometry.Measure.Area.leastArea g γ.toContinuousLoop := by
  apply le_antisymm
  · apply le_csInf (DifferentialGeometry.Geometry.Measure.Area.competitorAreas_nonempty g γ.toContinuousLoop hctr (γ.isLipschitz g))
    rintro _ ⟨v, rfl⟩
    exact hmin v
  · obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
    have htracelip : ∀ theta, ulip.map (diskBoundary theta) = γ (σ.map theta) := by
      simpa only [hulip] using htrace
    obtain ⟨v, hv⟩ := zero_area_trace_annulus g γ hγ σ ulip htracelip
    have hle := DifferentialGeometry.Geometry.Measure.Area.leastArea_le_competitor g γ.toContinuousLoop v
    simpa only [hv, hulip] using hle

omit hSigma in
theorem exists_diskCompetitor_diskArea_eq_leastArea_of_minimizingDiskCompetitor
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ.toContinuousLoop))
    (hctr : IsContractibleLoop γ.toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (σ : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (σ.map theta))
    (hmin : ∀ v : DiskCompetitor g γ.toContinuousLoop,
      diskArea g u.map ≤ diskArea g v.1.map) :
    ∃ w : DiskCompetitor g γ.toContinuousLoop,
      diskArea g w.1.map = DifferentialGeometry.Geometry.Measure.Area.leastArea g γ.toContinuousLoop := by
  have hA := diskArea_eq_leastArea_of_minimizingDiskCompetitor g γ hγ hctr u σ htrace hmin
  obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
  have htracelip : ∀ theta, ulip.map (diskBoundary theta) = γ (σ.map theta) := by
    simpa only [hulip] using htrace
  obtain ⟨v, hv⟩ := zero_area_trace_annulus g γ hγ σ ulip htracelip
  exact ⟨v, by rw [hv, hulip]; exact hA⟩

omit hSigma in
theorem diskArea_eq_leastArea_of_minimizingSmoothDisk_of_density
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ.toContinuousLoop))
    (hctr : IsContractibleLoop γ.toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (σ : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (σ.map theta))
    (hmin : ∀ v : SmoothDisk (I := I) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = γ theta) →
        diskArea g u.map ≤ diskArea g v.map)
    (hdensity : ∀ v : DiskCompetitor g γ.toContinuousLoop,
      ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
        (∀ j theta, (w j).map (diskBoundary theta) = γ theta) ∧
          Tendsto (fun j => diskArea g (w j).map) atTop (𝓝 (diskArea g v.1.map))) :
    diskArea g u.map = DifferentialGeometry.Geometry.Measure.Area.leastArea g γ.toContinuousLoop :=
  diskArea_eq_leastArea_of_minimizingDiskCompetitor g γ hγ hctr u σ htrace
    (diskArea_le_of_minimizingSmoothDisk_of_density g γ u hmin hdensity)

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem diskArea_const_le_diskCompetitor (g : SmoothRiemannianMetric I Q) (q : Q)
    (v : DiskCompetitor g (constantLoops q)) :
    diskArea g (⇑(SmoothDisk.const (I := I) (Q := Q) q).map) ≤ diskArea g v.1.map := by
  rw [show (⇑(SmoothDisk.const (I := I) (Q := Q) q).map : Disk → Q) = (fun _ : Disk => q)
    from rfl, diskArea_const]
  exact diskArea_nonneg g v.1.map

variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

end DifferentialGeometry.Geometry.MinimalSurface.Plateau
