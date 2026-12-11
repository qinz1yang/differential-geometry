module

public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.LoopSpace.Loops

public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau


section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [hT2 : T2Space Q] [hCompact : CompactSpace Q]
  [hBoundary : I.Boundaryless] [hSigma : SigmaCompactSpace Q]

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem exists_smoothDisk_sequence_tendsto_area_of_minimizingDiskCompetitor
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (v : DiskCompetitor g γ.toContinuousLoop)
    (hupper : ∀ epsilon : ℝ, 0 < epsilon →
      ∃ w : SmoothDisk (I := I) (Q := Q),
        (∀ theta, w.map (diskBoundary theta) = γ theta) ∧
          diskArea g w.map ≤ diskArea g v.1.map + epsilon)
    (hmin : ∀ u : SmoothDisk (I := I) (Q := Q),
      (∀ theta, u.map (diskBoundary theta) = γ theta) →
        diskArea g v.1.map ≤ diskArea g u.map) :
    ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
      (∀ j theta, (w j).map (diskBoundary theta) = γ theta) ∧
        Tendsto (fun j => diskArea g (w j).map) atTop (𝓝 (diskArea g v.1.map)) := by
  choose w hw hle using fun j : ℕ =>
    hupper (1 / ((j : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos j))
  have hlow (j : ℕ) : diskArea g v.1.map ≤ diskArea g (w j).map := hmin (w j) (hw j)
  have hub (j : ℕ) : diskArea g (w j).map ≤ diskArea g v.1.map + 1 / ((j : ℝ) + 1) := hle j
  refine ⟨w, hw, ?_⟩
  refine (tendsto_iff_norm_sub_tendsto_zero).mpr ?_
  refine squeeze_zero_norm (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : diskArea g (w j).map - diskArea g v.1.map ≤ 1 / ((j : ℝ) + 1) :=
    sub_le_iff_le_add'.mpr (hub j)
  have h2 : diskArea g v.1.map - diskArea g (w j).map ≤ 1 / ((j : ℝ) + 1) :=
    (sub_nonpos.mpr (hlow j)).trans (one_div_nonneg.mpr (Nat.cast_add_one_pos j).le)
  rw [norm_norm, Real.norm_eq_abs]
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem smoothDiskDensityAt_iff_areaUpperApproximation_of_minimizingDiskCompetitor
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (v : DiskCompetitor g γ.toContinuousLoop)
    (hmin : ∀ u : SmoothDisk (I := I) (Q := Q),
      (∀ theta, u.map (diskBoundary theta) = γ theta) →
        diskArea g v.1.map ≤ diskArea g u.map) :
    (∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
        (∀ j theta, (w j).map (diskBoundary theta) = γ theta) ∧
          Tendsto (fun j => diskArea g (w j).map) atTop (𝓝 (diskArea g v.1.map))) ↔
      (∀ epsilon : ℝ, 0 < epsilon →
        ∃ w : SmoothDisk (I := I) (Q := Q),
          (∀ theta, w.map (diskBoundary theta) = γ theta) ∧
            diskArea g w.map ≤ diskArea g v.1.map + epsilon) := by
  constructor
  · intro h epsilon hepsilon
    obtain ⟨w, hw, ht⟩ := h
    obtain ⟨j, hj⟩ := (ht.eventually (Metric.ball_mem_nhds _ hepsilon)).exists
    refine ⟨w j, hw j, ?_⟩
    rw [Real.dist_eq] at hj
    exact le_of_lt (sub_lt_iff_lt_add'.mp (abs_lt.mp hj).2)
  · intro h
    exact exists_smoothDisk_sequence_tendsto_area_of_minimizingDiskCompetitor g γ v h hmin

end

end DifferentialGeometry.Geometry.MinimalSurface.Plateau

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening
open DifferentialGeometry.Geometry.Measure


section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

end

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
