module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauDiskDensityReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.MinimalDiskAreaVariationReduction
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.PlateauDiskDensitySmoothTrace
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.PlateauFrontierMinimality
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.PlateauUpperComparisonDiskAreaApproximation

public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.Width

open Surgery.Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [hT2 : T2Space Q] [hCompact : CompactSpace Q]
  [hBoundary : I.Boundaryless] [hSigma : SigmaCompactSpace Q]

omit hSigma in
theorem exists_smoothDisk_sequence_tendsto_area_of_diskArea_eq_leastArea
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (hupper : PlateauDiskDensityAreaUpperApproximation (I := I) (Q := Q) g γ.toContinuousLoop)
    (v : DiskCompetitor g γ.toContinuousLoop)
    (hv : diskArea g v.1.map = Area.FreeLoop.leastArea g γ.toContinuousLoop) :
    ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
      (∀ j theta, (w j).map (diskBoundary theta) = γ theta) ∧
        Tendsto (fun j => diskArea g (w j).map) atTop (𝓝 (diskArea g v.1.map)) := by
  refine exists_smoothDisk_sequence_tendsto_area_of_minimizingDiskCompetitor g γ v
    (fun epsilon hepsilon => hupper v epsilon hepsilon) ?_
  intro u hu
  rw [hv]
  obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
  simpa only [hulip] using Area.FreeLoop.leastArea_le_competitor g γ.toContinuousLoop
    ⟨ulip, fun theta => by rw [hulip]; exact hu theta⟩

omit hSigma in
theorem diskArea_eq_leastArea_of_minimizingSmoothDisk_and_areaUpperApproximation
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ.toContinuousLoop))
    (hctr : IsContractibleLoop γ.toContinuousLoop)
    (hupper : PlateauDiskDensityAreaUpperApproximation (I := I) (Q := Q) g γ.toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (sigma.map theta))
    (hmin : ∀ v : SmoothDisk (I := I) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = γ theta) →
        diskArea g u.map ≤ diskArea g v.map) :
    diskArea g u.map = Area.FreeLoop.leastArea g γ.toContinuousLoop := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun epsilon hepsilon => ?_
    have hbound : diskArea g u.map - epsilon ≤
        Area.FreeLoop.leastArea g γ.toContinuousLoop := by
      apply le_csInf (Area.FreeLoop.competitorAreas_nonempty g γ.toContinuousLoop hctr (γ.isLipschitz g))
      rintro _ ⟨v, rfl⟩
      obtain ⟨w, hw, hle⟩ := hupper v (epsilon / 2) (half_pos hepsilon)
      exact sub_le_iff_le_add.mpr
        ((hmin w hw).trans (hle.trans (add_le_add le_rfl (half_le_self hepsilon.le))))
    exact sub_le_iff_le_add.mp hbound
  · obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
    have htracelip : ∀ theta, ulip.map (diskBoundary theta) =
        γ.toContinuousLoop (sigma.map theta) := by
      simpa only [hulip] using htrace
    obtain ⟨v, hv⟩ := zero_area_trace_annulus g γ hγ sigma ulip htracelip
    have hle := Area.FreeLoop.leastArea_le_competitor g γ.toContinuousLoop v
    simpa only [hv, hulip] using hle

omit hT2 hCompact hBoundary hSigma in
theorem minimizingConformalInteriorDisk_of_smoothInteriorDisk_of_areaUpperApproximation
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (hupper : PlateauDiskDensityAreaUpperApproximation (I := I) (Q := Q) g γ.toContinuousLoop)
    (h : HasConformalMinimizingSmoothInteriorDisk (I := I) (Q := Q) g γ) :
    HasMinimizingConformalInteriorDisk (I := I) (Q := Q) g γ := by
  obtain ⟨u, hconf, hharm, htrace, hfinite, hminS⟩ := h
  refine ⟨u, hconf, hharm, htrace, hfinite, fun v => ?_⟩
  refine le_of_forall_pos_le_add fun epsilon hepsilon => ?_
  obtain ⟨w, hw, hle⟩ := hupper v epsilon hepsilon
  exact (hminS w hw).trans hle

omit hSigma in
theorem hasConformalMinimizingInteriorDisk_of_smoothInteriorDisk_of_areaUpperApproximation
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (hupper : PlateauDiskDensityAreaUpperApproximation (I := I) (Q := Q) g γ.toContinuousLoop)
    (h : HasConformalMinimizingSmoothInteriorDisk (I := I) (Q := Q) g γ) :
    HasConformalMinimizingInteriorDisk (I := I) (Q := Q) g γ := by
  obtain ⟨u, hconf, hharm, htrace, hfinite, hmin⟩ :=
    minimizingConformalInteriorDisk_of_smoothInteriorDisk_of_areaUpperApproximation g γ hupper h
  exact ⟨u, hconf, hharm, htrace, hfinite,
    lipschitzDisk_minimization_of_diskCompetitor_minimization g hmin,
    smoothDisk_minimization_of_lipschitzDisk_minimization g
      (lipschitzDisk_minimization_of_diskCompetitor_minimization g hmin)⟩

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem not_plateauDiskDensityAreaUpperApproximation_chordLengthLoop :
    ¬ PlateauDiskDensityAreaUpperApproximation (I := 𝓘(ℝ, ℝ)) (Q := ℝ)
        (Geometry.standardEuclideanMetric ℝ) chordLengthLoop := by
  intro h
  obtain ⟨w, hw, -⟩ := h chordLengthDiskCompetitor 1 one_pos
  exact not_contMDiff_loopLift_chordLengthLoop
    ((SmoothDisk.contMDiff_trace w).congr fun t =>
      (hw (t : Surgery.Topology.Circle)).symm)

end

end DifferentialGeometry.RicciFlow.Extinction.Width

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening
open DifferentialGeometry.Geometry.Measure

open Surgery.Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]

theorem diskArea_eq_leastArea_of_minimizingSmoothDisk_of_areaUpperApproximation
    (g : SmoothRiemannianMetric I M) (γ : Width.RegularLoop I M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (Width.loopLift γ.toContinuousLoop))
    (hctr : IsContractibleLoop γ.toContinuousLoop)
    (u : Width.SmoothDisk (I := I) (Q := M)) (sigma : Width.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta : Surgery.Topology.Circle,
      u.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = γ.toContinuousLoop (sigma.map theta))
    (hmin : ∀ v : Width.SmoothDisk (I := I) (Q := M),
      (∀ theta : Surgery.Topology.Circle,
        v.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = γ.toContinuousLoop theta) →
        DifferentialGeometry.Geometry.Measure.diskArea g u.map ≤ DifferentialGeometry.Geometry.Measure.diskArea g v.map)
    (hupper : Width.PlateauDiskDensityAreaUpperApproximation (I := I) (Q := M) g
      γ.toContinuousLoop) :
    DifferentialGeometry.Geometry.Measure.diskArea g u.map = Area.FreeLoop.leastArea g γ.toContinuousLoop := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun epsilon hepsilon => ?_
    have hbound : DifferentialGeometry.Geometry.Measure.diskArea g u.map - epsilon ≤
        Area.FreeLoop.leastArea g γ.toContinuousLoop := by
      apply le_csInf (Area.FreeLoop.competitorAreas_nonempty g γ.toContinuousLoop hctr
        (γ.isLipschitz g))
      rintro _ ⟨v, rfl⟩
      obtain ⟨w, hw, hle⟩ := hupper v (epsilon / 2) (half_pos hepsilon)
      exact sub_le_iff_le_add.mpr
        ((hmin w hw).trans (hle.trans (add_le_add le_rfl (half_le_self hepsilon.le))))
    exact sub_le_iff_le_add.mp hbound
  · obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
    have htracelip : ∀ theta, ulip.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) =
        γ.toContinuousLoop (sigma.map theta) := by
      simpa only [hulip] using htrace
    obtain ⟨v, hv⟩ := Width.zero_area_trace_annulus g γ hγ sigma ulip htracelip
    have hle := Area.FreeLoop.leastArea_le_competitor g γ.toContinuousLoop v
    simpa only [hv, hulip] using hle

theorem exists_diskCompetitor_area_eq_leastArea_of_minimizingSmoothDisk_and_areaUpperApproximation
    (g : SmoothRiemannianMetric I M) (γ : Width.RegularLoop I M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (Width.loopLift γ.toContinuousLoop))
    (hctr : IsContractibleLoop γ.toContinuousLoop)
    (u : Width.SmoothDisk (I := I) (Q := M)) (sigma : Width.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta : Surgery.Topology.Circle,
      u.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = γ.toContinuousLoop (sigma.map theta))
    (hmin : ∀ v : Width.SmoothDisk (I := I) (Q := M),
      (∀ theta : Surgery.Topology.Circle,
        v.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = γ.toContinuousLoop theta) →
        DifferentialGeometry.Geometry.Measure.diskArea g u.map ≤ DifferentialGeometry.Geometry.Measure.diskArea g v.map)
    (hupper : Width.PlateauDiskDensityAreaUpperApproximation (I := I) (Q := M) g
      γ.toContinuousLoop) :
    ∃ w : DifferentialGeometry.Geometry.Measure.DiskCompetitor g γ.toContinuousLoop,
      DifferentialGeometry.Geometry.Measure.diskArea g w.1.map =
        Area.FreeLoop.leastArea g γ.toContinuousLoop := by
  have hA := diskArea_eq_leastArea_of_minimizingSmoothDisk_of_areaUpperApproximation g γ hγ hctr
    u sigma htrace hmin hupper
  obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
  have htracelip : ∀ theta, ulip.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) =
      γ.toContinuousLoop (sigma.map theta) := by
    simpa only [hulip] using htrace
  obtain ⟨v, hv⟩ := Width.zero_area_trace_annulus g γ hγ sigma ulip htracelip
  exact ⟨v, by rw [hv, hulip]; exact hA⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  {D : RealTimeInterval} {a b : ℝ}

theorem exists_diskCompetitor_diskArea_eq_loopFamilyLeastArea_of_areaUpperApproximation
    (B : RicciBackground (I := I) (M := M) D a b)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t))
    (hslice : ∀ t ∈ Ico a b, ∃ (u : Width.SmoothDisk (I := I) (Q := M))
        (sigma : Width.SmoothWeaklyMonotoneCircleMap),
      (∀ θ : Surgery.Topology.Circle,
        u.map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ t (sigma.map θ)) ∧
      ∀ v : Width.SmoothDisk (I := I) (Q := M),
        (∀ θ : Surgery.Topology.Circle, v.map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ t θ) →
          DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) u.map ≤
            DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) v.map)
    (hupper : ∀ t ∈ Ico a b,
      Width.PlateauDiskDensityAreaUpperApproximation (I := I) (Q := M)
        (B.family.metric t) (γ t)) :
    ∀ t ∈ Ico a b, ∃ u : DifferentialGeometry.Geometry.Measure.DiskCompetitor (B.family.metric t) (γ t),
      DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) u.1.map = loopFamilyLeastArea B.family.metric γ t := by
  intro t ht
  have htIcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  obtain ⟨u, sigma, htrace, hmin⟩ := hslice t ht
  have hγt := (curveOfLoopFamily γ).smooth_slice hγ htIcc
  obtain ⟨w, hw⟩ :=
    exists_diskCompetitor_area_eq_leastArea_of_minimizingSmoothDisk_and_areaUpperApproximation
      (g := B.family.metric t) (γ := regularLoopSlice γ hγ t htIcc) hγt (hctr t htIcc) u sigma
      htrace hmin (hupper t ht)
  refine ⟨w, ?_⟩
  rw [loopFamilyLeastArea_eq_regularLeastAreaSlice B.family.metric γ hγ hctr t htIcc]
  exact hw

theorem curveShorteningLeastAreaAttainment_of_areaUpperApproximation
    (B : RicciBackground (I := I) (M := M) D a b)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t))
    (hslice : ∀ t ∈ Ico a b, ∃ (u : Width.SmoothDisk (I := I) (Q := M))
        (sigma : Width.SmoothWeaklyMonotoneCircleMap),
      (∀ θ : Surgery.Topology.Circle,
        u.map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ t (sigma.map θ)) ∧
      ∀ v : Width.SmoothDisk (I := I) (Q := M),
        (∀ θ : Surgery.Topology.Circle, v.map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ t θ) →
          DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) u.map ≤
            DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) v.map)
    (hupper : ∀ t ∈ Ico a b,
      Width.PlateauDiskDensityAreaUpperApproximation (I := I) (Q := M)
        (B.family.metric t) (γ t)) :
    CurveShorteningLeastAreaAttainment (I := I) (M := M) B γ :=
  exists_diskCompetitor_diskArea_eq_loopFamilyLeastArea_of_areaUpperApproximation B γ hγ hctr
    hslice hupper

end

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
