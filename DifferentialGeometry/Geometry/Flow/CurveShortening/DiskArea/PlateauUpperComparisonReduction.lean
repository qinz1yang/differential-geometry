module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauUpperComparisonReduction
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.LeastAreaAttainment
public import DifferentialGeometry.Geometry.MinimalSurface.Width.Comparison
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.DiskVariation
public import DifferentialGeometry.Analysis.Calculus.Derivative.UpperContact
public import DifferentialGeometry.Geometry.Metric.Comparison.CompactBilipschitz
public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea

open DifferentialGeometry.Topology.Homotopy.LoopModel DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [hT2 : T2Space Q] [hCompact : CompactSpace Q]
  [hBoundary : I.Boundaryless] [hSigma : SigmaCompactSpace Q]

variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit hSigma in
theorem loopFamilyLeastArea_transportedArea_le
    (W : SmoothMetricWindow (I := I) (M := Q) D a b) (t₀ : ℝ)
    (gamma : ℝ → DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q)) (sigma : MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) =
      (gamma t₀).toContinuousLoop (sigma.map theta))
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta,
      Phi t ((gamma t₀).toContinuousLoop theta) = (gamma t).toContinuousLoop theta)
    (t : ℝ) (ht : t ∈ Icc a b) :
    loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t ≤
      u.transportedArea W.family.metric Phi t := by
  have hγtsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift (gamma t).toContinuousLoop) := by
    have h := CurveMap.space_slice_contMDiffOn
      (curveOfLoopFamily (fun v => (gamma v).toContinuousLoop)) (Icc a b) hgamma t ht
    rwa [contMDiffOn_univ] at h
  let γt : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q := regularLoopSlice (fun v => (gamma v).toContinuousLoop) hgamma t ht
  obtain ⟨L, hL⟩ := DifferentialGeometry.exists_riemannianEDistOf_diffeomorph_le (W.family.metric t) (Phi t)
  obtain ⟨ulip, hulip⟩ := u.exists_lipschitz (W.family.metric t)
  let f : C(Q, Q) := ⟨fun x => Phi t x, (Phi t).continuous⟩
  let w : LipschitzDisk (W.family.metric t) :=
    DifferentialGeometry.Geometry.Measure.LipschitzDisk.postcompose (W.family.metric t) (W.family.metric t) f L hL ulip
  have htracew : ∀ theta, w.map (diskBoundary theta) = γt.toContinuousLoop (sigma.map theta) := by
    intro theta
    have hu : ulip.map (diskBoundary theta) = u.map (diskBoundary theta) := by rw [hulip]
    change Phi t (ulip.map (diskBoundary theta)) = (gamma t).toContinuousLoop (sigma.map theta)
    rw [hu, htrace theta, hboundary t ht (sigma.map theta)]
  obtain ⟨v, hv⟩ := MinimalSurface.Plateau.zero_area_trace_annulus (W.family.metric t) γt hγtsmooth sigma w htracew
  have hle : sInf (DifferentialGeometry.Geometry.Measure.Area.competitorAreas (W.family.metric t) ((gamma t).toContinuousLoop)) ≤
      diskArea (W.family.metric t) v.1.map :=
    csInf_le (DifferentialGeometry.Geometry.Measure.Area.competitorAreas_bddBelow _ _) ⟨v, rfl⟩
  rw [hv] at hle
  refine hle.trans_eq ?_
  rw [MinimalSurface.Plateau.SmoothDisk.transportedArea]
  congr 1
  funext z
  have hu : ulip.map z = u.map z := by rw [hulip]
  change f (ulip.map z) = Phi t (u.map z)
  rw [hu]
  rfl

omit hSigma in
theorem transportedArea_at_base_eq_loopFamilyLeastArea
    (W : SmoothMetricWindow (I := I) (M := Q) D a b) (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hctr : IsContractibleLoop (gamma t₀).toContinuousLoop)
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q)) (sigma : MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) =
      (gamma t₀).toContinuousLoop (sigma.map theta))
    (hmin : ∀ v : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = (gamma t₀).toContinuousLoop theta) →
        diskArea (W.family.metric t₀) u.map ≤ diskArea (W.family.metric t₀) v.map)
    (Phi : ℝ → Diffeomorph I I Q Q ∞) (hid : ∀ q, Phi t₀ q = q)
    (hdensity : ∀ v : DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      ∃ w : ℕ → MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q),
        (∀ j theta, (w j).map (diskBoundary theta) = (gamma t₀).toContinuousLoop theta) ∧
          Tendsto (fun j => diskArea (W.family.metric t₀) (w j).map) atTop
            (𝓝 (diskArea (W.family.metric t₀) v.1.map))) :
    loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀ =
      u.transportedArea W.family.metric Phi t₀ := by
  have ht₀Icc : t₀ ∈ Icc a b := ⟨ht₀.1, ht₀.2.le⟩
  have hγtsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift (gamma t₀).toContinuousLoop) := by
    have h := CurveMap.space_slice_contMDiffOn
      (curveOfLoopFamily (fun v => (gamma v).toContinuousLoop)) (Icc a b) hgamma t₀ ht₀Icc
    rwa [contMDiffOn_univ] at h
  let γt : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q :=
    regularLoopSlice (fun v => (gamma v).toContinuousLoop) hgamma t₀ ht₀Icc
  have hatt := DifferentialGeometry.Topology.ThreeManifold.Surgery.diskArea_eq_leastArea_of_minimizingSmoothDisk
    (g := W.family.metric t₀) (γ := γt) hγtsmooth hctr u sigma htrace hmin hdensity
  have htrans : u.transportedArea W.family.metric Phi t₀ =
      diskArea (W.family.metric t₀) u.map := by
    rw [MinimalSurface.Plateau.SmoothDisk.transportedArea]
    congr 1
    funext z
    exact hid (u.map z)
  rw [htrans, AreaEvolution.loopFamilyLeastArea_eq (W.family.metric) (fun v => (gamma v).toContinuousLoop) t₀]
  exact hatt.symm

omit hSigma in
theorem rfs_plateau_upper_comparison_of_smoothDiskDensity_and_transportedAreaDeriv
    (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hctr : DifferentialGeometry.Topology.Homotopy.LoopModel.IsContractibleLoop (gamma t₀).toContinuousLoop)
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q)) (sigma : MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t₀ (sigma.map theta))
    (hmin : ∀ v : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = gamma t₀ theta) →
        diskArea (W.family.metric t₀) u.map ≤ diskArea (W.family.metric t₀) v.map)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta)
    (hdensity : ∀ v : DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      ∃ w : ℕ → MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q),
        (∀ j theta, (w j).map (diskBoundary theta) = gamma t₀ theta) ∧
          Tendsto (fun j => diskArea (W.family.metric t₀) (w j).map) atTop
            (𝓝 (diskArea (W.family.metric t₀) v.1.map)))
    (hintDensity : IntegrableOn
      (DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀))
      (Metric.closedBall (0 : ℂ) 1))
    (hintFlux : IntervalIntegrable
      (u.boundaryFluxDensity (W.family.metric t₀)
        (u.isotopyVelocity Phi (Icc a b) t₀ hid)) volume 0 1)
    (hderiv : HasDerivWithinAt (u.transportedArea W.family.metric Phi)
      ((1 / 2 : ℝ) *
        (∫ z in Metric.closedBall (0 : ℂ) 1,
          DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀) z) -
        u.boundaryFlux (W.family.metric t₀) (u.isotopyVelocity Phi (Icc a b) t₀ hid))
      (Icc a b) t₀) :
    let V := u.isotopyVelocity Phi (Icc a b) t₀ hid
    let metricTerm := u.metricVariationDensity W.family.metric (Icc a b) t₀
    let variation := (1 / 2 : ℝ) *
      (∫ z in Metric.closedBall (0 : ℂ) 1, DifferentialGeometry.Geometry.Measure.diskExtension metricTerm z) -
        u.boundaryFlux (W.family.metric t₀) V
    IntegrableOn (DifferentialGeometry.Geometry.Measure.diskExtension metricTerm) (Metric.closedBall (0 : ℂ) 1) ∧
      IntervalIntegrable (u.boundaryFluxDensity (W.family.metric t₀) V) volume 0 1 ∧
      (∀ t ∈ Icc a b,
        loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t ≤
          u.transportedArea W.family.metric Phi t) ∧
      loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀ =
        u.transportedArea W.family.metric Phi t₀ ∧
      HasDerivWithinAt (u.transportedArea W.family.metric Phi) variation (Icc a b) t₀ ∧
      ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
        (loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) (t₀ + h) -
          loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀) / h ≤
            variation + epsilon := by
  dsimp only
  refine ⟨hintDensity, hintFlux, ?_, ?_, hderiv, ?_⟩
  · intro t ht
    exact loopFamilyLeastArea_transportedArea_le W t₀ gamma hgamma u sigma htrace Phi
      (fun t ht theta => hboundary t ht theta) t ht
  · exact transportedArea_at_base_eq_loopFamilyLeastArea W t₀ ht₀ gamma hgamma hctr u sigma
      htrace hmin Phi hid hdensity
  · refine DifferentialGeometry.Analysis.right_slope_le_of_upper_contact ht₀ hderiv ?_ ?_
    · intro t ht
      exact loopFamilyLeastArea_transportedArea_le W t₀ gamma hgamma u sigma htrace Phi
        (fun t ht theta => hboundary t ht theta) t ht
    · exact transportedArea_at_base_eq_loopFamilyLeastArea W t₀ ht₀ gamma hgamma hctr u sigma
        htrace hmin Phi hid hdensity

end DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea
