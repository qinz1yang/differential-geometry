module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.MinimizingDisk
public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaError.Boundary
public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaError.Congruence
public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaError.Diffeomorphism
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution.Diffeomorphism
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ConformalAreaDensity
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.PlateauUpperComparison
public import DifferentialGeometry.Topology.LoopSpace.WeaklyMonotone.Fibers
public import DifferentialGeometry.Topology.Manifold.ModelChange.StandardModel
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Evolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LeastAreaAttainment
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.DiskVariationCurvature

public section

section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.AreaEvolution

open CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [T2Space Q] [CompactSpace Q]

variable [SigmaCompactSpace Q]

private theorem leastArea_slope_le_of_minimizingDisk_and_boundaryIsotopy
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := 𝓘(ℝ, E)) (M := Q) D a b)
    (hdim : Module.finrank ℝ E = 3)
    (gamma : ℝ → DifferentialGeometry.Topology.LoopSpace.RegularLoop 𝓘(ℝ, E) Q)
    (hgamma : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := 𝓘(ℝ, E)) (Icc a b))
    (hi : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).ImmersedOn
      (I := 𝓘(ℝ, E)) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → Q))
    (t : ℝ) (ht : t ∈ Ico a b)
    (hctr : DifferentialGeometry.Topology.Homotopy.LoopModel.IsContractibleLoop (gamma t).toContinuousLoop)
    (u : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (sigma : MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t (sigma.map theta))
    (hconformal : u.IsConformal (B.family.metric t)) (hharmonic : u.IsHarmonic (B.family.metric t))
    (hmin : ∀ v : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = gamma t theta) →
        diskArea (B.family.metric t) u.map ≤ diskArea (B.family.metric t) v.map)
    (Phi : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q Q ∞)
    (hPhi : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun p : Q × ℝ => Phi p.2 p.1) (univ ×ˢ Icc a b))
    (hid : ∀ q, Phi t q = q)
    (hboundary : ∀ s ∈ Icc a b, ∀ theta, Phi s (gamma t theta) = gamma s theta) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) (t + h) -
        DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) t) / h ≤
      -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t *
        DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) t / 2 +
      (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).areaError
        B.family.metric (Icc a b) t + ε := by
  have htcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  have himm : ∀ s ∈ Icc a b, ∀ x,
      DifferentialGeometry.Topology.LoopSpace.loopVelocity (I := 𝓘(ℝ, E)) (gamma s).toContinuousLoop x ≠ 0 :=
    fun s hs x => hi x s hs
  obtain ⟨_, hflux, _, hcontact, _, hslope⟩ := DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.rfs_plateau_upper_comparison
    B.toSmoothMetricWindow t ht gamma hgamma hctr u sigma htrace
    hconformal hharmonic hmin Phi hPhi hid hboundary
  have harea : diskArea (B.family.metric t) u.map =
      DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) t := by
    rw [MinimalSurface.Plateau.SmoothDisk.transportedArea] at hcontact
    have heq : (fun z : Disk => Phi t (u.map z)) = u.map := funext fun z => hid (u.map z)
    rw [heq] at hcontact
    exact hcontact.symm
  have hmetric : ∀ z : Disk, ∀ X Y : E,
      HasDerivAt (fun r : ℝ => (B.family.metric r).inner (u.map z) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, E)) (B.family.metric t) (u.map z) X Y) t := by
    intro z X Y
    have h := metricDerivAt (I := 𝓘(ℝ, E)) (M := Q)
      (show DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓘(ℝ, E)) (M := Q) from B.family)
      B.equation ⟨t, B.regular htcc⟩ (u.map z) X Y
    change HasDerivAt (fun r : ℝ => (B.family.metric r).inner (u.map z) X Y)
      (-2 * metricRicciAt (I := 𝓘(ℝ, E)) (B.family.metric t) (u.map z) (vec2 X Y)) t at h
    exact h.congr_deriv (congrArg (fun r : ℝ => -2 * r)
      (DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor (I := 𝓘(ℝ, E))
        (B.family.metric t) (u.map z) X Y))
  have hbdd : BddBelow (Set.range (B.family.scalar t)) := by
    exact (isCompact_range (metricScalar_smooth (B.family.metric t)).continuous).bddBelow
  have hslice : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift (gamma t).toContinuousLoop) :=
    (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).smooth_slice hgamma htcc
  have herr := MinimalSurface.Plateau.SmoothDisk.intervalIntegrable_boundaryNormalVelocityError_isotopy B.family.metric
    B.smooth B.regular (uniqueDiffOn_Icc B.lt) (fun s => (gamma s).toContinuousLoop)
    hgamma hi htcc u (gamma t) rfl sigma htrace Phi hid hboundary
  have hvar :=
    MinimalSurface.Plateau.SmoothDisk.transportedAreaVariation_le_of_isConformal_isHarmonic_of_uniqueDiffWithinAt
    hdim B.family u ((uniqueDiffOn_Icc B.lt) t htcc) (gamma t) sigma htrace
    (u.nonconstant_of_embedded_trace (gamma t) sigma htrace (hemb t htcc))
    hconformal hharmonic hslice (himm t htcc) hmetric (u.isotopyVelocity Phi (Icc a b) t hid)
    hflux herr (u.integrableOn_scalar_mul_conformalFactor (B.family.metric t)) hbdd
  have herrEq := MinimalSurface.Plateau.SmoothDisk.boundaryAreaError_isotopy_eq_areaError B.family.metric
    B.smooth B.regular (uniqueDiffOn_Icc B.lt) (fun s => (gamma s).toContinuousLoop)
    hgamma hi htcc u (gamma t) rfl sigma htrace Phi hid hboundary
  rw [harea, herrEq] at hvar
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hslope ε hε
  refine ⟨δ, hδ, fun h hh hb => ?_⟩
  linarith [hbound h hh hb]

private theorem leastArea_slope_le_of_minimizingDisk
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := 𝓘(ℝ, E)) (M := Q) D a b)
    (hdim : Module.finrank ℝ E = 3)
    (gamma : ℝ → DifferentialGeometry.Topology.LoopSpace.RegularLoop 𝓘(ℝ, E) Q)
    (hgamma : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := 𝓘(ℝ, E)) (Icc a b))
    (hi : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).ImmersedOn
      (I := 𝓘(ℝ, E)) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → Q))
    (t : ℝ) (ht : t ∈ Ico a b)
    (hctr : DifferentialGeometry.Topology.Homotopy.LoopModel.IsContractibleLoop (gamma t).toContinuousLoop)
    (u : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (sigma : MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t (sigma.map theta))
    (hconformal : u.IsConformal (B.family.metric t)) (hharmonic : u.IsHarmonic (B.family.metric t))
    (hmin : ∀ v : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = gamma t theta) →
        diskArea (B.family.metric t) u.map ≤ diskArea (B.family.metric t) v.map) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) (t + h) -
        DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) t) / h ≤
      -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t *
        DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) t / 2 +
      (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).areaError
        B.family.metric (Icc a b) t + ε := by
  let : Nonempty Q := ⟨u.map diskCenter⟩
  have htcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  obtain ⟨r, hr, Phi, hPhi, hid, hboundary⟩ := DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.rfs_csf_boundary_isotopy
    (fun s => (gamma s).toContinuousLoop) hgamma hi hemb t htcc
  let b' : ℝ := min b (t + r / 2)
  have htb' : t < b' := lt_min ht.2 (by linarith)
  have hb'b : b' ≤ b := min_le_left _ _
  have hsub : Icc t b' ⊆ Icc a b := Icc_subset_Icc ht.1 hb'b
  have hstrip : Icc t b' ⊆ Icc a b ∩ Ioo (t - r) (t + r) := by
    intro s hs
    refine ⟨hsub hs, ?_, ?_⟩
    · linarith [hs.1]
    · have hs' : s ≤ t + r / 2 := hs.2.trans (min_le_right _ _)
      linarith
  let B' : RicciBackground (I := 𝓘(ℝ, E)) (M := Q) D t b' :=
    { family := B.family, smooth := B.smooth, lt := htb', regular := fun s hs => B.regular (hsub
      hs),
      equation := B.equation, B₀ := B.B₀, B₁ := B.B₁, B₂ := B.B₂,
      B₀_nonneg := B.B₀_nonneg, B₁_nonneg := B.B₁_nonneg, B₂_nonneg := B.B₂_nonneg,
      ricci_bound := fun s hs p => B.ricci_bound s (hsub hs) p,
      riemann_bound := fun s hs p => B.riemann_bound s (hsub hs) p,
      nablaRicci_bound := fun s hs p => B.nablaRicci_bound s (hsub hs) p }
  have hgamma' : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).SmoothOn
      (I := 𝓘(ℝ, E)) (Icc t b') :=
    hgamma.mono (Set.prod_mono (subset_univ _) hsub)
  have hi' : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).ImmersedOn
      (I := 𝓘(ℝ, E)) (Icc t b') := fun x s hs => hi x s (hsub hs)
  have hestimate := leastArea_slope_le_of_minimizingDisk_and_boundaryIsotopy B' hdim gamma
    hgamma' hi' (fun s hs => hemb s (hsub hs)) t ⟨le_rfl, htb'⟩ hctr u sigma htrace
    hconformal hharmonic hmin Phi (hPhi.mono (Set.prod_mono (subset_univ _) hstrip)) hid
    (fun s hs => hboundary s (hstrip hs))
  have herr : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).areaError
      B.family.metric (Icc t b') t =
      (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).areaError
      B.family.metric (Icc a b) t :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.areaError_eq_of_subset _ _ hgamma hsub ⟨le_rfl, htb'.le⟩
      ((uniqueDiffOn_Icc htb') t ⟨le_rfl, htb'.le⟩)
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hestimate ε hε
  refine ⟨min δ (b' - t), lt_min hδ (sub_pos.mpr htb'), fun h hh _ => ?_⟩
  have hhδ : h < δ := hh.2.trans_le (min_le_left _ _)
  have hb' : t + h ≤ b' := by
    have hhl := hh.2.trans_le (min_le_right _ _)
    linarith
  have hres := hbound h ⟨hh.1, hhδ⟩ hb'
  change _ ≤ -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t *
    DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) t / 2 +
    (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).areaError
      B.family.metric (Icc t b') t + ε at hres
  rw [herr] at hres
  exact hres

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.AreaEvolution

end

end

section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening
open DifferentialGeometry.Geometry.Measure

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M]

private theorem leastArea_slope_le_of_conformal_minimizing_disk_standardModel
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := 𝓘(ℝ, E)) (M := M) D a b)
    (hdim : Module.finrank ℝ E = 3) (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).SmoothOn (I := 𝓘(ℝ, E)) (Icc a b))
    (hi : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).ImmersedOn (I := 𝓘(ℝ, E)) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t))
    (t : ℝ) (ht : t ∈ Ico a b) (hctr : IsContractibleLoop (γ t))
    (u : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := M))
    (sigma : MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = γ t (sigma.map theta))
    (hconformal : u.IsConformal (B.family.metric t)) (hharmonic : u.IsHarmonic (B.family.metric t))
    (hmin : ∀ v : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := M),
      (∀ theta, v.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = γ t theta) →
        DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) u.map ≤ DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) v.map) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ (t + h) - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t) / h
        ≤
        -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t / 2 +
          (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε := by
  classical
  have htcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  let gamma : ℝ → DifferentialGeometry.Topology.LoopSpace.RegularLoop 𝓘(ℝ, E) M := fun s =>
    if hs : s ∈ Icc a b then DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.regularLoopSlice γ hγ s hs else DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.regularLoopSlice γ hγ t htcc
  have hGamma (s : ℝ) (hs : s ∈ Icc a b) : (gamma s).toContinuousLoop = γ s := by
    simp only [gamma, dite_eq_left hs, DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.regularLoopSlice]
  have hgamma : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).SmoothOn
      (I := 𝓘(ℝ, E)) (Icc a b) := by
    apply hγ.congr
    intro p hp
    exact congrArg (fun f : ContinuousFreeLoop M => f (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (hGamma p.2
      hp.2)
  have hi' : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).ImmersedOn
      (I := 𝓘(ℝ, E)) (Icc a b) := by
    intro x s hs
    have hX := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.X_eq_of_slice_eq (E := E)
      (c := DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun r => (gamma r).toContinuousLoop)) (c' := DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ)
      (t := s) (fun theta => congrArg (fun f : ContinuousFreeLoop M => f theta) (hGamma s hs)) x
    rw [hX]
    exact hi x s hs
  have hemb' : ∀ s ∈ Icc a b, Topology.IsEmbedding (gamma s : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → M) := by
    intro s hs
    rw [hGamma s hs]
    exact hemb s hs
  have hctr' : IsContractibleLoop (gamma t).toContinuousLoop := by rw [hGamma t htcc]; exact hctr
  have htrace' : ∀ theta, u.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = gamma t (sigma.map theta) := by
    intro theta
    rw [hGamma t htcc]
    exact htrace theta
  have hmin' : ∀ v : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := M),
      (∀ theta, v.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = gamma t theta) →
        DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) u.map ≤ DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) v.map := by
    intro v hv
    apply hmin v
    intro theta
    have h := hv theta
    change v.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = (gamma t).toContinuousLoop theta at h
    rwa [hGamma t htcc] at h
  have hest := AreaEvolution.leastArea_slope_le_of_minimizingDisk B hdim gamma hgamma hi' hemb' t ht hctr'
    u sigma htrace' hconformal hharmonic hmin'
  have herr : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).areaError
      B.family.metric (Icc a b) t = (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.areaError_eq_of_eqOn B.family.metric
      (fun s hs theta => congrArg (fun f : ContinuousFreeLoop M => f theta) (hGamma s hs)) htcc
  have hA (s : ℝ) (hs : s ∈ Icc a b) :
      DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) s =
        DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s := by
    simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea, hGamma s hs]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hest ε hε
  refine ⟨δ, hδ, fun h hh hb => ?_⟩
  have hth : t + h ∈ Icc a b := ⟨by linarith [ht.1, hh.1], hb⟩
  have hresult := hbound h hh hb
  rw [hA (t + h) hth, hA t htcc, herr] at hresult
  exact hresult

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

end

section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening
open DifferentialGeometry.Geometry.Measure

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]
  [T2Space A] [CompactSpace A] [SigmaCompactSpace A]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  [CompactSpace A] [SigmaCompactSpace A] in
private theorem minimizing_comp_diffeomorph
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A)
    (γ : ContinuousFreeLoop M) (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := M))
    (hmin : ∀ v : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := M),
      (∀ theta, v.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = γ theta) →
        DifferentialGeometry.Geometry.Measure.diskArea g u.map ≤ DifferentialGeometry.Geometry.Measure.diskArea g v.map) :
    ∀ v : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := A),
      (∀ theta, v.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = Φ (γ theta)) →
        DifferentialGeometry.Geometry.Measure.diskArea (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm)
          (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph Φ u).map ≤
        DifferentialGeometry.Geometry.Measure.diskArea (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) v.map := by
  intro v hv
  have htr : ∀ theta, (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph Φ.symm v).map
      (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = γ theta := by
    intro theta
    change Φ.symm (v.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta)) = γ theta
    rw [hv, Φ.symm_apply_apply]
  have hm := hmin (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph Φ.symm v) htr
  rw [DifferentialGeometry.Geometry.diskArea_pullbackMetricCross, DifferentialGeometry.Geometry.diskArea_pullbackMetricCross]
  have hu : (fun z : DifferentialGeometry.Geometry.Measure.Disk => Φ.symm ((MinimalSurface.Plateau.SmoothDisk.compDiffeomorph Φ u).map z)) =
      u.map := by
    funext z
    exact Φ.symm_apply_apply (u.map z)
  rw [hu]
  exact hm

omit [T2Space A] [CompactSpace A] [SigmaCompactSpace A] [IsManifold 𝓘(ℝ, E) ∞ A] in
theorem leastArea_slope_le_of_conformal_minimizing_disk
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    (hdim : Module.finrank ℝ E = 3) (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t))
    (t : ℝ) (ht : t ∈ Ico a b) (hctr : IsContractibleLoop (γ t))
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := M))
    (sigma : MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = γ t (sigma.map theta))
    (hconformal : u.IsConformal (B.family.metric t)) (hharmonic : u.IsHarmonic (B.family.metric t))
    (hmin : ∀ v : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := M),
      (∀ theta, v.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = γ t theta) →
        DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) u.map ≤ DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) v.map) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ (t + h) - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t) / h
        ≤
        -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t / 2 +
          (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε := by
  let c := DifferentialGeometry.Topology.Manifold.ModelChange.standardModelCopy (I := I) (M := M)
    (ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy.compactSpace
    c
  let Φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ c.Q := c.equiv
  let γ' : ℝ → ContinuousFreeLoop c.Q :=
    fun s => (⟨Φ, Φ.continuous⟩ : C(M, c.Q)).comp (γ s)
  let u' : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := c.Q) := MinimalSurface.Plateau.SmoothDisk.compDiffeomorph Φ u
  obtain ⟨B', hB'⟩ := exists_ricciBackground_pullback B Φ
  have hm (s : ℝ) : B'.family.metric s =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (B.family.metric s) Φ.symm :=
    congrArg (fun F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓘(ℝ, E)) (M := c.Q) => F.metric s) hB'
  have hγ' : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ').SmoothOn (I := 𝓘(ℝ, E)) (Icc a b) :=
    hγ.postcomposeDiffeomorph Φ
  have hi' : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ').ImmersedOn (I := 𝓘(ℝ, E)) (Icc a b) :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.ImmersedOn.postcomposeDiffeomorph hγ hi Φ
  have hemb' : ∀ s ∈ Icc a b, Topology.IsEmbedding (γ' s) := by
    intro s hs
    exact Φ.toHomeomorph.isEmbedding.comp (hemb s hs)
  have hctr' : IsContractibleLoop (γ' t) := hctr.postcompose ⟨Φ, Φ.continuous⟩
  have htrace' : ∀ theta, u'.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = γ' t (sigma.map theta) := by
    intro theta
    change Φ (u.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta)) = Φ (γ t (sigma.map theta))
    rw [htrace]
  have hconf' : u'.IsConformal (B'.family.metric t) := by
    rw [hm]
    exact MinimalSurface.Plateau.SmoothDisk.isConformal_comp_diffeomorph Φ (B.family.metric t) u hconformal
  have hharm' : u'.IsHarmonic (B'.family.metric t) := by
    rw [hm]
    exact MinimalSurface.Plateau.SmoothDisk.isHarmonic_comp_diffeomorph Φ (B.family.metric t) u hharmonic
  have hmin' : ∀ v : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := c.Q),
      (∀ theta, v.map (DifferentialGeometry.Geometry.Measure.diskBoundary theta) = γ' t theta) →
        DifferentialGeometry.Geometry.Measure.diskArea (B'.family.metric t) u'.map ≤ DifferentialGeometry.Geometry.Measure.diskArea (B'.family.metric t) v.map := by
    rw [hm]
    exact minimizing_comp_diffeomorph (B.family.metric t) Φ (γ t) u hmin
  have hslope := leastArea_slope_le_of_conformal_minimizing_disk_standardModel B' hdim γ'
    hγ' hi' hemb' t ht hctr' u' sigma htrace' hconf' hharm' hmin'
  have hA (s : ℝ) : DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B'.family.metric γ' s =
      DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s := by
    rw [hB']
    exact DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.loopFamilyLeastArea_postcomposeDiffeomorph B.family.metric Φ γ s
  have hscalar : DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B'.family t = DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t := by
    rw [hB']
    exact DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.scalarMinimum_pullback (show DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) from B.family) Φ t
  have herr : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ').areaError B'.family.metric (Icc a b) t =
      (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t := by
    rw [hB']
    exact (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError_postcomposeDiffeomorph Φ B.family.metric hγ hi t
      ⟨ht.1, ht.2.le⟩ ((uniqueDiffOn_Icc B.lt) t ⟨ht.1, ht.2.le⟩)
  simpa only [hA, hscalar, herr] using hslope

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

end
