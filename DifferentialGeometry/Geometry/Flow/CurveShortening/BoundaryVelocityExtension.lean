module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.PlateauMorreyFrontier.Defs
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.PlateauUpperComparison
public import DifferentialGeometry.Analysis.Calculus.Derivative.IntervalInteriorDeriv
public import DifferentialGeometry.Topology.Manifold.ModelChange.StandardModel

public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.boundaryFluxDensity_congr (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) {V V' : ∀ z : Disk, TangentSpace I (u.map z)}
    (h : ∀ x : ℝ, V (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) =
      V' (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) :
    u.boundaryFluxDensity g V = u.boundaryFluxDensity g V' := by
  funext x
  simp only [MinimalSurface.Plateau.SmoothDisk.boundaryFluxDensity, h x]

theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.boundaryFlux_congr (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) {V V' : ∀ z : Disk, TangentSpace I (u.map z)}
    (h : ∀ x : ℝ, V (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) =
      V' (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) :
    u.boundaryFlux g V = u.boundaryFlux g V' := by
  unfold MinimalSurface.Plateau.SmoothDisk.boundaryFlux
  rw [MinimalSurface.Plateau.SmoothDisk.boundaryFluxDensity_congr u g h]

omit [IsManifold I ∞ Q] in
theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.isotopyVelocity_diskBoundary_eq_curveVelocity
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q)) (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (J : Set ℝ) (t₀ : ℝ) (hid : ∀ q, Phi t₀ q = q)
    (γ : ℝ → ContinuousFreeLoop Q)
    (hbdy : ∀ t ∈ J, ∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, Phi t (γ t₀ z) = γ t z)
    (htrace : ∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, u.map (diskBoundary z) = γ t₀ z)
    (x : ℝ) :
    (u.isotopyVelocity Phi J t₀ hid (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) : E) =
      ((curveOfLoopFamily γ).velocity (I := I) J x t₀ : E) := by
  have hfun : ∀ t ∈ J, Phi t (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) =
      (curveOfLoopFamily γ).lift x t := by
    intro t ht
    simpa only [CurveMap.lift, curveOfLoopFamily, htrace (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)]
      using hbdy t ht (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
  have hpt : Phi t₀ (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) =
      (curveOfLoopFamily γ).lift x t₀ := by
    simpa only [CurveMap.lift, curveOfLoopFamily, htrace (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)]
      using hid (γ t₀ (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
  have hmain := mfderivWithin_congr (I := 𝓘(ℝ, ℝ)) (I' := I)
    (f₁ := fun t : ℝ => Phi t (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))))
    (f := fun t : ℝ => (curveOfLoopFamily γ).lift x t) (s := J) (x := t₀) hfun hpt
  have hval := congrArg (fun L => L 1) hmain
  change ((mfderivWithin 𝓘(ℝ, ℝ) I
      (fun t : ℝ => Phi t (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))) J t₀ 1 :
        TangentSpace I (Phi t₀ (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))))) : E) =
    (((curveOfLoopFamily γ).velocity (I := I) J x t₀ :
      TangentSpace I ((curveOfLoopFamily γ).lift x t₀)) : E)
  exact congrArg (fun w => (w : E)) hval

omit [IsManifold I ∞ Q] in
theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.isotopyVelocity_congr_of_mem_nhds
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q)) (Phi : ℝ → Diffeomorph I I Q Q ∞)
    {J J' : Set ℝ} (t₀ : ℝ) (hid : ∀ q, Phi t₀ q = q) (hJ : J ∈ 𝓝 t₀)
    (hJ' : J' ∈ 𝓝 t₀) :
    u.isotopyVelocity Phi J t₀ hid = u.isotopyVelocity Phi J' t₀ hid := by
  funext z
  change mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) J t₀ 1 =
    mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) J' t₀ 1
  rw [mfderivWithin_of_mem_nhds hJ, mfderivWithin_of_mem_nhds hJ']

theorem transportedAreaFirstVariation_of_isotopy_smoothOn_nhds
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space Q] [CompactSpace Q] [SigmaCompactSpace Q]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ} (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q)) (hconformal : u.IsConformal (W.family.metric t₀))
    (hharmonic : u.IsHarmonic (W.family.metric t₀))
    (Phi : ℝ → Diffeomorph I I Q Q ∞) {T : Set ℝ} (hTopen : IsOpen T) (hT₀ : t₀ ∈ T)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ T))
    (hid : ∀ q, Phi t₀ q = q) :
    DiskArea.PlateauMorreyFrontier.TransportedAreaFirstVariation W t₀ u Phi hid := by
  classical
  let c : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy I Q E :=
    DifferentialGeometry.Topology.Manifold.ModelChange.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q :=
    DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy.compactSpace c
  have hreg : D.regular ∈ 𝓝 t₀ :=
    D.regular_isOpen.mem_nhds (W.regular ⟨ht₀.1, ht₀.2.le⟩)
  obtain ⟨-, hFluxT, hDerivT⟩ :=
    MinimalSurface.Plateau.SmoothDisk.hasDerivAt_transportedArea_isotopy_flux c W.smooth hreg u hconformal hharmonic
      hTopen hT₀ Phi hPhi hid
  have hslice (z : Disk) :
      MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) t₀ :=
    ((hPhi.contMDiffAt ((isOpen_univ.prod hTopen).mem_nhds ⟨mem_univ _, hT₀⟩)).comp t₀
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hvel : u.isotopyVelocity Phi (Icc a b) t₀ hid =
      u.isotopyVelocity Phi T t₀ hid := by
    funext z
    change mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) (Icc a b) t₀ 1 =
      mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) T t₀ 1
    exact congrArg (fun L => L 1)
      (DifferentialGeometry.Analysis.mfderivWithin_Icc_eq_mfderivWithin_of_isOpen ht₀ (hslice z) hTopen hT₀)
  have hdiff₁ (z : Disk) : DifferentiableAt ℝ (fun t : ℝ =>
      (W.family.metric t).inner (u.map z) (u.differential z (1 : ℂ))
        (u.differential z (1 : ℂ))) t₀ :=
    ((W.smooth.coeff (u.map z) (u.differential z (1 : ℂ))
      (u.differential z (1 : ℂ))).contDiffAt hreg).differentiableAt (by simp)
  have hdiff₂ (z : Disk) : DifferentiableAt ℝ (fun t : ℝ =>
      (W.family.metric t).inner (u.map z) (u.differential z Complex.I)
        (u.differential z Complex.I)) t₀ :=
    ((W.smooth.coeff (u.map z) (u.differential z Complex.I)
      (u.differential z Complex.I)).contDiffAt hreg).differentiableAt (by simp)
  have hdensInt : (∫ z in Metric.closedBall (0 : ℂ) 1,
        DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity W.family.metric T t₀) z) =
      ∫ z in Metric.closedBall (0 : ℂ) 1,
        DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀) z := by
    refine setIntegral_congr_fun measurableSet_closedBall (fun z hz => ?_)
    rw [show DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity W.family.metric T t₀) z =
        u.metricVariationDensity W.family.metric T t₀ ⟨z, hz⟩ from dite_eq_left hz,
      show DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀) z =
        u.metricVariationDensity W.family.metric (Icc a b) t₀ ⟨z, hz⟩ from dite_eq_left hz]
    simp only [MinimalSurface.Plateau.SmoothDisk.metricVariationDensity]
    split_ifs with hpos
    · rw [derivWithin_of_mem_nhds (hTopen.mem_nhds hT₀),
        derivWithin_of_mem_nhds (hTopen.mem_nhds hT₀),
        DifferentialGeometry.Analysis.derivWithin_Icc_eq_deriv_of_mem_Ico ht₀ (hdiff₁ ⟨z, hz⟩),
        DifferentialGeometry.Analysis.derivWithin_Icc_eq_deriv_of_mem_Ico ht₀ (hdiff₂ ⟨z, hz⟩)]
    · rfl
  refine ⟨?_, ?_⟩
  · rw [hvel]
    exact hFluxT
  · have hb : HasDerivWithinAt (u.transportedArea W.family.metric Phi)
        ((1 / 2 : ℝ) * (∫ z in Metric.closedBall (0 : ℂ) 1,
          DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity W.family.metric T t₀) z) -
          u.boundaryFlux (W.family.metric t₀) (u.isotopyVelocity Phi T t₀ hid))
        (Icc a b) t₀ := hDerivT.hasDerivWithinAt
    rw [← hdensInt, hvel]
    exact hb

theorem exists_diskBoundaryVelocityExtension_of_loopFamilyVelocityExtension
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space Q] [CompactSpace Q] [SigmaCompactSpace Q]
    {a b : ℝ} (γ : ℝ → ContinuousFreeLoop Q) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo a b)
    (hvel : LoopFamilyVelocityExtension (I := I) a b γ)
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q))
    (htrace : ∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, u.map (diskBoundary z) = γ t₀ z) :
    ∃ ε > 0, ∃ Φ : ℝ → Diffeomorph I I Q Q ∞, ∃ hid : ∀ q, Φ t₀ q = q,
      (∀ t ∈ Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε), ∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle,
        Φ t (γ t₀ z) = γ t z) ∧
      ∀ x : ℝ, (u.isotopyVelocity Φ (Icc a b) t₀ hid
          (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) : E) =
        ((curveOfLoopFamily γ).velocity (I := I) (Icc a b) x t₀ : E) := by
  obtain ⟨X, hX, hvelIci, hvelIic⟩ := hvel
  obtain ⟨ε, hε, Φ, hΦ, hid, htraj⟩ :=
    Diffeomorph.exists_isotopy_of_velocityExtension (I := I) (M := Q)
      a b γ t₀ ⟨ht₀.1.le, ht₀.2.le⟩ X hX hvelIci hvelIic
  have hS : Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε) ∈ 𝓝 t₀ :=
    Filter.inter_mem (Icc_mem_nhds_iff.mpr ⟨ht₀.1, ht₀.2⟩)
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  refine ⟨ε, hε, Φ, hid, htraj, fun x => ?_⟩
  have hIcc : Icc a b ∈ 𝓝 t₀ := Icc_mem_nhds_iff.mpr ⟨ht₀.1, ht₀.2⟩
  have hvelIcc : (curveOfLoopFamily γ).velocity (I := I) (Icc a b) x t₀ =
      (curveOfLoopFamily γ).velocity (I := I)
        (Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε)) x t₀ := by
    simp only [CurveMap.velocity, CurveMap.lift, curveOfLoopFamily]
    rw [mfderivWithin_of_mem_nhds hIcc, mfderivWithin_of_mem_nhds hS]
  rw [MinimalSurface.Plateau.SmoothDisk.isotopyVelocity_congr_of_mem_nhds u Φ t₀ hid hIcc hS, hvelIcc]
  exact MinimalSurface.Plateau.SmoothDisk.isotopyVelocity_diskBoundary_eq_curveVelocity u Φ _ t₀ hid γ htraj htrace x

theorem exists_transportedAreaFirstVariation_of_loopFamilyVelocityExtension
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space Q] [CompactSpace Q] [SigmaCompactSpace Q]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ} (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (γ : ℝ → ContinuousFreeLoop Q) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo a b)
    (hvel : LoopFamilyVelocityExtension (I := I) a b γ)
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q)) (hconformal : u.IsConformal (W.family.metric t₀))
    (hharmonic : u.IsHarmonic (W.family.metric t₀)) :
    ∃ ε > 0, ∃ Φ : ℝ → Diffeomorph I I Q Q ∞, ∃ hid : ∀ q, Φ t₀ q = q,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Φ p.2 p.1)
        (univ ×ˢ (Ioo a b ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ t ∈ Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε), ∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle,
        Φ t (γ t₀ z) = γ t z) ∧
      DiskArea.PlateauMorreyFrontier.TransportedAreaFirstVariation W t₀ u Φ hid := by
  obtain ⟨X, hX, hvelIci, hvelIic⟩ := hvel
  obtain ⟨ε, hε, Φ, hΦ, hid, htraj⟩ :=
    Diffeomorph.exists_isotopy_of_velocityExtension (I := I) (M := Q)
      a b γ t₀ ⟨ht₀.1.le, ht₀.2.le⟩ X hX hvelIci hvelIic
  have hsub : Ioo a b ∩ Ioo (t₀ - ε) (t₀ + ε) ⊆ Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε) :=
    fun t ht => ⟨⟨ht.1.1.le, ht.1.2.le⟩, ht.2⟩
  have hΦ' := hΦ.mono (Set.prod_mono Subset.rfl hsub)
  refine ⟨ε, hε, Φ, hid, hΦ', htraj, ?_⟩
  exact transportedAreaFirstVariation_of_isotopy_smoothOn_nhds W t₀ ⟨ht₀.1.le, ht₀.2⟩ u
    hconformal hharmonic Φ (isOpen_Ioo.inter isOpen_Ioo)
    ⟨ht₀, by constructor <;> linarith⟩ hΦ' hid

end DifferentialGeometry.Geometry.Flow.CurveShortening
