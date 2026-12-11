module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.UniformRampFrontier
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.Flow.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.InitialRampBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LoopFamilyContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProjectedAreaBounds

public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.Families

open DifferentialGeometry.Topology.Homotopy.LoopModel DifferentialGeometry.Topology.LoopSpace CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [SigmaCompactSpace Q] [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [hConnected : ConnectedSpace Q] [hBoundary : I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

include hT2 hCompact hConnected hBoundary

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ Q] [SigmaCompactSpace Q]
  hT2 hCompact hConnected hBoundary in
private theorem productCurve_slice_sub_const_of_map_eq_initialRamp (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve Q)
    (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → Q) (t : ℝ) (hc : c.SmoothOn (I := I) {t})
    (hmap : ∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, c.map z t = (γ z, z)) :
    ∃ k : ℝ, ∀ x, c.y x t = x + k := by
  have hcy : Continuous fun x : ℝ => c.y x t := by
    have hz : ContDiffOn ℝ ∞ (fun z : ℝ => (z, t)) univ := by fun_prop
    have h := hc.2.comp hz (fun z _ => ⟨mem_univ z, mem_singleton t⟩)
    exact continuousOn_univ.mp h.continuousOn
  have hcoe : ∀ x : ℝ, ((c.y x t - x : ℝ) : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) = 0 := by
    intro x
    rw [AddCircle.coe_sub, c.lift_eq x t, hmap (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)]
    simp
  obtain ⟨k, hk⟩ :=
    DifferentialGeometry.Topology.sub_eq_const_of_coe_eq hcy continuous_id hcoe
  exact ⟨k, fun x => by
    have h := hk x
    simp only [id_eq] at h
    linarith⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ Q] [SigmaCompactSpace Q]
  hT2 hCompact hConnected hBoundary in
theorem productCurve_degree_eq_one_of_map_eq_initialRamp (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve Q)
    (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → Q) (t : ℝ) (hc : c.SmoothOn (I := I) {t})
    (hmap : ∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, c.map z t = (γ z, z)) :
    c.degree = 1 := by
  obtain ⟨k, hk⟩ := productCurve_slice_sub_const_of_map_eq_initialRamp c γ t hc hmap
  have h0 : c.y 0 t = (0 : ℝ) + k := hk 0
  have h1 : c.y (0 + 1) t = ((0 : ℝ) + 1) + k := hk (0 + 1)
  have hinc : c.y (0 + 1) t = c.y 0 t + (c.degree : ℝ) := c.increment 0 t
  have hz : (c.degree : ℝ) = 1 := by linarith
  exact_mod_cast hz

omit [SigmaCompactSpace Q] in
theorem rampAreaBounds_of_projection_frontiers
    (B : RicciBackground (I := I) (M := Q) D a b)
    (hslope : curveShorteningLeastAreaSlope (I := I) (M := Q) B)
    (hcurv : curveShorteningTotalCurvatureBound (I := I) (M := Q) B)
    (Ainit : ℝ) (hAinit : 0 ≤ Ainit) :
    RampAreaBounds (I := I) (Q := Q) (D := D) (a := a) (b := b) B Ainit := by
  intro L Theta hL hTheta lambda hlambda hlambda_one c hsol hlen htot γ hγ hctr hLa
  have hagree : ∀ z t, t ∈ Icc a b → γ t z = c.projection z t := fun z t ht => hγ t ht z
  have hγsmooth : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b) := by
    rw [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.SmoothOn]
    refine hsol.smooth.1.congr ?_
    intro p hp
    exact hagree (p.1 : AddCircle (1 : ℝ)) p.2 hp.2
  have hcont := continuousOn_loopFamilyLeastArea_of_contractible B γ hγsmooth hctr
  obtain ⟨hrange, hslopeBound⟩ := rfs_csf_projection_upper_control B hslope hcurv L Theta Ainit hL
    hTheta hAinit lambda hlambda hlambda_one c hsol γ hagree hctr hcont hlen htot hLa
  exact ⟨hcont, hrange, hslopeBound⟩

omit [SigmaCompactSpace Q] in
theorem rampUniformBoundsInput_of_extinction_frontiers
    (B : RicciBackground (I := I) (M := Q) D a b) (Ainit : ℝ) (hAinit : 0 ≤ Ainit)
    (hev : RampLengthEvolution (I := I) (Q := Q) (D := D) (a := a) (b := b) B)
    (hcurv : curveShorteningTotalCurvatureBound (I := I) (M := Q) B)
    (hslope : curveShorteningLeastAreaSlope (I := I) (M := Q) B) :
    RampUniformBoundsInput (I := I) (Q := Q) (D := D) (a := a) (b := b) B Ainit :=
  ⟨rfs_rampProductBounds_of_length_evolution B hev hcurv,
    rampAreaBounds_of_projection_frontiers B hslope hcurv Ainit hAinit⟩

omit [SigmaCompactSpace Q] in
omit [SigmaCompactSpace Q] [hCompact : CompactSpace Q] [hConnected : ConnectedSpace Q] [hBoundary : I.Boundaryless] in
theorem rfs_rampFamilyFlowSolutions_of_ramp_frontiers
    (B : RicciBackground (I := I) (M := Q) D a b) {d : ℕ}
    (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (prepared : RegularFamily (I := I) (Q := Q) (Sphere 2))
    (hsmooth : HasContinuousSmoothLoopJets e prepared)
    (lambda : ℝ) (hlambda : 0 < lambda)
    (hinit : @Continuous (Sphere 2) (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve Q) inferInstance
      (DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductInitialTopology e a) (fun p => initialRamp ((prepared p).1)))
    (K : RampExistenceInput (I := I) (M := Q) (D := D) (a := a) (b := b) B lambda)
    (L : RampFamilyInput (I := I) (M := Q) (D := D) (a := a) (b := b) (N := d) B lambda e) :
    RampFamilyFlowSolutions (I := I) (Q := Q) (D := D) (a := a) (b := b) B e prepared lambda := by
  have haI : ({a} : Set ℝ) ⊆ Icc a b := by
    intro x hx
    rw [mem_singleton_iff] at hx
    subst hx
    exact ⟨le_rfl, B.lt.le⟩
  have hsmooth_at : ∀ p : Sphere 2,
      (initialRamp ((prepared p).1)).SmoothOn (I := I) {a} := by
    intro p
    have hγmd : ContMDiff 𝓘(ℝ, ℝ) I ∞
        (fun t : ℝ => ((prepared p).1).toContinuousLoop (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) :=
      hsmooth.1 p
    obtain ⟨h1, h2⟩ := initialRamp_smoothOn (I := I) (Q := Q)
      (γ := ((prepared p).1).toContinuousLoop) hγmd
    exact ⟨h1.mono (Set.prod_mono Subset.rfl (Set.subset_univ _)),
      h2.mono (Set.prod_mono Subset.rfl (Set.subset_univ _))⟩
  have hramp_at : ∀ p : Sphere 2,
      (initialRamp ((prepared p).1)).IsRampOn B.family.metric lambda {a} := by
    intro p
    refine ⟨fun x t _ => initialRamp_immersedOn ((prepared p).1) x t trivial, fun x t ht => ?_⟩
    rw [mem_singleton_iff] at ht
    rw [ht]
    simpa only [DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.angle, DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.unitTangent, DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.speed,
      DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.inner] using
      initialRamp_angle_pos (B.family.metric a) hlambda ((prepared p).1) x a
  obtain ⟨solutions, hcont, hdata⟩ := rfs_csf_ramp_family B lambda e
    (fun p : Sphere 2 => initialRamp ((prepared p).1)) hinit hsmooth_at hramp_at K L
  refine ⟨solutions, hcont, fun p => ⟨(hdata p).1, (hdata p).2.1, ?_, ?_⟩⟩
  · exact productCurve_degree_eq_one_of_map_eq_initialRamp (solutions p)
      (((prepared p).1).toContinuousLoop) a
      ⟨(hdata p).1.smooth.1.mono (Set.prod_mono Subset.rfl haI),
        (hdata p).1.smooth.2.mono (Set.prod_mono Subset.rfl haI)⟩
      (fun z => by rw [(hdata p).2.2 z]; rfl)
  · intro z
    rw [(hdata p).2.2 z]
    rfl

end DifferentialGeometry.RicciFlow.Extinction.Families
