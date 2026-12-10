module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauDiskDensitySmoothTrace
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.PlateauDiskDensity
public import DifferentialGeometry.Analysis.Complex.ChordLength

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

omit [FiniteDimensional ℝ E] in
theorem contMDiff_loopLift_of_plateauDiskDensity
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q)
    (v : DiskCompetitor g γ) (h : PlateauDiskDensity (I := I) (Q := Q) g γ) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ) := by
  obtain ⟨w, hw, _⟩ := h v
  exact (MinimalSurface.Plateau.SmoothDisk.contMDiff_trace (w 0)).congr fun t =>
    (hw 0 (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
theorem DiskSmoothExtension.contMDiff_trace {u : C(Disk, Q)} {U : ℂ → Q}
    (h : DiskSmoothExtension I u U) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => u (diskBoundary (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) := by
  obtain ⟨heq, N, _hN, hDN, hU⟩ := h
  have hcomp := hU.comp_contMDiff MinimalSurface.Plateau.contMDiff_diskBoundary_coe
    (fun t => hDN (diskBoundary (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)).property)
  exact hcomp.congr fun t =>
    (heq (diskBoundary (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))).symm

omit [FiniteDimensional ℝ E] in
theorem not_hasDiskSmoothExtensionDensity_of_not_contMDiff
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q)
    (v : DiskCompetitor g γ) (hγ : ¬ ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ)) :
    ¬ HasDiskSmoothExtensionDensity (I := I) (Q := Q) g γ := by
  intro h
  obtain ⟨vj, Uj, hdata, _⟩ := h v
  exact hγ ((DiskSmoothExtension.contMDiff_trace (hdata 0).1).congr fun t =>
    ((hdata 0).2 (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)).symm)

omit [FiniteDimensional ℝ E] in
theorem not_plateauDiskDensity_of_not_contMDiff
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q)
    (v : DiskCompetitor g γ) (hγ : ¬ ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ)) :
    ¬ PlateauDiskDensity (I := I) (Q := Q) g γ :=
  fun h => hγ (contMDiff_loopLift_of_plateauDiskDensity g γ v h)

omit [FiniteDimensional ℝ E] in
def HasSmoothLoopDiskSmoothExtensionDensity (g : SmoothRiemannianMetric I Q) : Prop :=
  ∀ γ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q, ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ) →
    HasDiskSmoothExtensionDensity (I := I) (Q := Q) g γ

omit [FiniteDimensional ℝ E] in
theorem plateauDiskDensity_of_hasSmoothLoopDiskSmoothExtensionDensity
    (g : SmoothRiemannianMetric I Q)
    (h : HasSmoothLoopDiskSmoothExtensionDensity (I := I) (Q := Q) g)
    {γ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ)) :
    PlateauDiskDensity (I := I) (Q := Q) g γ :=
  plateauDiskDensity_of_hasDiskSmoothExtensionDensity (I := I) (Q := Q) g γ (h γ hγ)

omit [FiniteDimensional ℝ E] in
theorem hasDiskSmoothExtensionDensity_of_subsingleton [Subsingleton Q] [Nonempty Q]
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q) :
    HasDiskSmoothExtensionDensity (I := I) (Q := Q) g γ := by
  intro v
  let q : Q := Classical.arbitrary Q
  refine ⟨fun _ => ContinuousMap.const Disk q, fun _ => fun _ => q, ?_, ?_⟩
  · intro j
    exact ⟨⟨fun z => Subsingleton.elim _ _, Set.univ, isOpen_univ, subset_univ _,
      contMDiffOn_const⟩, fun θ => Subsingleton.elim _ _⟩
  · have hv : diskArea g v.1.map = 0 := by
      have hmap : ⇑v.1.map = fun _ : Disk => q := funext fun z => Subsingleton.elim _ _
      rw [hmap, diskArea_const]
    have hw : diskArea g (⇑(ContinuousMap.const Disk q)) = 0 := by
      have hmap : ⇑(ContinuousMap.const Disk q) = fun _ : Disk => q := rfl
      rw [hmap, diskArea_const]
    simpa only [hw, hv] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

omit [FiniteDimensional ℝ E] in
theorem hasSmoothLoopDiskSmoothExtensionDensity_of_subsingleton [Subsingleton Q] [Nonempty Q]
    (g : SmoothRiemannianMetric I Q) :
    HasSmoothLoopDiskSmoothExtensionDensity (I := I) (Q := Q) g :=
  fun γ _ => hasDiskSmoothExtensionDensity_of_subsingleton g γ

end General

section EuclideanLine


private def chordLineCurve (t : ℝ) : ℂ := (2 * Real.pi : ℂ) * (t : ℂ)

private def chordCurve (t : ℝ) : ℂ := Complex.exp (chordLineCurve t * Complex.I)

private theorem not_differentiableAt_chordCurveNorm :
    ¬ DifferentiableAt ℝ (fun t : ℝ => ‖chordCurve t - 1‖) 0 := by
  have h : (fun t : ℝ => ‖chordCurve t - 1‖) =
      fun t : ℝ => ‖Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - 1‖ := by
    funext t
    have harg : ((2 * Real.pi : ℂ) * (t : ℂ)) * Complex.I =
        (((2 * Real.pi * t : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [chordCurve, chordLineCurve, harg]
  rw [h]
  exact DifferentialGeometry.Analysis.not_differentiableAt_norm_exp_two_pi_I_mul_sub_one

def chordLengthLoop : DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop ℝ :=
  ⟨fun θ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => ‖(AddCircle.toCircle θ : ℂ) - 1‖,
    continuous_norm.comp
      ((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub continuous_const)⟩

def chordLengthDiskMap : C(Disk, ℝ) :=
  ⟨fun z : Disk => ‖(z : ℂ) - 1‖,
    continuous_norm.comp (continuous_subtype_val.sub continuous_const)⟩

theorem chordLengthDiskMap_lipschitz :
    ∃ L : ℝ≥0, ∀ z w : Disk,
      riemannianEDistOf (Geometry.standardEuclideanMetric ℝ) (chordLengthDiskMap z)
        (chordLengthDiskMap w) ≤ (L : ℝ≥0∞) * edist z w := by
  refine ⟨1, fun z w => ?_⟩
  rw [Geometry.riemannianEDistOf_standardEuclideanMetric, ENNReal.coe_one, one_mul, edist_dist,
    edist_dist, Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  calc |‖(z : ℂ) - 1‖ - ‖(w : ℂ) - 1‖| ≤ ‖((z : ℂ) - 1) - ((w : ℂ) - 1)‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖(z : ℂ) - (w : ℂ)‖ := by ring_nf

def chordLengthDiskCompetitor :
    DiskCompetitor (Geometry.standardEuclideanMetric ℝ) chordLengthLoop :=
  ⟨⟨chordLengthDiskMap, chordLengthDiskMap_lipschitz⟩, fun _ => rfl⟩

private theorem loopLift_chordLengthLoop :
    DifferentialGeometry.Topology.LoopSpace.loopLift chordLengthLoop = fun t : ℝ => ‖chordCurve t - 1‖ := by
  funext t
  change ‖((AddCircle.toCircle (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) : _root_.Circle) : ℂ) - 1‖ =
    ‖chordCurve t - 1‖
  rw [chordCurve, chordLineCurve, AddCircle.toCircle_apply_mk t, _root_.Circle.coe_exp]
  norm_num

theorem not_contMDiff_loopLift_chordLengthLoop :
    ¬ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift chordLengthLoop) := by
  intro h
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift chordLengthLoop) 0 :=
    h.contMDiffAt (x := 0)
  have h2 : ContDiffAt ℝ ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift chordLengthLoop) 0 :=
    contMDiffAt_iff_contDiffAt.mp h1
  exact (show ¬ DifferentiableAt ℝ (DifferentialGeometry.Topology.LoopSpace.loopLift chordLengthLoop) 0 from by
      rw [loopLift_chordLengthLoop]
      exact not_differentiableAt_chordCurveNorm)
    (h2.differentiableAt (by simp))

theorem not_hasDiskSmoothExtensionDensity_chordLengthLoop :
    ¬ HasDiskSmoothExtensionDensity (I := 𝓘(ℝ, ℝ)) (Q := ℝ)
      (Geometry.standardEuclideanMetric ℝ) chordLengthLoop :=
  not_hasDiskSmoothExtensionDensity_of_not_contMDiff (Geometry.standardEuclideanMetric ℝ)
    chordLengthLoop chordLengthDiskCompetitor not_contMDiff_loopLift_chordLengthLoop

theorem not_plateauDiskDensity_chordLengthLoop :
    ¬ PlateauDiskDensity (I := 𝓘(ℝ, ℝ)) (Q := ℝ)
      (Geometry.standardEuclideanMetric ℝ) chordLengthLoop :=
  not_plateauDiskDensity_of_not_contMDiff (Geometry.standardEuclideanMetric ℝ) chordLengthLoop
    chordLengthDiskCompetitor not_contMDiff_loopLift_chordLengthLoop

end EuclideanLine

end DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea
