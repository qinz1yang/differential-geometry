module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauClassical.Defs
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ComponentHarmonic
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskLocality
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskTensionSmoothness
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import DifferentialGeometry.Topology.Circle.Lift

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter Topology DifferentialGeometry
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau

open DifferentialGeometry.Topology.Homotopy.LoopModel

section StandardModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
def smoothDiskOfSmoothDiskExtension {u : C(Disk, Q)} {U : ℂ → Q}
    (h : Geometry.SmoothDiskExtension (E := E) u U) :
    SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q) where
  map := u
  smooth z := by
    obtain ⟨heq, N, hN, hDN, hUN⟩ := h
    refine ⟨{
      map := U
      domain := N
      isOpen_domain := hN
      mem_domain := hDN z.property
      smooth := hUN
      agrees := ?_ }⟩
    intro w hw
    rw [heq ⟨w, hw.2⟩]
    exact (DifferentialGeometry.Geometry.Measure.diskExtension_coe u ⟨w, hw.2⟩).symm

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem SmoothDisk.differential_eq_diskMapPartial (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    {U : ℂ → Q} (h : Geometry.SmoothDiskExtension (E := E) w.map U) (z : Disk) (v : ℂ) :
    (w.differential z v : E) = (Geometry.diskMapPartial U z v : E) := by
  obtain ⟨heq, N, hN, hDN, hUN⟩ := h
  have hcongr : EqOn (DifferentialGeometry.Geometry.Measure.diskExtension (⇑w.map)) U (Metric.closedBall (0 : ℂ) 1) := by
    intro y hy
    rw [DifferentialGeometry.Geometry.Measure.diskExtension_coe w.map ⟨y, hy⟩, heq ⟨y, hy⟩]
  have h1 : mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (DifferentialGeometry.Geometry.Measure.diskExtension (⇑w.map))
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) =
      mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (Metric.closedBall (0 : ℂ) 1) (z : ℂ) :=
    mfderivWithin_congr_of_mem hcongr z.property
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (z : ℂ) :=
    (hUN.contMDiffAt (hN.mem_nhds (hDN z.property))).mdifferentiableAt (by simp)
  have h2 : mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (Metric.closedBall (0 : ℂ) 1) (z : ℂ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (z : ℂ) :=
    hmd.hasMFDerivAt.hasMFDerivWithinAt.mfderivWithin
      (disk_uniqueDiffWithinAt z).uniqueMDiffWithinAt
  change mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (DifferentialGeometry.Geometry.Measure.diskExtension (⇑w.map))
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (z : ℂ) v
  exact congrArg (fun (L : ℂ →L[ℝ] E) => (L v : E)) (h1.trans h2)

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem SmoothDisk.diskSmoothUpToBoundary (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) :
    Geometry.DiskSmoothUpToBoundary (E := E) w.map :=
  w.contMDiffOn_extension.congr fun z hz =>
    (Geometry.diskExtension_coe w.map ⟨z, hz⟩).trans
      (DifferentialGeometry.Geometry.Measure.diskExtension_coe w.map ⟨z, hz⟩).symm

theorem SmoothDisk.isConformalAt_iff_diskMapConformalAt
    (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (h : Geometry.SmoothDiskExtension (E := E) w.map U) (z : Disk) :
    (g.inner (w.map z) (w.differential z 1) (w.differential z Complex.I) = 0 ∧
      g.inner (w.map z) (w.differential z 1) (w.differential z 1) =
        g.inner (w.map z) (w.differential z Complex.I) (w.differential z Complex.I)) ↔
      Geometry.DiskMapConformalAt g U (z : ℂ) := by
  have hd (v : ℂ) := SmoothDisk.differential_eq_diskMapPartial w h z v
  have hpt : U (z : ℂ) = w.map z := h.1 z
  constructor
  · intro hw
    refine ⟨?_, ?_⟩
    · rw [hpt, ← hd 1, ← hd Complex.I]
      exact hw.1
    · rw [hpt, ← hd 1, ← hd Complex.I]
      exact hw.2
  · intro hw
    refine ⟨?_, ?_⟩
    · rw [← hpt, hd 1, hd Complex.I]
      exact hw.1
    · rw [← hpt, hd 1, hd Complex.I]
      exact hw.2

theorem SmoothDisk.isConformal_iff_diskMapConformalAt
    (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (h : Geometry.SmoothDiskExtension (E := E) w.map U) :
    w.IsConformal g ↔ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Geometry.DiskMapConformalAt g U z := by
  constructor
  · intro hw z hz
    exact (SmoothDisk.isConformalAt_iff_diskMapConformalAt w g h ⟨z, hz⟩).mp (hw ⟨z, hz⟩)
  · intro hw z
    exact (SmoothDisk.isConformalAt_iff_diskMapConformalAt w g h z).mpr (hw z z.property)

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
def DiskLocalExtension.ofSmoothDiskExtension {u : C(Disk, Q)} {U : ℂ → Q}
    (h : Geometry.SmoothDiskExtension (E := E) u U) (z : Disk) :
    DiskLocalExtension (I := 𝓘(ℝ, E)) u z :=
  let N := Classical.choose h.2
  let hN := Classical.choose_spec h.2
  { map := U
    domain := N
    isOpen_domain := hN.1
    mem_domain := hN.2.1 z.property
    smooth := hN.2.2
    agrees := fun w hw => by
      rw [h.1 ⟨w, hw.2⟩]
      exact (DifferentialGeometry.Geometry.Measure.diskExtension_coe u ⟨w, hw.2⟩).symm }

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
@[simp] theorem DiskLocalExtension.of_smoothDiskExtension_map
    {u : C(Disk, Q)} {U : ℂ → Q} (h : Geometry.SmoothDiskExtension (E := E) u U) (z : Disk) :
    (DiskLocalExtension.ofSmoothDiskExtension h z).map = U := rfl

variable [FiniteDimensional ℝ E]

theorem diskLocalTension_eq_diskMapTension (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (U : ℂ → Q) (z : ℂ) :
    (diskLocalTension g U z : E) = (Geometry.diskMapTension g U z : E) := rfl

theorem SmoothDisk.diskMapTension_eq_zero_of_isHarmonic
    (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (h : Geometry.SmoothDiskExtension (E := E) w.map U)
    (z : Disk) (hw : w.IsHarmonic g) :
    (Geometry.diskMapTension g U (z : ℂ) : E) = 0 := by
  have h0 := hw z (DiskLocalExtension.ofSmoothDiskExtension h z)
  rwa [DiskLocalExtension.of_smoothDiskExtension_map,
    diskLocalTension_eq_diskMapTension] at h0

theorem SmoothDisk.diskMapTension_eq_zero_of_isHarmonic_interior
    (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (hw : w.IsHarmonic g) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (Geometry.diskMapTension g (DifferentialGeometry.Geometry.Measure.diskExtension (⇑w.map)) z : E) = 0 := by
  have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz
  let F := Classical.choice (w.smooth ⟨z, hz'⟩)
  have h0 : diskLocalTension g F.map z = 0 := hw ⟨z, hz'⟩ F
  have hmem : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
  have hgerm : F.map =ᶠ[𝓝 z] DifferentialGeometry.Geometry.Measure.diskExtension (⇑w.map) := by
    filter_upwards [F.isOpen_domain.mem_nhds F.mem_domain, hmem] with y hyd hyb
    exact F.agrees ⟨hyd, hyb⟩
  rw [← diskLocalTension_eq_diskMapTension, ← diskLocalTension_congr_germ g F.map _ z hgerm]
  exact h0

theorem SmoothDisk.isHarmonic_of_diskMapTension_eq_zero_interior
    (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (Geometry.diskMapTension g (DifferentialGeometry.Geometry.Measure.diskExtension (⇑w.map)) z : E) = 0) (z : Disk) (hz : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1) :
    ∀ F : DiskLocalExtension (I := 𝓘(ℝ, E)) w.map z, diskLocalTension g F.map (z : ℂ) = 0 := by
  intro F
  have hmem : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 (z : ℂ) :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
  have hgerm : F.map =ᶠ[𝓝 (z : ℂ)] DifferentialGeometry.Geometry.Measure.diskExtension (⇑w.map) := by
    filter_upwards [F.isOpen_domain.mem_nhds F.mem_domain, hmem] with y hyd hyb
    exact F.agrees ⟨hyd, hyb⟩
  rw [diskLocalTension_congr_germ g F.map (DifferentialGeometry.Geometry.Measure.diskExtension (⇑w.map)) (z : ℂ) hgerm,
    diskLocalTension_eq_diskMapTension]
  exact h z hz

omit [FiniteDimensional ℝ E] in
theorem SmoothDisk.isConformal_of_diskMapConformalAt_on_ball
    (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (h : Geometry.SmoothDiskExtension (E := E) w.map U)
    (hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, Geometry.DiskMapConformalAt g U z) :
    w.IsConformal g := by
  obtain ⟨heq, N, hN, hDN, hU⟩ := h
  exact (SmoothDisk.isConformal_iff_diskMapConformalAt w g ⟨heq, N, hN, hDN, hU⟩).mpr
    (Geometry.diskMapConformalAt_of_ball g hN hU hDN hball)

theorem SmoothDisk.isHarmonic_of_diskMapTension_eq_zero_on_ball
    (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (h : Geometry.SmoothDiskExtension (E := E) w.map U)
    (hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, (Geometry.diskMapTension g U z : E) = 0) :
    w.IsHarmonic g := by
  obtain ⟨heq, N, hN, hDN, hU⟩ := h
  intro z F
  have hgermU (w' : ℂ) (hw' : w' ∈ Metric.ball (0 : ℂ) 1) :
      U =ᶠ[𝓝 w'] DifferentialGeometry.Geometry.Measure.diskExtension (⇑w.map) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw'] with y hy
    have hyb : y ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hy
    rw [DifferentialGeometry.Geometry.Measure.diskExtension_coe w.map ⟨y, hyb⟩]
    exact heq ⟨y, hyb⟩
  have hgermF (w' : ℂ) (hw' : w' ∈ Metric.ball (0 : ℂ) 1)
      (hwd : w' ∈ F.domain) : F.map =ᶠ[𝓝 w'] DifferentialGeometry.Geometry.Measure.diskExtension (⇑w.map) := by
    filter_upwards [F.isOpen_domain.mem_nhds hwd,
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw') Metric.ball_subset_closedBall]
      with y hyd hyb
    exact F.agrees ⟨hyd, hyb⟩
  have hcase : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∨ (z : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) := by
    by_cases hz : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1
    · exact Or.inl hz
    · refine Or.inr ?_
      rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
      exact z.property
  rcases hcase with hz | hz
  · have h1 : (Geometry.diskMapTension g F.map (z : ℂ) : E)
        = (Geometry.diskMapTension g U (z : ℂ) : E) :=
      (Geometry.diskMapTension_congr_of_eventuallyEq g (hgermF _ hz F.mem_domain)).trans
        (Geometry.diskMapTension_congr_of_eventuallyEq g (hgermU _ hz)).symm
    rw [diskLocalTension_eq_diskMapTension]
    exact h1.trans (hball _ hz)
  · have hzero : (Geometry.diskMapTension g F.map (z : ℂ) : E) = 0 :=
      Geometry.diskMapTension_eq_zero_of_mem_closure_ball g F.isOpen_domain F.smooth
        F.mem_domain hz (fun w' hw' hwd => by
          have h1 : (Geometry.diskMapTension g F.map w' : E)
              = (Geometry.diskMapTension g U w' : E) :=
            (Geometry.diskMapTension_congr_of_eventuallyEq g (hgermF _ hw' hwd)).trans
              (Geometry.diskMapTension_congr_of_eventuallyEq g (hgermU _ hw')).symm
          exact h1.trans (hball _ hw'))
    rw [diskLocalTension_eq_diskMapTension]
    exact hzero

end StandardModel

section Trace

variable {Q : Type*} [TopologicalSpace Q]

theorem isSignedWeaklyMonotoneTrace_iff_diskWeakJordanTrace (u : C(Disk, Q))
    (γ : ContinuousFreeLoop Q) :
    IsSignedWeaklyMonotoneTrace u γ ↔ Geometry.DiskWeakJordanTrace γ u := by
  constructor
  · rintro ⟨φ, hφ, hm, ht⟩
    have hper : Function.Periodic (fun t : ℝ => (φ t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) 1 :=
      hm.elim (fun h => periodic_circle_coe h.2)
        (fun h => DifferentialGeometry.Topology.periodic_circle_coe_of_sub_one h.2)
    obtain ⟨σ, hσ⟩ := DifferentialGeometry.Topology.circleMapOfLift hφ hper
    refine ⟨σ, ⟨φ, hφ, fun t => (hσ t).symm, hm⟩, ?_⟩
    refine ContinuousMap.ext fun θ => ?_
    refine QuotientAddGroup.induction_on θ ?_
    intro t
    simp only [Topology.diskTrace, ContinuousMap.comp_apply,
      Area.diskBoundary_eq_topologicalDiskBoundary]
    exact (ht t).trans (congrArg γ (hσ t)).symm
  · rintro ⟨σ, ⟨φ, hφ, hσ, hm⟩, htrace⟩
    refine ⟨φ, hφ, hm, fun t => ?_⟩
    have h1 : u (diskBoundary (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) = γ (σ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
      have h2 := congrArg (fun f : C(Topology.loopCircle, Q) => f (t : Topology.loopCircle)) htrace
      simpa only [Topology.diskTrace, ContinuousMap.comp_apply,
        Area.diskBoundary_eq_topologicalDiskBoundary] using h2
    exact h1.trans (congrArg γ (hσ t)).symm

end Trace

section Loops

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem isSmoothEmbeddedLoop_of_regularLoop (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop 𝓘(ℝ, E) Q)
    (hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ.toContinuousLoop))
    (hemb : Topology.IsEmbedding (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → Q))
    (himm : ∀ t : ℝ, DifferentialGeometry.Topology.LoopSpace.loopVelocity (I := 𝓘(ℝ, E)) γ.toContinuousLoop t ≠ 0) :
    Geometry.IsSmoothEmbeddedLoop (E := E) γ.toContinuousLoop :=
  (Geometry.isSmoothEmbeddedLoop_iff γ.toContinuousLoop).mpr ⟨hsmooth, hemb, himm⟩

end Loops

section Competitors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [FiniteDimensional ℝ E] in
theorem diskArea_eq_riemannianDiskArea_of_diskCompetitor
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (γ : ContinuousFreeLoop Q)
    (v : DiskCompetitor g γ) :
    diskArea g v.1.map = Geometry.riemannianDiskArea g v.1.map :=
  diskArea_eq_riemannianDiskArea g v.1.map

section StandardDensity

variable [CompactSpace Q] [T3Space Q]

theorem smooth_exact_disk_density_stdModel
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop 𝓘(ℝ, E) Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ.toContinuousLoop))
    (v : DiskCompetitor g γ.toContinuousLoop) :
    ∃ w : ℕ → SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q),
      (∀ j θ, (w j).map (diskBoundary θ) = γ θ) ∧
      Filter.Tendsto (fun j => diskArea g (w j).map) Filter.atTop (𝓝 (diskArea g v.1.map)) :=
  smooth_exact_disk_density g γ hγ v

end StandardDensity

end Competitors

section Transport

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

def SmoothDisk.compDiffeomorph (Φ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    (u : SmoothDisk (I := I₁) (Q := M₁)) : SmoothDisk (I := I₂) (Q := M₂) where
  map := ⟨fun z => Φ (u.map z), Φ.continuous.comp u.map.continuous⟩
  smooth z := by
    obtain ⟨F⟩ := u.smooth z
    refine ⟨{
      map := fun w => Φ (F.map w)
      domain := F.domain
      isOpen_domain := F.isOpen_domain
      mem_domain := F.mem_domain
      smooth := Φ.contMDiff.comp_contMDiffOn F.smooth
      agrees := ?_ }⟩
    intro w hw
    simp only [DifferentialGeometry.Geometry.Measure.diskExtension, dite_eq_left hw.2, F.agrees ⟨hw.1, hw.2⟩, ContinuousMap.coe_mk]

def PlateauClassical.InteriorSmoothDisk.compDiffeomorph (Φ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    (u : InteriorSmoothDisk (I := I₁) (Q := M₁)) : InteriorSmoothDisk (I := I₂) (Q := M₂) where
  map := ⟨fun z => Φ (u.map z), Φ.continuous.comp u.map.continuous⟩
  smooth z hz := by
    obtain ⟨F⟩ := u.smooth z hz
    refine ⟨{
      map := fun w => Φ (F.map w)
      domain := F.domain
      isOpen_domain := F.isOpen_domain
      mem_domain := F.mem_domain
      smooth := Φ.contMDiff.comp_contMDiffOn F.smooth
      agrees := ?_ }⟩
    intro w hw
    simp only [DifferentialGeometry.Geometry.Measure.diskExtension, dite_eq_left hw.2, F.agrees ⟨hw.1, hw.2⟩, ContinuousMap.coe_mk]

omit [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂] in
theorem IsSignedWeaklyMonotoneTrace.comp_diffeomorph (Φ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    {u : Disk → M₁} {γ : ContinuousFreeLoop M₁} (h : IsSignedWeaklyMonotoneTrace u γ) :
    IsSignedWeaklyMonotoneTrace (fun z => Φ (u z))
      ((⟨Φ, Φ.continuous⟩ : C(M₁, M₂)).comp γ) := by
  obtain ⟨φ, hφ, hm, ht⟩ := h
  exact ⟨φ, hφ, hm, fun t => congrArg Φ (ht t)⟩

omit [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂] in
theorem SmoothDisk.comp_diffeomorph_map (Φ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    (u : SmoothDisk (I := I₁) (Q := M₁)) (z : Disk) :
    (SmoothDisk.compDiffeomorph Φ u).map z = Φ (u.map z) := rfl

end Transport

end DifferentialGeometry.Geometry.MinimalSurface.Plateau
