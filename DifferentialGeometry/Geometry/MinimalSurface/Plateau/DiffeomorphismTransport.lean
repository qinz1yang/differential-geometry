module

public import DifferentialGeometry.Geometry.Comparison.Variation.Curve.LocalVelocity
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossDifferential
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.Pullback
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackCross
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.ChainRule
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Affine
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Surjectivity
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong.Defs
public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.Measure.Area.SpanningArea
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross.Defs
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauDiskSmoothness
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.LoopSpace.Loops

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]

namespace CurveMap

end CurveMap
end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [IsManifold 𝓘(ℝ, E) ∞ A] in
theorem diskExtension_comp_diffeomorph (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A)
    (u : SmoothDisk (I := I) (Q := Q)) :
    DifferentialGeometry.Geometry.Measure.diskExtension (SmoothDisk.compDiffeomorph Φ u).map =
      fun z => Φ (DifferentialGeometry.Geometry.Measure.diskExtension u.map z) := by
  funext z
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1
  · rw [DifferentialGeometry.Geometry.Measure.diskExtension, dite_eq_left hz, DifferentialGeometry.Geometry.Measure.diskExtension, dite_eq_left hz]
    rfl
  · rw [DifferentialGeometry.Geometry.Measure.diskExtension, dite_eq_right hz, DifferentialGeometry.Geometry.Measure.diskExtension, dite_eq_right hz]
    rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [IsManifold 𝓘(ℝ, E) ∞ A] in
theorem SmoothDisk.differential_comp_diffeomorph (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A)
    (u : SmoothDisk (I := I) (Q := Q)) (z : Disk) (X : ℂ) :
    (SmoothDisk.compDiffeomorph Φ u).differential z X =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (u.map z) (u.differential z X) := by
  have hL : (SmoothDisk.compDiffeomorph Φ u).differential z X =
      mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
        (DifferentialGeometry.Geometry.Measure.diskExtension (SmoothDisk.compDiffeomorph Φ u).map)
        (Metric.closedBall (0 : ℂ) 1) (z : ℂ) X := rfl
  have hR : u.differential z X =
      mfderivWithin 𝓘(ℝ, ℂ) I (DifferentialGeometry.Geometry.Measure.diskExtension u.map)
        (Metric.closedBall (0 : ℂ) 1) (z : ℂ) X := rfl
  rw [hL, hR, diskExtension_comp_diffeomorph]
  have hcomp := mfderiv_comp_mfderivWithin_of_eq (s := Metric.closedBall (0 : ℂ) 1)
    (f := DifferentialGeometry.Geometry.Measure.diskExtension u.map) (g := (Φ : Q → A)) (y := u.map z)
    (Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((u.contMDiffOn_extension (z : ℂ) z.property).mdifferentiableWithinAt (by simp))
    (disk_uniqueDiffWithinAt z).uniqueMDiffWithinAt
    (DifferentialGeometry.Geometry.Measure.diskExtension_coe u.map z)
  simp only [Function.comp_def] at hcomp ⊢
  rw [hcomp]
  rfl

theorem SmoothDisk.inner_comp_diffeomorph [T2Space A]
    (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : SmoothRiemannianMetric I Q)
    (u : SmoothDisk (I := I) (Q := Q)) (z : Disk) (X Y : ℂ) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm).inner
        ((SmoothDisk.compDiffeomorph Φ u).map z)
        ((SmoothDisk.compDiffeomorph Φ u).differential z X)
        ((SmoothDisk.compDiffeomorph Φ u).differential z Y) =
      g.inner (u.map z) (u.differential z X) (u.differential z Y) := by
  rw [SmoothDisk.comp_diffeomorph_map]
  rw [SmoothDisk.differential_comp_diffeomorph, SmoothDisk.differential_comp_diffeomorph]
  exact DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.inner_pullbackMetricCross_comp g Φ (u.map z)
    (u.differential z X) (u.differential z Y)

theorem SmoothDisk.isConformal_comp_diffeomorph [T2Space A]
    (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : SmoothRiemannianMetric I Q)
    (u : SmoothDisk (I := I) (Q := Q)) (h : u.IsConformal g) :
    (SmoothDisk.compDiffeomorph Φ u).IsConformal
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) := by
  intro z
  obtain ⟨h1, h2⟩ := h z
  exact ⟨(SmoothDisk.inner_comp_diffeomorph Φ g u z 1 Complex.I).trans h1,
    (SmoothDisk.inner_comp_diffeomorph Φ g u z 1 1).trans
      (h2.trans (SmoothDisk.inner_comp_diffeomorph Φ g u z Complex.I Complex.I).symm)⟩

omit [FiniteDimensional ℝ E] in
theorem chartRepAt_straightLine_differentiableAt {F : ℂ → Q} {z v : ℂ}
    (hF : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ F z) :
    DifferentiableAt ℝ (chartRepAt (I := I) (fun t : ℝ => F (z + t • v))
      (fun t : ℝ => mfderiv 𝓘(ℝ, ℂ) I F (z + t • v) v) 0) 0 := by
  have hnear : ∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℝ, ℂ) I F y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (I := 𝓘(ℝ, ℂ)) (I' := I) (f := F) (n := 2)
      (by decide)).mp (hF.of_le (by decide))).mono
      (fun y hy => hy.mdifferentiableAt (by decide))
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => F (z + t • v)) 0 :=
    (show ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (F ∘ fun t : ℝ => z + t • v) 0 from
      hF.comp_of_eq ((by fun_prop : ContDiffAt ℝ ∞ (fun t : ℝ => z + t • v) 0).contMDiffAt) (by simp))
  refine (Comparison.Variation.Curve.velocity_rep_diffAt (I := I) _ _ hγ).congr_of_eventuallyEq ?_
  have hline : Tendsto (fun t : ℝ => z + t • v) (𝓝 (0 : ℝ)) (𝓝 z) := by
    have hc : Continuous fun t : ℝ => z + t • v := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto (0 : ℝ)
  filter_upwards [hline.eventually hnear] with s hs
  simp only [chartRepAt_apply, DifferentialGeometry.Manifold.mfderiv_comp_add_smul_real (I := I) hs]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [IsManifold 𝓘(ℝ, E) ∞ A] in
theorem mfderiv_compDiffeomorph_straightLine
    (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) {F : ℂ → Q} {z v : ℂ} {s : ℝ}
    (hF : MDifferentiableAt 𝓘(ℝ, ℂ) I F (z + s • v)) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w => Φ (F w)) (z + s • v) v =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (F (z + s • v))
        (mfderiv 𝓘(ℝ, ℂ) I F (z + s • v) v) := by
  have hΦ : MDifferentiableAt I 𝓘(ℝ, E) (Φ : Q → A) (F (z + s • v)) :=
    Φ.contMDiff.contMDiffAt.mdifferentiableAt (by decide)
  simpa only [Function.comp_def] using
    (mfderiv_comp_apply (I := 𝓘(ℝ, ℂ)) (I' := I) (I'' := 𝓘(ℝ, E))
      (f := F) (g := (Φ : Q → A)) (x := z + s • v) hΦ hF v)

theorem covDerivAlong_straightLine_natCross [I.Boundaryless] [T2Space Q] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A)
    {F : ℂ → Q} {z v : ℂ} (hF : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ F z) :
    covDerivAlong (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm)
        (fun t : ℝ => Φ (F (z + t • v)))
        (fun t : ℝ => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w => Φ (F w)) (z + t • v) v) 0 =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (F (z + 0 • v))
        (covDerivAlong g (fun t : ℝ => F (z + t • v))
          (fun t : ℝ => mfderiv 𝓘(ℝ, ℂ) I F (z + t • v) v) 0) := by
  have hnear : ∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℝ, ℂ) I F y := by
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) I 2 F z := hF.of_le (by decide)
    exact ((contMDiffAt_iff_contMDiffAt_nhds (I := 𝓘(ℝ, ℂ)) (I' := I) (f := F) (n := 2)
      (by decide)).mp h2).mono (fun y hy => hy.mdifferentiableAt (by decide))
  have hline : Tendsto (fun t : ℝ => z + t • v) (𝓝 (0 : ℝ)) (𝓝 z) := by
    have hc : Continuous fun t : ℝ => z + t • v := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto (0 : ℝ)
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => F (z + t • v)) 0 := by
    have h := hF.comp_of_eq ((by fun_prop : ContDiffAt ℝ ∞ (fun t : ℝ => z + t • v) 0).contMDiffAt) (by simp)
    simpa only [Function.comp_def] using h
  have hV : DifferentiableAt ℝ (chartRepAt (I := I) (fun t : ℝ => F (z + t • v))
      (fun t : ℝ => mfderiv 𝓘(ℝ, ℂ) I F (z + t • v) v) 0) 0 :=
    chartRepAt_straightLine_differentiableAt (I := I) hF
  have hnat := DifferentialGeometry.Geometry.Connection.covDerivAlong_pullbackMetricCross_symm
    (g := g) (Φ := Φ)
    (γ := fun t : ℝ => F (z + t • v))
    (V := fun t : ℝ => mfderiv 𝓘(ℝ, ℂ) I F (z + t • v) v) 0 hγ hV
  have hfield : (fun t : ℝ => (mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (F (z + t • v))
      (mfderiv 𝓘(ℝ, ℂ) I F (z + t • v) v) : E)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w => Φ (F w)) (z + t • v) v : E)) := by
    filter_upwards [hline.eventually hnear] with t ht
    exact congrArg (fun x => (x : E)) (mfderiv_compDiffeomorph_straightLine Φ ht).symm
  have hcongr := covDerivAlong_congr_curve (g := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm)
    (γ := fun t : ℝ => Φ (F (z + t • v)))
    (γ' := fun t : ℝ => Φ (F (z + t • v)))
    (V := fun t : ℝ => mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (F (z + t • v))
      (mfderiv 𝓘(ℝ, ℂ) I F (z + t • v) v))
    (V' := fun t : ℝ => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w => Φ (F w)) (z + t • v) v)
    (t := 0) (by filter_upwards with t; rfl) hfield
  exact hcongr.symm.trans hnat

private noncomputable def straightLineTension (g : SmoothRiemannianMetric I Q)
    (F : ℂ → Q) (z v : ℂ) : TangentSpace I (F z) :=
  covDerivAlong g (fun t : ℝ => F (z + t • v))
    (fun t => mfderiv 𝓘(ℝ, ℂ) I F (z + t • v) v) 0

private noncomputable def diskLocalTensionRaw (g : SmoothRiemannianMetric I Q)
    (F : ℂ → Q) (z : ℂ) : TangentSpace I (F z) :=
  straightLineTension g F z (1 : ℂ) + straightLineTension g F z Complex.I

private theorem diskLocalTension_eq_raw (g : SmoothRiemannianMetric I Q) (F : ℂ → Q) (z : ℂ) :
    diskLocalTension g F z = diskLocalTensionRaw g F z := by
  simp only [diskLocalTension, diskLocalTensionRaw]
  generalize_proofs h1 h2
  apply congrArg₂ (fun x y : TangentSpace I (F z) => x + y)
  · cases h1
    rfl
  · cases h2
    rfl

private theorem straightLineTension_natCrossAt [I.Boundaryless] [T2Space Q] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A)
    {F : ℂ → Q} {z : ℂ} (hF : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ F z) (v : ℂ) :
    straightLineTension (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) (fun w => Φ (F w)) z v =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (F z) (straightLineTension g F z v) := by
  rw [straightLineTension, straightLineTension]
  rw [covDerivAlong_straightLine_natCross (g := g) (Φ := Φ) (v := v) hF]
  have key : ∀ X : TangentSpace I (F (z + (0 : ℝ) • v)),
      (mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (F (z + (0 : ℝ) • v)) X : E) =
        (mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (F z) X : E) := by
    intro X
    rw [show F (z + (0 : ℝ) • v) = F z from congrArg F (by simp)]
  exact key _

private theorem diskLocalTensionRaw_natCrossAt [I.Boundaryless] [T2Space Q] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A)
    {F : ℂ → Q} {z : ℂ} (hF : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ F z) :
    diskLocalTensionRaw (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) (fun w => Φ (F w)) z =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (F z) (diskLocalTensionRaw g F z) := by
  simp only [diskLocalTensionRaw]
  rw [map_add, straightLineTension_natCrossAt (g := g) (Φ := Φ) hF (1 : ℂ),
    straightLineTension_natCrossAt (g := g) (Φ := Φ) hF Complex.I]

theorem diskLocalTension_natCrossAt [I.Boundaryless] [T2Space Q] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A)
    {F : ℂ → Q} {z : ℂ} (hF : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ F z) :
    diskLocalTension (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) (fun w => Φ (F w)) z =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (F z) (diskLocalTension g F z) := by
  have h1 := diskLocalTension_eq_raw (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm)
    (fun w => Φ (F w)) z
  have h2 := diskLocalTension_eq_raw g F z
  have h3 := diskLocalTensionRaw_natCrossAt (g := g) (Φ := Φ) hF
  exact h1.trans (h3.trans (congrArg (mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (F z)) h2.symm))

theorem SmoothDisk.isHarmonic_comp_diffeomorph [I.Boundaryless] [T2Space Q] [T2Space A]
    (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : SmoothRiemannianMetric I Q)
    (u : SmoothDisk (I := I) (Q := Q)) (h : u.IsHarmonic g) :
    (SmoothDisk.compDiffeomorph Φ u).IsHarmonic
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) := by
  intro z F
  set G : ℂ → Q := fun w => Φ.symm (F.map w) with hG
  have hGsm : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ G z :=
    (Φ.symm.contMDiff.comp_contMDiffOn F.smooth).contMDiffAt
      (F.isOpen_domain.mem_nhds F.mem_domain)
  have hnat := diskLocalTension_natCrossAt (g := g) (Φ := Φ) (F := G) hGsm
  have hfun : (fun w => Φ (G w)) = F.map := funext fun w => Φ.apply_symm_apply (F.map w)
  rw [hfun] at hnat
  have hagrees : EqOn G (DifferentialGeometry.Geometry.Measure.diskExtension u.map) (F.domain ∩ Metric.closedBall (0 : ℂ) 1) := by
    intro w hw
    obtain ⟨hwd, hwb⟩ := hw
    have hFw : F.map w = Φ (u.map ⟨w, hwb⟩) := by
      have h1 : F.map w = DifferentialGeometry.Geometry.Measure.diskExtension (SmoothDisk.compDiffeomorph Φ u).map w :=
        F.agrees ⟨hwd, hwb⟩
      rw [h1, DifferentialGeometry.Geometry.Measure.diskExtension, dite_eq_left hwb, SmoothDisk.comp_diffeomorph_map]
    change Φ.symm (F.map w) = DifferentialGeometry.Geometry.Measure.diskExtension u.map w
    rw [hFw, Φ.symm_apply_apply]
    exact (DifferentialGeometry.Geometry.Measure.diskExtension_coe u.map ⟨w, hwb⟩).symm
  have hzero : diskLocalTension g G z = 0 :=
    h z { map := G
          domain := F.domain
          isOpen_domain := F.isOpen_domain
          mem_domain := F.mem_domain
          smooth := Φ.symm.contMDiff.comp_contMDiffOn F.smooth
          agrees := hagrees }
  rw [hnat, hzero, map_zero]
  rfl

def _root_.DifferentialGeometry.Topology.LoopSpace.RegularLoop.postcomposeDiffeomorph (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q) :
    DifferentialGeometry.Topology.LoopSpace.RegularLoop 𝓘(ℝ, E) A where
  toContinuousLoop :=
    ⟨fun θ => Φ (γ θ), Φ.contMDiff.continuous.comp γ.toContinuousLoop.continuous⟩
  contMDiff_lift := by
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1
      (fun t : ℝ => Φ (γ.toContinuousLoop (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
    exact ((Φ.contMDiff.of_le (by decide)).comp γ.contMDiff_lift)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [IsManifold 𝓘(ℝ, E) ∞ A] in
@[simp] theorem _root_.DifferentialGeometry.Topology.LoopSpace.RegularLoop.postcomposeDiffeomorph_apply (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A)
    (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q) (θ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) :
    γ.postcomposeDiffeomorph Φ θ = Φ (γ θ) := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [IsManifold 𝓘(ℝ, E) ∞ A] in
theorem loopVelocity_postcomposeDiffeomorph
    (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ.toContinuousLoop)) (x : ℝ) :
    DifferentialGeometry.Topology.LoopSpace.loopVelocity (I := 𝓘(ℝ, E)) (γ.postcomposeDiffeomorph Φ).toContinuousLoop x =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (γ.toContinuousLoop (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
        (DifferentialGeometry.Topology.LoopSpace.loopVelocity (I := I) γ.toContinuousLoop x) := by
  have hinner : MDifferentiableAt 𝓘(ℝ, ℝ) I
      (fun t : ℝ => γ.toContinuousLoop (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) x :=
    hγ.mdifferentiableAt (by decide)
  have hΦ : MDifferentiableAt I 𝓘(ℝ, E) (Φ : Q → A)
      (γ.toContinuousLoop (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) :=
    Φ.contMDiff.contMDiffAt.mdifferentiableAt (by decide)
  have h := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓘(ℝ, E))
    (f := fun t : ℝ => γ.toContinuousLoop (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
    (g := (Φ : Q → A)) (x := x) hΦ hinner (1 : TangentSpace 𝓘(ℝ, ℝ) x)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun t : ℝ => Φ (γ.toContinuousLoop (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) x
        (1 : TangentSpace 𝓘(ℝ, ℝ) x) =
    mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (γ.toContinuousLoop (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
      (DifferentialGeometry.Topology.LoopSpace.loopVelocity (I := I) γ.toContinuousLoop x)
  exact h

theorem SmoothDisk.isConformal_comp_diffeomorph_symm [T2Space A]
    (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : SmoothRiemannianMetric I Q)
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := A))
    (h : u.IsConformal (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm)) :
    (SmoothDisk.compDiffeomorph Φ.symm u).IsConformal g := by
  let v := SmoothDisk.compDiffeomorph Φ.symm u
  have hext (v₁ v₂ : SmoothDisk (I := 𝓘(ℝ, E)) (Q := A))
      (hm : v₁.map = v₂.map) : v₁ = v₂ := by
    cases v₁
    cases v₂
    cases hm
    rfl
  have hback : SmoothDisk.compDiffeomorph Φ v = u := by
    apply hext
    exact ContinuousMap.ext fun z => Φ.apply_symm_apply (u.map z)
  have hforward : (SmoothDisk.compDiffeomorph Φ v).IsConformal
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) := by
    rw [hback]
    exact h
  change v.IsConformal g
  intro z
  refine ⟨?_, ?_⟩
  · exact (SmoothDisk.inner_comp_diffeomorph Φ g v z 1 Complex.I).symm.trans
      (hforward z).1
  · exact (SmoothDisk.inner_comp_diffeomorph Φ g v z 1 1).symm.trans
      ((hforward z).2.trans
        (SmoothDisk.inner_comp_diffeomorph Φ g v z Complex.I Complex.I))

theorem SmoothDisk.isHarmonic_comp_diffeomorph_symm
    [I.Boundaryless] [T2Space Q] [T2Space A]
    (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : SmoothRiemannianMetric I Q)
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := A))
    (h : u.IsHarmonic (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm)) :
    (SmoothDisk.compDiffeomorph Φ.symm u).IsHarmonic g := by
  intro z F
  let G : DiskLocalExtension (I := 𝓘(ℝ, E)) u.map z := {
    map := fun w => Φ (F.map w)
    domain := F.domain
    isOpen_domain := F.isOpen_domain
    mem_domain := F.mem_domain
    smooth := Φ.contMDiff.comp_contMDiffOn F.smooth
    agrees := by
      intro w hw
      have hF : F.map w = Φ.symm (u.map ⟨w, hw.2⟩) :=
        (F.agrees hw).trans
          (DifferentialGeometry.Geometry.Measure.diskExtension_coe (SmoothDisk.compDiffeomorph Φ.symm u).map ⟨w, hw.2⟩)
      change Φ (F.map w) = DifferentialGeometry.Geometry.Measure.diskExtension u.map w
      rw [hF, Φ.apply_symm_apply]
      exact (DifferentialGeometry.Geometry.Measure.diskExtension_coe u.map ⟨w, hw.2⟩).symm }
  have hzero : diskLocalTension (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm)
      (fun w => Φ (F.map w)) z = 0 := h z G
  have hnat := diskLocalTension_natCrossAt (g := g) (Φ := Φ)
    (F := F.map) (F.smooth.contMDiffAt (F.isOpen_domain.mem_nhds F.mem_domain))
  exact (DifferentialGeometry.Topology.Manifold.MFDeriv.mfderiv_diffeomorph_eq_zero_iff
    Φ (diskLocalTension g F.map z)).mp
    (hnat.symm.trans hzero)

end DifferentialGeometry.Geometry.MinimalSurface.Plateau
