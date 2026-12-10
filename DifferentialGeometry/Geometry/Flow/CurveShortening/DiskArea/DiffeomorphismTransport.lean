module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiffeomorphismTransport
import all DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiffeomorphismTransport
public import DifferentialGeometry.Geometry.Comparison.Variation.Curve.LocalVelocity
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossDifferential
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.Pullback
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackCross
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.DiskBoundaryIntegral
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Evolution
public import DifferentialGeometry.Geometry.Flow.CurveShortening.LocalExistence
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.ChainRule
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Affine
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Surjectivity

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]



def postcomposeDiffeomorph (c : CurveMap Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) : CurveMap A :=
  fun θ t => Φ (c θ t)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [IsManifold 𝓘(ℝ, E) ∞ A] in
theorem lift_postcomposeDiffeomorph (c : CurveMap Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (x t : ℝ) :
    (c.postcomposeDiffeomorph Φ).lift x t = Φ (c.lift x t) := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [IsManifold 𝓘(ℝ, E) ∞ A] in
theorem X_postcomposeDiffeomorph (c : CurveMap Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A)
    (x t : ℝ) (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => c.lift y t) x) :
    (c.postcomposeDiffeomorph Φ).X x t =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (c.lift x t) (c.X x t) := by
  have hΦ : MDifferentiableAt I 𝓘(ℝ, E) (Φ : Q → A) (c.lift x t) :=
    Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  rw [CurveMap.X, CurveMap.X]
  rw [show (fun y => (c.postcomposeDiffeomorph Φ).lift y t) =
      (Φ : Q → A) ∘ (fun y => c.lift y t) from rfl]
  rw [mfderiv_comp x hΦ hf]
  rfl

theorem speed_postcomposeDiffeomorph [T2Space A] (c : CurveMap Q)
    (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : ℝ → SmoothRiemannianMetric I Q) (x t : ℝ)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => c.lift y t) x) :
    (c.postcomposeDiffeomorph Φ).speed (fun s => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g s) Φ.symm) x t =
      c.speed g x t := by
  have hinner : (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) Φ.symm).inner (Φ (c.lift x t))
      (mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (c.lift x t) (c.X x t))
      (mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (c.lift x t) (c.X x t)) =
      (g t).inner (c.lift x t) (c.X x t) (c.X x t) :=
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.inner_pullbackMetricCross_comp (g t) Φ (c.lift x t) (c.X x t) (c.X x t)
  rw [CurveMap.speed, CurveMap.speed, CurveMap.lift_postcomposeDiffeomorph,
    CurveMap.X_postcomposeDiffeomorph c Φ x t hf, hinner]
theorem unitTangent_postcomposeDiffeomorph [T2Space A] (c : CurveMap Q)
    (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : ℝ → SmoothRiemannianMetric I Q) (x t : ℝ)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => c.lift y t) x) :
    (c.postcomposeDiffeomorph Φ).unitTangent
        (fun s => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g s) Φ.symm) x t =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (c.lift x t) (c.unitTangent g x t) := by
  rw [CurveMap.unitTangent, CurveMap.unitTangent,
    CurveMap.speed_postcomposeDiffeomorph c Φ g x t hf,
    CurveMap.X_postcomposeDiffeomorph c Φ x t hf, map_smul]
  rfl

theorem Dx_postcomposeDiffeomorph [I.Boundaryless] [T2Space Q] [T2Space A]
    (c : CurveMap Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : ℝ → SmoothRiemannianMetric I Q)
    (V : c.Field (I := I)) (x t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun y => c.lift y t) x)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) (fun y => c.lift y t)
      (fun y => V y t) x) x) :
    (c.postcomposeDiffeomorph Φ).Dx (fun s => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g s) Φ.symm)
        (fun y t' => mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (c.lift y t') (V y t')) x t =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (c.lift x t) (c.Dx g V x t) := by
  simp only [CurveMap.Dx]
  exact DifferentialGeometry.Geometry.Connection.covDerivAlong_pullbackMetricCross_symm
    (g t) Φ (fun y => c.lift y t) (fun y => V y t) x hγ hV

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
theorem slice_contMDiffAt (c : CurveMap Q) (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (x : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun y => c.lift y t) x :=
  (((contMDiffOn_univ.mp (CurveMap.space_slice_contMDiffOn c J hc t ht)) x).contMDiffAt
    Filter.univ_mem)

omit [FiniteDimensional ℝ E] in
theorem unitTangent_chartRep_differentiableAt
    (c : CurveMap Q) (g : ℝ → SmoothRiemannianMetric I Q) (t x : ℝ)
    (hc : c.SmoothOn (I := I) univ) (hi : c.ImmersedOn (I := I) univ) :
    DifferentiableAt ℝ (chartRepAt (I := I) (fun y => c.lift y t)
      (fun y => c.unitTangent g y t) x) x :=
  Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two
    ((c.unitTangent_contMDiff g univ hc hi t (mem_univ t)).contMDiffAt.of_le
      (by decide : (2 : WithTop ℕ∞) ≤ ∞))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
theorem slice_mdifferentiableAt (c : CurveMap Q) (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (x : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => c.lift y t) x :=
  (CurveMap.slice_contMDiffAt c J hc t ht x).mdifferentiableAt (by simp)

theorem curvatureVector_postcomposeDiffeomorph [I.Boundaryless]
    [T2Space Q] [T2Space A]
    (c : CurveMap Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : ℝ → SmoothRiemannianMetric I Q)
    (hc : c.SmoothOn (I := I) univ) (hi : c.ImmersedOn (I := I) univ) (x t : ℝ) :
    (c.postcomposeDiffeomorph Φ).curvatureVector
        (fun s => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g s) Φ.symm) x t =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (c.lift x t) (c.curvatureVector g x t) := by
  have hV : DifferentiableAt ℝ (chartRepAt (I := I) (fun y => c.lift y t)
      (fun y => c.unitTangent g y t) x) x :=
    CurveMap.unitTangent_chartRep_differentiableAt c g t x hc hi
  have hVT : (c.postcomposeDiffeomorph Φ).unitTangent
      (fun s => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g s) Φ.symm) =
      fun y t' => mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (c.lift y t') (c.unitTangent g y t') := by
    funext y t'
    exact CurveMap.unitTangent_postcomposeDiffeomorph c Φ g y t'
      (CurveMap.slice_mdifferentiableAt c univ hc t' (mem_univ t') y)
  rw [CurveMap.curvatureVector, CurveMap.curvatureVector, CurveMap.Ds, CurveMap.Ds, hVT,
    CurveMap.Dx_postcomposeDiffeomorph c Φ g (c.unitTangent g) x t
      (CurveMap.slice_contMDiffAt c univ hc t (mem_univ t) x) hV,
    CurveMap.speed_postcomposeDiffeomorph c Φ g x t
      (CurveMap.slice_mdifferentiableAt c univ hc t (mem_univ t) x)]
  rw [map_smul]
  rfl


end DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap
namespace DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]

theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.conformalFactor_comp_diffeomorph [T2Space A]
    (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : SmoothRiemannianMetric I Q)
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q)) (z : Disk) :
    (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph Φ u).conformalFactor
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) z = u.conformalFactor g z := by
  rw [MinimalSurface.Plateau.SmoothDisk.conformalFactor, MinimalSurface.Plateau.SmoothDisk.conformalFactor, MinimalSurface.Plateau.SmoothDisk.inner_comp_diffeomorph]

theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.sectionalDensity_comp_diffeomorph [I.Boundaryless] [T2Space Q] [T2Space A]
    (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : SmoothRiemannianMetric I Q)
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q)) (z : Disk) :
    (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph Φ u).sectionalDensity
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) z = u.sectionalDensity g z := by
  rw [MinimalSurface.Plateau.SmoothDisk.sectionalDensity, MinimalSurface.Plateau.SmoothDisk.sectionalDensity,
    MinimalSurface.Plateau.SmoothDisk.conformalFactor_comp_diffeomorph]
  by_cases hpos : 0 < u.conformalFactor g z
  · rw [ite_eq_left hpos, ite_eq_left hpos]
    congr 1
    rw [MinimalSurface.Plateau.SmoothDisk.differential_comp_diffeomorph, MinimalSurface.Plateau.SmoothDisk.differential_comp_diffeomorph]
    exact DifferentialGeometry.Geometry.Curvature.Riemann.sectionalCurvature_pullbackMetricCross_symm
      g Φ (u.map z) (u.differential z 1) (u.differential z Complex.I)
  · rw [ite_eq_right hpos, ite_eq_right hpos]

theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.inwardConormal_comp_diffeomorph [T2Space A]
    (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : SmoothRiemannianMetric I Q)
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q)) (z : Disk) :
    (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph Φ u).inwardConormal
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) z =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (u.map z) (u.inwardConormal g z) := by
  have hcf := MinimalSurface.Plateau.SmoothDisk.conformalFactor_comp_diffeomorph Φ g u z
  rw [MinimalSurface.Plateau.SmoothDisk.inwardConormal, MinimalSurface.Plateau.SmoothDisk.inwardConormal, MinimalSurface.Plateau.SmoothDisk.comp_diffeomorph_map, hcf]
  by_cases h : 0 < u.conformalFactor g z
  · rw [ite_eq_left h, ite_eq_left h, MinimalSurface.Plateau.SmoothDisk.differential_comp_diffeomorph, map_smul]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.boundarySpeed_comp_diffeomorph [T2Space A]
    (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : SmoothRiemannianMetric I Q)
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q)) (x : ℝ) :
    (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph Φ u).boundarySpeed
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) x = u.boundarySpeed g x := by
  rw [MinimalSurface.Plateau.SmoothDisk.boundarySpeed, MinimalSurface.Plateau.SmoothDisk.boundarySpeed, MinimalSurface.Plateau.SmoothDisk.comp_diffeomorph_map,
    MinimalSurface.Plateau.SmoothDisk.differential_comp_diffeomorph, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.inner_pullbackMetricCross_comp]

theorem disk_curvature_inequality_of_standardModelCopy
    [hBoundary : I.Boundaryless] [hT2 : T2Space Q]
    (g : SmoothRiemannianMetric I Q)
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q))
    (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q) (sigma : MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (sigma.map theta))
    (c : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy I Q E) [CompactSpace c.Q]
    (γ' : DifferentialGeometry.Topology.LoopSpace.RegularLoop 𝓘(ℝ, E) c.Q)
    (hγ' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ'.toContinuousLoop))
    (himm' : ∀ x, DifferentialGeometry.Topology.LoopSpace.loopVelocity (I := 𝓘(ℝ, E)) γ'.toContinuousLoop x ≠ 0)
    (htrace' : ∀ theta, (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph c.equiv u).map (diskBoundary theta) =
      γ' (sigma.map theta))
    (hnonconstant' : ¬ ∃ q : c.Q, ∀ z : Disk, (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph c.equiv u).map z = q)
    (hconformal' : (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph c.equiv u).IsConformal
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g c.equiv.symm))
    (hharmonic' : (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph c.equiv u).IsHarmonic
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g c.equiv.symm))
    (hbd : ∀ x : ℝ, (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph c.equiv u).boundaryCurvatureDensity
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g c.equiv.symm) γ' sigma htrace' x =
      u.boundaryCurvatureDensity g γ sigma htrace x) :
    IntegrableOn (DifferentialGeometry.Geometry.Measure.diskExtension (u.sectionalDensity g)) (Metric.closedBall (0 : ℂ) 1) ∧
      IntervalIntegrable (u.boundaryCurvatureDensity g γ sigma htrace) volume 0 1 ∧
      2 * Real.pi ≤
        (∫ z in Metric.closedBall (0 : ℂ) 1, DifferentialGeometry.Geometry.Measure.diskExtension (u.sectionalDensity g) z) +
        ∫ x in (0 : ℝ)..1, u.boundaryCurvatureDensity g γ sigma htrace x := by
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g c.equiv.symm
  let u' : MinimalSurface.Plateau.SmoothDisk (I := 𝓘(ℝ, E)) (Q := c.Q) := MinimalSurface.Plateau.SmoothDisk.compDiffeomorph c.equiv u
  obtain ⟨hint1, hint2, hineq⟩ := MinimalSurface.Plateau.SmoothDisk.curvature_inequality_standardModel g' u'
    hnonconstant' hconformal' hharmonic' γ' hγ' himm' sigma htrace'
  have hsd : DifferentialGeometry.Geometry.Measure.diskExtension (u'.sectionalDensity g') = DifferentialGeometry.Geometry.Measure.diskExtension (u.sectionalDensity g) := by
    funext z
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1
    · rw [DifferentialGeometry.Geometry.Measure.diskExtension, dite_eq_left hz, DifferentialGeometry.Geometry.Measure.diskExtension, dite_eq_left hz]
      exact MinimalSurface.Plateau.SmoothDisk.sectionalDensity_comp_diffeomorph c.equiv g u ⟨z, hz⟩
    · rw [DifferentialGeometry.Geometry.Measure.diskExtension, dite_eq_right hz, DifferentialGeometry.Geometry.Measure.diskExtension, dite_eq_right hz]
      exact MinimalSurface.Plateau.SmoothDisk.sectionalDensity_comp_diffeomorph c.equiv g u diskCenter
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsd]
    exact hint1
  · exact hint2.congr (fun x _ => hbd x)
  · rw [hsd] at hineq
    rw [intervalIntegral.integral_congr (fun x _ => hbd x)] at hineq
    exact hineq

theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.boundaryCurvatureDensity_eq (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (sigma : MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (sigma.map theta)) (x : ℝ) :
    u.boundaryCurvatureDensity g γ sigma htrace x =
      (fun (v : TangentSpace I (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))) =>
          g.inner (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) v
              (u.inwardConormal g (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) *
            u.boundarySpeed g x)
        (CurveMap.curvatureVector (fun theta _ => γ theta) (fun _ => g) (sigma.lift x) 0) := by
  simp only [MinimalSurface.Plateau.SmoothDisk.boundaryCurvatureDensity]
  generalize_proofs h
  cases h
  rfl

def boundaryDensityValue (g : SmoothRiemannianMetric I Q) (p : Q)
    (v n : TangentSpace I p) (s : ℝ) : ℝ :=
  g.inner p v n * s

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
theorem smoothOn_regularLoop (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ.toContinuousLoop)) :
    CurveMap.SmoothOn (fun θ _ => γ θ) (I := I) univ := by
  rw [CurveMap.SmoothOn]
  intro p _
  have hfst : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (Prod.fst : ℝ × ℝ → ℝ) (univ ×ˢ univ) p := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffWithinAt_fst
  exact ((hγ p.1).contMDiffWithinAt).comp p hfst (fun q _ => mem_univ _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
theorem immersedOn_regularLoop (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (himm : ∀ x, DifferentialGeometry.Topology.LoopSpace.loopVelocity (I := I) γ.toContinuousLoop x ≠ 0) :
    CurveMap.ImmersedOn (fun θ _ => γ θ) (I := I) univ :=
  fun x _ _ => himm x

omit [FiniteDimensional ℝ E] in
theorem boundaryDensityValue_eq (g : SmoothRiemannianMetric I Q) (p : Q)
    (v n : TangentSpace I p) (s : ℝ) :
    boundaryDensityValue g p v n s = g.inner p v n * s := rfl

theorem _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.boundaryCurvatureDensity_comp_diffeomorph [I.Boundaryless]
    [T2Space Q] [T2Space A]
    (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : SmoothRiemannianMetric I Q)
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q)) (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ.toContinuousLoop))
    (himm : ∀ x, DifferentialGeometry.Topology.LoopSpace.loopVelocity (I := I) γ.toContinuousLoop x ≠ 0)
    (sigma : MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (sigma.map theta))
    (htrace' : ∀ theta, (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph Φ u).map (diskBoundary theta) =
      (γ.postcomposeDiffeomorph Φ) (sigma.map theta)) (x : ℝ) :
    (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph Φ u).boundaryCurvatureDensity
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) (γ.postcomposeDiffeomorph Φ) sigma
        htrace' x =
      u.boundaryCurvatureDensity g γ sigma htrace x := by
  have hp : γ (sigma.lift x) = u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
    rw [← sigma.lift_eq x]
    exact (htrace (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)).symm
  have hnat := CurveMap.curvatureVector_postcomposeDiffeomorph (fun θ _ => γ θ) Φ (fun _ => g)
    (DiskArea.smoothOn_regularLoop γ hγ)
    (DiskArea.immersedOn_regularLoop γ himm) (sigma.lift x) 0
  have hW : CurveMap.curvatureVector (fun θ _ => (γ.postcomposeDiffeomorph Φ) θ)
        (fun _ => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) (sigma.lift x) 0 =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
        (CurveMap.curvatureVector (fun θ _ => γ θ) (fun _ => g) (sigma.lift x) 0) :=
    hnat.trans (congrArg (fun p : Q => (mfderiv I 𝓘(ℝ, E) (Φ : Q → A) p
      (CurveMap.curvatureVector (fun θ _ => γ θ) (fun _ => g) (sigma.lift x) 0) : E)) hp)
  rw [MinimalSurface.Plateau.SmoothDisk.boundaryCurvatureDensity_eq (u := MinimalSurface.Plateau.SmoothDisk.compDiffeomorph Φ u)
        (g := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) (γ := γ.postcomposeDiffeomorph Φ)
        (sigma := sigma) (htrace := htrace') (x := x),
      MinimalSurface.Plateau.SmoothDisk.boundaryCurvatureDensity_eq (u := u) (g := g) (γ := γ) (sigma := sigma)
        (htrace := htrace) (x := x)]
  simp only []
  rw [hW, MinimalSurface.Plateau.SmoothDisk.comp_diffeomorph_map, MinimalSurface.Plateau.SmoothDisk.inwardConormal_comp_diffeomorph,
    MinimalSurface.Plateau.SmoothDisk.boundarySpeed_comp_diffeomorph]
  exact congrArg (fun a : ℝ => a * u.boundarySpeed g x)
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.inner_pullbackMetricCross_comp g Φ
      (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
      (CurveMap.curvatureVector (fun θ _ => γ θ) (fun _ => g) (sigma.lift x) 0)
      (u.inwardConormal g (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))))

theorem disk_curvature_inequality [hBoundary : I.Boundaryless] [hT2 : T2Space Q]
    [hCompact : CompactSpace Q]
    (g : SmoothRiemannianMetric I Q)
    (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q))
    (hnonconstant : ¬ ∃ q : Q, ∀ z : Disk, u.map z = q)
    (hconformal : u.IsConformal g) (hharmonic : u.IsHarmonic g)
    (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift γ.toContinuousLoop))
    (himm : ∀ x, DifferentialGeometry.Topology.LoopSpace.loopVelocity (I := I) γ.toContinuousLoop x ≠ 0)
    (sigma : MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (sigma.map theta)) :
    IntegrableOn (DifferentialGeometry.Geometry.Measure.diskExtension (u.sectionalDensity g)) (Metric.closedBall (0 : ℂ) 1) ∧
      IntervalIntegrable (u.boundaryCurvatureDensity g γ sigma htrace) volume 0 1 ∧
      2 * Real.pi ≤
        (∫ z in Metric.closedBall (0 : ℂ) 1, DifferentialGeometry.Geometry.Measure.diskExtension (u.sectionalDensity g) z) +
        ∫ x in (0 : ℝ)..1, u.boundaryCurvatureDensity g γ sigma htrace x := by
  classical
  let c : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy I Q E :=
    DifferentialGeometry.Topology.Manifold.ModelChange.standardModelCopy (I := I) (M := Q) (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
      (DifferentialGeometry.Topology.LoopSpace.loopLift (γ.postcomposeDiffeomorph c.equiv).toContinuousLoop) := by
    have h := c.equiv.contMDiff.comp hγ
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
      (fun x : ℝ => c.equiv (γ.toContinuousLoop (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
    exact h
  have himm' : ∀ x, DifferentialGeometry.Topology.LoopSpace.loopVelocity (I := 𝓘(ℝ, E))
      (γ.postcomposeDiffeomorph c.equiv).toContinuousLoop x ≠ 0 := by
    intro x hzero
    rw [MinimalSurface.Plateau.loopVelocity_postcomposeDiffeomorph c.equiv γ hγ x] at hzero
    exact himm x ((DifferentialGeometry.Topology.Manifold.MFDeriv.mfderiv_diffeomorph_eq_zero_iff
      c.equiv _).mp hzero)
  have htrace' : ∀ theta, (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph c.equiv u).map (diskBoundary theta) =
      (γ.postcomposeDiffeomorph c.equiv) (sigma.map theta) := by
    intro theta
    rw [MinimalSurface.Plateau.SmoothDisk.comp_diffeomorph_map, htrace theta]
    rfl
  have hnonconstant' : ¬ ∃ q : c.Q, ∀ z : Disk,
      (MinimalSurface.Plateau.SmoothDisk.compDiffeomorph c.equiv u).map z = q := by
    rintro ⟨q, hq⟩
    refine hnonconstant ⟨c.equiv.symm q, fun z => ?_⟩
    have h := hq z
    rw [MinimalSurface.Plateau.SmoothDisk.comp_diffeomorph_map] at h
    rw [← h, c.equiv.symm_apply_apply]
  exact disk_curvature_inequality_of_standardModelCopy g u γ sigma htrace c
    (γ.postcomposeDiffeomorph c.equiv) hγ' himm' htrace' hnonconstant'
    (MinimalSurface.Plateau.SmoothDisk.isConformal_comp_diffeomorph c.equiv g u hconformal)
    (MinimalSurface.Plateau.SmoothDisk.isHarmonic_comp_diffeomorph c.equiv g u hharmonic)
    (fun x => MinimalSurface.Plateau.SmoothDisk.boundaryCurvatureDensity_comp_diffeomorph c.equiv g u γ hγ himm sigma
      htrace htrace' x)

end DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea
