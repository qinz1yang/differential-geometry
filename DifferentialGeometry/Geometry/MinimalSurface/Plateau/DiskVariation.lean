module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import DifferentialGeometry.Geometry.Curvature.CurveReparametrization
public import DifferentialGeometry.Geometry.Curvature.DiskBoundary
public import DifferentialGeometry.Geometry.Conformal.DiskRegularizer
public import DifferentialGeometry.Geometry.Curvature.DiskSectionalDensity
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SectionalCurvature
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential
public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.Measure.Area.EuclideanDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential.Defs
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension.Defs
public import DifferentialGeometry.Topology.Manifold.SmoothExtension

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.RicciFlow.Extinction.Width


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

section SmoothExtension

variable [I.Boundaryless] [T2Space Q] [CompactSpace Q] [hne : Nonempty Q]

omit [CompleteSpace E] in
theorem SmoothDisk.exists_smoothExtension (u : SmoothDisk (I := I) (Q := Q)) :
    ∃ U : ℂ → Q, (∀ z : Disk, U z = u.map z) ∧
      ∃ N : Set ℂ, IsOpen N ∧ Metric.closedBall (0 : ℂ) 1 ⊆ N ∧
        ContMDiffOn 𝓘(ℝ, ℂ) I ∞ U N := by
  have hT2 : T2Space Q := ‹T2Space Q›
  have hCompact : CompactSpace Q := ‹CompactSpace Q›
  have hNonempty : Nonempty Q := hne
  have hFinite : FiniteDimensional ℝ E := ‹FiniteDimensional ℝ E›
  obtain ⟨U, -, heq, N, hN, hsub, hsm⟩ :=
    DifferentialGeometry.Topology.exists_contMDiffOn_extension_closedBall
      (I := I) (n := (⊤ : ℕ∞)) (0 : ℂ) (by norm_num) u.map (fun x => by
        obtain ⟨F⟩ := u.smooth x
        exact ⟨F.map, F.domain, F.isOpen_domain, F.mem_domain, F.smooth,
          fun y hy => (F.agrees ⟨hy, y.property⟩).trans (DifferentialGeometry.Geometry.Measure.diskExtension_coe u.map y)⟩)
  exact ⟨U, heq, N, hN, hsub, hsm⟩

end SmoothExtension

section StandardModelDensity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

omit [CompleteSpace E] in
theorem SmoothDisk.exists_smoothDiskExtension (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := M)) :
    ∃ U : ℂ → M, DifferentialGeometry.Geometry.SmoothDiskExtension (E := E) u.map U := by
  have hT2 : T2Space M := ‹T2Space M›
  have hCompact : CompactSpace M := ‹CompactSpace M›
  have hu : DiskSmoothUpToBoundary (E := E) u.map := by
    unfold DiskSmoothUpToBoundary
    refine (u.contMDiffOn_extension).congr ?_
    intro z hz
    simp only [Geometry.diskExtension, Function.comp_apply, DifferentialGeometry.Geometry.Measure.diskExtension, dite_eq_left hz]
    rw [diskRetraction_coe ⟨z, hz⟩]
  exact exists_smoothDiskExtension_of_diskSmoothUpToBoundary hu

end StandardModelDensity

variable [hBoundary : I.Boundaryless] [hT2 : T2Space Q] [hCompact : CompactSpace Q]
include hBoundary hT2 hCompact

end DifferentialGeometry.RicciFlow.Extinction.Width
