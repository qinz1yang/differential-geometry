module

public import DifferentialGeometry.Topology.LoopSpace.WeaklyMonotone.Fibers
public import DifferentialGeometry.Topology.Manifold.ModelChange.StandardModel
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskTransport
public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.LoopSpace.Loops
public import DifferentialGeometry.Topology.LoopSpace.WeaklyMonotone

public section

section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.Width


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [T2Space Q] [CompactSpace Q]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] in
theorem SmoothDisk.nonconstant_of_embedded_trace
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma (sigma.map theta))
    (hemb : Topology.IsEmbedding (gamma : Surgery.Topology.Circle → Q)) :
    ¬ ∃ q : Q, ∀ z : Disk, u.map z = q := by
  have hσ : DifferentialGeometry.Geometry.IsWeaklyMonotoneOnce sigma.map :=
    ⟨sigma.lift, sigma.smooth_lift.continuous,
      fun t => (sigma.lift_eq t).symm, Or.inl ⟨sigma.monotone_lift, sigma.increment⟩⟩
  rintro ⟨q, hq⟩
  have hconst (theta : Surgery.Topology.Circle) : gamma theta = q := by
    obtain ⟨x, hx⟩ := hσ.surjective theta
    rw [← hx, ← htrace x]
    exact hq _
  have heq : (((1 / 2 : ℝ) : Surgery.Topology.Circle)) = 0 :=
    hemb.injective ((hconst _).trans (hconst _).symm)
  have hreal := (AddCircle.coe_eq_zero_iff_of_mem_Ico
    (p := (1 : ℝ)) (a := (1 / 2 : ℝ)) (by norm_num)).mp heq
  norm_num at hreal

variable [SigmaCompactSpace Q]

end DifferentialGeometry.RicciFlow.Extinction.Width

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

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M]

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

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]
  [T2Space A] [CompactSpace A] [SigmaCompactSpace A]

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

end
