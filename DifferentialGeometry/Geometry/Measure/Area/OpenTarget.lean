module

public import DifferentialGeometry.Geometry.Manifold.MFDeriv.OpenSubtype
public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.Measure.Area.Manifold
public import DifferentialGeometry.Geometry.Measure.Area.SpanningArea
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import DifferentialGeometry.Topology.Manifold.OpenTarget

@[expose] public section

open Bundle Manifold DifferentialGeometry
open scoped Bundle Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem riemannianAreaDensity_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (u : ℂ → U) (z : ℂ) :
    riemannianAreaDensity (g.restrictOpen U) u z =
      riemannianAreaDensity g (Subtype.val ∘ u) z := by
  unfold riemannianAreaDensity
  rw [DifferentialGeometry.Topology.mfderiv_subtypeVal_comp]
  rfl

theorem riemannianArea_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (u : ℂ → U) (s : Set ℂ) :
    riemannianArea (g.restrictOpen U) u s = riemannianArea g (Subtype.val ∘ u) s := by
  unfold riemannianArea
  congr 1
  funext z
  exact riemannianAreaDensity_restrictOpen g U u z

theorem riemannianDiskArea_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (u : DifferentialGeometry.Topology.closedDisk → U) :
    riemannianDiskArea (g.restrictOpen U) u = riemannianDiskArea g (Subtype.val ∘ u) :=
  riemannianArea_restrictOpen g U (diskExtension u) _

theorem diskExtension_subtypeVal (U : TopologicalSpace.Opens M) (u : Measure.Disk → U) :
    Measure.diskExtension (fun z => (u z : M)) = Subtype.val ∘ Measure.diskExtension u := by
  funext z
  simp only [Measure.diskExtension, Function.comp_apply]
  split_ifs <;> rfl

theorem diskArea_subtypeVal [T2Space M] (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (u : C(Measure.Disk, U)) :
    letI : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
    Measure.diskArea (g.restrictOpen U) u = Measure.diskArea g (fun z => (u z : M)) := by
  let : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  unfold Measure.diskArea
  apply MeasureTheory.setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
  intro z hz
  simp only [Measure.diskJacobian, diskExtension_subtypeVal]
  exact parametricJacobian_subtypeVal g U (Measure.diskExtension u) _ z
    (Measure.disk_uniqueDiffWithinAt (⟨z, hz⟩ : Measure.Disk)).uniqueMDiffWithinAt

end DifferentialGeometry.Geometry
