module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import DifferentialGeometry.Analysis.Integration.Measure.UniformIntegrability
public import DifferentialGeometry.Geometry.Measure.Area.RiemannianArea
public import DifferentialGeometry.Geometry.Measure.Area.SpanningArea
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ConformalEnergy
public import DifferentialGeometry.Topology.LoopSpace.Loops
public import DifferentialGeometry.Topology.LoopSpace.WeaklyMonotone

@[expose] public section

noncomputable section

open Bundle Manifold DifferentialGeometry MeasureTheory Set ContinuousMap
open DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

structure IsSmoothEmbeddedLoop (γ : freeLoop M) : Prop where
  smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle))
  embedding : Topology.IsEmbedding γ
  immersed : ∀ t : ℝ,
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ (s : loopCircle)) t 1 ≠ 0

def DiskWeakJordanTrace (γ : freeLoop M) (u : C(closedDisk, M)) : Prop :=
  ∃ σ : C(loopCircle, loopCircle), IsWeaklyMonotoneOnce σ ∧ diskTrace u = γ.comp σ

structure IsMorreyDisk (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) (u : C(closedDisk, M)) : Prop where
  smoothInterior : DiskSmoothInterior (E := E) u
  conformal : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension u) z
  harmonic : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension u) z = 0
  finiteEnergy : IntegrableOn (diskMapEnergyDensity g (diskExtension u)) (Metric.closedBall 0 1)
  trace : DiskWeakJordanTrace γ u
  minimizesLipschitz : ∀ v : C(closedDisk, M), DiskWeakJordanTrace γ v →
    (∃ L : ℝ≥0, ∀ z w : closedDisk,
      riemannianEDistOf g (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) →
        riemannianDiskArea g u ≤ riemannianDiskArea g v
  minimizesSmooth : ∀ v : C(closedDisk, M), DiskSmoothUpToBoundary (E := E) v → diskTrace v = γ →
    riemannianDiskArea g u ≤ riemannianDiskArea g v

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem isSmoothEmbeddedLoop_iff (γ : freeLoop M) :
    IsSmoothEmbeddedLoop (E := E) γ ↔
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)) ∧
        Topology.IsEmbedding γ ∧
          ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
            (fun s : ℝ => γ (s : loopCircle)) t 1 ≠ 0 :=
  ⟨fun h => ⟨h.smooth, h.embedding, h.immersed⟩,
    fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem IsMorreyDisk.integrableArea {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)} (h : IsMorreyDisk g γ u) :
    IntegrableOn (riemannianAreaDensity g (diskExtension u)) (Metric.closedBall 0 1) :=
  diskArea_integrable_of_conformal_energy g u h.conformal h.finiteEnergy

theorem diskArea_le_of_isMorreyDisk_lipschitzDisk (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : freeLoop M} {u : C(Disk, M)}
    (h : IsMorreyDisk g γ u)
    (w : LipschitzDisk (I := 𝓘(ℝ, E)) (Q := M) g)
    (hw : ∀ theta, w.map (Measure.diskBoundary theta) = γ theta) :
    diskArea g (⇑u) ≤ diskArea g (⇑w.map) := by
  have htr : DiskWeakJordanTrace γ w.map := by
    refine ⟨ContinuousMap.id loopCircle, ?_, ?_⟩
    · exact ⟨fun t : ℝ => t, continuous_id, fun _ => rfl,
        Or.inl ⟨monotone_id, fun _ => rfl⟩⟩
    · exact (ContinuousMap.ext hw).trans (ContinuousMap.comp_id γ).symm
  have hle := h.minimizesLipschitz w.map htr w.isLipschitz
  rw [diskArea_eq_riemannianDiskArea, diskArea_eq_riemannianDiskArea]
  exact hle

theorem IsMorreyDisk.exists_pos_integral_energy_lt
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M} {u : C(closedDisk, M)}
    (h : IsMorreyDisk g γ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ a : ℂ,
      (∫ z in Metric.closedBall a r ∩ Metric.closedBall (0 : ℂ) 1,
        diskMapEnergyDensity g (diskExtension u) z) < ε := by
  obtain ⟨r, hr, hbound⟩ := h.finiteEnergy.exists_pos_integral_norm_closedBall_lt hε
  refine ⟨r, hr, fun a => ?_⟩
  have hle := norm_integral_le_integral_norm
    (μ := volume.restrict (Metric.closedBall a r ∩ Metric.closedBall (0 : ℂ) 1))
    (diskMapEnergyDensity g (diskExtension u))
  rw [Real.norm_eq_abs] at hle
  exact ((le_abs_self _).trans hle).trans_lt (hbound a)

section ConstantLoops

open DifferentialGeometry.RicciFlow.Surgery.Topology

theorem diskArea_le_of_lipschitzDisk_of_constantLoops
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    (g : SmoothRiemannianMetric I Q) (q : Q)
    (w : LipschitzDisk g) (hw : ∀ theta, w.map (Measure.diskBoundary theta) = constantLoops q theta) :
    diskArea g (fun _ : Disk => q) ≤ diskArea g w.map := by
  let _ := hw
  rw [diskArea_const g q]
  exact diskArea_nonneg g w.map

end ConstantLoops

theorem diskTrace_not_mem_of_weakTrace {Y : Type*} [TopologicalSpace Y] {γ : freeLoop Y}
    {v : C(closedDisk, Y)} (htr : DiskWeakJordanTrace γ v) {B : Set Y} (hγ : ∀ θ, γ θ ∉ B)
    (θ : loopCircle) : diskTrace v θ ∉ B := by
  obtain ⟨σ, -, hσ⟩ := htr
  have h : diskTrace v θ = γ (σ θ) := congrArg (fun c : freeLoop Y => c θ) hσ
  rw [h]
  exact hγ _

end DifferentialGeometry.Geometry
