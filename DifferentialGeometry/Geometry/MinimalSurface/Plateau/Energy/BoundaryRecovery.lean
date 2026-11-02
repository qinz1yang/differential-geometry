import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BoundedDerivative
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Integrability
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WitnessCongruence
import DifferentialGeometry.Analysis.Sobolev.Interpolation.BoundaryRecovery
import DifferentialGeometry.Geometry.Metric.Pullback.Continuity
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.Composition
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.Retraction
import DifferentialGeometry.Topology.LoopSpace.Regular
import DifferentialGeometry.Topology.Manifold.Embedding.CompactRetraction
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Approximation.DiskApproximation

section

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem exists_disk_competitors_of_eventually_target_valued_recovery
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F} (hΦ : Continuous Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) (f : ℕ → ℂ → F) (K : ℕ → ℝ≥0)
    (hf : ∀ n, LipschitzWith (K n) (f n))
    (hfK : ∀ᶠ n in atTop, MapsTo (f n) (Metric.closedBall (0 : ℂ) 1) (range Φ))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n t, f n (circleMap 0 1 (2 * Real.pi * t)) =
      Φ (γ ((ψ n t : ℝ) : loopCircle)))
    {I : ℝ} (henergy : Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) 1,
      (pullbackMetricCoefficients g r (f n z) (fderiv ℝ (f n) z 1) (fderiv ℝ (f n) z 1) +
        pullbackMetricCoefficients g r (f n z)
          (fderiv ℝ (f n) z Complex.I) (fderiv ℝ (f n) z Complex.I)) / 2) atTop (𝓝 I)) :
    ∃ (N : ℕ) (w : ℕ → C(closedDisk, M)) (τ : ℕ → C(loopCircle, loopCircle)),
      (∀ k, τ k = affineCircleMap (ψ (k + N)) (hψ (k + N)) (ψ (k + N)).map_add_one) ∧
      (∀ k (t : ℝ), τ k (t : loopCircle) = ((ψ (k + N) t : ℝ) : loopCircle)) ∧
      (∀ k z, w k z = r (f (k + N) z)) ∧
      (∀ k z, Φ (w k z) = f (k + N) z) ∧
      (∀ k, IsWeaklyMonotoneOnce (τ k)) ∧
      (∀ k, diskTrace (w k) = γ.comp (τ k)) ∧
      (∀ k, w k ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      Tendsto (fun k => riemannianDiskEnergy g (w k)) atTop (𝓝 I) ∧
      sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ) ≤ I := by
  apply exists_disk_competitors_of_retracted_lipschitz_sequence
  all_goals assumption
end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem exists_weakly_monotone_disks_tendsto_energy_of_continuous_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) {KΓ : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (q : C(closedDisk, M))
    (hq : ContDiffOn ℝ 1 (Φ ∘ diskExtension q) (ball (0 : ℂ) 1))
    (hE : IntegrableOn (fun z => ‖fderiv ℝ (Φ ∘ diskExtension q) z‖ ^ 2) (ball (0 : ℂ) 1))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ) :
    ∃ (qn : ℕ → C(closedDisk, M)) (τn : ℕ → C(loopCircle, loopCircle)),
      (∀ n, qn n ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      (∀ n, IsWeaklyMonotoneOnce (τn n) ∧ τn n 0 = 0 ∧
        τn n ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) ∧
        τn n ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle)) ∧
      (∀ n, diskTrace (qn n) = γ.comp (τn n)) ∧
      TendstoUniformly (fun n (z : closedDisk) => Φ (qn n z)) (fun z => Φ (q z)) atTop ∧
      TendstoUniformly (fun n t => τn n t) τ atTop ∧
      Tendsto (fun n => riemannianDiskEnergy g (qn n)) atTop (𝓝 (riemannianDiskEnergy g q)) ∧
      sInf ((fun u : C(closedDisk, M) => riemannianDiskEnergy g u) ''
        weaklyMonotoneDiskCompetitors g γ) ≤ riemannianDiskEnergy g q  := by
  apply exists_weakly_monotone_disks_tendsto_energy_of_retracted_continuous_disk
  all_goals assumption
end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_weakly_monotone_disks_tendsto_energy_of_weak_representative
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) {KΓ : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (ball (0 : V) 1))
    (v : V → F) (hvc : ContDiffOn ℝ 1 v (ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (ball (0 : V) 1)] w)
    (hvK : MapsTo v (ball (0 : V) 1) (range Φ))
    (q : C(closedDisk, M))
    (hq : ∀ z ∈ ball (0 : ℂ) 1, diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z)))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ) :
    ∃ (qn : ℕ → C(closedDisk, M)) (τn : ℕ → C(loopCircle, loopCircle)),
      (∀ n, qn n ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      (∀ n, IsWeaklyMonotoneOnce (τn n) ∧ τn n 0 = 0 ∧
        τn n ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) ∧
        τn n ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle)) ∧
      (∀ n, diskTrace (qn n) = γ.comp (τn n)) ∧
      TendstoUniformly (fun n (z : closedDisk) => Φ (qn n z)) (fun z => Φ (q z)) atTop ∧
      TendstoUniformly (fun n t => τn n t) τ atTop ∧
      Tendsto (fun n => riemannianDiskEnergy g (qn n)) atTop (𝓝 (riemannianDiskEnergy g q)) ∧
      sInf ((fun u : C(closedDisk, M) => riemannianDiskEnergy g u) ''
        weaklyMonotoneDiskCompetitors g γ) ≤ riemannianDiskEnergy g q  := by
  apply exists_weakly_monotone_disks_tendsto_energy_of_weak_disk_representative
  all_goals assumption
end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Manifold Filter Set MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T3Space M] [PreconnectedSpace M]

theorem exists_disk_competitors_of_eventually_compact_source_recovery
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {r : F → M} {U K : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (γ : freeLoop M) (f : ℕ → ℂ → F) (L : ℕ → ℝ≥0)
    (hf : ∀ n, LipschitzWith (L n) (f n))
    (hfK : ∀ᶠ n in atTop, MapsTo (f n) (Metric.closedBall (0 : ℂ) 1) K)
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n t, r (f n (circleMap 0 1 (2 * Real.pi * t))) =
      γ ((ψ n t : ℝ) : loopCircle))
    {I : ℝ} (henergy : Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) 1,
      (pullbackMetricCoefficients g r (f n z) (fderiv ℝ (f n) z 1) (fderiv ℝ (f n) z 1) +
        pullbackMetricCoefficients g r (f n z)
          (fderiv ℝ (f n) z Complex.I) (fderiv ℝ (f n) z Complex.I)) / 2) atTop (𝓝 I)) :
    ∃ (N : ℕ) (w : ℕ → C(closedDisk, M)) (τ : ℕ → C(loopCircle, loopCircle)),
      (∀ k, MapsTo (f (k + N)) (Metric.closedBall (0 : ℂ) 1) K) ∧
      (∀ k (t : ℝ), τ k (t : loopCircle) = ((ψ (k + N) t : ℝ) : loopCircle)) ∧
      (∀ k z, w k z = r (f (k + N) z)) ∧
      (∀ k, IsWeaklyMonotoneOnce (τ k)) ∧
      (∀ k, diskTrace (w k) = γ.comp (τ k)) ∧
      (∀ k, w k ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      Tendsto (fun k => riemannianDiskEnergy g (w k)) atTop (𝓝 I) ∧
      sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ) ≤ I := by
  apply exists_disk_competitors_of_compact_lipschitz_sequence
  all_goals assumption
end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [PreconnectedSpace M]

theorem exists_weakly_monotone_disks_tendsto_energy_in_embedding_neighborhood
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {N : Set M} (hN : IsOpen N)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : Φ '' N ⊆ U) (hleft : ∀ x ∈ N, r (Φ x) = x)
    (γ : freeLoop M) {KΓ : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (q : C(closedDisk, M)) (hqN : range q ⊆ N)
    (hq : ContDiffOn ℝ 1 (Φ ∘ diskExtension q) (ball (0 : ℂ) 1))
    (hE : IntegrableOn (fun z => ‖fderiv ℝ (Φ ∘ diskExtension q) z‖ ^ 2) (ball (0 : ℂ) 1))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ) :
    ∃ (qn : ℕ → C(closedDisk, M)) (τn : ℕ → C(loopCircle, loopCircle)) (a : ℕ → ℝ),
      (∀ n, qn n ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      (∀ n, IsWeaklyMonotoneOnce (τn n) ∧ τn n 0 = 0 ∧
        τn n ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) ∧
        τn n ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle)) ∧
      (∀ n, diskTrace (qn n) = γ.comp (τn n)) ∧
      (∀ n, a n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto a atTop (𝓝 1) ∧
      (∀ n, EqOn (diskExtension (qn n)) (diskExtension q) (closedBall (0 : ℂ) (a n))) ∧
      TendstoUniformly (fun n (z : closedDisk) => Φ (qn n z)) (fun z => Φ (q z)) atTop ∧
      TendstoUniformly (fun n t => τn n t) τ atTop ∧
      Tendsto (fun n => riemannianDiskEnergy g (qn n)) atTop (𝓝 (riemannianDiskEnergy g q)) ∧
      sInf ((fun u : C(closedDisk, M) => riemannianDiskEnergy g u) ''
        weaklyMonotoneDiskCompetitors g γ) ≤ riemannianDiskEnergy g q := by
  apply exists_weakly_monotone_disks_tendsto_energy_in_local_embedding
  all_goals assumption
end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [PreconnectedSpace M]

theorem exists_weakly_monotone_disks_tendsto_energy_of_contMDiffOn
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ => γ (t : loopCircle)))
    (q : C(closedDisk, M))
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension q) (ball (0 : ℂ) 1))
    (hE : IntegrableOn (diskMapEnergyDensity g (diskExtension q)) (closedBall (0 : ℂ) 1))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ) :
    ∃ (qn : ℕ → C(closedDisk, M)) (τn : ℕ → C(loopCircle, loopCircle)) (a : ℕ → ℝ),
      (∀ n, qn n ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      (∀ n, IsWeaklyMonotoneOnce (τn n) ∧ τn n 0 = 0 ∧
        τn n ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) ∧
        τn n ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle)) ∧
      (∀ n, diskTrace (qn n) = γ.comp (τn n)) ∧
      (∀ n, a n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto a atTop (𝓝 1) ∧
      (∀ n, EqOn (diskExtension (qn n)) (diskExtension q) (closedBall (0 : ℂ) (a n))) ∧
      TendstoUniformly (fun n t => τn n t) τ atTop ∧
      Tendsto (fun n => riemannianDiskEnergy g (qn n)) atTop (𝓝 (riemannianDiskEnergy g q)) ∧
      sInf ((fun u : C(closedDisk, M) => riemannianDiskEnergy g u) ''
        weaklyMonotoneDiskCompetitors g γ) ≤ riemannianDiskEnergy g q := by
  apply exists_weakly_monotone_disk_approximation
  all_goals assumption
end DifferentialGeometry.Geometry

end

end
