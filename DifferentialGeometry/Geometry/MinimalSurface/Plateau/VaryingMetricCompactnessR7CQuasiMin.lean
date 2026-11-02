import DifferentialGeometry.Geometry.Collapse.SublevelCore.CompactTransfer
import DifferentialGeometry.Geometry.Measure.Area.OpenTarget
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.Lipschitz
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyExistenceReduction
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenTargetDifferential
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
import DifferentialGeometry.Geometry.Metric.Comparison.LocalDistanceComparison
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.QuasiMinimality

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Bundle Manifold TopologicalSpace
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianEDistOf_val_le_two_mul (W : Opens M)
    (Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) W) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hle : ∀ (x : W) (v : TangentSpace 𝓘(ℝ, E) x), g.inner x v v ≤ 4 * Ghat.inner x v v)
    (a b : W) :
    riemannianEDistOf g (a : M) (b : M) ≤ 2 * riemannianEDistOf Ghat a b := by
  have h := riemannianEDistOf_map_le_sqrt_mul_of_inner_le
    (g := g) (h := Ghat) (f := (Subtype.val : W → M))
    (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := W)) (c := 4) (by norm_num)
    (fun z v => by
      rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E)) W z v]
      exact hle z v) a b
  have hsqrt : Real.sqrt 4 = (2 : ℝ) := by norm_num
  simpa [hsqrt] using h

theorem riemannianAreaDensity_val_le [T2Space M] (W : Opens M)
    (Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) W) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {c : ℝ} (hc : 0 < c)
    (hle : ∀ (x : W) (v : TangentSpace 𝓘(ℝ, E) x), g.inner x v v ≤ c * Ghat.inner x v v)
    (w : ℂ → W) (z : ℂ) :
    riemannianAreaDensity g (Subtype.val ∘ w) z ≤ c * riemannianAreaDensity Ghat w z := by
  exact riemannianAreaDensity_le_of_inner_le W Ghat g hc hle w z

theorem local_quasi_minimality [T3Space M]
    {G g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (W : Opens M)
    (Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) W) {O : Set M}
    (hupper : ∀ (x : W) (v : TangentSpace 𝓘(ℝ, E) x), g.inner x v v ≤ 2 * Ghat.inner x v v)
    (hlower : ∀ x ∈ O, ∀ v : TangentSpace 𝓘(ℝ, E) x, G.inner x v v ≤ 2 * g.inner x v v)
    (hagree : ∀ x : W, (x : M) ∈ O → Ghat.inner x = G.inner x)
    {Γ : freeLoop M} {u : C(closedDisk, M)} (hu : IsMorreyDisk g Γ u) (huO : range u ⊆ O)
    (u' : C(closedDisk, W)) (hu' : ∀ z, (u' z : M) = u z)
    (w : C(closedDisk, W))
    (hwΓ : DiskWeakJordanTrace Γ ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp w))
    {L : ℝ≥0} (hwL : ∀ z z', riemannianEDistOf Ghat (w z) (w z') ≤ (L : ℝ≥0∞) * edist z z')
    {R : Set ℂ} (hR : IsClosed R) (hout : ∀ z : closedDisk, (z : ℂ) ∉ R → w z = u' z) :
    (∫ z in closedBall (0 : ℂ) 1 ∩ R, diskMapEnergyDensity Ghat (diskExtension u') z) ≤
      4 * ∫ z in closedBall (0 : ℂ) 1 ∩ R, diskMapEnergyDensity Ghat (diskExtension w) z := by
  have h := local_quasi_minimality_of_metric_comparable (G := G) (g := g)
    W Ghat (O := O) (a := 2) (b := 2) (by norm_num) (by norm_num)
    hupper hlower hagree hu huO u' hu' w hwΓ hwL hR hout
  calc (∫ z in closedBall (0 : ℂ) 1 ∩ R, diskMapEnergyDensity Ghat (diskExtension u') z)
      ≤ 2 * 2 * ∫ z in closedBall (0 : ℂ) 1 ∩ R,
          diskMapEnergyDensity Ghat (diskExtension w) z := h
    _ = 4 * ∫ z in closedBall (0 : ℂ) 1 ∩ R,
          diskMapEnergyDensity Ghat (diskExtension w) z := by ring

end DifferentialGeometry.Geometry
