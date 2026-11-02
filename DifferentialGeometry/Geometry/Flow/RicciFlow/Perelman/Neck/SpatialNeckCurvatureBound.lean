import DifferentialGeometry.Geometry.Curvature.HighCurvatureModelWitnesses
import DifferentialGeometry.Geometry.Neck.SpatialNormalization
import DifferentialGeometry.Geometry.Thurston.SurfaceCurvatureAlgebra
import DifferentialGeometry.Geometry.Neck.NeckCurvatureNorm
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Geometry.Curvature.RiemannPerturbation

set_option autoImplicit false

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Surgery.Topology

section Restrict

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

end Restrict

private local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp⟩

theorem SpatialNeck.sqrt_rmNormSq_map_le {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps : ℝ} {x : M}
    (nk : SpatialNeck g eps x) {y : Cylinder} (hy : y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) :
    Real.sqrt (normSq0S g (nk.map y) 4 (metricRm04At g (nk.map y))) ≤
      1200 * metricScalarAt g x := by
  have heps := nk.eps_pos
  have hsmall := nk.eps_small
  have hinv : 11 < eps⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) heps]
    linarith
  set δ : ℝ := (eps⁻¹ - 1)⁻¹ with hδ
  have hδinv : δ⁻¹ = eps⁻¹ - 1 := by rw [hδ, inv_inv]
  have hfit : δ⁻¹ + 1 ≤ eps⁻¹ := by rw [hδinv]; linarith
  obtain ⟨V, Φ, hΦ, hjet⟩ := nk.exists_neckBuffer_pullback_bound hfit
  have hyB : y ∈ (neckBuffer δ : Set NeckCylinder) := by
    change -δ⁻¹ - 1 < y.2 ∧ y.2 < δ⁻¹ + 1
    rw [hδinv]
    constructor <;> linarith [hy.2.1, hy.2.2]
  let z : neckBuffer δ := ⟨y, hyB⟩
  let _ : SigmaCompactSpace (neckBuffer δ) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen NeckCylinderModel
      (neckBuffer δ).isOpen)
  have hceil : (2 : ℕ) ≤ ⌈eps⁻¹⌉₊ := by
    have h := Nat.le_ceil eps⁻¹
    have h2 : (2 : ℝ) ≤ (⌈eps⁻¹⌉₊ : ℝ) := by linarith
    exact_mod_cast h2
  have hpert := sqrt_normSq_metricRm04At_le_of_metricDerivNorm_le
    (roundCylinderMetric.restrictOpen (neckBuffer δ))
    (DifferentialGeometry.scaleMetric (metricScalarAt g x) nk.Q_pos
      (Diffeomorph.pullbackMetricCross (g.restrictOpen V) Φ))
    z (delta := eps) (by linarith) (fun a ha => hjet a (ha.trans hceil) z)
  rw [rmNormSq_restrictOpen, rmNormSq_roundCylinder, Real.sqrt_one,
    rmNormSq_scaleMetric, riemannNormSq_cross, rmNormSq_restrictOpen, hΦ] at hpert
  have hdim : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) : ℕ) : ℝ) = 3 := by simp
  rw [hdim] at hpert
  have hQ := nk.Q_pos
  set N := normSq0S g (nk.map y) 4 (metricRm04At g (nk.map y))
  have hsq : Real.sqrt ((metricScalarAt g x)⁻¹ ^ 2 * N) =
      (metricScalarAt g x)⁻¹ * Real.sqrt N := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hQ.le)]
  rw [hsq] at hpert
  have hb : (metricScalarAt g x)⁻¹ * Real.sqrt N ≤ 1200 := by
    have : 4 * (1 + (3 : ℝ) ^ 2 * eps * (1 + 360)) ≤ 1200 := by nlinarith
    linarith
  rw [inv_mul_le_iff₀ hQ] at hb
  linarith

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
