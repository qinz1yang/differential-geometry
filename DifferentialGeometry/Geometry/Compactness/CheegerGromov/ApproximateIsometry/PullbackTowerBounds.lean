import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.TensorError

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle
open scoped Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

section PartialTrans

protected noncomputable def PartialDiffeomorph.trans {P : Type u} [TopologicalSpace P]
    [ChartedSpace H P] [hManifoldP : IsManifold I ∞ P]
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    (Φ' : PartialDiffeomorph I I N P (∞ : WithTop ℕ∞)) :
    PartialDiffeomorph I I M P (∞ : WithTop ℕ∞) where
  toPartialEquiv := Φ.toPartialEquiv.trans Φ'.toPartialEquiv
  open_source := by
    let _ := hManifoldP
    have hsrc : (Φ.toPartialEquiv.trans Φ'.toPartialEquiv).source
        = Φ.source ∩ (Φ : M → N) ⁻¹' Φ'.source := rfl
    rw [hsrc]
    exact Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_source
      Φ'.open_source
  open_target := by
    have htgt : (Φ.toPartialEquiv.trans Φ'.toPartialEquiv).target
        = Φ'.target ∩ (Φ'.symm : P → N) ⁻¹' Φ.target := by
      rw [PartialEquiv.trans_target]
      rfl
    rw [htgt]
    exact Φ'.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ'.open_target
      Φ.open_target
  contMDiffOn_toFun := by
    have hsrc : (Φ.toPartialEquiv.trans Φ'.toPartialEquiv).source
        = Φ.source ∩ (Φ : M → N) ⁻¹' Φ'.source := rfl
    rw [hsrc]
    exact Φ'.contMDiffOn_toFun.comp
      (Φ.contMDiffOn_toFun.mono Set.inter_subset_left)
      (fun y hy => hy.2)
  contMDiffOn_invFun := by
    have htgt : (Φ.toPartialEquiv.trans Φ'.toPartialEquiv).target
        = Φ'.target ∩ (Φ'.symm : P → N) ⁻¹' Φ.target := by
      rw [PartialEquiv.trans_target]
      rfl
    rw [htgt]
    exact Φ.symm.contMDiffOn_toFun.comp
      (Φ'.symm.contMDiffOn_toFun.mono Set.inter_subset_left)
      (fun y hy => hy.2)

end PartialTrans

section TowerZero

end TowerZero

section C0Equiv

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem sqrt_normSq_two_le
    {K : Set M} {g h : SmoothRiemannianMetric I M} {C : Real}
    (hEq : MetricUniformEquivalentOn (I := I) K g h C)
    {x : M} (hx : x ∈ K)
    (A : Tensor0SBundle.Tensor0SSpace
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    Real.sqrt (Tensor0SBundle.normSq0S (I := I) h x 2 A) ≤
      Real.sqrt (C ^ 2) *
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 2 A) := by
  obtain ⟨μ, basis, hginv, hhinv, hμ_nonneg, hμ_le⟩ :=
    exists_diagInv_of_metricUniformEquivalentOn
      (I := I) (K := K) (g := g) (h := h) (C := C) hEq hx
  have hle :
      Tensor0SBundle.normSq0S (I := I) h x 2 A ≤
        C ^ 2 * Tensor0SBundle.normSq0S (I := I) g x 2 A := by
    simpa using
      Tensor0SBundle.normSq0S_diag_le
        (I := I) (g := g) (h := h) (x := x) (s := 2)
        basis μ C hginv hhinv hμ_nonneg hμ_le A
  calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) h x 2 A)
      ≤ Real.sqrt (C ^ 2 * Tensor0SBundle.normSq0S (I := I) g x 2 A) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (C ^ 2) * Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 2 A) :=
        Real.sqrt_mul (by positivity) _

end C0Equiv

end CheegerGromovCompactness
end DifferentialGeometry
