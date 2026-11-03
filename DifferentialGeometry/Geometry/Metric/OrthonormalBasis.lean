module

public import DifferentialGeometry.Geometry.Metric.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem exists_basis_of_metric_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
      ∀ i, b i = e i := by
  classical
  have hli : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s c hsum k hk
    have hzero : g.inner x (e k) (∑ j ∈ s, c j • e j) = 0 := by
      rw [hsum]
      simp
    rw [map_sum] at hzero
    have hpull : ∀ j ∈ s,
        g.inner x (e k) (c j • e j) = c j * (if k = j then 1 else 0) := by
      intro j _
      rw [(g.inner x (e k)).map_smul, smul_eq_mul, hON k j]
    rw [Finset.sum_congr rfl hpull] at hzero
    rw [Finset.sum_eq_single_of_mem k hk] at hzero
    · simpa using hzero
    · intro j _ hjk
      rw [ite_eq_right (fun h => hjk h.symm), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    rfl
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' e hli hcard, ?_⟩
  intro i
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

end DifferentialGeometry.Geometry.Riemannian
