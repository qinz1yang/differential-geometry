module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import DifferentialGeometry.Geometry.Metric.MetricFiberData.Defs

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open scoped RealInnerProductSpace

theorem exists_unique_isSelfAdjoint_of_symmetric_bilin
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ u v, B u v = B v u) :
    ∃! T : V →L[ℝ] V, _root_.IsSelfAdjoint T ∧ ∀ u v, inner ℝ (T u) v = B u v := by
  let Bs : V →L⋆[ℝ] V →L[ℝ] ℝ := B
  let T : V →L[ℝ] V := InnerProductSpace.continuousLinearMapOfBilin Bs
  have hT : ∀ u v, inner ℝ (T u) v = B u v := by
    intro u v
    exact InnerProductSpace.continuousLinearMapOfBilin_apply Bs u v
  have hself : _root_.IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    ext u
    refine ext_inner_right ℝ ?_
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm (T v) u, hT v u,
      ← hB u v, ← hT u v]
  refine ⟨T, ⟨hself, hT⟩, ?_⟩
  intro T' hT'
  ext u
  refine ext_inner_right ℝ ?_
  intro v
  rw [hT'.2 u v, hT u v]

theorem exists_unique_isSelfAdjoint_of_symmetric_bilin_metricData
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (D : DifferentialGeometry.Tensor0SBundle.MetricFiberData V)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ u v, B u v = B v u) :
    ∃! T : V →L[ℝ] V,
      (∀ u v, D.inner (T u) v = B u v) ∧
        (∀ u v, D.inner (T u) v = D.inner u (T v)) := by
  let Blin : V →ₗ[ℝ] Module.Dual ℝ V :=
    { toFun := fun u => (B u : V →ₗ[ℝ] ℝ)
      map_add' := by
        intro u v
        ext w
        simp
      map_smul' := by
        intro c u
        ext w
        simp }
  let Tlin : V →ₗ[ℝ] V := D.flat.symm.toLinearMap.comp Blin
  let T : V →L[ℝ] V := LinearMap.toContinuousLinearMap Tlin
  have hT : ∀ u, D.flat (T u) = (B u : V →ₗ[ℝ] ℝ) := by
    intro u
    exact D.flat.apply_symm_apply _
  have hInner : ∀ u v, D.inner (T u) v = B u v := by
    intro u v
    change D.flat (T u) v = B u v
    exact congrArg (fun (l : V →ₗ[ℝ] ℝ) => l v) (hT u)
  have hSelf : ∀ u v, D.inner (T u) v = D.inner u (T v) := by
    intro u v
    rw [hInner u v, D.inner_comm u (T v), hInner v u, hB]
  refine ⟨T, ⟨hInner, hSelf⟩, ?_⟩
  intro T' hT'
  ext u
  apply D.flat.injective
  ext v
  change D.inner (T' u) v = D.inner (T u) v
  rw [hT'.1 u v, hInner u v]

end Spectral
end Analysis
end DifferentialGeometry
