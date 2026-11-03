module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import DifferentialGeometry.Geometry.Coordinates.Frame.Chart

@[expose] public section

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff

namespace DifferentialGeometry
namespace Tensor
namespace BundleSectionContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [Module.Finite ℝ E] in
private lemma continuousOn_coordChangeL_apply
    (α β : M) (v : E) :
    ContinuousOn (fun b : M =>
      ((trivializationAt E (TangentSpace I) β).coordChangeL ℝ
        (trivializationAt E (TangentSpace I) α) b) v)
      ((chartAt H β).source ∩ (chartAt H α).source) := by
  have hcLM := contMDiffOn_coordChangeL (n := (∞ : WithTop ℕ∞)) (IB := I) (F := E)
    (E := (TangentSpace I : M → Type _))
    (trivializationAt E (TangentSpace I) β)
    (trivializationAt E (TangentSpace I) α)
  have hcont := hcLM.continuousOn
  rw [Coordinates.trivializationAt_baseSet_eq_chartAt_source, Coordinates.trivializationAt_baseSet_eq_chartAt_source] at hcont
  exact hcont.clm_apply continuousOn_const

omit [Module.Finite ℝ E] in
private lemma continuousOn_symm_coordChangeL_apply
    (α β : M) (v : E) :
    ContinuousOn (fun b : M =>
      ((trivializationAt E (TangentSpace I) β).coordChangeL ℝ
        (trivializationAt E (TangentSpace I) α) b).symm v)
      ((chartAt H β).source ∩ (chartAt H α).source) := by
  have hcLM := contMDiffOn_symm_coordChangeL (n := (∞ : WithTop ℕ∞)) (IB := I) (F := E)
    (E := (TangentSpace I : M → Type _))
    (trivializationAt E (TangentSpace I) β)
    (trivializationAt E (TangentSpace I) α)
  have hcont := hcLM.continuousOn
  rw [Coordinates.trivializationAt_baseSet_eq_chartAt_source, Coordinates.trivializationAt_baseSet_eq_chartAt_source] at hcont
  exact hcont.clm_apply continuousOn_const

omit [Module.Finite ℝ E] in
private lemma triv_alpha_clmAt_at_symmL_beta_eq_coordChangeL
    (α β : M) {b : M}
    (hbβ : b ∈ (chartAt H β).source) (hbα : b ∈ (chartAt H α).source) (v : E) :
    (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
        ((trivializationAt E (TangentSpace I) β).symmL ℝ b v) =
      ((trivializationAt E (TangentSpace I) β).coordChangeL ℝ
        (trivializationAt E (TangentSpace I) α) b) v := by
  have hbβ' :
      b ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    rw [Coordinates.trivializationAt_baseSet_eq_chartAt_source]; exact hbβ
  have hbα' :
      b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [Coordinates.trivializationAt_baseSet_eq_chartAt_source]; exact hbα
  rw [Trivialization.coordChangeL_apply _ _ ⟨hbβ', hbα'⟩]
  have hsymm : (trivializationAt E (TangentSpace I) β).symmL ℝ b v =
      (trivializationAt E (TangentSpace I) β).symm b v := by
    exact Bundle.Trivialization.symmL_apply _ hbβ' _
  rw [hsymm,
    Bundle.Trivialization.continuousLinearMapAt_apply,
    Bundle.Trivialization.coe_linearMapAt_of_mem _ hbα']

end BundleSectionContinuity
end Tensor
end DifferentialGeometry

end
