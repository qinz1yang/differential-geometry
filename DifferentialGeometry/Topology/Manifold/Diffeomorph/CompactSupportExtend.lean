module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Manifold.BallComplement
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Metric Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold.Diffeomorph

section Extend

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

def extendOpens (U : TopologicalSpace.Opens M) (f : U → U) (y : M) : M :=
  haveI := Classical.propDecidable
  if h : y ∈ U then (f ⟨y, h⟩).val else y

omit [IsManifold I ∞ M] in
theorem contMDiff_extendOpens (U : TopologicalSpace.Opens M) {f : U → U}
    (hf : ContMDiff I I ∞ f) {K : Set U} (hK : IsCompact K) (hfix : ∀ x, x ∉ K → f x = x) :
    ContMDiff I I ∞ (extendOpens U f) := by
  intro y
  by_cases hy : y ∈ U
  · have h : ContMDiffAt I I ∞ (fun x : U => extendOpens U f x) ⟨y, hy⟩ := by
      have he : (fun x : U => extendOpens U f x) = fun x => (f x).val :=
        funext fun x => show extendOpens U f x = (f x).val from by
          rw [extendOpens, dite_eq_left_of_eq_true (eq_true x.property)]
      rw [he]
      exact (contMDiff_subtype_val.comp hf).contMDiffAt
    exact contMDiffAt_subtype_iff.mp h
  · have hKc : IsClosed (Subtype.val '' K : Set M) :=
      (hK.image continuous_subtype_val).isClosed
    have hyK : y ∉ Subtype.val '' K := by
      rintro ⟨x, -, rfl⟩
      exact hy x.property
    have hev : extendOpens U f =ᶠ[𝓝 y] id := by
      filter_upwards [hKc.isOpen_compl.mem_nhds hyK] with z hz
      by_cases hzU : z ∈ U
      · rw [show extendOpens U f z = (f ⟨z, hzU⟩).val from by
            rw [extendOpens, dite_eq_left_of_eq_true (eq_true hzU)],
          hfix ⟨z, hzU⟩ (fun h => hz ⟨_, h, rfl⟩)]
        rfl
      · exact show extendOpens U f z = z from by
          rw [extendOpens, dite_eq_right_of_eq_false (eq_false hzU)]
    exact contMDiffAt_id.congr_of_eventuallyEq hev

omit [IsManifold I ∞ M] in
theorem exists_extend_of_isCompact (U : TopologicalSpace.Opens M) (Ψ : U ≃ₘ⟮I, I⟯ U) (K : Set U)
    (hK : IsCompact K) (hfix : ∀ x, x ∉ K → Ψ x = x) :
    ∃ Ψ' : M ≃ₘ⟮I, I⟯ M, (∀ x : U, Ψ' x = Ψ x) ∧ ∀ y, y ∉ Subtype.val '' K → Ψ' y = y := by
  have hfix' : ∀ x, x ∉ K → Ψ.symm x = x := by
    intro x hx
    have h := hfix x hx
    conv_lhs => rw [← h]
    exact Ψ.symm_apply_apply x
  have hleft : ∀ y, extendOpens U Ψ.symm (extendOpens U Ψ y) = y := by
    intro y
    by_cases hy : y ∈ U
    · rw [show extendOpens U Ψ y = (Ψ ⟨y, hy⟩).val from by
          rw [extendOpens, dite_eq_left_of_eq_true (eq_true hy)],
        show extendOpens U Ψ.symm (Ψ ⟨y, hy⟩) = (Ψ.symm (Ψ ⟨y, hy⟩)).val from by
          rw [extendOpens, dite_eq_left_of_eq_true (eq_true (Ψ ⟨y, hy⟩).property)],
        Ψ.symm_apply_apply]
    · rw [show extendOpens U Ψ y = y from by
          rw [extendOpens, dite_eq_right_of_eq_false (eq_false hy)],
        show extendOpens U Ψ.symm y = y from by
          rw [extendOpens, dite_eq_right_of_eq_false (eq_false hy)]]
  have hright : ∀ y, extendOpens U Ψ (extendOpens U Ψ.symm y) = y := by
    intro y
    by_cases hy : y ∈ U
    · rw [show extendOpens U Ψ.symm y = (Ψ.symm ⟨y, hy⟩).val from by
          rw [extendOpens, dite_eq_left_of_eq_true (eq_true hy)],
        show extendOpens U Ψ (Ψ.symm ⟨y, hy⟩) = (Ψ (Ψ.symm ⟨y, hy⟩)).val from by
          rw [extendOpens, dite_eq_left_of_eq_true (eq_true (Ψ.symm ⟨y, hy⟩).property)],
        Ψ.apply_symm_apply]
    · rw [show extendOpens U Ψ.symm y = y from by
          rw [extendOpens, dite_eq_right_of_eq_false (eq_false hy)],
        show extendOpens U Ψ y = y from by
          rw [extendOpens, dite_eq_right_of_eq_false (eq_false hy)]]
  refine ⟨{ toFun := extendOpens U Ψ
            invFun := extendOpens U Ψ.symm
            left_inv := hleft
            right_inv := hright
            contMDiff_toFun := contMDiff_extendOpens U Ψ.contMDiff hK hfix
            contMDiff_invFun := contMDiff_extendOpens U Ψ.symm.contMDiff hK hfix' },
    fun x => show extendOpens U Ψ x = (Ψ x).val from by
      rw [extendOpens, dite_eq_left_of_eq_true (eq_true x.property)], fun y hy => ?_⟩
  change extendOpens U Ψ y = y
  by_cases hyU : y ∈ U
  · rw [show extendOpens U Ψ y = (Ψ ⟨y, hyU⟩).val from by
        rw [extendOpens, dite_eq_left_of_eq_true (eq_true hyU)],
      hfix ⟨y, hyU⟩ (fun h => hy ⟨_, h, rfl⟩)]
  · exact show extendOpens U Ψ y = y from by
      rw [extendOpens, dite_eq_right_of_eq_false (eq_false hyU)]

end Extend

end DifferentialGeometry.Topology.Manifold.Diffeomorph
