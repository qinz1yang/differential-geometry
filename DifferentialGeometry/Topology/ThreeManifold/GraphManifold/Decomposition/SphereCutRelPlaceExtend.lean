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
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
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

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Extend

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

def extendOpens (U : TopologicalSpace.Opens M) (f : U → U) (y : M) : M :=
  haveI := Classical.propDecidable
  if h : y ∈ U then (f ⟨y, h⟩).val else y

omit [IsManifold I ∞ M] [T2Space M] in
theorem extendOpens_of_mem (U : TopologicalSpace.Opens M) (f : U → U) (x : U) :
    extendOpens U f x = (f x).val := by
  rw [extendOpens, dite_eq_left_of_eq_true (eq_true x.property)]

omit [IsManifold I ∞ M] [T2Space M] in
theorem extendOpens_of_not_mem (U : TopologicalSpace.Opens M) (f : U → U) {y : M} (hy : y ∉ U) :
    extendOpens U f y = y := by
  rw [extendOpens, dite_eq_right_of_eq_false (eq_false hy)]

omit [IsManifold I ∞ M] [T2Space M] in
theorem extendOpens_of_mem' (U : TopologicalSpace.Opens M) (f : U → U) {y : M} (hy : y ∈ U) :
    extendOpens U f y = (f ⟨y, hy⟩).val :=
  extendOpens_of_mem U f ⟨y, hy⟩

omit [IsManifold I ∞ M] in
theorem contMDiff_extendOpens (U : TopologicalSpace.Opens M) {f : U → U}
    (hf : ContMDiff I I ∞ f) {K : Set U} (hK : IsCompact K) (hfix : ∀ x, x ∉ K → f x = x) :
    ContMDiff I I ∞ (extendOpens U f) := by
  intro y
  by_cases hy : y ∈ U
  · have h : ContMDiffAt I I ∞ (fun x : U => extendOpens U f x) ⟨y, hy⟩ := by
      have he : (fun x : U => extendOpens U f x) = fun x => (f x).val :=
        funext (extendOpens_of_mem U f)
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
      · rw [extendOpens_of_mem' U f hzU, hfix ⟨z, hzU⟩ (fun h => hz ⟨_, h, rfl⟩)]
        rfl
      · exact extendOpens_of_not_mem U f hzU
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
    · rw [extendOpens_of_mem' U _ hy, extendOpens_of_mem U Ψ.symm (Ψ ⟨y, hy⟩),
        Ψ.symm_apply_apply]
    · rw [extendOpens_of_not_mem U _ hy, extendOpens_of_not_mem U _ hy]
  have hright : ∀ y, extendOpens U Ψ (extendOpens U Ψ.symm y) = y := by
    intro y
    by_cases hy : y ∈ U
    · rw [extendOpens_of_mem' U _ hy, extendOpens_of_mem U Ψ (Ψ.symm ⟨y, hy⟩),
        Ψ.apply_symm_apply]
    · rw [extendOpens_of_not_mem U _ hy, extendOpens_of_not_mem U _ hy]
  refine ⟨{ toFun := extendOpens U Ψ
            invFun := extendOpens U Ψ.symm
            left_inv := hleft
            right_inv := hright
            contMDiff_toFun := contMDiff_extendOpens U Ψ.contMDiff hK hfix
            contMDiff_invFun := contMDiff_extendOpens U Ψ.symm.contMDiff hK hfix' },
    fun x => extendOpens_of_mem U Ψ x, fun y hy => ?_⟩
  change extendOpens U Ψ y = y
  by_cases hyU : y ∈ U
  · rw [extendOpens_of_mem' U _ hyU, hfix ⟨y, hyU⟩ (fun h => hy ⟨_, h, rfl⟩)]
  · exact extendOpens_of_not_mem U _ hyU

end Extend

theorem isConnected_normAnnulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrank : 1 < Module.rank ℝ E) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsConnected (ball (0 : E) b \ closedBall (0 : E) a) := by
  have hsphere : IsConnected (sphere (0 : E) 1) :=
    (isPathConnected_sphere hrank 0 zero_le_one).isConnected
  have hIoo : IsConnected (Ioo a b) := isConnected_Ioo hab
  have heq : (fun p : E × ℝ => p.2 • p.1) '' (sphere (0 : E) 1 ×ˢ Ioo a b) =
      ball (0 : E) b \ closedBall (0 : E) a := by
    ext y
    constructor
    · rintro ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
      have hv1 : ‖v‖ = 1 := by simpa [mem_sphere_iff_norm] using hv
      have ht0 : 0 < t := lt_trans ha ht.1
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hv1, mul_one]
        exact ht.2
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hv1,
          mul_one]
        exact not_le.mpr ht.1
    · intro hy
      have hd1 : dist y 0 < b := mem_ball.mp hy.1
      have hd2 : a < dist y 0 := by
        have := hy.2
        rw [mem_closedBall] at this
        exact not_le.mp this
      rw [dist_zero_right] at hd1 hd2
      have hpos : 0 < ‖y‖ := lt_trans ha hd2
      refine ⟨(‖y‖⁻¹ • y, ‖y‖), ⟨?_, ⟨hd2, hd1⟩⟩, ?_⟩
      · rw [mem_sphere_iff_norm]
        simp only [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
      · simp only [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [← heq]
  exact (hsphere.prod hIoo).image _ (by fun_prop)

section Complement

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E3 H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem exists_ball_subset_source (c : PartialDiffeomorph (𝓡 3) I E3 M ∞)
    (hc : closedBall 0 2 ⊆ c.source) : ∃ ε > (0 : ℝ), ball (0 : E3) (2 + ε) ⊆ c.source := by
  obtain ⟨δ, hδ, hδs⟩ := (isCompact_closedBall (0 : E3) 2).exists_cthickening_subset_open
    c.open_source hc
  refine ⟨δ, hδ, fun x hx => hδs ?_⟩
  rw [cthickening_closedBall hδ.le (by norm_num), add_comm]
  exact ball_subset_closedBall hx

theorem connectedSpace_compl_ballImage [ConnectedSpace M] [T2Space M]
    (c : PartialDiffeomorph (𝓡 3) I E3 M ∞) (hc : closedBall 0 2 ⊆ c.source) :
    ConnectedSpace ((c '' closedBall 0 2)ᶜ : Set M) := by
  exact DifferentialGeometry.Topology.Manifold.connectedSpace_compl_closedBall_image
    (n := 3) (by norm_num) c hc

end Complement

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
