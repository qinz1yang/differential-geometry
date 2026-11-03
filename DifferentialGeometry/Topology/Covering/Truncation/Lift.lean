module

public import Mathlib.Topology.Path
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.Subpath

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Topology
namespace UniversalCover

open Set unitInterval

lemma uc_trans_truncate_class
    {X : Type*} [TopologicalSpace X] {a b : X} (γ : _root_.Path a b)
    {s₀ s : ℝ} (h0 : (0 : ℝ) ≤ s₀) (h0s : s₀ ≤ s) (hs1 : s ≤ 1) :
    (_root_.Path.Homotopic.Quotient.mk
        (γ.truncateOfLE (le_trans h0 h0s)) :
      _root_.Path.Homotopic.Quotient (γ.extend 0) (γ.extend s))
      = _root_.Path.Homotopic.Quotient.mk
          ((γ.truncateOfLE h0).trans (γ.truncateOfLE h0s)) := by
  set p : _root_.Path (γ.extend 0) (γ.extend s) :=
      γ.truncateOfLE (le_trans h0 h0s) with hp_def
  set q : _root_.Path (γ.extend 0) (γ.extend s) :=
      (γ.truncateOfLE h0).trans (γ.truncateOfLE h0s) with hq_def
  have h_0_s : (0 : ℝ) ≤ s := le_trans h0 h0s
  refine _root_.Quotient.sound ?_
  let rhsIdx : I → ℝ := fun t =>
      if (t : ℝ) ≤ 1 / 2 then min (2 * (t : ℝ)) s₀
      else min (max (2 * (t : ℝ) - 1) s₀) s
  let lhsIdx : I → ℝ := fun t => min (t : ℝ) s
  have hcont_rhsIdx : Continuous rhsIdx := by
    refine Continuous.if_le
      (f' := fun t : I => min (2 * (t : ℝ)) s₀)
      (g' := fun t : I => min (max (2 * (t : ℝ) - 1) s₀) s)
      (f := fun t : I => (t : ℝ))
      (g := fun _ : I => (1 / 2 : ℝ))
      ?hf' ?hg' continuous_subtype_val continuous_const ?heq
    case hf' =>
      exact (continuous_const.mul continuous_subtype_val).min continuous_const
    case hg' =>
      exact (((continuous_const.mul continuous_subtype_val).sub continuous_const).max
        continuous_const).min continuous_const
    case heq =>
      intro t ht
      have ht' : (t : ℝ) = 1 / 2 := ht
      change min (2 * (t : ℝ)) s₀ = min (max (2 * (t : ℝ) - 1) s₀) s
      have hone : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      have hsub : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
      rw [ht', hsub, hone, min_eq_right (h0s.trans hs1), max_eq_right h0, min_eq_left h0s]
  have hcont_lhsIdx : Continuous lhsIdx :=
    continuous_subtype_val.min continuous_const
  have hp_apply : ∀ t : I, p t = γ.extend (lhsIdx t) := by
    intro t
    change (γ.truncate 0 s) t = _
    change γ.extend (min (max (t : ℝ) 0) s) = γ.extend (min (t : ℝ) s)
    rw [max_eq_left t.2.1]
  have hq_apply : ∀ t : I, q t = γ.extend (rhsIdx t) := by
    intro t
    change ((γ.truncateOfLE h0).trans (γ.truncateOfLE h0s)) t = _
    rw [_root_.Path.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dite_eq_left ht]
      have h2t_nn : (0 : ℝ) ≤ 2 * (t : ℝ) :=
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) t.2.1
      change (γ.truncate 0 s₀) _ = _
      change γ.extend (min (max (2 * (t : ℝ)) 0) s₀) = γ.extend (rhsIdx t)
      rw [max_eq_left h2t_nn]
      simp only [rhsIdx, ite_eq_left ht]
    · rw [dite_eq_right ht]
      change (γ.truncate s₀ s) _ = _
      change γ.extend (min (max (2 * (t : ℝ) - 1) s₀) s) = γ.extend (rhsIdx t)
      simp only [rhsIdx, ite_eq_right ht]
  refine ⟨{
    toFun := fun ut => γ.extend
      ((1 - (ut.1 : ℝ)) * lhsIdx ut.2 + (ut.1 : ℝ) * rhsIdx ut.2)
    continuous_toFun := ?cont
    map_zero_left := ?mz
    map_one_left := ?mo
    prop' := ?prop }⟩
  case cont =>
    refine γ.continuous_extend.comp ?_
    refine ((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).mul
        (hcont_lhsIdx.comp continuous_snd)).add ?_
    exact (continuous_subtype_val.comp continuous_fst).mul
      (hcont_rhsIdx.comp continuous_snd)
  case mz =>
    intro t
    dsimp only
    rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    change γ.extend (lhsIdx t) = p t
    exact (hp_apply t).symm
  case mo =>
    intro t
    dsimp only
    rw [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    change γ.extend (rhsIdx t) = q t
    exact (hq_apply t).symm
  case prop =>
    intro u t htmem
    rcases htmem with ht0 | ht1
    · subst ht0
      change γ.extend ((1 - (u : ℝ)) * lhsIdx 0 + (u : ℝ) * rhsIdx 0)
        = p.toContinuousMap 0
      have hl0 : lhsIdx 0 = 0 := by
        simp only [lhsIdx, Icc.coe_zero, min_eq_left h_0_s]
      have hr0 : rhsIdx 0 = 0 := by
        simp only [rhsIdx, Icc.coe_zero, ite_eq_left (by norm_num : (0:ℝ) ≤ 1/2),
          mul_zero, min_eq_left h0]
      rw [hl0, hr0]
      simp only [mul_zero, add_zero]
      change γ.extend 0 = p 0
      rw [p.source]
    · rw [Set.mem_singleton_iff] at ht1
      subst ht1
      change γ.extend ((1 - (u : ℝ)) * lhsIdx 1 + (u : ℝ) * rhsIdx 1)
        = p.toContinuousMap 1
      have hl1 : lhsIdx 1 = s := by
        simp only [lhsIdx, Icc.coe_one, min_eq_right hs1]
      have hr1 : rhsIdx 1 = s := by
        have h_one : (2 : ℝ) * 1 - 1 = 1 := by norm_num
        simp only [rhsIdx, Icc.coe_one, ite_eq_right (by norm_num : ¬(1:ℝ) ≤ 1/2),
          h_one, max_eq_left (h0s.trans hs1), min_eq_right hs1]
      rw [hl1, hr1]
      have hadd : (1 - (u : ℝ)) * s + (u : ℝ) * s = s := by
        rw [← add_mul, sub_add_cancel, one_mul]
      rw [hadd]
      change γ.extend s = p 1
      rw [p.target]

end UniversalCover
end Topology
end Riemannian
end Geometry
end DifferentialGeometry
