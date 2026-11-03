module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import DifferentialGeometry.Topology.Covering.Smooth
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}

private theorem isLocalDiffeomorph_exp (n : WithTop ℕ∞) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n Complex.exp := by
  intro z
  let s : Set ℂ := {w | (w - z).im ∈ Ioo (-Real.pi) Real.pi}
  let t : Set ℂ := {w | w / Complex.exp z ∈ Complex.slitPlane}
  have hs : IsOpen s := by
    dsimp only [s]
    exact isOpen_Ioo.preimage (by fun_prop : Continuous fun w : ℂ => (w - z).im)
  have ht : IsOpen t := by
    dsimp only [t]
    exact Complex.isOpen_slitPlane.preimage
      (by fun_prop : Continuous fun w : ℂ => w / Complex.exp z)
  refine ⟨{
    toPartialEquiv := {
      toFun := Complex.exp
      invFun := fun w => z + Complex.log (w / Complex.exp z)
      source := s
      target := t
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
    }
    open_source := hs
    open_target := ht
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }, ?_, ?_⟩
  · intro w hw
    dsimp only [s, t] at hw ⊢
    have hw' : (w - z).im ∈ Ioo (-Real.pi) Real.pi := hw
    have hmem : Complex.exp (w - z) ∈ Complex.slitPlane := by
      rw [Complex.exp_mem_slitPlane]
      have hmod : toIocMod Real.two_pi_pos (-Real.pi) (w - z).im = (w - z).im :=
        (toIocMod_eq_self Real.two_pi_pos).mpr
          ⟨hw'.1, by simpa [two_mul] using hw'.2.le⟩
      rw [hmod]
      exact hw'.2.ne
    change Complex.exp w / Complex.exp z ∈ Complex.slitPlane
    rwa [← Complex.exp_sub]
  · intro w hw
    dsimp only [s, t] at hw ⊢
    have hq : w / Complex.exp z ∈ Complex.slitPlane := hw
    have harg : (w / Complex.exp z).arg < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi (w / Complex.exp z)) (Complex.slitPlane_arg_ne_pi hq)
    constructor
    · simpa only [add_sub_cancel_left, Complex.log_im] using
        Complex.neg_pi_lt_log_im (w / Complex.exp z)
    · simpa only [add_sub_cancel_left, Complex.log_im] using harg
  · intro w hw
    dsimp only [s] at hw
    rw [← Complex.exp_sub]
    rw [Complex.log_exp hw.1 hw.2.le]
    ring
  · intro w hw
    dsimp only [t] at hw
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hw)]
    field_simp [Complex.exp_ne_zero z]
  · exact ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).contMDiff.contMDiffOn
  · intro w hw
    dsimp only [t] at hw
    have hlog : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n Complex.log
        (w / Complex.exp z) :=
      (Complex.contDiffAt_log hw (n := n)).restrict_scalars ℝ |>.contMDiffAt
    have hdiv : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n
        (fun w : ℂ => w / Complex.exp z) w :=
      ((contDiffAt_id (𝕜 := ℝ) (x := w)).div_const (Complex.exp z)).contMDiffAt
    exact (contMDiffAt_const.add (hlog.comp w hdiv)).contMDiffWithinAt
  · change (z - z).im ∈ Ioo (-Real.pi) Real.pi
    rw [sub_self, Complex.zero_im]
    exact ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩
  · intro w hw
    rfl

theorem contMDiff_logarithm_of_continuous {f g : M → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) n f) (hg : Continuous g)
    (hexp : ∀ x, Complex.exp (g x) = f x) : ContMDiff I 𝓘(ℝ, ℂ) n g := by
  exact contMDiff_of_continuous_of_comp_isLocalDiffeomorph
    (isLocalDiffeomorph_exp n) hg (by simpa only [Function.comp_def, hexp] using hf)

theorem exists_contMDiff_logarithm [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    {f : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) n f) (hne : ∀ x, f x ≠ 0)
    (x₀ : M) (z₀ : ℂ) (hz₀ : Complex.exp z₀ = f x₀) :
    ∃ g : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) n g ∧ g x₀ = z₀ ∧
      ∀ x, Complex.exp (g x) = f x := by
  let F : C(M, {z : ℂ // z ≠ 0}) :=
    ⟨fun x ↦ ⟨f x, hne x⟩, hf.continuous.subtype_mk _⟩
  obtain ⟨g, ⟨hg₀, hg⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F x₀ z₀ (Subtype.ext hz₀)
  have he (x : M) : Complex.exp (g x) = f x :=
    congrArg Subtype.val (congrFun hg x)
  exact ⟨g, contMDiff_logarithm_of_continuous hf g.continuous he, hg₀, he⟩

end DifferentialGeometry.Topology.Manifold
