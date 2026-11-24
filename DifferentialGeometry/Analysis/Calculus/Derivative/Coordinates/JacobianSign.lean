module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Module.Convex
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Nontrivial.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem det_fderiv_ne_zero_of_partialDiffeomorph
    (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) {x : E} (hx : x ∈ e.source) :
    (fderiv ℝ e x).toLinearMap.det ≠ 0 := by
  let A := fderiv ℝ e x
  let B := fderiv ℝ e.symm (e x)
  have hA : HasFDerivAt e A x :=
    ((e.contMDiffOn.contDiffOn.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
  have hB : HasFDerivAt e.symm B (e x) :=
    ((e.symm.contMDiffOn.contDiffOn.contDiffAt
      (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)).hasFDerivAt
  have heq : (e.symm ∘ e) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E :=
    ((hB.comp x hA).congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id x)
  have hprod : B.toLinearMap.det * A.toLinearMap.det = 1 := by
    rw [← LinearMap.det_comp]
    change (B.comp A).toLinearMap.det = 1
    rw [hBA]
    simp
  intro h
  change A.toLinearMap.det = 0 at h
  rw [h, mul_zero] at hprod
  exact zero_ne_one hprod

theorem det_fderiv_pos_iff_of_preconnected
    (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
    (hconn : IsPreconnected e.source) {x y : E} (hx : x ∈ e.source) (hy : y ∈ e.source) :
    0 < (fderiv ℝ e x).toLinearMap.det ↔ 0 < (fderiv ℝ e y).toLinearMap.det := by
  have hc : ContinuousOn (fun z ↦ (fderiv ℝ e z).toLinearMap.det) e.source :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (e.contMDiffOn.contDiffOn.continuousOn_fderiv_of_isOpen e.open_source (by simp))
  have hprop (a b : E) (ha : a ∈ e.source) (hb : b ∈ e.source)
      (hpos : 0 < (fderiv ℝ e a).toLinearMap.det) :
      0 < (fderiv ℝ e b).toLinearMap.det := by
    by_contra hn
    obtain ⟨z, hz, hzero⟩ := hconn.intermediate_value hb ha hc
      (show (0 : ℝ) ∈ Icc (fderiv ℝ e b).toLinearMap.det (fderiv ℝ e a).toLinearMap.det from
        ⟨le_of_not_gt hn, hpos.le⟩)
    exact det_fderiv_ne_zero_of_partialDiffeomorph e hz hzero
  exact ⟨hprop x y hx hy, hprop y x hy hx⟩

end DifferentialGeometry.Analysis

namespace Diffeomorph

theorem det_fderiv_pos_of_eqOn_compl_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E ≃ₘ[ℝ] E) {K : Set E} (hK : IsCompact K)
    (hfix : EqOn F id Kᶜ) (x : E) :
    0 < (fderiv ℝ F x).toLinearMap.det := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    let _ := h
    rw [LinearMap.det_eq_one_of_subsingleton]
    exact zero_lt_one
  | inr h =>
    let _ := h
    obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hK.ne_univ
    have hnear : (F : E → E) =ᶠ[𝓝 y] id :=
      Filter.Eventually.mono (hK.isClosed.isOpen_compl.mem_nhds hy) hfix
    have hypos : 0 < (fderiv ℝ F y).toLinearMap.det := by
      rw [hnear.fderiv_eq, fderiv_id]
      simp
    exact (DifferentialGeometry.Analysis.det_fderiv_pos_iff_of_preconnected F.toPartialDiffeomorph
      isPreconnected_univ (mem_univ y) (mem_univ x)).mp hypos

end Diffeomorph

end

section LinearSquare

noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem det_pos_iff_of_coordinate_linear_square
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F ≃L[ℝ] E) (c : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞)
    (hc : IsPreconnected c.source) {a b : E} (ha : a ∈ c.source) (hb : b ∈ c.source)
    (A : F →L[ℝ] F) (B : E →L[ℝ] E)
    (hsquare : A.comp (fderiv ℝ c a) = (fderiv ℝ c b).comp B) :
    0 < A.toLinearMap.det ↔ 0 < B.toLinearMap.det := by
  let C := c.trans L.toDiffeomorph.toPartialDiffeomorph
  have hCs : C.source = c.source := by
    ext x
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_univ _⟩⟩
  have hCder (x : E) (hx : x ∈ c.source) :
      fderiv ℝ C x = (L : F →L[ℝ] E).comp (fderiv ℝ c x) :=
    (L.hasFDerivAt.comp x (((c.contMDiffOn.contDiffOn.contDiffAt
      (c.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)).fderiv
  let M := (L : F →L[ℝ] E).comp (A.comp (L.symm : E →L[ℝ] F))
  have hM : M.toLinearMap.det = A.toLinearMap.det :=
    LinearMap.det_conj A.toLinearMap L.toLinearEquiv
  have hcomp : M.comp (fderiv ℝ C a) = (fderiv ℝ C b).comp B := by
    rw [hCder a ha, hCder b hb]
    ext x
    change L (A (L.symm (L (fderiv ℝ c a x)))) = L (fderiv ℝ c b (B x))
    rw [L.symm_apply_apply]
    exact congrArg L (congrArg (fun K : E →L[ℝ] F ↦ K x) hsquare)
  have hprod : M.toLinearMap.det * (fderiv ℝ C a).toLinearMap.det =
      (fderiv ℝ C b).toLinearMap.det * B.toLinearMap.det := by
    rw [← LinearMap.det_comp, ← LinearMap.det_comp]
    exact congrArg (fun K : E →L[ℝ] E ↦ K.toLinearMap.det) hcomp
  have hsign := det_fderiv_pos_iff_of_preconnected C (hCs ▸ hc) (hCs ▸ ha) (hCs ▸ hb)
  have hnza := det_fderiv_ne_zero_of_partialDiffeomorph C (hCs ▸ ha)
  have hnzb := det_fderiv_ne_zero_of_partialDiffeomorph C (hCs ▸ hb)
  have hpos : 0 < (fderiv ℝ C a).toLinearMap.det * (fderiv ℝ C b).toLinearMap.det := by
    rcases lt_or_gt_of_ne hnza with hn | hp
    · exact mul_pos_of_neg_of_neg hn
        (lt_of_le_of_ne (le_of_not_gt (fun h ↦ (not_lt_of_gt hn) (hsign.mpr h))) hnzb)
    · exact mul_pos hp (hsign.mp hp)
  have hsq : 0 < (fderiv ℝ C a).toLinearMap.det * (fderiv ℝ C a).toLinearMap.det :=
    mul_self_pos.mpr hnza
  have heq : M.toLinearMap.det * ((fderiv ℝ C a).toLinearMap.det * (fderiv ℝ C a).toLinearMap.det) =
      B.toLinearMap.det * ((fderiv ℝ C a).toLinearMap.det * (fderiv ℝ C b).toLinearMap.det) := by
    nlinarith [congrArg (fun r : ℝ ↦ r * (fderiv ℝ C a).toLinearMap.det) hprod]
  have hi := congrArg (fun r : ℝ ↦ 0 < r) heq
  rw [mul_pos_iff_of_pos_right hsq, mul_pos_iff_of_pos_right hpos, hM] at hi
  exact Iff.of_eq hi

end DifferentialGeometry.Analysis
end
end LinearSquare

section JacobianCoordinates

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem det_fderiv_pos_iff_of_coordinate_conjugacy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
    (hc : IsPreconnected c.source) (f g : E → E) {a : E}
    (ha : a ∈ c.source) (hga : g a ∈ c.source)
    (hf : DifferentiableAt ℝ f (c a)) (hg : DifferentiableAt ℝ g a)
    (heq : f ∘ c =ᶠ[𝓝 a] c ∘ g) :
    0 < (fderiv ℝ f (c a)).toLinearMap.det ↔ 0 < (fderiv ℝ g a).toLinearMap.det := by
  have hca := ((c.contMDiffOn.contDiffOn.contDiffAt
    (c.open_source.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have hcga := ((c.contMDiffOn.contDiffOn.contDiffAt
    (c.open_source.mem_nhds hga)).differentiableAt (by simp)).hasFDerivAt
  have hder := ((hf.hasFDerivAt.comp a hca).congr_of_eventuallyEq heq.symm).unique
    (hcga.comp a hg.hasFDerivAt)
  have hprod : (fderiv ℝ f (c a)).toLinearMap.det * (fderiv ℝ c a).toLinearMap.det =
      (fderiv ℝ c (g a)).toLinearMap.det * (fderiv ℝ g a).toLinearMap.det := by
    rw [← LinearMap.det_comp, ← LinearMap.det_comp]
    exact congrArg (fun L : E →L[ℝ] E ↦ L.toLinearMap.det) hder
  have hsign := det_fderiv_pos_iff_of_preconnected c hc ha hga
  have hnza := det_fderiv_ne_zero_of_partialDiffeomorph c ha
  have hnzb := det_fderiv_ne_zero_of_partialDiffeomorph c hga
  rcases lt_or_gt_of_ne hnza with hneg | hpos
  · have hnegb : (fderiv ℝ c (g a)).toLinearMap.det < 0 :=
      lt_of_le_of_ne (le_of_not_gt (fun hb ↦ (not_lt_of_gt hneg) (hsign.mpr hb))) hnzb
    constructor
    · intro h
      by_contra hh
      have hleft := mul_neg_of_pos_of_neg h hneg
      have hright := mul_nonneg_of_nonpos_of_nonpos hnegb.le (le_of_not_gt hh)
      linarith
    · intro h
      by_contra hh
      have hleft := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hh) hneg.le
      have hright := mul_neg_of_neg_of_pos hnegb h
      linarith
  · have hposb := hsign.mp hpos
    constructor
    · intro h
      by_contra hh
      have hleft := mul_pos h hpos
      have hright := mul_nonpos_of_nonneg_of_nonpos hposb.le (le_of_not_gt hh)
      linarith
    · intro h
      by_contra hh
      have hleft := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) hpos.le
      have hright := mul_pos hposb h
      linarith

theorem det_fderiv_pos_iff_of_equivalent_coordinates
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F ≃L[ℝ] E) (c : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞)
    (hc : IsPreconnected c.source) (f : F → F) (g : E → E) {a : E}
    (ha : a ∈ c.source) (hga : g a ∈ c.source)
    (hf : DifferentiableAt ℝ f (c a)) (hg : DifferentiableAt ℝ g a)
    (heq : f ∘ c =ᶠ[𝓝 a] c ∘ g) :
    0 < (fderiv ℝ f (c a)).toLinearMap.det ↔ 0 < (fderiv ℝ g a).toLinearMap.det := by
  let C := c.trans L.toDiffeomorph.toPartialDiffeomorph
  have hCs : C.source = c.source := by
    ext x
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_univ _⟩⟩
  let H : E → E := fun x ↦ L (f (L.symm x))
  have hLin : L.symm (C a) = c a := L.symm_apply_apply _
  have hf' : HasFDerivAt f (fderiv ℝ f (c a)) (L.symm (C a)) := by
    rw [hLin]
    exact hf.hasFDerivAt
  have hH : HasFDerivAt H ((L : F →L[ℝ] E).comp
      ((fderiv ℝ f (c a)).comp (L.symm : E →L[ℝ] F))) (C a) :=
    L.hasFDerivAt.comp (C a) (hf'.comp (C a) L.symm.hasFDerivAt)
  have hcomm : H ∘ C =ᶠ[𝓝 a] C ∘ g := by
    filter_upwards [heq] with x hx
    change L (f (L.symm (L (c x)))) = L (c (g x))
    rw [L.symm_apply_apply]
    exact congrArg L hx
  have hi := det_fderiv_pos_iff_of_coordinate_conjugacy C (hCs ▸ hc) H g
    (hCs ▸ ha) (hCs ▸ hga) hH.differentiableAt hg hcomm
  rw [hH.fderiv] at hi
  change 0 < ((L.toLinearEquiv : F →ₗ[ℝ] E).comp
    ((fderiv ℝ f (c a)).toLinearMap.comp (L.symm.toLinearEquiv : E →ₗ[ℝ] F))).det ↔ _ at hi
  have hdet := LinearMap.det_conj (fderiv ℝ f (c a)).toLinearMap L.toLinearEquiv
  change ((L.toLinearEquiv : F →ₗ[ℝ] E).comp
    ((fderiv ℝ f (c a)).toLinearMap.comp (L.symm.toLinearEquiv : E →ₗ[ℝ] F))).det = _ at hdet
  rw [hdet] at hi
  exact hi

end DifferentialGeometry.Analysis
end
end JacobianCoordinates

section JacobianWithinSign

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem det_fderivWithin_ne_zero_of_inverse
    {S T : Set E} (hS : UniqueDiffOn ℝ S)
    (f g : E → E) (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g T)
    (hmap : MapsTo f S T) (hleft : ∀ x ∈ S, g (f x) = x) {x : E} (hx : x ∈ S) :
    (fderivWithin ℝ f S x).toLinearMap.det ≠ 0 := by
  let A := fderivWithin ℝ f S x
  let B := fderivWithin ℝ g T (f x)
  have hA : HasFDerivWithinAt f A S x :=
    (hf.differentiableOn (by simp) x hx).hasFDerivWithinAt
  have hB : HasFDerivWithinAt g B T (f x) :=
    (hg.differentiableOn (by simp) (f x) (hmap hx)).hasFDerivWithinAt
  have heq : (id : E → E) =ᶠ[𝓝[S] x] g ∘ f := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hleft y hy).symm
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E :=
    (hS x hx).eq ((hB.comp x hA hmap).congr_of_eventuallyEq heq (hleft x hx).symm)
      (hasFDerivAt_id x).hasFDerivWithinAt
  have hprod : B.toLinearMap.det * A.toLinearMap.det = 1 := by
    rw [← LinearMap.det_comp]
    change (B.comp A).toLinearMap.det = 1
    rw [hBA]
    simp
  intro h
  change A.toLinearMap.det = 0 at h
  rw [h, mul_zero] at hprod
  exact zero_ne_one hprod

theorem det_fderivWithin_pos_iff_of_inverse
    {S T : Set E} (hS : UniqueDiffOn ℝ S) (hconn : IsPreconnected S)
    (f g : E → E) (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g T)
    (hmap : MapsTo f S T) (hleft : ∀ x ∈ S, g (f x) = x)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    0 < (fderivWithin ℝ f S x).toLinearMap.det ↔
      0 < (fderivWithin ℝ f S y).toLinearMap.det := by
  have hc : ContinuousOn (fun z ↦ (fderivWithin ℝ f S z).toLinearMap.det) S :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (hf.continuousOn_fderivWithin hS (by simp))
  have hprop (a b : E) (ha : a ∈ S) (hb : b ∈ S)
      (hp : 0 < (fderivWithin ℝ f S a).toLinearMap.det) :
      0 < (fderivWithin ℝ f S b).toLinearMap.det := by
    by_contra hn
    obtain ⟨z, hz, hzero⟩ := hconn.intermediate_value hb ha hc
      (show (0 : ℝ) ∈ Icc (fderivWithin ℝ f S b).toLinearMap.det
        (fderivWithin ℝ f S a).toLinearMap.det from ⟨le_of_not_gt hn, hp.le⟩)
    exact det_fderivWithin_ne_zero_of_inverse hS f g hf hg hmap hleft hz hzero
  exact ⟨hprop x y hx hy, hprop y x hy hx⟩

end DifferentialGeometry.Analysis
end
end JacobianWithinSign
