module

public import DifferentialGeometry.Topology.Manifold.SphereDirection
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1StandardGeometry
public import DifferentialGeometry.Topology.Manifold.CollarStretch
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NeckBox
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section
section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold Manifold
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

open DifferentialGeometry.Topology.Manifold
  (collarStretch collarStretchIso collarStretchIso_symm_le)

def compress (l : ℝ) {a : ℝ} (ha : 0 ≤ a) (τ : ℝ) : ℝ :=
  -l * (collarStretchIso ha).symm (-τ / l)

def compressInv (l a : ℝ) (t : ℝ) : ℝ :=
  -l * collarStretch a (-t / l)

variable {l a : ℝ}

theorem compressInv_compress (hl : 0 < l) (ha : 0 ≤ a) (τ : ℝ) :
    compressInv l a (compress l ha τ) = τ := by
  have h : -(-l * (collarStretchIso ha).symm (-τ / l)) / l = (collarStretchIso ha).symm (-τ / l) := by
    field_simp
  rw [compressInv, compress, h, ← DifferentialGeometry.Topology.Manifold.collarStretchIso_apply ha,
    OrderIso.apply_symm_apply]
  field_simp

theorem compress_compressInv (hl : 0 < l) (ha : 0 ≤ a) (t : ℝ) :
    compress l ha (compressInv l a t) = t := by
  have h : -(-l * collarStretch a (-t / l)) / l = collarStretch a (-t / l) := by
    field_simp
  rw [compress, compressInv, h, ← DifferentialGeometry.Topology.Manifold.collarStretchIso_apply ha,
    OrderIso.symm_apply_apply]
  field_simp

theorem contDiff_compress (ha : 0 ≤ a) : ContDiff ℝ ∞ (compress l ha) :=
  contDiff_const.mul ((DifferentialGeometry.Topology.Manifold.contDiff_collarStretchIso_symm ha).comp
    (contDiff_id.neg.div_const l))

theorem contDiff_compressInv : ContDiff ℝ ∞ (compressInv l a) :=
  contDiff_const.mul ((DifferentialGeometry.Topology.Manifold.contDiff_collarStretch a).comp
    (contDiff_id.neg.div_const l))

theorem compress_of_nonneg (hl : 0 < l) (ha : 0 ≤ a) {τ : ℝ} (hτ : 0 ≤ τ) :
    compress l ha τ = τ := by
  have hu : -τ / l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le
  have hG : (collarStretchIso ha) (-τ / l) = -τ / l :=
    DifferentialGeometry.Topology.Manifold.collarStretch_of_nonpos a hu
  have h : (collarStretchIso ha).symm (-τ / l) = -τ / l := by
    conv_lhs => rw [← hG]
    exact OrderIso.symm_apply_apply _ _
  rw [compress, h]
  field_simp

theorem le_compress (hl : 0 < l) (ha : 0 ≤ a) (τ : ℝ) : τ ≤ compress l ha τ := by
  have h := collarStretchIso_symm_le ha (-τ / l)
  have h' : -l * (-τ / l) ≤ -l * (collarStretchIso ha).symm (-τ / l) :=
    mul_le_mul_of_nonpos_left h (by linarith)
  have he : -l * (-τ / l) = τ := by field_simp
  rw [compress]
  linarith

theorem compress_nonpos (hl : 0 < l) (ha : 0 ≤ a) {τ : ℝ} (hτ : τ ≤ 0) :
    compress l ha τ ≤ 0 := by
  have hu : 0 ≤ -τ / l := div_nonneg (by linarith) hl.le
  have h := DifferentialGeometry.Topology.Manifold.collarStretchIso_symm_nonneg ha hu
  rw [compress]
  nlinarith

theorem compress_eq_add (hl : 0 < l) (ha : 0 ≤ a) {τ : ℝ} (hτ : τ ≤ -l * (1 / 2 + a)) :
    compress l ha τ = τ + l * a := by
  have hu : 1 / 2 + a ≤ -τ / l := by
    rw [le_div_iff₀ hl]
    linarith
  have hG : (collarStretchIso ha) (-τ / l - a) = -τ / l := by
    rw [DifferentialGeometry.Topology.Manifold.collarStretchIso_apply,
      DifferentialGeometry.Topology.Manifold.collarStretch_of_half_le a (by linarith)]
    ring
  have h : (collarStretchIso ha).symm (-τ / l) = -τ / l - a := by
    conv_lhs => rw [← hG]
    exact OrderIso.symm_apply_apply _ _
  rw [compress, h]
  field_simp
  ring

theorem hasDerivAt_compressInv (t : ℝ) :
    HasDerivAt (compressInv l a)
      (-l * ((1 + a * (deriv Real.smoothTransition (2 * (-t / l)) * 2)) * (-1 / l))) t := by
  have h1 : HasDerivAt (fun t : ℝ => -t / l) (-1 / l) t := by
    simpa using ((hasDerivAt_id t).neg).div_const l
  have h2 := (DifferentialGeometry.Topology.Manifold.hasDerivAt_collarStretch a (-t / l)).comp t h1
  exact h2.const_mul (-l)

theorem compressInv_deriv_pos (hl : 0 < l) (ha : 0 ≤ a) (t : ℝ) :
    0 < -l * ((1 + a * (deriv Real.smoothTransition (2 * (-t / l)) * 2)) * (-1 / l)) := by
  have h : 0 ≤ deriv Real.smoothTransition (2 * (-t / l)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h' : 0 ≤ a * (deriv Real.smoothTransition (2 * (-t / l)) * 2) :=
    mul_nonneg ha (mul_nonneg h (by norm_num))
  have he : -l * ((1 + a * (deriv Real.smoothTransition (2 * (-t / l)) * 2)) * (-1 / l)) =
      1 + a * (deriv Real.smoothTransition (2 * (-t / l)) * 2) := by
    field_simp
  rw [he]
  linarith

theorem hasDerivAt_compress (hl : 0 < l) (ha : 0 ≤ a) (τ : ℝ) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (compress l ha) d τ := by
  have hd := hasDerivAt_compressInv (l := l) (a := a) (compress l ha τ)
  have hpos := compressInv_deriv_pos hl ha (compress l ha τ)
  refine ⟨_, inv_pos.mpr hpos, ?_⟩
  apply HasDerivAt.of_local_left_inverse (contDiff_compress ha).continuous.continuousAt hd hpos.ne'
  exact Eventually.of_forall fun t => compressInv_compress hl ha t

def neckCompressDiffeo (hl : 0 < l) (ha : 0 ≤ a) :
    (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)⟯ (EuclideanSpace ℝ (Fin 2) × ℝ) where
  toFun q := (q.1, compress l ha q.2)
  invFun q := (q.1, compressInv l a q.2)
  left_inv q := by simp [compressInv_compress hl ha]
  right_inv q := by simp [compress_compressInv hl ha]
  contMDiff_toFun := (contDiff_fst.prodMk ((contDiff_compress ha).comp contDiff_snd)).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (contDiff_compressInv.comp contDiff_snd)).contMDiff

def neckCompress {M H' : Type*} [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
    (N : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) I (EuclideanSpace ℝ (Fin 2) × ℝ) M ∞)
    (hl : 0 < l) (ha : 0 ≤ a) :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) I (EuclideanSpace ℝ (Fin 2) × ℝ) M ∞ :=
  (neckCompressDiffeo hl ha).toPartialDiffeomorph.trans N

section neckCompress

variable {M H' : Type*} [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  (N : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) I (EuclideanSpace ℝ (Fin 2) × ℝ) M ∞)
  (hl : 0 < l) (ha : 0 ≤ a)

theorem neckCompress_apply (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    neckCompress N hl ha q = N (q.1, compress l ha q.2) := by
  rw [neckCompress]
  rfl

omit N ha in
theorem mem_neckCompress_source {N : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) I
      (EuclideanSpace ℝ (Fin 2) × ℝ) M ∞} {ha : 0 ≤ a} {q : EuclideanSpace ℝ (Fin 2) × ℝ} :
    q ∈ (neckCompress N hl ha).source ↔ (q.1, compress l ha q.2) ∈ N.source := by
  change q ∈ univ ∩ _ ↔ _
  simp only [univ_inter, mem_preimage]
  rfl

theorem neckCompress_target_subset : (neckCompress N hl ha).target ⊆ N.target :=
  fun _ hp => hp.1

end neckCompress

theorem compress_mem_Icc (hl : 0 < l) (ha : 0 ≤ a) {τ B : ℝ} (hτ : |τ| ≤ B) :
    |compress l ha τ| ≤ B := by
  rcases le_total 0 τ with h | h
  · rwa [compress_of_nonneg hl ha h]
  · have h1 := le_compress hl ha τ
    have h2 := compress_nonpos hl ha h
    rw [abs_of_nonpos h2]
    rw [abs_of_nonpos h] at hτ
    linarith

theorem neckCompress_mem_closedNeckDomain (hl : 0 < l) (ha : 0 ≤ a) {ε : ℝ}
    {q : EuclideanSpace ℝ (Fin 2) × ℝ} (hq : q ∈ closedNeckDomain ε) :
    (q.1, compress l ha q.2) ∈ closedNeckDomain ε :=
  ⟨hq.1, compress_mem_Icc hl ha hq.2⟩

theorem neckCompress_mem_neckDomain (hl : 0 < l) (ha : 0 ≤ a) {ε : ℝ}
    {q : EuclideanSpace ℝ (Fin 2) × ℝ} (hq : q ∈ neckDomain ε) :
    (q.1, compress l ha q.2) ∈ neckDomain ε := by
  refine ⟨hq.1, ?_⟩
  rcases le_total 0 q.2 with h | h
  · change |compress l ha q.2| < 2 * ε
    rw [compress_of_nonneg hl ha h]
    exact hq.2
  · have h1 := le_compress hl ha q.2
    have h2 := compress_nonpos hl ha h
    have h3 := hq.2
    change |compress l ha q.2| < 2 * ε
    rw [abs_of_nonpos h2]
    rw [abs_of_nonpos h] at h3
    linarith

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
end
end

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold Manifold
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {l a : ℝ}

def radialCompress (l : ℝ) {a : ℝ} (ha : 0 ≤ a) (r : ℝ) : ℝ :=
  1 + compress l ha (r - 1) - l * a * (1 - Real.smoothTransition (8 * r - 1))

theorem radialCompress_of_le (hl : 0 < l) (ha : 0 ≤ a) (hla : l * (1 / 2 + a) ≤ 3 / 4) {r : ℝ}
    (hr : r ≤ 1 / 8) : radialCompress l ha r = r := by
  rw [radialCompress, compress_eq_add hl ha (by nlinarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem radialCompress_of_quarter_le (ha : 0 ≤ a) {r : ℝ} (hr : 1 / 4 ≤ r) :
    radialCompress l ha r = 1 + compress l ha (r - 1) := by
  rw [radialCompress, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem radialCompress_of_one_le (hl : 0 < l) (ha : 0 ≤ a) {r : ℝ} (hr : 1 ≤ r) :
    radialCompress l ha r = r := by
  rw [radialCompress_of_quarter_le ha (by linarith), compress_of_nonneg hl ha (by linarith)]
  ring

theorem contDiff_radialCompress (ha : 0 ≤ a) : ContDiff ℝ ∞ (radialCompress l ha) :=
  ((contDiff_const.add ((contDiff_compress ha).comp (contDiff_id.sub contDiff_const))).sub
    (contDiff_const.mul (contDiff_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))))

theorem hasDerivAt_radialCompress_pos (hl : 0 < l) (ha : 0 ≤ a) (r : ℝ) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (radialCompress l ha) d r := by
  obtain ⟨dc, hdc, hc⟩ := hasDerivAt_compress hl ha (r - 1)
  have h1 : HasDerivAt (fun r : ℝ => compress l ha (r - 1)) dc r := hc.comp_sub_const r 1
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (8 * r - 1)) (8 * r - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have h3 : HasDerivAt (fun r : ℝ => Real.smoothTransition (8 * r - 1))
      (deriv Real.smoothTransition (8 * r - 1) * 8) r := by
    have h4 : HasDerivAt (fun r : ℝ => 8 * r - 1) 8 r := by
      simpa using ((hasDerivAt_id r).const_mul (8 : ℝ)).sub_const 1
    exact h2.comp r h4
  have h5 : HasDerivAt (radialCompress l ha)
      (0 + dc - l * a * (0 - deriv Real.smoothTransition (8 * r - 1) * 8)) r :=
    ((hasDerivAt_const r (1 : ℝ)).add h1).sub ((hasDerivAt_const r (1 : ℝ)).sub h3 |>.const_mul (l * a))
  refine ⟨_, ?_, h5⟩
  have hs : 0 ≤ deriv Real.smoothTransition (8 * r - 1) := Real.smoothTransition.monotone.deriv_nonneg
  have hla : 0 ≤ l * a := mul_nonneg hl.le ha
  nlinarith

theorem strictMono_radialCompress (hl : 0 < l) (ha : 0 ≤ a) : StrictMono (radialCompress l ha) := by
  apply strictMono_of_deriv_pos
  intro r
  obtain ⟨d, hd, hD⟩ := hasDerivAt_radialCompress_pos hl ha r
  rw [hD.deriv]
  exact hd

theorem surjective_radialCompress (hl : 0 < l) (ha : 0 ≤ a) (hla : l * (1 / 2 + a) ≤ 3 / 4) :
    Surjective (radialCompress l ha) := by
  refine (contDiff_radialCompress ha).continuous.surjective ?_ ?_
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    exact (radialCompress_of_one_le hl ha hr).symm
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot (1 / 8)] with r hr
    exact (radialCompress_of_le hl ha hla hr).symm

def radialCompressIso (hl : 0 < l) (ha : 0 ≤ a) (hla : l * (1 / 2 + a) ≤ 3 / 4) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (radialCompress l ha) (strictMono_radialCompress hl ha)
    (surjective_radialCompress hl ha hla)

theorem radialCompressIso_apply (hl : 0 < l) (ha : 0 ≤ a) (hla : l * (1 / 2 + a) ≤ 3 / 4) (r : ℝ) :
    radialCompressIso hl ha hla r = radialCompress l ha r :=
  rfl

theorem contDiff_radialCompressIso_symm (hl : 0 < l) (ha : 0 ≤ a) (hla : l * (1 / 2 + a) ≤ 3 / 4) :
    ContDiff ℝ ∞ (radialCompressIso hl ha hla).symm := by
  apply Homeomorph.contDiff_symm_deriv (radialCompressIso hl ha hla).toHomeomorph
    (f' := deriv (radialCompress l ha))
  · intro r
    obtain ⟨d, hd, hD⟩ := hasDerivAt_radialCompress_pos hl ha r
    rw [hD.deriv]
    exact hd.ne'
  · intro r
    exact ((contDiff_radialCompress ha).differentiable (by simp) r).hasDerivAt
  · exact contDiff_radialCompress ha

theorem radialCompressIso_symm_of_le (hl : 0 < l) (ha : 0 ≤ a) (hla : l * (1 / 2 + a) ≤ 3 / 4)
    {t : ℝ} (ht : t ≤ 1 / 8) : (radialCompressIso hl ha hla).symm t = t := by
  conv_lhs => rw [← radialCompress_of_le hl ha hla ht, ← radialCompressIso_apply hl ha hla]
  exact OrderIso.symm_apply_apply _ _

def radialScaleMap (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x + ((f ‖x‖ - ‖x‖) / ‖x‖) • x

theorem radialScaleMap_eq_smul (f : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    radialScaleMap f x = (f ‖x‖ / ‖x‖) • x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h : x + ((f ‖x‖ - ‖x‖) / ‖x‖) • x = (1 + (f ‖x‖ - ‖x‖) / ‖x‖) • x := by
    rw [add_smul, one_smul]
  rw [radialScaleMap, h]
  congr 1
  field_simp
  ring

theorem radialScaleMap_zero (f : ℝ → ℝ) : radialScaleMap f 0 = 0 := by
  simp [radialScaleMap]

theorem contDiff_radialScaleMap {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {δ : ℝ} (hδ : 0 < δ)
    (hfδ : ∀ r, r < δ → f r = r) : ContDiff ℝ ∞ (radialScaleMap f) := by
  have hs : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => (f ‖x‖ - ‖x‖) / ‖x‖) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < δ
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      rw [hfδ ‖y‖ hy, sub_self, zero_div]
    · have hx0 : x ≠ 0 := by
        intro h
        rw [h, norm_zero] at hx
        exact hx hδ
      have hn : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖) x := contDiffAt_norm ℝ hx0
      exact ((hf.contDiffAt.comp x hn).sub hn).div hn (norm_ne_zero_iff.mpr hx0)
  exact contDiff_id.add (hs.smul contDiff_id)

theorem norm_radialScaleMap {f : ℝ → ℝ} (hf : ∀ r, 0 < r → 0 < f r) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) : ‖radialScaleMap f x‖ = f ‖x‖ := by
  rw [radialScaleMap_eq_smul f hx, norm_smul]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [Real.norm_of_nonneg (div_nonneg (hf _ hn).le hn.le)]
  field_simp

theorem radialScaleMap_radialMap {f g : ℝ → ℝ} (hg : ∀ r, 0 < r → 0 < g r)
    (hfg : ∀ r, 0 < r → f (g r) = r) (x : EuclideanSpace ℝ (Fin 3)) :
    radialScaleMap f (radialScaleMap g x) = x := by
  by_cases hx : x = 0
  · rw [hx, radialScaleMap_zero, radialScaleMap_zero]
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hgx : radialScaleMap g x ≠ 0 := by
      rw [radialScaleMap_eq_smul g hx]
      exact smul_ne_zero (div_pos (hg _ hn) hn).ne' hx
    have hng : ‖radialScaleMap g x‖ = g ‖x‖ := norm_radialScaleMap hg hx
    rw [radialScaleMap_eq_smul f hgx, hng, radialScaleMap_eq_smul g hx, smul_smul, hfg _ hn]
    have hgp := hg _ hn
    rw [show ‖x‖ / g ‖x‖ * (g ‖x‖ / ‖x‖) = 1 by field_simp, one_smul]

theorem radialCompress_pos (hl : 0 < l) (ha : 0 ≤ a) (hla : l * (1 / 2 + a) ≤ 3 / 4) {r : ℝ}
    (hr : 0 < r) : 0 < radialCompress l ha r := by
  have h := strictMono_radialCompress hl ha hr
  rwa [radialCompress_of_le hl ha hla (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h

theorem radialCompressIso_symm_pos (hl : 0 < l) (ha : 0 ≤ a) (hla : l * (1 / 2 + a) ≤ 3 / 4)
    {t : ℝ} (ht : 0 < t) : 0 < (radialCompressIso hl ha hla).symm t := by
  have h := (radialCompressIso hl ha hla).symm.strictMono ht
  rwa [radialCompressIso_symm_of_le hl ha hla (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h

def radialCompressDiffeo (hl : 0 < l) (ha : 0 ≤ a) (hla : l * (1 / 2 + a) ≤ 3 / 4) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := radialScaleMap (radialCompress l ha)
  invFun := radialScaleMap (radialCompressIso hl ha hla).symm
  left_inv x := radialScaleMap_radialMap (fun r hr => radialCompress_pos hl ha hla hr)
    (fun r _ => OrderIso.symm_apply_apply (radialCompressIso hl ha hla) r) x
  right_inv x := radialScaleMap_radialMap (fun r hr => radialCompressIso_symm_pos hl ha hla hr)
    (fun r _ => OrderIso.apply_symm_apply (radialCompressIso hl ha hla) r) x
  contMDiff_toFun := (contDiff_radialScaleMap (contDiff_radialCompress ha) (by norm_num : (0 : ℝ) < 1 / 8)
    (fun r hr => radialCompress_of_le hl ha hla hr.le)).contMDiff
  contMDiff_invFun := (contDiff_radialScaleMap (contDiff_radialCompressIso_symm hl ha hla)
    (by norm_num : (0 : ℝ) < 1 / 8)
    (fun r hr => radialCompressIso_symm_of_le hl ha hla hr.le)).contMDiff

theorem radialCompressDiffeo_apply (hl : 0 < l) (ha : 0 ≤ a) (hla : l * (1 / 2 + a) ≤ 3 / 4)
    (x : EuclideanSpace ℝ (Fin 3)) :
    radialCompressDiffeo hl ha hla x = radialScaleMap (radialCompress l ha) x :=
  rfl

theorem norm_radialCompressDiffeo (hl : 0 < l) (ha : 0 ≤ a) (hla : l * (1 / 2 + a) ≤ 3 / 4)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ‖radialCompressDiffeo hl ha hla x‖ = radialCompress l ha ‖x‖ := by
  rw [radialCompressDiffeo_apply]
  exact norm_radialScaleMap (fun r hr => radialCompress_pos hl ha hla hr) hx

theorem radialCompressDiffeo_image_closedBall (hl : 0 < l) (ha : 0 ≤ a)
    (hla : l * (1 / 2 + a) ≤ 3 / 4) :
    radialCompressDiffeo hl ha hla '' closedBall 0 1 = closedBall 0 1 := by
  have hiff : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖radialCompressDiffeo hl ha hla x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, radialCompressDiffeo_apply, radialScaleMap_zero, norm_zero]
    · rw [norm_radialCompressDiffeo hl ha hla hx]
      conv_lhs => rw [← radialCompress_of_one_le hl ha (le_refl (1 : ℝ))]
      exact (strictMono_radialCompress hl ha).le_iff_le
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.mpr ((hiff x).mpr (mem_closedBall_zero_iff.mp hx))
  · intro hy
    refine ⟨(radialCompressDiffeo hl ha hla).symm y, ?_, by simp⟩
    apply mem_closedBall_zero_iff.mpr
    rw [← hiff, Diffeomorph.apply_symm_apply]
    exact mem_closedBall_zero_iff.mp hy

theorem southCapMap_smul_of_pos {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) {c : ℝ} (hc : 0 < c) :
    southCapMap (c • x) = ((southCapMap x).1, c * ‖x‖ - 1) := by
  rw [southCapMap_apply, southCapMap_apply,
    DifferentialGeometry.Topology.Manifold.sphereDirection_smul_of_pos _ hx hc, norm_smul,
    Real.norm_of_nonneg hc.le]

theorem capMap_radialCompressDiffeo (hl : 0 < l) (ha : 0 ≤ a) (hla : l * (1 / 2 + a) ≤ 3 / 4)
    (b : Bool) {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 / 4 ≤ ‖x‖) :
    capMap b (radialCompressDiffeo hl ha hla x) =
      ((capMap b x).1, compress l ha (capMap b x).2) := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    norm_num at hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hc : 0 < radialCompress l ha ‖x‖ / ‖x‖ := div_pos (radialCompress_pos hl ha hla hn) hn
  have hcx : radialCompress l ha ‖x‖ / ‖x‖ * ‖x‖ - 1 = compress l ha (‖x‖ - 1) := by
    rw [div_mul_cancel₀ _ hn.ne', radialCompress_of_quarter_le ha hx]
    ring
  rw [radialCompressDiffeo_apply, radialScaleMap_eq_smul _ hx0]
  cases b
  · change southCapMap _ = ((southCapMap x).1, compress l ha (southCapMap x).2)
    rw [southCapMap_smul_of_pos hx0 hc, hcx]
    rfl
  · change southCapMap (reflectThree _) =
      ((southCapMap (reflectThree x)).1, compress l ha (southCapMap (reflectThree x)).2)
    have hr0 : reflectThree x ≠ 0 := fun h => hx0 (reflectThree.map_eq_zero_iff.mp h)
    rw [LinearIsometryEquiv.map_smul, southCapMap_smul_of_pos hr0 hc, norm_reflectThree, hcx,
      southCapMap_apply (reflectThree x), norm_reflectThree]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
