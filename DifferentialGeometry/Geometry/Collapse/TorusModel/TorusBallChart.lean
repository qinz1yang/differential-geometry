module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import DifferentialGeometry.Geometry.Collapse.TorusModel.LatticeTorusEll
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Metric DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] torusMetricSpace

section Chart

variable (Λ : TorusPeriods) {f : ℝ} (hf0 : 0 < f) (hf : ∀ i, f ≤ Λ.L i)

include hf0 hf in
theorem latticeVec_norm_ge (n : TorusGroup Λ) (hn : n ≠ 1) :
    f ≤ ‖latticeVec Λ n‖ := by
  by_contra hlt0
  have hlt := not_le.mp hlt0
  apply hn
  apply latticeVec_injective Λ
  rw [latticeVec_one]
  ext i
  have h1 := abs_toInts_mul_le_norm Λ n i
  by_contra hne
  have hz : (n.toInts i : ℤ) ≠ 0 := by
    intro h0
    apply hne
    simp [latticeVec_apply, h0]
  have h2 : (1 : ℝ) ≤ |((n.toInts i : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have h3 := hf i
  nlinarith [Λ.pos i]

include hf0 hf in
theorem torPi_inj_of_close {y y' : E3} (h : ‖y - y'‖ < f)
    (he : torPi Λ y = torPi Λ y') : y = y' := by
  obtain ⟨n, hn⟩ := torPi_eq_iff.mp he
  by_cases h1 : n = 1
  · subst h1
    rw [latticeVec_one, add_zero] at hn
    exact hn.symm
  · exfalso
    have h2 := latticeVec_norm_ge Λ hf0 hf n h1
    have h3 : latticeVec Λ n = y' - y := by rw [hn]; abel
    rw [h3, ← norm_neg, neg_sub] at h2
    linarith

include hf0 hf in
theorem dist_torPi_eq {y y' : E3} (h : ‖y - y'‖ < f / 2) :
    dist (torPi Λ y) (torPi Λ y') = ‖y - y'‖ := by
  refine le_antisymm (dist_le_of_edist_le Λ _ _ _ (norm_nonneg _)
    (edist_torPi_le Λ y y')) ?_
  refine le_dist_of_ofReal_le Λ _ _ _ (le_edist_torPi Λ y y' _ fun n => ?_)
  by_cases h1 : n = 1
  · subst h1
    rw [latticeVec_one, add_zero]
  · have h2 := latticeVec_norm_ge Λ hf0 hf n h1
    have e : latticeVec Λ n = (y - y') - (y - (y' + latticeVec Λ n)) := by abel
    have h3 := norm_sub_le (y - y') (y - (y' + latticeVec Λ n))
    rw [← e] at h3
    linarith

include hf0 hf in
theorem torPi_image_ball (pt : E3) {R : ℝ} (hRf : R ≤ f / 2) :
    torPi Λ '' ball pt R = ball (torPi Λ pt) R := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_ball] at hy ⊢
    rw [dist_eq_norm] at hy
    rw [dist_comm, dist_torPi_eq Λ hf0 hf (by rw [norm_sub_rev]; linarith)]
    rwa [norm_sub_rev]
  · intro hx
    rw [mem_ball, dist_comm] at hx
    obtain ⟨y, hy, hyn⟩ := exists_lift_of_dist_lt Λ pt x hx
    exact ⟨y, by rwa [mem_ball, dist_eq_norm, norm_sub_rev], hy⟩

include hf0 hf in
theorem torPi_injOn_ball (pt : E3) {R : ℝ} (hRf : R ≤ f / 2) :
    InjOn (torPi Λ) (ball pt R) := by
  intro y hy y' hy' he
  rw [mem_ball, dist_eq_norm] at hy hy'
  refine torPi_inj_of_close Λ hf0 hf ?_ he
  calc ‖y - y'‖ = ‖(y - pt) - (y' - pt)‖ := by congr 1; abel
    _ ≤ ‖y - pt‖ + ‖y' - pt‖ := norm_sub_le _ _
    _ < f := by linarith

include hf0 hf in
def torusChart (pt : E3) {R : ℝ} (hRf : R ≤ f / 2) :
    PartialDiffeomorph I3 I3 E3 (Tor Λ) ∞ where
  toPartialEquiv := (torPi_injOn_ball Λ hf0 hf pt hRf).toPartialEquiv (torPi Λ) (ball pt R)
  open_source := isOpen_ball
  open_target := (torPi_isLocalDiffeomorph Λ).isOpenMap _ isOpen_ball
  contMDiffOn_toFun := (contMDiff_torPi Λ).contMDiffOn
  contMDiffOn_invFun := by
    rintro x ⟨y₀, hy₀, rfl⟩
    obtain ⟨Φ, hΦ, heq⟩ := (torPi_isLocalDiffeomorph Λ) y₀
    have hx₀ : torPi Λ y₀ ∈ Φ.target := by
      rw [heq hΦ]; exact Φ.map_source hΦ
    have hW : IsOpen {x | x ∈ Φ.target ∧ Φ.symm x ∈ ball pt R} := by
      have := Φ.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_target
        (isOpen_ball (x := pt) (ε := R))
      simpa only [PartialDiffeomorph.symm_source, inter_def, mem_preimage] using this
    have hxW : torPi Λ y₀ ∈ {x | x ∈ Φ.target ∧ Φ.symm x ∈ ball pt R} := by
      refine ⟨hx₀, ?_⟩
      have : Φ.symm (torPi Λ y₀) = y₀ := by
        rw [heq hΦ]; exact Φ.symm_apply_apply hΦ
      rwa [this]
    have hat : ContMDiffAt I3 I3 ∞ Φ.symm (torPi Λ y₀) :=
      (Φ.symm.contMDiffOn_toFun).contMDiffAt (Φ.open_target.mem_nhds hx₀)
    refine ContMDiffAt.contMDiffWithinAt (hat.congr_of_eventuallyEq ?_)
    filter_upwards [hW.mem_nhds hxW] with x hx
    have hy' : Φ.symm x ∈ ball pt R := hx.2
    have hmem : Φ.symm x ∈ Φ.source := Φ.map_target hx.1
    have h1 : torPi Λ (Φ.symm x) = x := by
      rw [heq hmem]; exact Φ.apply_symm_apply hx.1
    have h2 : ((torPi_injOn_ball Λ hf0 hf pt hRf).toPartialEquiv (torPi Λ)
        (ball pt R)).symm (torPi Λ (Φ.symm x)) = Φ.symm x :=
      PartialEquiv.left_inv _ hy'
    rw [h1] at h2
    exact h2

def euclidBallChart (pt : E3) {R : ℝ} (hR : 0 < R) : PartialDiffeomorph I3 I3 E3 E3 ∞ where
  toPartialEquiv := (OpenPartialHomeomorph.univBall pt R).symm.toPartialEquiv
  open_source := (OpenPartialHomeomorph.univBall pt R).open_target
  open_target := (OpenPartialHomeomorph.univBall pt R).open_source
  contMDiffOn_toFun := by
    rw [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.univBall_target pt hR]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn
  contMDiffOn_invFun := OpenPartialHomeomorph.contDiff_univBall.contDiffOn.contMDiffOn

theorem euclidBallChart_source (pt : E3) {R : ℝ} (hR : 0 < R) :
    (euclidBallChart pt hR).source = ball pt R :=
  OpenPartialHomeomorph.univBall_target pt hR

theorem euclidBallChart_target (pt : E3) {R : ℝ} (hR : 0 < R) :
    (euclidBallChart pt hR).target = univ :=
  OpenPartialHomeomorph.univBall_source pt R

include hf0 hf in
theorem exists_ballDiffeo (pt : E3) {R : ℝ} (hR : 0 < R) (hRf : R ≤ f / 2) :
    ∃ Ψ : PartialDiffeomorph I3 I3 (Tor Λ) E3 ∞,
      Ψ.source = ball (torPi Λ pt) R ∧ Ψ.target = univ := by
  refine ⟨(torusChart Λ hf0 hf pt hRf).symm.trans (euclidBallChart pt hR), ?_, ?_⟩
  · have himg : (torusChart Λ hf0 hf pt hRf).target = ball (torPi Λ pt) R :=
      torPi_image_ball Λ hf0 hf pt hRf
    change ((torusChart Λ hf0 hf pt hRf).toPartialEquiv.symm.trans
      (euclidBallChart pt hR).toPartialEquiv).source = _
    rw [PartialEquiv.trans_source]
    ext x
    simp only [mem_inter_iff, PartialEquiv.symm_source, mem_preimage]
    refine ⟨fun h => himg ▸ h.1, fun h => ⟨himg ▸ h, ?_⟩⟩
    have hx : x ∈ (torusChart Λ hf0 hf pt hRf).target := himg ▸ h
    have := (torusChart Λ hf0 hf pt hRf).map_target hx
    rw [euclidBallChart_source pt hR]
    exact this
  · change ((torusChart Λ hf0 hf pt hRf).toPartialEquiv.symm.trans
      (euclidBallChart pt hR).toPartialEquiv).target = _
    rw [PartialEquiv.trans_target]
    ext z
    simp only [mem_inter_iff, mem_preimage]
    have hz : z ∈ (euclidBallChart pt hR).target := by
      rw [euclidBallChart_target pt hR]; exact mem_univ z
    refine ⟨fun _ => mem_univ z, fun _ => ⟨hz, ?_⟩⟩
    have := (euclidBallChart pt hR).map_target hz
    rw [euclidBallChart_source pt hR] at this
    exact this

include hf0 hf in
theorem klSmall (p : Tor Λ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hRδ : R ≤ δ * (f / 4)) :
    Nonempty (@KleinerLottApprox (Tor Λ) E3
      ((torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)) _ p 0 δ) := by
  classical
  obtain ⟨pt, rfl⟩ := torPi_surjective Λ p
  have hRd : R / δ ≤ f / 4 := by rw [div_le_iff₀ hδ]; linarith
  let lift : Tor Λ → E3 := fun x =>
    if h : ∃ y, torPi Λ y = x ∧ ‖pt - y‖ < R / δ then h.choose else pt
  have hlift : ∀ x : Tor Λ, dist x (torPi Λ pt) < R / δ →
      torPi Λ (lift x) = x ∧ ‖pt - lift x‖ < R / δ := by
    intro x hx
    have h : ∃ y, torPi Λ y = x ∧ ‖pt - y‖ < R / δ :=
      exists_lift_of_dist_lt Λ pt x (by rwa [dist_comm] at hx)
    simp only [lift, h, ↓reduceDIte]
    exact h.choose_spec
  have hbase : lift (torPi Λ pt) = pt := by
    have h := hlift (torPi Λ pt) (by rw [dist_self]; positivity)
    refine torPi_inj_of_close Λ hf0 hf ?_ h.1
    have := h.2
    rw [norm_sub_rev] at this
    linarith
  have hmem : ∀ x : Tor Λ, x ∈ @Metric.ball (Tor Λ)
      ((torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace (torPi Λ pt) δ⁻¹ →
      dist x (torPi Λ pt) < R / δ := by
    intro x hx
    have h1 : R⁻¹ * dist x (torPi Λ pt) < δ⁻¹ := by
      have := (@Metric.mem_ball (Tor Λ)
        ((torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace _ _ _).mp hx
      rwa [MetricSpace.rescale_dist] at this
    rw [lt_div_iff₀ hδ]
    have h2 := mul_lt_mul_of_pos_left h1 hR
    rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at h2
    rw [inv_eq_one_div, mul_one_div] at h2
    rw [lt_div_iff₀ hδ] at h2
    linarith
  have hdist : ∀ x x' : Tor Λ, dist x (torPi Λ pt) < R / δ →
      dist x' (torPi Λ pt) < R / δ →
      dist x x' = ‖lift x - lift x'‖ := by
    intro x x' hx hx'
    obtain ⟨h1, h2⟩ := hlift x hx
    obtain ⟨h1', h2'⟩ := hlift x' hx'
    have := dist_torPi_eq Λ hf0 hf (y := lift x) (y' := lift x') (by
      calc ‖lift x - lift x'‖ = ‖(pt - lift x') - (pt - lift x)‖ := by congr 1; abel
        _ ≤ ‖pt - lift x'‖ + ‖pt - lift x‖ := norm_sub_le _ _
        _ < f / 2 := by linarith)
    rwa [h1, h1'] at this
  refine ⟨@KleinerLottApprox.mk (Tor Λ) E3 ((torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)) _
    (torPi Λ pt) 0 δ hδ hδ1 (fun x => R⁻¹ • (lift x - pt)) ?_ ?_ ?_⟩
  · simp [hbase]
  · intro x hx x' hx'
    rw [MetricSpace.rescale_dist, hdist x x' (hmem x hx) (hmem x' hx'), dist_eq_norm,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le]
    have e : lift x - pt - (lift x' - pt) = lift x - lift x' := by abel
    rw [e, sub_self, abs_zero]
    exact hδ.le
  · intro z hz
    have hz' : ‖z‖ < δ⁻¹ - δ := by rwa [dist_zero_right] at hz
    have hRz : R * ‖z‖ < R / δ := by
      have : ‖z‖ < δ⁻¹ := by linarith
      rw [div_eq_mul_inv]
      exact mul_lt_mul_of_pos_left this hR
    have hxd : dist (torPi Λ (pt + R • z)) (torPi Λ pt) = R * ‖z‖ := by
      rw [dist_torPi_eq Λ hf0 hf (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]; linarith)]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    obtain ⟨h1, h2⟩ := hlift (torPi Λ (pt + R • z)) (by rw [hxd]; exact hRz)
    have hl : lift (torPi Λ (pt + R • z)) = pt + R • z := by
      refine torPi_inj_of_close Λ hf0 hf ?_ h1
      have e : lift (torPi Λ (pt + R • z)) - (pt + R • z) =
          -(pt - lift (torPi Λ (pt + R • z))) - R • z := by abel
      rw [e]
      calc ‖-(pt - lift (torPi Λ (pt + R • z))) - R • z‖
          ≤ ‖-(pt - lift (torPi Λ (pt + R • z)))‖ + ‖R • z‖ := norm_sub_le _ _
        _ < f := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg hR.le]
          linarith
    have hmemx : torPi Λ (pt + R • z) ∈ @Metric.ball (Tor Λ)
        ((torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace (torPi Λ pt)
          δ⁻¹ := by
      rw [@Metric.mem_ball (Tor Λ)
        ((torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace _ _ _,
        MetricSpace.rescale_dist, hxd, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
      linarith
    have hz0 : z ∈ (fun x => R⁻¹ • (lift x - pt)) '' @Metric.ball (Tor Λ)
        ((torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace (torPi Λ pt)
          δ⁻¹ := by
      refine ⟨torPi Λ (pt + R • z), hmemx, ?_⟩
      simp only [hl, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [Metric.infDist_zero_of_mem hz0]
    exact hδ.le

end Chart

end DifferentialGeometry.Geometry.Collapse
