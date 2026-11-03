module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspBoundaryBandApplications
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarOneEndLowerDistance
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspVolumeTransfer
public import DifferentialGeometry.Analysis.Integration.Measure.ExpDensity
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
import all DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspVolumeTransfer
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.MeasureTheory.Measure.RegularityCompacts
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Order.Real
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

noncomputable section

open Set MeasureTheory Function
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal Real

namespace DifferentialGeometry.Geometry.Collapse

attribute [local instance] DifferentialGeometry.Geometry.Collapse.instMeasTorus
private local instance instBorelTorus : BorelSpace Topology.Torus := ⟨rfl⟩

universe u

theorem measurableSet_halfEllipsoid (gT : SmoothRiemannianMetric torusModel Topology.Torus) (x : Topology.Torus)
    (z₁ ρ : ℝ) :
    MeasurableSet[borel (Topology.Torus × ℝ)] {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₁) ^ 2 + (riemannianEDistOf gT x p.1).toReal ^ 2 < ρ ^ 2} := by
  let : MeasurableSpace (Topology.Torus × ℝ) := borel (Topology.Torus × ℝ)
  have : BorelSpace (Topology.Torus × ℝ) := ⟨rfl⟩
  have hD : Continuous fun t : Topology.Torus => (riemannianEDistOf gT x t).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous
      (Geometry.Riemannian.continuous_riemannianEDist gT x) fun t => riemannianEDistOf_ne_top gT x t
  exact (isClosed_le continuous_const continuous_snd).measurableSet.inter
    (isOpen_lt (((continuous_snd.sub continuous_const).pow 2).add ((hD.comp continuous_fst).pow 2))
      continuous_const).measurableSet

theorem halfEllipsoid_measure_ne_top (gT : SmoothRiemannianMetric torusModel Topology.Torus) (x : Topology.Torus)
    (z₁ ρ : ℝ) :
    (@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _ (riemannianVolumeMeasure torusModel Topology.Torus gT) volume)
      {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
        (p.2 - z₁) ^ 2 + (riemannianEDistOf gT x p.1).toReal ^ 2 < ρ ^ 2} ≠ ⊤ := by
  have : IsFiniteMeasure (riemannianVolumeMeasure torusModel Topology.Torus gT) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := torusModel) (M := Topology.Torus) gT
  have hsub : {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₁) ^ 2 + (riemannianEDistOf gT x p.1).toReal ^ 2 < ρ ^ 2} ⊆
      univ ×ˢ Icc (z₁ - |ρ|) (z₁ + |ρ|) := by
    rintro p ⟨-, hp⟩
    have h2 : (p.2 - z₁) ^ 2 < |ρ| ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg (riemannianEDistOf gT x p.1).toReal]
    have := abs_lt_of_sq_lt_sq' h2 (abs_nonneg ρ)
    exact ⟨mem_univ _, by linarith [this.1], by linarith [this.2]⟩
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top

theorem cuspMeasure_le_flat (gT : SmoothRiemannianMetric torusModel Topology.Torus)
    {S : Set (Topology.Torus × ℝ)} (hS : MeasurableSet[borel (Topology.Torus × ℝ)] S) (hSd : ∀ p ∈ S, 0 ≤ p.2) :
    ((@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _ (riemannianVolumeMeasure torusModel Topology.Torus gT)
        volume).withDensity fun p => ENNReal.ofReal (Real.exp (-p.2))) S ≤
      (@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _ (riemannianVolumeMeasure torusModel Topology.Torus gT)
        volume) S := by
  let : IsFiniteMeasure (riemannianVolumeMeasure torusModel Topology.Torus gT) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := torusModel) (M := Topology.Torus) gT
  exact MeasureTheory.withDensity_exp_le_prod
    (mu := riemannianVolumeMeasure torusModel Topology.Torus gT)
    (measurableSet_prod_of_borel hS) hSd

theorem exp_mul_flat_le_cuspMeasure (gT : SmoothRiemannianMetric torusModel Topology.Torus)
    {S : Set (Topology.Torus × ℝ)} (hS : MeasurableSet[borel (Topology.Torus × ℝ)] S) {h : ℝ}
    (hSd : ∀ p ∈ S, p.2 ≤ h) :
    ENNReal.ofReal (Real.exp (-h)) *
        (@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _ (riemannianVolumeMeasure torusModel Topology.Torus gT)
          volume) S ≤
      ((@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _ (riemannianVolumeMeasure torusModel Topology.Torus gT)
        volume).withDensity fun p => ENNReal.ofReal (Real.exp (-p.2))) S := by
  let : IsFiniteMeasure (riemannianVolumeMeasure torusModel Topology.Torus gT) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := torusModel) (M := Topology.Torus) gT
  exact MeasureTheory.withDensity_exp_ge_const_mul
    (mu := riemannianVolumeMeasure torusModel Topology.Torus gT)
    (measurableSet_prod_of_borel hS) hSd

theorem rpow_three_halves_eq {x : ℝ} (hx : 0 < x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}

theorem NearlyCuspidalBoundary.ball_sandwich (B : NearlyCuspidalBoundary W g K δ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 1000) {q : W.Carrier}
    (hq : distanceToBoundary W g q ≤ ENNReal.ofReal (1 / 100)) :
    ∃ i, ∃ x : Topology.Torus, ∃ z₁ : ℝ, 0 ≤ z₁ ∧ z₁ ≤ (1 / 100) / Real.sqrt (1 - δ) ∧
      (B.collar i).toFun (x, halfSpaceOneLift z₁) = q ∧
      let F : ℝ → ℝ := fun r =>
        ((@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
          (riemannianVolumeMeasure torusModel Topology.Torus (B.collar i).cusp.torusMetric) volume)
          {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧ (p.2 - z₁) ^ 2 +
            (riemannianEDistOf (B.collar i).cusp.torusMetric x p.1).toReal ^ 2 < r ^ 2}).toReal
      let lm : ℝ := Real.sqrt ((1 - δ) * Real.exp (-(4 / 100)))
      let lp : ℝ := Real.sqrt (1 + δ)
      ∀ r : ℝ, 0 < r → r ≤ 1 / 100 →
        lm ^ 3 * F (r / lp) ≤ (ballVolume g q r).toReal ∧
          (ballVolume g q r).toReal ≤ lp ^ 3 * F (r / lm) := by
  have hδ1 : δ < 1 := by linarith only [hδ]
  set m := Real.sqrt (1 - δ) with hm
  have hm2 : 1 / 2 ≤ m := Real.le_sqrt_of_sq_le (by nlinarith only [hδ])
  have hmpos : 0 < m := by linarith only [hm2]
  have hb₀m : (1 / 100) / m ≤ 2 / 100 := by
    rw [div_le_iff₀ hmpos]
    linarith only [hm2]
  obtain ⟨i, x, z₁, hz₁0, hz₁, hxq⟩ :=
    B.exists_collar_coordinate hδ1 (by norm_num)
      (by rw [cuspDepth, ← hm]; linarith only [hb₀m]) hq
  refine ⟨i, x, z₁, hz₁0, hz₁, hxq, ?_⟩
  intro F lm lp r hr hr1
  set e := B.collar i with he
  set gT := e.cusp.torusMetric with hgT
  set μ₀ := @Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
    (riemannianVolumeMeasure torusModel Topology.Torus gT) volume with hμ₀
  set μH := μ₀.withDensity fun p => ENNReal.ofReal (Real.exp (-p.2)) with hμH
  set E : ℝ → Set (Topology.Torus × ℝ) := fun ρ => {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧ (p.2 - z₁) ^ 2 +
    (riemannianEDistOf gT x p.1).toReal ^ 2 < ρ ^ 2} with hE
  set L : Topology.Torus × ℝ → CuspHalfSpace := fun p => (p.1, halfSpaceOneLift p.2) with hL
  have hz₁2 : z₁ ≤ 2 / 100 := hz₁.trans hb₀m
  set p₁ : CuspHalfSpace := (x, halfSpaceOneLift z₁) with hp₁
  have hp₁z : p₁.2.val 0 = z₁ := by
    change max z₁ 0 = z₁
    exact max_eq_left hz₁0
  have hp₁d : p₁ ∈ cuspDomain := by
    change p₁.2.val 0 < cuspDepth
    rw [hp₁z, cuspDepth]
    linarith only [hz₁2]
  have hlp2 : lp ^ 2 = 1 + δ := Real.sq_sqrt (by linarith only [hδ0])
  have hlp1 : 1 ≤ lp := Real.le_sqrt_of_sq_le (by linarith only [hδ0])
  have hexp : Real.sqrt (Real.exp (-(4 / 100))) = Real.exp (-(4 / 100) / 2) :=
    (Real.exp_half _).symm
  have hlm : lm = m * Real.exp (-(4 / 100) / 2) := by
    change Real.sqrt ((1 - δ) * Real.exp (-(4 / 100))) = _
    rw [Real.sqrt_mul (sub_nonneg.mpr hδ1.le), hexp]
  have hexp2 : 1 / 2 ≤ Real.exp (-(4 / 100) / 2) := by
    have := Real.add_one_le_exp (-(4 / 100) / 2)
    linarith only [this]
  have hlm4 : 1 / 4 ≤ lm := by
    rw [hlm]
    calc
      (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ m * Real.exp (-(4 / 100) / 2) :=
        mul_le_mul hm2 hexp2 (by norm_num) hmpos.le
  have hlmpos : 0 < lm := by linarith only [hlm4]
  have hlm_le_m : lm ≤ m := by
    rw [hlm]
    have : Real.exp (-(4 / 100) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    exact mul_le_of_le_one_right hmpos.le this
  have hlm2 : lm ^ 2 = (1 - δ) * Real.exp (-(4 / 100)) :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hδ1.le) (Real.exp_pos _).le)
  have hlm3 : lm ^ 3 ≤ (1 - δ) ^ ((3 : ℝ) / 2) * Real.exp (-(4 / 100)) := by
    rw [rpow_three_halves_eq (sub_pos.mpr hδ1), ← hm]
    have h3 : lm ^ 3 = lm ^ 2 * lm := by ring
    rw [h3, hlm2]
    have hpos : 0 ≤ (1 - δ) * Real.exp (-(4 / 100)) :=
      mul_nonneg (sub_nonneg.mpr hδ1.le) (Real.exp_pos _).le
    calc
      (1 - δ) * Real.exp (-(4 / 100)) * lm
          ≤ (1 - δ) * Real.exp (-(4 / 100)) * m :=
        mul_le_mul_of_nonneg_left hlm_le_m hpos
      _ = (1 - δ) * m * Real.exp (-(4 / 100)) := by ring
  have hlp3 : (1 + δ) ^ ((3 : ℝ) / 2) = lp ^ 3 := by
    rw [rpow_three_halves_eq (by linarith only [hδ0] : (0 : ℝ) < 1 + δ)]
    change (1 + δ) * lp = lp ^ 3
    rw [← hlp2]
    ring
  have hEheight : ∀ ρ, 0 ≤ ρ → ∀ p ∈ E ρ, p.2 < z₁ + ρ := by
    intro ρ hρ p hp
    have h2 : (p.2 - z₁) ^ 2 < ρ ^ 2 := by
      exact lt_of_le_of_lt
        (le_add_of_nonneg_right (sq_nonneg (riemannianEDistOf gT x p.1).toReal)) hp.2
    linarith only [(abs_lt_of_sq_lt_sq' h2 hρ).2]
  have hLz : ∀ p : Topology.Torus × ℝ, 0 ≤ p.2 → (L p).2.val 0 = p.2 := by
    intro p hp
    change max p.2 0 = p.2
    exact max_eq_left hp
  have hEm : ∀ ρ, MeasurableSet[borel (Topology.Torus × ℝ)] (E ρ) := fun ρ =>
    measurableSet_halfEllipsoid gT x z₁ ρ
  have hEd : ∀ ρ, 0 ≤ ρ → ρ ≤ 1 / 10 → ∀ p ∈ E ρ, 0 ≤ p.2 ∧ p.2 < cuspDepth := by
    intro ρ hρ hρ1 p hp
    refine ⟨hp.1, ?_⟩
    have := hEheight ρ hρ p hp
    rw [cuspDepth]
    linarith only [this, hz₁2, hρ1]
  have hrlp0 : 0 ≤ r / lp := div_nonneg hr.le (by linarith only [hlp1])
  have hrlp : r / lp ≤ r := div_le_self hr.le hlp1
  have hrlm0 : 0 ≤ r / lm := div_nonneg hr.le hlmpos.le
  have hrlm : r / lm ≤ 4 / 100 := by
    rw [div_le_iff₀ hlmpos]
    linarith only [hr1, hlm4]
  have hin1 : e.toFun '' (L '' E (r / lp)) ⊆ riemannianBallOf g q r := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hLd : L p ∈ cuspDomain := by
      change (L p).2.val 0 < cuspDepth
      rw [hLz p hp.1]
      exact (hEd (r / lp) hrlp0 (by linarith only [hrlp, hr1]) p hp).2
    have hQ : (p₁.2.val 0 - (L p).2.val 0) ^ 2 +
        (riemannianEDistOf e.cusp.torusMetric p₁.1 (L p).1).toReal ^ 2 <
          (r / Real.sqrt (1 + δ)) ^ 2 := by
      rw [hp₁z, hLz p hp.1]
      have h := hp.2
      have hsq : (z₁ - p.2) ^ 2 = (p.2 - z₁) ^ 2 := by ring
      rw [hsq]
      exact h
    have := e.image_subset_ball_flat (by linarith only [hδ0]) hp₁d hr ⟨L p, ⟨hLd, hQ⟩, rfl⟩
    rw [← hxq]
    exact this
  have hin2 : riemannianBallOf g q r ⊆ e.toFun '' (L '' E (r / lm)) := by
    intro y hy
    have hy' : riemannianEDistOf g q y < ENNReal.ofReal r := hy
    have hd : riemannianEDistOf g (e.toFun p₁) y <
        ENNReal.ofReal (Real.sqrt (1 - δ) * (4 / 100 / 2)) := by
      rw [hxq]
      refine hy'.trans_le (ENNReal.ofReal_le_ofReal ?_)
      rw [← hm]
      linarith only [hr1, hm2]
    obtain ⟨p', hp'd, -, hp'y, hlow⟩ := e.exists_preimage_frozen_le_riemannianEDistOf
      (z₀ := 0) (a := 4 / 100) (by rw [cuspDepth]; norm_num)
      (by rw [hp₁z, sub_zero, abs_of_nonneg hz₁0]; linarith only [hz₁2]) hd
    rw [hxq] at hlow
    have hlow' := hlow.trans_lt hy'
    rw [ENNReal.ofReal_lt_ofReal_iff hr, neg_zero, Real.exp_zero, one_mul, hp₁z, ← hm,
      ← mul_assoc, ← hlm] at hlow'
    have hz'0 : 0 ≤ p'.2.val 0 := p'.2.2
    refine ⟨p', ⟨(p'.1, p'.2.val 0), ⟨hz'0, ?_⟩, ?_⟩, hp'y⟩
    · have hQ : Real.sqrt ((p'.2.val 0 - z₁) ^ 2 +
          (riemannianEDistOf gT x p'.1).toReal ^ 2) < r / lm := by
        rw [lt_div_iff₀ hlmpos, mul_comm]
        exact hlow'
      have hQ0 : 0 ≤ (p'.2.val 0 - z₁) ^ 2 + (riemannianEDistOf gT x p'.1).toReal ^ 2 := by
        positivity
      have := (Real.sqrt_lt' (by positivity)).mp hQ
      exact this
    · change (p'.1, halfSpaceOneLift (p'.2.val 0)) = p'
      rw [halfSpaceOneLift_val_zero_self]
  have hfin : IsFiniteMeasure (riemannianVolumeMeasure W.model W.Carrier g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := W.model) (M := W.Carrier) g
  have hV : ballVolume g q r = riemannianVolumeMeasure W.model W.Carrier g
      (riemannianBallOf g q r) := rfl
  have hVtop : ballVolume g q r ≠ ⊤ := by rw [hV]; exact measure_ne_top _ _
  have hlow := (e.volume_transfer hδ0 hδ1 (hEm (r / lp))
    (hEd (r / lp) hrlp0 (by linarith only [hrlp, hr1]))).1
  have hup := (e.volume_transfer hδ0 hδ1 (hEm (r / lm))
    (hEd (r / lm) hrlm0 (by linarith only [hrlm]))).2
  have hHlow := exp_mul_flat_le_cuspMeasure gT (hEm (r / lp)) (h := 4 / 100) fun p hp => by
    have := hEheight (r / lp) hrlp0 p hp
    linarith only [this, hz₁2, hrlp, hr1]
  have hHup := cuspMeasure_le_flat gT (hEm (r / lm)) fun p hp => hp.1
  have hFtop : ∀ ρ, μ₀ (E ρ) ≠ ⊤ := fun ρ => halfEllipsoid_measure_ne_top gT x z₁ ρ
  constructor
  · have hENN : ENNReal.ofReal (lm ^ 3) * μ₀ (E (r / lp)) ≤ ballVolume g q r := by
      calc ENNReal.ofReal (lm ^ 3) * μ₀ (E (r / lp))
          ≤ ENNReal.ofReal ((1 - δ) ^ ((3 : ℝ) / 2) * Real.exp (-(4 / 100))) *
            μ₀ (E (r / lp)) :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hlm3) zero_le
        _ = ENNReal.ofReal ((1 - δ) ^ ((3 : ℝ) / 2)) *
            (ENNReal.ofReal (Real.exp (-(4 / 100))) * μ₀ (E (r / lp))) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hδ1.le) _), mul_assoc]
        _ ≤ ENNReal.ofReal ((1 - δ) ^ ((3 : ℝ) / 2)) * μH (E (r / lp)) :=
          mul_le_mul_of_nonneg_left hHlow zero_le
        _ ≤ riemannianVolumeMeasure W.model W.Carrier g (e.toFun '' (L '' E (r / lp))) := hlow
        _ ≤ ballVolume g q r := by rw [hV]; exact measure_mono hin1
    have := ENNReal.toReal_mono hVtop hENN
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hlmpos.le 3)] at this
  · have hENN : ballVolume g q r ≤ ENNReal.ofReal (lp ^ 3) * μ₀ (E (r / lm)) := by
      calc ballVolume g q r
          ≤ riemannianVolumeMeasure W.model W.Carrier g (e.toFun '' (L '' E (r / lm))) := by
            rw [hV]; exact measure_mono hin2
        _ ≤ ENNReal.ofReal ((1 + δ) ^ ((3 : ℝ) / 2)) * μH (E (r / lm)) := hup
        _ ≤ ENNReal.ofReal (lp ^ 3) * μ₀ (E (r / lm)) := by
          rw [hlp3]
          exact mul_le_mul_of_nonneg_left hHup zero_le
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hFtop _)) hENN
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith only [hlp1]) 3)] at this

end DifferentialGeometry.Geometry.Collapse
