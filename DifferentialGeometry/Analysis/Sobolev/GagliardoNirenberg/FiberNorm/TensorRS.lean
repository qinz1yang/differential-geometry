module

public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.DiscreteLogConvexity
public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.SecondOrderInterpolation
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.MeasureTheory.Measure.CompleteLattice
import all Mathlib.Order.MinMax
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)


noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm


variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section GeneralValenceRS

open _root_.Bundle

def gnLogConst (n k : ℕ) (V : ℝ) : ℝ :=
  max (max (gnStepConst n k) 1)
    (gnStepConst n k * (1 / V) + gnStepConst n k)

def gnRsConst (n k : ℕ) (V : ℝ) : ℝ :=
  gnLogConst n k V ^ (2 * k ^ 2) * (max 1 V) ^ 2

private noncomputable def lpFiberJetLadder_rs
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) (u : Integration.L2.SmoothSections.SmoothCcTensor g r s)
    (Λ₀ : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then
    Λ₀ * Real.sqrt ((Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) Set.univ).toReal
  else if i = k then
    Integration.L2.Pairing.tensorL2Norm (I := I) g r (s + k)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s k u).toFun
  else
    (∫ x, (riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i u).toSection x)) ^ ((k : ℝ) / i)
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure I M g)) ^ ((i : ℝ) / (2 * k))

omit [BoundarylessManifold I M] in
private theorem lpFiberJet_logConvex_iteratedCovGrad_rs
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ,
      K = gnLogConst (Module.finrank ℝ E) k
        (Real.sqrt ((Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) Set.univ).toReal) ∧
      1 ≤ K ∧
      ∀ (u : Integration.L2.SmoothSections.SmoothCcTensor g r s) (Λ₀ : ℝ), 0 ≤ Λ₀ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g r s x (u.toSection x) ≤ Λ₀ ^ 2) →
        ∀ i : ℕ, i + 1 < k →
          (lpFiberJetLadder_rs (I := I) (M := M) g r s k u Λ₀ (i + 1)) ^ 2 ≤
            K * lpFiberJetLadder_rs (I := I) (M := M) g r s k u Λ₀ i *
              lpFiberJetLadder_rs (I := I) (M := M) g r s k u Λ₀ (i + 2) := by
  classical
  obtain ⟨Kf, hKf_eq, hKf1, hfin⟩ :=
    secondOrderInterp_lpFiberJet_fin_rs (I := I) (M := M) g k r hk
  obtain ⟨Ks, hKs_eq, hKs1, hsupc⟩ :=
    secondOrderInterp_lpFiberJet_sup_rs (I := I) (M := M) g k r hk
  have hk0 : (k : ℕ) ≠ 0 := by omega
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  have hkRpos : (0 : ℝ) < (k : ℝ) := by positivity
  set V : ℝ := Real.sqrt ((Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) Set.univ).toReal with hV
  have hVnn : 0 ≤ V := Real.sqrt_nonneg _
  refine ⟨gnLogConst (Module.finrank ℝ E) k V, ?_, ?_, ?_⟩
  · rw [hV]
  · rw [gnLogConst]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  intro u Λ₀ hΛ₀ hsup
  set K : ℝ := gnLogConst (Module.finrank ℝ E) k V with hKdef
  have hKf_le : Kf ≤ K := by
    rw [hKf_eq, hKdef, gnLogConst]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hKsV_le : Ks * (1 / V) + Ks ≤ K := by
    rw [hKs_eq, hKdef, gnLogConst]
    exact le_max_right _ _
  set J : ℕ → ℝ := fun i =>
    (∫ x, (riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i u).toSection x)) ^ ((k : ℝ) / i)
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure I M g)) ^ ((i : ℝ) / (2 * k)) with hJdef
  have hJnn : ∀ i, 0 ≤ J i := by
    intro i; rw [hJdef]
    exact Real.rpow_nonneg (integral_nonneg (fun x =>
      Real.rpow_nonneg (riemannianFiberNormSq_nonneg (I := I) (M := M) g r (s + i) x _) _)) _
  have hread : ∀ i, 1 ≤ i → lpFiberJetLadder_rs (I := I) (M := M) g r s k u Λ₀ i = J i := by
    intro i hi1
    rcases eq_or_ne i k with hik | hik
    · subst hik
      rw [hJdef]
      simp only [lpFiberJetLadder_rs, ite_eq_right (show i ≠ 0 by omega), ite_true]
      set t : ℝ := Integration.L2.Pairing.tensorL2Norm (I := I) g r (s + i)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i u).toFun with ht
      have htnn : 0 ≤ t := Integration.L2.Pairing.tensorL2Norm_nonneg (I := I) (M := M) g r (s + i) _
      have hbridge : (∫ x, riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i u).toSection x)
          ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure I M g)) = t ^ 2 := by
        rw [ht, Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g r
          (s + i)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i u)]
      have hii : (i : ℝ) / i = 1 := by
        rw [div_self]; exact_mod_cast (show i ≠ 0 by omega)
      symm
      calc (∫ x, (riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i u).toSection x)) ^ ((i : ℝ) / i)
              ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure I M g)) ^ ((i : ℝ) / (2 * i))
          = (∫ x, riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i u).toSection x)
              ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure I M g)) ^ ((1 : ℝ) / 2) := by
              rw [hii]
              simp only [Real.rpow_one]
              rw [show (i : ℝ) / (2 * i) = 1 / 2 by field_simp]
        _ = (t ^ 2) ^ ((1 : ℝ) / 2) := by rw [hbridge]
        _ = t := by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_mul htnn]
              norm_num
    · rw [hJdef]
      simp only [lpFiberJetLadder_rs, ite_eq_right (show i ≠ 0 by omega), ite_eq_right hik]
  rcases eq_or_lt_of_le hVnn with hV0 | hVpos
  · have hmuzero : (Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) = 0 := by
      have hfin : (Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) Set.univ ≠ ⊤ := by
        have := Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
          (I := I) (M := M) g
        exact (MeasureTheory.measure_ne_top _ _)
      have htoReal0 : ((Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) Set.univ).toReal = 0 := by
        have hsqrt0 : Real.sqrt ((Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) Set.univ).toReal
            = 0 := by rw [← hV]; exact hV0.symm
        have hle := Real.sqrt_eq_zero'.mp hsqrt0
        exact le_antisymm hle ENNReal.toReal_nonneg
      have huniv0 : (Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) Set.univ = 0 := by
        rwa [ENNReal.toReal_eq_zero_iff, or_iff_left hfin] at htoReal0
      exact MeasureTheory.Measure.measure_univ_eq_zero.mp huniv0
    have hJ0 : ∀ i, 1 ≤ i → J i = 0 := by
      intro i hi
      simp only [hJdef, hmuzero, MeasureTheory.integral_zero_measure]
      apply Real.zero_rpow
      have hiR : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
      positivity
    intro i _hik
    have h1 : lpFiberJetLadder_rs (I := I) (M := M) g r s k u Λ₀ (i + 1) = 0 := by
      rw [hread (i + 1) (by omega), hJ0 (i + 1) (by omega)]
    have h3 : lpFiberJetLadder_rs (I := I) (M := M) g r s k u Λ₀ (i + 2) = 0 := by
      rw [hread (i + 2) (by omega), hJ0 (i + 2) (by omega)]
    rw [h1, h3]; ring_nf
    positivity
  · have hVne : V ≠ 0 := ne_of_gt hVpos
    intro i hik
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · subst hi0
      rw [hread 1 (by omega), hread 2 (by omega)]
      have hc0eq : lpFiberJetLadder_rs (I := I) (M := M) g r s k u Λ₀ 0 = Λ₀ * V := by
        rw [show lpFiberJetLadder_rs (I := I) (M := M) g r s k u Λ₀ 0
              = Λ₀ * Real.sqrt ((Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) Set.univ).toReal
            from by unfold lpFiberJetLadder_rs; rw [ite_eq_left rfl], ← hV]
      rw [hc0eq]
      have hstep := hsupc s u Λ₀ hΛ₀ hsup
      have e1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
      have e2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [show ((k : ℝ) / 1) = ((k : ℝ) / ((1 : ℕ) : ℝ)) by norm_num,
          show ((1 : ℝ) / (2 * k)) = (((1 : ℕ) : ℝ) / (2 * k)) by norm_num,
          show ((k : ℝ) / 2) = ((k : ℝ) / ((2 : ℕ) : ℝ)) by norm_num,
          show ((2 : ℝ) / (2 * k)) = (((2 : ℕ) : ℝ) / (2 * k)) by norm_num] at hstep
      have hstep' : (J 1) ^ 2 ≤ Ks * Λ₀ * J 2 := hstep
      refine le_trans hstep' ?_
      have hJ2nn : 0 ≤ J 2 := hJnn 2
      have hreconc : Ks * Λ₀ ≤ K * (Λ₀ * V) := by
        have hKsKV : Ks ≤ K * V := by
          have hKsdivV : Ks / V ≤ K := by
            have hKsle : Ks ≤ Ks * (1 / V) + Ks := by
              have : 0 ≤ Ks * (1 / V) := by positivity
              linarith
            have : Ks * (1 / V) ≤ K := le_trans (by linarith) hKsV_le
            rw [div_eq_mul_one_div]; exact le_trans this (le_refl _)
          calc Ks = (Ks / V) * V := by field_simp
            _ ≤ K * V := mul_le_mul_of_nonneg_right hKsdivV hVnn
        nlinarith [hKsKV, hΛ₀, mul_nonneg (le_trans zero_le_one hKs1) hΛ₀]
      exact mul_le_mul_of_nonneg_right hreconc hJ2nn
    · rw [hread (i + 1) (by omega), hread i hipos, hread (i + 2) (by omega)]
      have hstep := hfin (s + i) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i u) i hipos hik
      have e1 : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
      have e2 : ((i : ℝ) + 2) = ((i + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [e1, e2] at hstep
      refine le_trans hstep ?_
      have hJinn : 0 ≤ J i := hJnn i
      have hJi2nn : 0 ≤ J (i + 2) := hJnn (i + 2)
      have hbase : Kf * J i * J (i + 2) ≤ K * J i * J (i + 2) := by
        apply mul_le_mul_of_nonneg_right _ hJi2nn
        apply mul_le_mul_of_nonneg_right hKf_le hJinn
      exact le_trans (le_of_eq (by rfl)) hbase

private theorem gn_rs_power_bound
    (c : ℕ → ℝ) (K Λ₀ V : ℝ) (j k : ℕ)
    (hc_nn : ∀ i, 0 ≤ c i) (hK1 : 1 ≤ K) (hΛ₀ : 0 ≤ Λ₀) (hVnn : 0 ≤ V)
    (hj0 : 0 < j) (hjk : j < k) (hc0_eq : c 0 = Λ₀ * V)
    (hpow : (c j) ^ k ≤ K ^ (k ^ 3) * (c 0) ^ (k - j) * (c k) ^ j) :
    (c j) ^ 2 ≤ (K ^ (2 * k ^ 2) * (max 1 V) ^ 2) *
      Λ₀ ^ (2 * (1 - (j : ℝ) / k)) * (c k) ^ (2 * (j : ℝ) / k) := by
  have hk0 : k ≠ 0 := by omega
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  have hkRpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hKnn : 0 ≤ K := le_trans zero_le_one hK1
  have hmax1 : (1 : ℝ) ≤ max 1 V := le_max_left _ _
  have hmaxV : V ≤ max 1 V := le_max_right _ _
  have hmax_nn : 0 ≤ max 1 V := le_trans zero_le_one hmax1
  have hc0_nn : 0 ≤ c 0 := hc_nn 0
  have hck_nn : 0 ≤ c k := hc_nn k
  have hcj_nn : 0 ≤ c j := hc_nn j
  have hpow_sq : ((c j) ^ 2) ^ k ≤
      (K ^ (k ^ 3)) ^ 2 * ((c 0) ^ 2) ^ (k - j) * ((c k) ^ 2) ^ j := by
    have hrw : ((c j) ^ 2) ^ k = ((c j) ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [hrw]
    have hbase_nn : 0 ≤ K ^ (k ^ 3) * (c 0) ^ (k - j) * (c k) ^ j := by positivity
    calc ((c j) ^ k) ^ 2 ≤ (K ^ (k ^ 3) * (c 0) ^ (k - j) * (c k) ^ j) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hpow 2
      _ = (K ^ (k ^ 3)) ^ 2 * ((c 0) ^ 2) ^ (k - j) * ((c k) ^ 2) ^ j := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          ring_nf
  have hcj2_nn : 0 ≤ (c j) ^ 2 := by positivity
  have hmono : (((c j) ^ 2) ^ k) ^ ((k : ℝ)⁻¹) ≤
      ((K ^ (k ^ 3)) ^ 2 * ((c 0) ^ 2) ^ (k - j) * ((c k) ^ 2) ^ j) ^ ((k : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) hpow_sq (by positivity)
  rw [Real.pow_rpow_inv_natCast hcj2_nn hk0] at hmono
  have hcast_sub : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by rw [Nat.cast_sub (le_of_lt hjk)]
  have hrhs : ((K ^ (k ^ 3)) ^ 2 * ((c 0) ^ 2) ^ (k - j) * ((c k) ^ 2) ^ j) ^ ((k : ℝ)⁻¹) =
      (K ^ (2 * k ^ 2)) * ((c 0) ^ 2) ^ ((1 : ℝ) - (j : ℝ) / k) * ((c k) ^ 2) ^ ((j : ℝ) / k) := by
    have hKpow_nn : 0 ≤ (K ^ (k ^ 3)) ^ 2 := by positivity
    have hc02_nn : 0 ≤ ((c 0) ^ 2) ^ (k - j) := by positivity
    have hck2_nn : 0 ≤ ((c k) ^ 2) ^ j := by positivity
    rw [Real.mul_rpow (by positivity) hck2_nn, Real.mul_rpow hKpow_nn hc02_nn]
    congr 1
    · congr 1
      · have hexpK : ((k ^ 3 * 2 : ℕ) : ℝ) * (k : ℝ)⁻¹ = ((2 * k ^ 2 : ℕ) : ℝ) := by
          push_cast
          field_simp
        rw [← pow_mul, ← Real.rpow_natCast K (k ^ 3 * 2), ← Real.rpow_mul hKnn, hexpK,
          Real.rpow_natCast K (2 * k ^ 2)]
      · have hexp0 : ((k - j : ℕ) : ℝ) * (k : ℝ)⁻¹ = (1 : ℝ) - (j : ℝ) / k := by
          rw [hcast_sub]
          field_simp
        rw [← Real.rpow_natCast ((c 0) ^ 2) (k - j), ← Real.rpow_mul (by positivity), hexp0]
    · rw [← Real.rpow_natCast ((c k) ^ 2) j, ← Real.rpow_mul (by positivity), div_eq_mul_inv]
  rw [hrhs] at hmono
  rw [hc0_eq] at hmono
  set ak : ℝ := c k with hak_def
  have hak_nn : 0 ≤ ak := hc_nn k
  have hak_pow : (ak ^ 2) ^ ((j : ℝ) / k) = ak ^ (2 * (j : ℝ) / k) := by
    rw [← Real.rpow_natCast ak 2, ← Real.rpow_mul hak_nn]
    congr 1
    push_cast; ring
  have hweight_nn : 0 ≤ (1 : ℝ) - (j : ℝ) / k := by
    have : (j : ℝ) / k ≤ 1 := by
      rw [div_le_one hkRpos]; exact_mod_cast le_of_lt hjk
    exact sub_nonneg.mpr this
  have hweight_le1 : (1 : ℝ) - (j : ℝ) / k ≤ 1 := by
    have : 0 ≤ (j : ℝ) / k := by positivity
    exact sub_le_self _ this
  have hLV_pow : ((Λ₀ * V) ^ 2) ^ ((1 : ℝ) - (j : ℝ) / k) =
      Λ₀ ^ (2 * ((1 : ℝ) - (j : ℝ) / k)) * (V ^ 2) ^ ((1 : ℝ) - (j : ℝ) / k) := by
    rw [mul_pow, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast Λ₀ 2, ← Real.rpow_mul hΛ₀]
    norm_num
  have hV2_le : (V ^ 2) ^ ((1 : ℝ) - (j : ℝ) / k) ≤ (max 1 V) ^ 2 := by
    have hV2_nn : 0 ≤ V ^ 2 := by positivity
    have h2max : (1 : ℝ) ≤ (max 1 V) ^ 2 := by
      have := pow_le_pow_left₀ (zero_le_one) hmax1 2
      rwa [one_pow] at this
    rcases le_total (V ^ 2) 1 with hle | hge
    · have h1 : (V ^ 2) ^ ((1 : ℝ) - (j : ℝ) / k) ≤ 1 :=
        Real.rpow_le_one hV2_nn hle hweight_nn
      exact le_trans h1 h2max
    · have h1 : (V ^ 2) ^ ((1 : ℝ) - (j : ℝ) / k) ≤ (V ^ 2) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hge hweight_le1
      rw [Real.rpow_one] at h1
      have hV2_le_max : V ^ 2 ≤ (max 1 V) ^ 2 := pow_le_pow_left₀ hVnn hmaxV 2
      exact le_trans h1 hV2_le_max
  calc (c j) ^ 2
      ≤ K ^ (2 * k ^ 2) * ((Λ₀ * V) ^ 2) ^ ((1 : ℝ) - (j : ℝ) / k) * (ak ^ 2) ^ ((j : ℝ) / k) :=
        hmono
    _ = K ^ (2 * k ^ 2) *
          (Λ₀ ^ (2 * ((1 : ℝ) - (j : ℝ) / k)) * (V ^ 2) ^ ((1 : ℝ) - (j : ℝ) / k)) *
          ak ^ (2 * (j : ℝ) / k) := by rw [hLV_pow, hak_pow]
    _ ≤ K ^ (2 * k ^ 2) *
          (Λ₀ ^ (2 * ((1 : ℝ) - (j : ℝ) / k)) * (max 1 V) ^ 2) *
          ak ^ (2 * (j : ℝ) / k) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left hV2_le (by positivity)
    _ = (K ^ (2 * k ^ 2) * (max 1 V) ^ 2) * Λ₀ ^ (2 * (1 - (j : ℝ) / k)) *
          ak ^ (2 * (j : ℝ) / k) := by ring

omit [BoundarylessManifold I M] in
theorem gn_rs_bound
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) (_hk : 1 ≤ k) :
    0 ≤ gnRsConst (Module.finrank ℝ E) k
        (Real.sqrt ((Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) Set.univ).toReal) ∧
      ∀ (u : Integration.L2.SmoothSections.SmoothCcTensor g r s) (Λ₀ : ℝ), 0 ≤ Λ₀ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g r s x (u.toSection x) ≤ Λ₀ ^ 2) →
        ∀ j : ℕ, 0 < j → j < k →
          (∫ x, (riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j u).toSection x)) ^ ((k : ℝ) / j)
              ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure I M g)) ^ ((j : ℝ) / k) ≤
            gnRsConst (Module.finrank ℝ E) k
                (Real.sqrt ((Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) Set.univ).toReal) *
              Λ₀ ^ (2 * (1 - (j : ℝ) / k)) *
              (Integration.L2.Pairing.tensorL2Norm (I := I) g r (s + k)
                  (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s k u).toFun) ^
                    (2 * (j : ℝ) / k) := by
  classical
  obtain ⟨K, hK_eq, hK1, hlc⟩ :=
    lpFiberJet_logConvex_iteratedCovGrad_rs (I := I) (M := M) g r s k _hk
  set V : ℝ := Real.sqrt ((Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) Set.univ).toReal with hV
  have hVnn : 0 ≤ V := Real.sqrt_nonneg _
  have hmax1 : (1 : ℝ) ≤ max 1 V := le_max_left _ _
  have hmaxV : V ≤ max 1 V := le_max_right _ _
  have hmax_nn : 0 ≤ max 1 V := le_trans zero_le_one hmax1
  set C : ℝ := K ^ (2 * k ^ 2) * (max 1 V) ^ 2 with hC
  have hKnn : 0 ≤ K := le_trans zero_le_one hK1
  have hC_nn : 0 ≤ C := by rw [hC]; positivity
  have hC_eq : C = gnRsConst (Module.finrank ℝ E) k V := by
    rw [hC, gnRsConst, hK_eq]
  refine ⟨?_, ?_⟩
  · rw [← hC_eq]
    exact hC_nn
  intro u Λ₀ hΛ₀ hsup j hj0 hjk
  rw [← hC_eq]
  have hk0 : (k : ℕ) ≠ 0 := by omega
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  have hkRpos : (0 : ℝ) < (k : ℝ) := by positivity
  set c : ℕ → ℝ := fun i => lpFiberJetLadder_rs (I := I) (M := M) g r s k u Λ₀ i with hc_def
  have hc_nn : ∀ i, 0 ≤ c i := by
    intro i
    rw [hc_def]
    simp only [lpFiberJetLadder_rs]
    split_ifs with hi0 hik
    · exact mul_nonneg hΛ₀ hVnn
    · exact Integration.L2.Pairing.tensorL2Norm_nonneg (I := I) (M := M) g r (s + k) _
    · exact Real.rpow_nonneg (integral_nonneg (fun x =>
        Real.rpow_nonneg (riemannianFiberNormSq_nonneg (I := I) (M := M) g r (s + i) x _) _)) _
  have hc_lc : ∀ i, i + 1 < k → (c (i + 1)) ^ 2 ≤ K * c i * c (i + 2) := by
    intro i hik; rw [hc_def]; exact hlc u Λ₀ hΛ₀ hsup i hik
  have hpow : (c j) ^ k ≤ K ^ (k ^ 3) * (c 0) ^ (k - j) * (c k) ^ j :=
    discrete_log_convex_power_interpolation c hc_nn K hK1 j k hc_lc hj0 hjk
  have hc0_eq : c 0 = Λ₀ * V := by
    simp only [hc_def, lpFiberJetLadder_rs, ite_eq_left rfl]
    rw [hV]
  have hck_eq : c k = Integration.L2.Pairing.tensorL2Norm (I := I) g r (s + k)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s k u).toFun := by
    simp only [hc_def, lpFiberJetLadder_rs, ite_eq_right (show k ≠ 0 by omega), ite_true]
  have hcj_sq : (c j) ^ 2 =
      (∫ x, (riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j u).toSection x)) ^ ((k : ℝ) / j)
          ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure I M g)) ^ ((j : ℝ) / k) := by
    simp only [hc_def, lpFiberJetLadder_rs, ite_eq_right (show j ≠ 0 by omega), ite_eq_right
      (show j ≠ k by omega)]
    set Iint : ℝ := ∫ x, (riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j u).toSection x)) ^ ((k : ℝ) / j)
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) with hIint
    have hIint_nn : 0 ≤ Iint := integral_nonneg (fun x =>
      Real.rpow_nonneg (riemannianFiberNormSq_nonneg (I := I) (M := M) g r (s + j) x _) _)
    have hexp : (j : ℝ) / (2 * k) * ((2 : ℕ) : ℝ) = (j : ℝ) / k := by
      push_cast
      rw [mul_comm, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [← Real.rpow_natCast (Iint ^ ((j : ℝ) / (2 * k))) 2,
        ← Real.rpow_mul hIint_nn, hexp]
  rw [← hcj_sq, ← hck_eq, hC]
  exact gn_rs_power_bound c K Λ₀ V j k hc_nn hK1 hΛ₀ hVnn hj0 hjk hc0_eq hpow

omit [BoundarylessManifold I M] in
theorem exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Integration.L2.SmoothSections.SmoothCcTensor g r s) (Λ₀ : ℝ), 0 ≤ Λ₀ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g r s x (u.toSection x) ≤ Λ₀ ^ 2) →
        ∀ j : ℕ, 0 < j → j < k →
          (∫ x, (riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j u).toSection x)) ^ ((k : ℝ) / j)
              ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure I M g)) ^ ((j : ℝ) / k) ≤
            C * Λ₀ ^ (2 * (1 - (j : ℝ) / k)) *
              (Integration.L2.Pairing.tensorL2Norm (I := I) g r (s + k)
                  (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s k u).toFun) ^
                    (2 * (j : ℝ) / k) := by
  refine ⟨gnRsConst (Module.finrank ℝ E) k
    (Real.sqrt ((Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) Set.univ).toReal), ?_⟩
  exact gn_rs_bound (I := I) (M := M) g r s k hk

end GeneralValenceRS

end DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm

end
