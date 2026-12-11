module

public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.TensorRS
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.ProductTwoTerm
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Field.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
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
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.IntervalCases
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section



noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance tensorRSRiemannianNormedAddCommGroup_local
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem integral_mul_le_Lp_mul_Lq_of_nonneg
    (g : SmoothRiemannianMetric I M) (φ ψ : M → ℝ)
    (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hψ0 : ∀ x, 0 ≤ ψ x)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∫ x, φ x * ψ x ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      (∫ x, φ x ^ p ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ^ (1 / p) *
      (∫ x, ψ x ^ q ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ^ (1 / q) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  set μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g with hμ
  have : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hp_pos : 0 < p := hpq.left_pos
  have hq_pos : 0 < q := hpq.right_pos
  have hφm : AEMeasurable (fun x => ENNReal.ofReal (φ x)) μ :=
    (hφc.measurable.ennreal_ofReal).aemeasurable
  have hψm : AEMeasurable (fun x => ENNReal.ofReal (ψ x)) μ :=
    (hψc.measurable.ennreal_ofReal).aemeasurable
  have hint_prod : Integrable (fun x => φ x * ψ x) μ :=
    (hφc.mul hψc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_φp : Integrable (fun x => φ x ^ p) μ :=
    ((hφc.rpow_const (fun x => Or.inr hp_pos.le)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hint_ψq : Integrable (fun x => ψ x ^ q) μ :=
    ((hψc.rpow_const (fun x => Or.inr hq_pos.le)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hφp0 : ∀ x, 0 ≤ φ x ^ p := fun x => Real.rpow_nonneg (hφ0 x) _
  have hψq0 : ∀ x, 0 ≤ ψ x ^ q := fun x => Real.rpow_nonneg (hψ0 x) _
  have hIφp_nn : 0 ≤ ∫ x, φ x ^ p ∂μ := integral_nonneg hφp0
  have hIψq_nn : 0 ≤ ∫ x, ψ x ^ q ∂μ := integral_nonneg hψq0
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := μ) hpq hφm hψm
  have hLHS_lint : (∫⁻ x, ((fun x => ENNReal.ofReal (φ x)) * (fun x => ENNReal.ofReal (ψ x))) x ∂μ)
      = ENNReal.ofReal (∫ x, φ x * ψ x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_prod
      (Eventually.of_forall (fun x => mul_nonneg (hφ0 x) (hψ0 x)))]
    refine lintegral_congr_ae (Eventually.of_forall (fun x => ?_))
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (hφ0 x)]
  have hφp_pt : ∀ x, (ENNReal.ofReal (φ x)) ^ p = ENNReal.ofReal (φ x ^ p) :=
    fun x => ENNReal.ofReal_rpow_of_nonneg (hφ0 x) hp_pos.le
  have hψq_pt : ∀ x, (ENNReal.ofReal (ψ x)) ^ q = ENNReal.ofReal (ψ x ^ q) :=
    fun x => ENNReal.ofReal_rpow_of_nonneg (hψ0 x) hq_pos.le
  have hφp_lint : (∫⁻ x, (ENNReal.ofReal (φ x)) ^ p ∂μ) = ENNReal.ofReal (∫ x, φ x ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_φp (Eventually.of_forall hφp0)]
    exact lintegral_congr_ae (Eventually.of_forall hφp_pt)
  have hψq_lint : (∫⁻ x, (ENNReal.ofReal (ψ x)) ^ q ∂μ) = ENNReal.ofReal (∫ x, ψ x ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_ψq (Eventually.of_forall hψq0)]
    exact lintegral_congr_ae (Eventually.of_forall hψq_pt)
  rw [hLHS_lint, hφp_lint, hψq_lint] at hHolder
  rw [ENNReal.ofReal_rpow_of_nonneg hIφp_nn (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hIψq_nn (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at hHolder
  have hrhs_nn : 0 ≤ (∫ x, φ x ^ p ∂μ) ^ (1 / p) * (∫ x, ψ x ^ q ∂μ) ^ (1 / q) := by positivity
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hHolder

private theorem integral_diagonalProductGrid_cell_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Sj Tj : ℕ → X → ℝ) (NS NT CSf CTf : ℕ → ℝ)
    (k : ℕ) (ΛS ΛT Cbig : ℝ)
    (hNS_nn : ∀ a, 0 ≤ NS a) (hNT_nn : ∀ b, 0 ≤ NT b)
    (hΛS : 0 ≤ ΛS) (hΛT : 0 ≤ ΛT)
    (hCSf_nn : ∀ m, 0 ≤ CSf m) (hCTf_nn : ∀ m, 0 ≤ CTf m)
    (hCbig1 : 1 ≤ Cbig)
    (hCSCT_le : ∀ m, m ≤ k → CSf m * CTf m ≤ Cbig)
    (hSnorm : ∀ a, ∫ x, Sj a x ∂μ = NS a ^ 2)
    (hTnorm : ∀ b, ∫ x, Tj b x ∂μ = NT b ^ 2)
    (hSj_nn : ∀ a x, 0 ≤ Sj a x) (hTj_nn : ∀ b x, 0 ≤ Tj b x)
    (hSj_int : ∀ a, Integrable (Sj a) μ) (hTj_int : ∀ b, Integrable (Tj b) μ)
    (hSsup0 : ∀ x, Sj 0 x ≤ ΛS ^ 2) (hTsup0 : ∀ x, Tj 0 x ≤ ΛT ^ 2)
    (holder : ∀ (i l : ℕ) (p q : ℝ), p.HolderConjugate q →
      ∫ x, Sj i x * Tj l x ∂μ ≤
        (∫ x, Sj i x ^ p ∂μ) ^ (1 / p) * (∫ x, Tj l x ^ q ∂μ) ^ (1 / q))
    (hSgn : ∀ m, 1 ≤ m → ∀ i, 0 < i → i < m →
      (∫ x, Sj i x ^ ((m : ℝ) / i) ∂μ) ^ ((i : ℝ) / m) ≤
        CSf m * ΛS ^ (2 * (1 - (i : ℝ) / m)) * NS m ^ (2 * (i : ℝ) / m))
    (hTgn : ∀ m, 1 ≤ m → ∀ l, 0 < l → l < m →
      (∫ x, Tj l x ^ ((m : ℝ) / l) ∂μ) ^ ((l : ℝ) / m) ≤
        CTf m * ΛT ^ (2 * (1 - (l : ℝ) / m)) * NT m ^ (2 * (l : ℝ) / m)) :
    ∀ i, i ≤ k → ∀ l, i + l ≤ k →
      ∫ x, Sj i x * Tj l x ∂μ ≤ Cbig *
        (ΛT ^ 2 * ∑ a ∈ Finset.range (k + 1), NS a ^ 2
          + ΛS ^ 2 * ∑ b ∈ Finset.range (k + 1), NT b ^ 2) := by
  have hCbig_nn : 0 ≤ Cbig := le_trans zero_le_one hCbig1
  have hAS_nn : 0 ≤ ΛT ^ 2 * ∑ a ∈ Finset.range (k + 1), NS a ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hAT_nn : 0 ≤ ΛS ^ 2 * ∑ b ∈ Finset.range (k + 1), NT b ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  intro i hik l hilk
  have hSi_in : NS i ^ 2 ≤
      ∑ a ∈ Finset.range (k + 1),
        NS a ^ 2 :=
    Finset.single_le_sum
      (f := fun a => NS a ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
  have hTl_in : NT l ^ 2 ≤
      ∑ b ∈ Finset.range (k + 1),
        NT b ^ 2 :=
    Finset.single_le_sum
      (f := fun b => NT b ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (by omega)))
  rcases Nat.eq_zero_or_pos i with hi0 | hipos
  · subst hi0
    have hbound : ∫ x, Sj 0 x * Tj l x ∂μ ≤ ΛS ^ 2 * ∫ x, Tj l x ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall (fun x => ?_)) ?_
        (Eventually.of_forall (fun x => ?_))
      · exact mul_nonneg (hSj_nn 0 x) (hTj_nn l x)
      · exact (hTj_int l).const_mul _
      · exact mul_le_mul_of_nonneg_right (hSsup0 x) (hTj_nn l x)
    rw [hTnorm l] at hbound
    calc ∫ x, Sj 0 x * Tj l x ∂μ
        ≤ ΛS ^ 2 * NT l ^ 2 := hbound
      _ ≤ Cbig * (ΛS ^ 2 * ∑ b ∈ Finset.range (k + 1),
            NT b ^ 2) := by
            rw [← mul_assoc, mul_comm (Cbig) (ΛS ^ 2), mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (le_trans hTl_in (le_mul_of_one_le_left (Finset.sum_nonneg
                (fun b _ => sq_nonneg _)) hCbig1)) (sq_nonneg _)
      _ ≤ Cbig * ((ΛT ^ 2 * ∑ a ∈ Finset.range (k + 1),
            NS a ^ 2)
          + (ΛS ^ 2 * ∑ b ∈ Finset.range (k + 1),
            NT b ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ hCbig_nn
            exact le_add_of_nonneg_left hAS_nn
  · rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · subst hl0
      have hbound : ∫ x, Sj i x * Tj 0 x ∂μ ≤ ΛT ^ 2 * ∫ x, Sj i x ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (Eventually.of_forall (fun x => ?_)) ?_
          (Eventually.of_forall (fun x => ?_))
        · exact mul_nonneg (hSj_nn i x) (hTj_nn 0 x)
        · exact (hSj_int i).const_mul _
        · calc Sj i x * Tj 0 x
              ≤ Sj i x * ΛT ^ 2 := mul_le_mul_of_nonneg_left (hTsup0 x) (hSj_nn i x)
            _ = ΛT ^ 2 * Sj i x := mul_comm _ _
      rw [hSnorm i] at hbound
      calc ∫ x, Sj i x * Tj 0 x ∂μ
          ≤ ΛT ^ 2 * NS i ^ 2 := hbound
        _ ≤ Cbig * (ΛT ^ 2 * ∑ a ∈ Finset.range (k + 1),
              NS a ^ 2) := by
              rw [← mul_assoc, mul_comm (Cbig) (ΛT ^ 2), mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (le_trans hSi_in (le_mul_of_one_le_left (Finset.sum_nonneg
                  (fun a _ => sq_nonneg _)) hCbig1)) (sq_nonneg _)
        _ ≤ Cbig * ((ΛT ^ 2 * ∑ a ∈ Finset.range (k + 1),
              NS a ^ 2)
            + (ΛS ^ 2 * ∑ b ∈ Finset.range (k + 1),
              NT b ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ hCbig_nn
              exact le_add_of_nonneg_right hAT_nn
    · set m : ℕ := i + l with hm
      have hmk : m ≤ k := by rw [hm]; exact hilk
      have hm1 : 1 ≤ m := by omega
      have hmi : i < m := by omega
      have hml : l < m := by omega
      have hm_posR : 0 < (m : ℝ) := by positivity
      set wi : ℝ := (i : ℝ) / m with hwi
      set wl : ℝ := (l : ℝ) / m with hwl
      have hwi_nn : 0 ≤ wi := by rw [hwi]; positivity
      have hwl_nn : 0 ≤ wl := by rw [hwl]; positivity
      have hwsum : wi + wl = 1 := by
        rw [hwi, hwl, ← add_div, show (i : ℝ) + l = (m : ℝ) by rw [hm, Nat.cast_add]]
        exact div_self (ne_of_gt hm_posR)
      have hi_posR : 0 < (i : ℝ) := by exact_mod_cast hipos
      have hl_posR : 0 < (l : ℝ) := by exact_mod_cast hlpos
      set p : ℝ := (m : ℝ) / i with hp
      set q : ℝ := (m : ℝ) / l with hq
      have hp_one : 1 < p := by rw [hp, lt_div_iff₀ hi_posR, one_mul]; exact_mod_cast hmi
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨hp_one, ?_⟩
        rw [hp, hq, inv_div, inv_div, ← add_div,
          show (i : ℝ) + l = (m : ℝ) by rw [hm, Nat.cast_add]]
        exact div_self (ne_of_gt hm_posR)
      have hHolder := holder i l p q hpq
      have h1p : (1 : ℝ) / p = wi := by rw [hp, one_div_div, hwi]
      have h1q : (1 : ℝ) / q = wl := by rw [hq, one_div_div, hwl]
      rw [h1p, h1q] at hHolder
      have hSe := hSgn m hm1 i hipos hmi
      have hTe := hTgn m hm1 l hlpos hml
      rw [mul_div_assoc 2 (i : ℝ) m, ← hwi] at hSe
      rw [mul_div_assoc 2 (l : ℝ) m, ← hwl] at hTe
      set Iφp : ℝ := ∫ x, Sj i x ^ p ∂μ with hIφp
      set Iψq : ℝ := ∫ x, Tj l x ^ q ∂μ with hIψq
      have hIφp_nn : 0 ≤ Iφp := by
        rw [hIφp]; exact integral_nonneg (fun x => Real.rpow_nonneg (hSj_nn i x) _)
      have hIψq_nn : 0 ≤ Iψq := by
        rw [hIψq]; exact integral_nonneg (fun x => Real.rpow_nonneg (hTj_nn l x) _)
      have hys := DifferentialGeometry.Analysis.Calculus.rpow_mul_le_of_weighted_bounds wi wl (CSf m) (CTf m) ΛS ΛT
        (NS m) (NT m) Iφp Iψq hwi_nn hwl_nn hwsum (hCSf_nn m) (hCTf_nn m) hΛS hΛT
        (hNS_nn m) (hNT_nn m) hIψq_nn hSe hTe
      have hNS_sum : NS m ^ 2 ≤
          ∑ a ∈ Finset.range (k + 1),
            NS a ^ 2 :=
        Finset.single_le_sum
          (f := fun a => NS a ^ 2)
          (fun a _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))
      have hNT_sum : NT m ^ 2 ≤
          ∑ b ∈ Finset.range (k + 1),
            NT b ^ 2 :=
        Finset.single_le_sum
          (f := fun b => NT b ^ 2)
          (fun b _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))
      have hwi_le1 : wi ≤ 1 := by
        rw [← hwsum]
        exact le_add_of_nonneg_right hwl_nn
      have hwl_le1 : wl ≤ 1 := by
        rw [← hwsum]
        exact le_add_of_nonneg_left hwi_nn
      calc ∫ x, Sj i x * Tj l x ∂μ
          ≤ Iφp ^ wi * Iψq ^ wl := hHolder
        _ ≤ CSf m * CTf m * (wi * (ΛT ^ 2 *
              NS m ^ 2)
            + wl * (ΛS ^ 2 *
              NT m ^ 2)) := hys
        _ ≤ Cbig * ((ΛT ^ 2 * ∑ a ∈ Finset.range (k + 1),
              NS a ^ 2)
            + (ΛS ^ 2 * ∑ b ∈ Finset.range (k + 1),
              NT b ^ 2)) := by
            refine le_trans (mul_le_mul_of_nonneg_right (hCSCT_le m hmk) ?_) ?_
            · have : 0 ≤ wi * (ΛT ^ 2 *
                  NS m ^ 2)
                + wl * (ΛS ^ 2 *
                  NT m ^ 2) := by positivity
              exact this
            · refine mul_le_mul_of_nonneg_left ?_ hCbig_nn
              have harm1 : wi * (ΛT ^ 2 *
                  NS m ^ 2) ≤
                  ΛT ^ 2 * ∑ a ∈ Finset.range (k + 1),
                    NS a ^ 2 := by
                calc wi * (ΛT ^ 2 *
                      NS m ^ 2)
                    ≤ 1 * (ΛT ^ 2 *
                      NS m ^ 2) :=
                      mul_le_mul_of_nonneg_right hwi_le1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                  _ = ΛT ^ 2 *
                      NS m ^ 2 := one_mul _
                  _ ≤ ΛT ^ 2 * ∑ a ∈ Finset.range (k + 1),
                        NS a ^ 2 :=
                      mul_le_mul_of_nonneg_left hNS_sum (sq_nonneg _)
              have harm2 : wl * (ΛS ^ 2 *
                  NT m ^ 2) ≤
                  ΛS ^ 2 * ∑ b ∈ Finset.range (k + 1),
                    NT b ^ 2 := by
                calc wl * (ΛS ^ 2 *
                      NT m ^ 2)
                    ≤ 1 * (ΛS ^ 2 *
                      NT m ^ 2) :=
                      mul_le_mul_of_nonneg_right hwl_le1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                  _ = ΛS ^ 2 *
                      NT m ^ 2 := one_mul _
                  _ ≤ ΛS ^ 2 * ∑ b ∈ Finset.range (k + 1),
                        NT b ^ 2 :=
                      mul_le_mul_of_nonneg_left hNT_sum (sq_nonneg _)
              exact add_le_add harm1 harm2

omit [BoundarylessManifold I M] in
theorem integral_iteratedCovGrad_fiberNormSq_prod_le
    (g : SmoothRiemannianMetric I M) (r s₁ s₂ k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Integration.L2.SmoothSections.SmoothCcTensor g r s₁) (T : Integration.L2.SmoothSections.SmoothCcTensor g 0 s₂)
        (ΛS ΛT : ℝ), 0 ≤ ΛS → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g r s₁ x (S.toSection x) ≤ ΛS ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 s₂ x (T.toSection x) ≤ ΛT ^ 2) →
        (∫ x, (∑ i ∈ Finset.range (k + 1),
            riemannianFiberNormSq (I := I) (M := M) g r (s₁ + i) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s₁ i S).toSection x)
              * ∑ l ∈ Finset.range (k + 1 - i),
                  riemannianFiberNormSq (I := I) (M := M) g 0 (s₂ + l) x
                    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s₂ l T).toSection x))
            ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
          C * (ΛT ^ 2 * ∑ i ∈ Finset.range (k + 1),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s₁ i S‖ ^ 2
              + ΛS ^ 2 * ∑ l ∈ Finset.range (k + 1),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s₂ l T‖ ^ 2) := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  set CSf : ℕ → ℝ := fun m =>
    if h : 1 ≤ m then
      (GagliardoNirenberg.FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs (I := I) (M := M) g r s₁ m
        h).choose
    else 0 with hCSf
  set CTf : ℕ → ℝ := fun m =>
    if h : 1 ≤ m then
      (GagliardoNirenberg.FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs (I := I) (M := M) g 0 s₂ m
        h).choose
    else 0 with hCTf
  have hCSf_nn : ∀ m, 0 ≤ CSf m := by
    intro m; rw [hCSf]; dsimp only; split
    · rename_i h
      exact (GagliardoNirenberg.FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
        (I := I) (M := M) g r s₁ m h).choose_spec.1
    · exact le_refl 0
  have hCTf_nn : ∀ m, 0 ≤ CTf m := by
    intro m; rw [hCTf]; dsimp only; split
    · rename_i h
      exact (GagliardoNirenberg.FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
        (I := I) (M := M) g 0 s₂ m h).choose_spec.1
    · exact le_refl 0
  set Cbig : ℝ := 1 + ∑ m ∈ Finset.range (k + 1), CSf m * CTf m with hCbig
  have hCbig1 : (1 : ℝ) ≤ Cbig := by
    rw [hCbig]
    have : (0 : ℝ) ≤ ∑ m ∈ Finset.range (k + 1), CSf m * CTf m :=
      Finset.sum_nonneg (fun m _ => mul_nonneg (hCSf_nn m) (hCTf_nn m))
    exact le_add_of_nonneg_right this
  have hCbig_nn : (0 : ℝ) ≤ Cbig := le_trans zero_le_one hCbig1
  have hCSCT_le : ∀ m, m ≤ k → CSf m * CTf m ≤ Cbig := by
    intro m hm
    rw [hCbig]
    have hmem : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hterm : CSf m * CTf m ≤ ∑ m' ∈ Finset.range (k + 1), CSf m' * CTf m' :=
      Finset.single_le_sum (fun m' _ => mul_nonneg (hCSf_nn m') (hCTf_nn m')) hmem
    exact le_trans hterm (le_add_of_nonneg_left zero_le_one)
  refine ⟨(k + 1) ^ 2 * Cbig, mul_nonneg (sq_nonneg _) hCbig_nn, ?_⟩
  intro S T ΛS ΛT hΛS hΛT hSsup hTsup
  set μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g with hμ
  set Sj : ℕ → M → ℝ := fun a x =>
    riemannianFiberNormSq (I := I) (M := M) g r (s₁ + a) x
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s₁ a S).toSection x) with hSj
  set Tj : ℕ → M → ℝ := fun b x =>
    riemannianFiberNormSq (I := I) (M := M) g 0 (s₂ + b) x
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s₂ b T).toSection x) with hTj
  have hSnorm : ∀ a, ∫ x, Sj a x ∂μ =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s₁ a S‖ ^ 2 := by
    intro a
    rw [hSj, hμ, Integration.L2.SmoothSections.SmoothCcTensor.norm_def]
    exact (Integration.L2.Tensor.tensorL2Norm_sq_eq_integral_riemannianFiberNormSq
      (I := I) (M := M) g r (s₁ + a) _).symm
  have hTnorm : ∀ b, ∫ x, Tj b x ∂μ =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s₂ b T‖ ^ 2 := by
    intro b
    rw [hTj, hμ, Integration.L2.SmoothSections.SmoothCcTensor.norm_def]
    exact (Integration.L2.Tensor.tensorL2Norm_sq_eq_integral_riemannianFiberNormSq
      (I := I) (M := M) g 0 (s₂ + b) _).symm
  have hSj_cont : ∀ a, Continuous (Sj a) := fun a => by
    rw [hSj]; exact GagliardoNirenberg.FiberNorm.continuous_riemannianFiberNormSq_section g r (s₁ + a) _
  have hTj_cont : ∀ b, Continuous (Tj b) := fun b => by
    rw [hTj]; exact GagliardoNirenberg.FiberNorm.continuous_riemannianFiberNormSq_section g 0 (s₂ + b) _
  have hSj_nn : ∀ a x, 0 ≤ Sj a x := fun a x => by
    rw [hSj]; exact riemannianFiberNormSq_nonneg (I := I) (M := M) g r (s₁ + a) x _
  have hTj_nn : ∀ b x, 0 ≤ Tj b x := fun b x => by
    rw [hTj]; exact riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s₂ + b) x _
  have hSj_int : ∀ a, Integrable (Sj a) μ := fun a => by
    rw [hμ]; exact (hSj_cont a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hTj_int : ∀ b, Integrable (Tj b) μ := fun b => by
    rw [hμ]; exact (hTj_cont b).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_cell : ∀ a b, Integrable (fun x => Sj a x * Tj b x) μ := fun a b => by
    rw [hμ]
    exact ((hSj_cont a).mul (hTj_cont b)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hSsup0 : ∀ x, Sj 0 x ≤ ΛS ^ 2 := by
    intro x; rw [hSj]; dsimp only
    rw [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero (I := I) g r s₁ S]
    exact hSsup x
  have hTsup0 : ∀ x, Tj 0 x ≤ ΛT ^ 2 := by
    intro x; rw [hTj]; dsimp only
    rw [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero (I := I) g 0 s₂ T]
    exact hTsup x
  let NS : ℕ → ℝ := fun a => ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s₁ a S‖
  let NT : ℕ → ℝ := fun b => ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s₂ b T‖
  have hAS_nn : 0 ≤ ΛT ^ 2 * ∑ a ∈ Finset.range (k + 1),
      NS a ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hAT_nn : 0 ≤ ΛS ^ 2 * ∑ b ∈ Finset.range (k + 1),
      NT b ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hSgn : ∀ m, 1 ≤ m → ∀ i, 0 < i → i < m →
      (∫ x, Sj i x ^ ((m : ℝ) / i) ∂μ) ^ ((i : ℝ) / m) ≤
        CSf m * ΛS ^ (2 * (1 - (i : ℝ) / m)) * NS m ^ (2 * (i : ℝ) / m) := by
    intro m hm i hi him
    have h := (GagliardoNirenberg.FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
      (I := I) (M := M) g r s₁ m hm).choose_spec.2 S ΛS hΛS hSsup i hi him
    have hCSf_m : (GagliardoNirenberg.FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
        (I := I) (M := M) g r s₁ m hm).choose = CSf m := by
      simp only [hCSf, dite_eq_left hm]
    rw [hCSf_m] at h
    rw [show Integration.L2.Pairing.tensorL2Norm (I := I) g r (s₁ + m)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s₁ m S).toFun = NS m from
      (Integration.L2.SmoothSections.SmoothCcTensor.norm_def
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s₁ m S)).symm] at h
    exact h
  have hTgn : ∀ m, 1 ≤ m → ∀ l, 0 < l → l < m →
      (∫ x, Tj l x ^ ((m : ℝ) / l) ∂μ) ^ ((l : ℝ) / m) ≤
        CTf m * ΛT ^ (2 * (1 - (l : ℝ) / m)) * NT m ^ (2 * (l : ℝ) / m) := by
    intro m hm l hl hlm
    have h := (GagliardoNirenberg.FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
      (I := I) (M := M) g 0 s₂ m hm).choose_spec.2 T ΛT hΛT hTsup l hl hlm
    have hCTf_m : (GagliardoNirenberg.FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
        (I := I) (M := M) g 0 s₂ m hm).choose = CTf m := by
      simp only [hCTf, dite_eq_left hm]
    rw [hCTf_m] at h
    rw [show Integration.L2.Pairing.tensorL2Norm (I := I) g 0 (s₂ + m)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s₂ m T).toFun = NT m from
      (Integration.L2.SmoothSections.SmoothCcTensor.norm_def
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s₂ m T)).symm] at h
    exact h
  have hcell := integral_diagonalProductGrid_cell_le μ Sj Tj NS NT CSf CTf k ΛS ΛT Cbig
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hΛS hΛT hCSf_nn hCTf_nn hCbig1
    hCSCT_le hSnorm hTnorm hSj_nn hTj_nn hSj_int hTj_int hSsup0 hTsup0
    (fun i l _ _ hpq => integral_mul_le_Lp_mul_Lq_of_nonneg g (Sj i) (Tj l)
      (hSj_cont i) (hTj_cont l) (hSj_nn i) (hTj_nn l) hpq) hSgn hTgn
  have hrw : (∫ x, ∑ i ∈ Finset.range (k + 1), Sj i x *
        ∑ l ∈ Finset.range (k + 1 - i), Tj l x ∂μ)
      = ∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k + 1 - i),
          ∫ x, Sj i x * Tj l x ∂μ := by
    rw [MeasureTheory.integral_finsetSum _
      (fun i _ => by
        rw [hμ]
        exact ((hSj_cont i).mul (continuous_finsetSum _
          (fun l _ => hTj_cont l))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show (∫ x, Sj i x * ∑ l ∈ Finset.range (k + 1 - i), Tj l x ∂μ)
          = ∫ x, ∑ l ∈ Finset.range (k + 1 - i), Sj i x * Tj l x ∂μ from by
        simp only [Finset.mul_sum],
      MeasureTheory.integral_finsetSum _ (fun l _ => hint_cell i l)]
  rw [hrw]
  have hsum_le : ∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k + 1 - i),
        ∫ x, Sj i x * Tj l x ∂μ ≤
      ∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k + 1 - i),
        Cbig * ((ΛT ^ 2 * ∑ a ∈ Finset.range (k + 1),
            NS a ^ 2)
          + (ΛS ^ 2 * ∑ b ∈ Finset.range (k + 1),
            NT b ^ 2)) := by
    refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun l hl => ?_))
    have hik : i ≤ k := by rw [Finset.mem_range] at hi; omega
    have hilk : i + l ≤ k := by
      rw [Finset.mem_range] at hi hl; omega
    exact hcell i hik l hilk
  refine le_trans hsum_le ?_
  set c : ℝ := Cbig * ((ΛT ^ 2 * ∑ a ∈ Finset.range (k + 1),
      NS a ^ 2)
    + (ΛS ^ 2 * ∑ b ∈ Finset.range (k + 1),
      NT b ^ 2)) with hc
  have hc_nn : 0 ≤ c := by
    rw [hc]; exact mul_nonneg hCbig_nn (add_nonneg hAS_nn hAT_nn)
  have hinner : ∀ i ∈ Finset.range (k + 1),
      (∑ _l ∈ Finset.range (k + 1 - i), c) ≤ (k + 1 : ℝ) * c := by
    intro i _
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (k + 1) i) hc_nn
  have hdouble : (∑ i ∈ Finset.range (k + 1), ∑ _l ∈ Finset.range (k + 1 - i), c)
      ≤ (k + 1 : ℝ) * ((k + 1 : ℝ) * c) := by
    calc (∑ i ∈ Finset.range (k + 1), ∑ _l ∈ Finset.range (k + 1 - i), c)
        ≤ ∑ _i ∈ Finset.range (k + 1), (k + 1 : ℝ) * c := Finset.sum_le_sum hinner
      _ = (k + 1 : ℝ) * ((k + 1 : ℝ) * c) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; push_cast; ring
  refine le_trans hdouble (le_of_eq ?_)
  rw [hc]
  ring

theorem ccTensorContract_topOrder_l2_twoTerm_mixed_le
    (g₀ : SmoothRiemannianMetric I M) (b₀ s₀ q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g₀ b₀ s₀) (W : SmoothCcTensor g₀ 0 b₀) (ΛΦ ΛW : ℝ),
        0 ≤ ΛΦ → 0 ≤ ΛW →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ b₀ s₀ x (Φ.toSection x) ≤ ΛΦ ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 b₀ x (W.toSection x) ≤ ΛW ^ 2) →
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s₀ q
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ s₀ Φ W)‖ ^ 2 ≤
          C * (ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2
              + ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2) := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  obtain ⟨Cgrid, hCgrid_nn, hCgrid⟩ :=
    integral_iteratedCovGrad_fiberNormSq_prod_le (I := I) g₀ b₀ s₀ b₀ q
  set Gk : ℝ := diagonalGridGrowthFactor (E := E) q with hGk
  have hGk_nn : 0 ≤ Gk := operatorFieldApplicationGdiag_nonneg (E := E) q
  refine ⟨Gk * Cgrid, by positivity, ?_⟩
  intro Φ W ΛΦ ΛW hΛΦ hΛW hΦsup hWsup
  set μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g₀ with hμ
  set P : SmoothCcTensor g₀ 0 s₀ := DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b₀ s₀ Φ W with hP
  have hLHS_eq : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s₀ q P‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s₀ + q) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s₀ q P).toSection x) ∂μ := by
    rw [hμ, Integration.L2.SmoothSections.SmoothCcTensor.norm_def
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s₀ q P)]
    have hfun : (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s₀ q P).toFun =
        fun x => DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I)
          (M := M) (r := 0) (s := s₀ + q) (x := x)
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s₀ q P).toSection x) := rfl
    rw [hfun]
    exact Integration.L2.Tensor.tensorL2Norm_sq_eq_integral_riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s₀ + q) _
  set grid : M → ℝ := fun x => ∑ i ∈ Finset.range (q + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ b₀ (s₀ + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ).toSection x)
        * ∑ l ∈ Finset.range (q + 1 - i),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (b₀ + l) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 b₀ l W).toSection x) with hgrid
  have hptwise : ∀ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s₀ + q) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s₀ q P).toSection x) ≤ Gk * grid x := by
    intro x
    rw [hGk, hgrid, hP]
    exact DifferentialGeometry.Analysis.Spectral.operatorFieldApplication_iteratedCovGrad_diagonalProductGrid_le (I := I) g₀ b₀ s₀ Φ W q
      x
  have hgrid_cont : Continuous grid := by
    rw [hgrid]
    refine continuous_finsetSum _ (fun i _ => (GagliardoNirenberg.FiberNorm.continuous_riemannianFiberNormSq_section g₀ b₀ (s₀ + i) _).mul ?_)
    exact continuous_finsetSum _ (fun l _ => GagliardoNirenberg.FiberNorm.continuous_riemannianFiberNormSq_section g₀ 0 (b₀ + l) _)
  have hgrid_int : Integrable grid μ := by
    rw [hμ]; exact hgrid_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono : ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s₀ + q) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s₀ q P).toSection x) ∂μ ≤
      Gk * ∫ x, grid x ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall (fun x =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (s₀ + q) x _)) ?_
      (Eventually.of_forall hptwise)
    exact hgrid_int.const_mul _
  have hgrid_bound := hCgrid Φ W ΛΦ ΛW hΛΦ hΛW hΦsup hWsup
  rw [hLHS_eq]
  calc ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s₀ + q) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s₀ q P).toSection x) ∂μ
      ≤ Gk * ∫ x, grid x ∂μ := hmono
    _ ≤ Gk * (Cgrid * (ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2
          + ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hGk_nn
        rw [hgrid]; exact hgrid_bound
    _ = Gk * Cgrid * (ΛW ^ 2 * ∑ i ∈ Finset.range (q + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ‖ ^ 2
          + ΛΦ ^ 2 * ∑ l ∈ Finset.range (q + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2) := by ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [BoundarylessManifold I M] in
theorem deTurckSmoothRemainderDiff_supercritical_pointwise_jet_le_fixedWindow
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) :
    ∃ Cemb : ℝ, 0 ≤ Cemb ∧
      ∀ (W : SmoothCcTensor g₀ 0 2) (x : M),
        (∑ m ∈ Finset.range 3,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m W).toSection x)) ≤
          Cemb ^ 2 * ∑ i ∈ Finset.range (a + 1 + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i W‖ ^ 2 := by
  classical
  obtain ⟨C0, hC0_nn, hC0⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g₀ 0 (2 + 0)
  obtain ⟨C1, hC1_nn, hC1⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g₀ 0 (2 + 1)
  obtain ⟨C2, hC2_nn, hC2⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g₀ 0 (2 + 2)
  set J : ℕ := Module.finrank ℝ E / 2 + 2 with hJ_def
  set D : ℝ := max C0 (max C1 C2) with hD_def
  have hD_nn : 0 ≤ D := by
    rw [hD_def]
    exact le_trans hC0_nn (le_max_left _ _)
  have hC0D : C0 ≤ D := by
    rw [hD_def]
    exact le_max_left _ _
  have hC1D : C1 ≤ D := by
    rw [hD_def]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2D : C2 ≤ D := by
    rw [hD_def]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨Real.sqrt (3 * D ^ 2), Real.sqrt_nonneg _, fun W x => ?_⟩
  set F : ℕ → ℝ := fun i => ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i W‖ ^ 2 with hF_def
  have hF_nn : ∀ i, 0 ≤ F i := fun i => by rw [hF_def]; exact sq_nonneg _
  set S : ℝ := ∑ i ∈ Finset.range (a + 1 + 1), F i with hS_def
  have hS_nn : 0 ≤ S := by
    rw [hS_def]
    exact Finset.sum_nonneg (fun i _ => hF_nn i)
  have hcomp_sum : ∀ q : ℕ,
      (∑ j ∈ Finset.range J,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + q) j
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q W)‖ ^ 2) =
        ∑ j ∈ Finset.range J, F (q + j) := by
    intro q
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hF_def]
    rw [iteratedCovGrad_comp_norm (I := I) (M := M) g₀ 2 q j W]
  have hsub : ∀ q ≤ 2, (∑ j ∈ Finset.range J, F (q + j)) ≤ S := by
    intro q hq
    rw [hS_def]
    have himg : (Finset.range J).image (fun j => q + j) ⊆
        Finset.range (a + 1 + 1) := by
      intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      rw [Finset.mem_range] at hj ⊢
      rw [hJ_def] at hj
      omega
    have hinj : ∀ j₁ ∈ Finset.range J, ∀ j₂ ∈ Finset.range J,
        q + j₁ = q + j₂ → j₁ = j₂ := by
      intro j₁ _ j₂ _ h
      omega
    calc (∑ j ∈ Finset.range J, F (q + j))
        = ∑ i ∈ (Finset.range J).image (fun j => q + j), F i :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ i ∈ Finset.range (a + 1 + 1), F i :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun i _ _ => hF_nn i)
  have hterm : ∀ q ≤ 2,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + q) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q W).toSection x) ≤ D ^ 2 * S := by
    intro q hq
    interval_cases q
    · have h := hC0 (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 W) x
      rw [hcomp_sum 0] at h
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 W).toSection x)
          ≤ C0 ^ 2 * ∑ j ∈ Finset.range J, F (0 + j) := h
        _ ≤ D ^ 2 * ∑ j ∈ Finset.range J, F (0 + j) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC0_nn hC0D 2)
              (Finset.sum_nonneg (fun j _ => hF_nn (0 + j)))
        _ ≤ D ^ 2 * S := mul_le_mul_of_nonneg_left (hsub 0 (by norm_num)) (sq_nonneg D)
    · have h := hC1 (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 W) x
      rw [hcomp_sum 1] at h
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 W).toSection x)
          ≤ C1 ^ 2 * ∑ j ∈ Finset.range J, F (1 + j) := h
        _ ≤ D ^ 2 * ∑ j ∈ Finset.range J, F (1 + j) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC1_nn hC1D 2)
              (Finset.sum_nonneg (fun j _ => hF_nn (1 + j)))
        _ ≤ D ^ 2 * S := mul_le_mul_of_nonneg_left (hsub 1 (by norm_num)) (sq_nonneg D)
    · have h := hC2 (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 W) x
      rw [hcomp_sum 2] at h
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 2) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 W).toSection x)
          ≤ C2 ^ 2 * ∑ j ∈ Finset.range J, F (2 + j) := h
        _ ≤ D ^ 2 * ∑ j ∈ Finset.range J, F (2 + j) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC2_nn hC2D 2)
              (Finset.sum_nonneg (fun j _ => hF_nn (2 + j)))
        _ ≤ D ^ 2 * S := mul_le_mul_of_nonneg_left (hsub 2 (by norm_num)) (sq_nonneg D)
  have hcol : (∑ q ∈ Finset.range 3,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + q) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q W).toSection x)) ≤ 3 * D ^ 2 * S := by
    have h := Finset.sum_le_sum (fun q hq =>
      hterm q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)))
    calc (∑ q ∈ Finset.range 3,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + q) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q W).toSection x))
        ≤ ∑ q ∈ Finset.range 3, D ^ 2 * S := h
      _ = 3 * D ^ 2 * S := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  rw [Real.sq_sqrt (by positivity)]
  exact hcol

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem normSq_iteratedCovGrad_iteratedCovGrad_eq
    (g₀ : SmoothRiemannianMetric I M) (m l : ℕ) (W : SmoothCcTensor g₀ 0 2) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m W)‖ ^ 2 =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + l) W‖ ^ 2 := by
  have hbridgeL : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m W)‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + m) + l) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m W)).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    rw [SmoothCcTensor.norm_def]
    exact Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq (I := I) (M := M) g₀ ((2 + m) + l)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m W))
  have hbridgeR : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + l) W‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (m + l)) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + l) W).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    rw [SmoothCcTensor.norm_def]
    exact Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq (I := I) (M := M) g₀ (2 + (m + l))
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + l) W)
  rw [hbridgeL, hbridgeR]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  have hrw := Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g₀ 0 2 m l W x
  simpa only [Nat.add_assoc] using hrw

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem jetSum_iteratedCovGrad_iteratedCovGrad_le
    (g₀ : SmoothRiemannianMetric I M) (q m : ℕ) (W : SmoothCcTensor g₀ 0 2) :
    (∑ l ∈ Finset.range (q + 1),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m W)‖ ^ 2) ≤
      ∑ i ∈ Finset.range (q + m + 1), ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i W‖ ^ 2 := by
  rw [show (∑ l ∈ Finset.range (q + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + m) l (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m W)‖ ^ 2) =
      ∑ l ∈ Finset.range (q + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + l) W‖ ^ 2 from
    Finset.sum_congr rfl (fun l _ => normSq_iteratedCovGrad_iteratedCovGrad_eq (I := I) g₀ m l W)]
  set f : ℕ → ℝ := fun i => ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i W‖ ^ 2 with hf_def
  have hf_nn : ∀ i, 0 ≤ f i := fun i => sq_nonneg _
  have himg : (Finset.range (q + 1)).image (fun l => m + l) ⊆ Finset.range (q + m + 1) := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨l, hl, rfl⟩ := hi
    rw [Finset.mem_range] at hl ⊢
    omega
  have hinj : ∀ l₁ ∈ Finset.range (q + 1), ∀ l₂ ∈ Finset.range (q + 1),
      m + l₁ = m + l₂ → l₁ = l₂ := fun l₁ _ l₂ _ h => by omega
  calc (∑ l ∈ Finset.range (q + 1), f (m + l))
      = ∑ i ∈ (Finset.range (q + 1)).image (fun l => m + l), f i :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ i ∈ Finset.range (q + m + 1), f i :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun i _ _ => hf_nn i)

end DifferentialGeometry.Analysis.Spectral

end
