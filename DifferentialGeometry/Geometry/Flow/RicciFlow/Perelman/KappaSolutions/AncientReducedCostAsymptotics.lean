module

public import DifferentialGeometry.Analysis.Asymptotics.MultiplicativeComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedCostDyadicComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.BaseTimeComparison
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance instTopologicalSpaceAncientReducedCostAsymptotics : TopologicalSpace F.M := F.topology
local instance instChartedSpaceAncientReducedCostAsymptotics : ChartedSpace H F.M := F.charted
local instance instIsManifoldAncientReducedCostAsymptotics : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

omit [I.Boundaryless] in
private theorem lCost_nonneg_of_ancient_time
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {T tau : ℝ} (hT : T ≤ 0) (htau : 0 ≤ tau) (p q : F.M) :
    0 ≤ lCost F.S T p q tau := by
  obtain ⟨R, hR⟩ := hF.globalScalarBound
  exact lCost_nonneg_of_scalar_nonneg F.S T htau
    (fun s hs x => (hR (T - s) ((sub_le_self T hs.1).trans hT) x).1) p q

theorem exists_ancientKappa_lCost_baseTime_mul_add_bounds
    (hdim : 2 ≤ Module.finrank ℝ E) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) {d delta : ℝ}
    (hd : 0 < d) (hdelta : 0 < delta) :
    ∃ C T : ℝ, 0 ≤ C ∧ d < T ∧ ∀ tau > T, ∀ p q : F.M,
      lCost F.S (-d) p q (tau - d) ≤ (1 + delta) * lCost F.S 0 p q tau + C ∧
      lCost F.S 0 p q tau ≤ (1 + delta) * lCost F.S (-d) p q (tau - d) + C := by
  obtain ⟨R, hR, hforward⟩ := exists_ancientKappa_lCost_terminal_le_sqrt_mul_add F hF
  obtain ⟨B, hB, hreverse⟩ := exists_ancientKappa_lCost_shift_le_mul_terminal_add F hdim hF
  obtain ⟨n, hn⟩ := exists_nat_gt (16 / delta)
  have hfrac : 16 / (n + 1 : ℝ) ≤ delta := by
    apply (div_le_iff₀ (by positivity : 0 < (n + 1 : ℝ))).mpr
    have h := (div_lt_iff₀ hdelta).mp hn
    calc
      16 ≤ (n : ℝ) * delta := h.le
      _ ≤ (n + 1 : ℝ) * delta :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hdelta.le
      _ = delta * (n + 1 : ℝ) := mul_comm _ _
  let a : ℝ := Real.sqrt (d / delta) + 1
  let L : ℝ := 2 * Real.sqrt d + 1
  have ha : 0 < a := by dsimp only [a]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hdL : 4 * d ≤ L ^ 2 := by
    dsimp only [L]
    calc
      4 * d = (2 * Real.sqrt d) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hd.le]
        norm_num
      _ ≤ (2 * Real.sqrt d + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) 2
  have hda : d ≤ delta * a ^ 2 := by
    have hs := Real.sq_sqrt (div_nonneg hd.le hdelta.le)
    have hdiv : delta * (d / delta) = d := mul_div_cancel₀ d hdelta.ne'
    have hlarge : d / delta ≤ a ^ 2 := by
      dsimp only [a]
      calc
        d / delta = (Real.sqrt (d / delta)) ^ 2 := hs.symm
        _ ≤ (Real.sqrt (d / delta) + 1) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2
    exact hdiv ▸ mul_le_mul_of_nonneg_left hlarge hdelta.le
  have hfactor : Real.sqrt (a ^ 2 + d) / a ≤ 1 + delta := by
    apply (div_le_iff₀ ha).mpr
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by positivity) ha.le, ?_⟩
    have hdeltaOne : (1 : ℝ) ≤ 1 + delta := le_add_of_nonneg_right hdelta.le
    have hdeltaFactor : 1 + delta ≤ (1 + delta) ^ 2 := by
      calc
        1 + delta = (1 + delta) * 1 := (mul_one _).symm
        _ ≤ (1 + delta) * (1 + delta) :=
          mul_le_mul_of_nonneg_left hdeltaOne (zero_le_one.trans hdeltaOne)
        _ = (1 + delta) ^ 2 := (pow_two _).symm
    calc
      a ^ 2 + d ≤ a ^ 2 + delta * a ^ 2 := add_le_add le_rfl hda
      _ = (1 + delta) * a ^ 2 := by rw [add_mul, one_mul]
      _ ≤ (1 + delta) ^ 2 * a ^ 2 :=
        mul_le_mul_of_nonneg_right hdeltaFactor (sq_nonneg a)
      _ = ((1 + delta) * a) ^ 2 := (mul_pow _ _ 2).symm
  let C1 : ℝ := 2 * R * (Real.sqrt (a ^ 2 + d)) ^ 3
  let C2 : ℝ := B * (L * (4 : ℝ) ^ n) ^ 3
  let T : ℝ := max (a ^ 2 + d) ((L * (4 : ℝ) ^ n) ^ 2) + d + 1
  have hC1 : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hC2 : 0 ≤ C2 := by dsimp only [C2]; positivity
  have hT : d < T := by
    dsimp only [T]
    have hmax := (sq_nonneg (L * (4 : ℝ) ^ n)).trans (le_max_right (a ^ 2 + d) _)
    linarith only [hmax]
  refine ⟨max C1 C2, T, hC1.trans (le_max_left _ _), hT, ?_⟩
  intro tau htau p q
  have hforwardTime : a ^ 2 + d < tau := by
    have hmax := le_max_left (a ^ 2 + d) ((L * (4 : ℝ) ^ n) ^ 2)
    dsimp only [T] at htau
    linarith only [hmax, htau, hd]
  have hreverseTime : (L * (4 : ℝ) ^ n) ^ 2 < tau := by
    have hmax := le_max_right (a ^ 2 + d) ((L * (4 : ℝ) ^ n) ^ 2)
    dsimp only [T] at htau
    linarith only [hmax, htau, hd]
  have hpos : 0 < tau := hd.trans (hT.trans htau)
  have hsigma : 0 < tau - d := sub_pos.mpr (hT.trans htau)
  constructor
  · apply (hreverse d L tau n hd hL hdL hreverseTime p q).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add_right hfrac 1)
        (lCost_nonneg_of_ancient_time F hF le_rfl hpos.le p q))
      (le_max_right C1 C2)
  · apply (hforward d a tau hd.le ha hforwardTime p q).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_right hfactor
        (lCost_nonneg_of_ancient_time F hF (neg_nonpos.mpr hd.le) hsigma.le p q))
      (le_max_left C1 C2)

theorem tendsto_lCost_baseTime_sub_div_sqrt_of_redLength_le
    (hdim : 2 ≤ Module.finrank ℝ E) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) {d : ℝ} (hd : 0 < d)
    (p : F.M) {tau : ℕ → ℝ} (htau : Tendsto tau atTop atTop) (q : ℕ → F.M)
    {A : ℝ} (hbound : ∀ᶠ i in atTop, redLength F.S 0 p (q i) (tau i) ≤ A) :
    Tendsto (fun i =>
      lCost F.S (-d) p (q i) (tau i - d) / (2 * Real.sqrt (tau i)) -
        redLength F.S 0 p (q i) (tau i)) atTop (𝓝 0) := by
  apply DifferentialGeometry.Analysis.tendsto_sub_zero_of_mul_add_div_sqrt_bounds htau hbound
  · intro delta hdelta
    obtain ⟨C, T, _, _, hcompare⟩ :=
      exists_ancientKappa_lCost_baseTime_mul_add_bounds F hdim hF hd hdelta
    refine ⟨C / 2, ?_⟩
    filter_upwards [htau.eventually_gt_atTop (max T 0)] with i hi
    have ht : T < tau i := lt_of_le_of_lt (le_max_left _ _) hi
    have hpos : 0 < tau i := lt_of_le_of_lt (le_max_right _ _) hi
    have h := div_le_div_of_nonneg_right ((hcompare (tau i) ht p (q i)).1)
      (by positivity : 0 ≤ 2 * Real.sqrt (tau i))
    change lCost F.S (-d) p (q i) (tau i - d) / (2 * Real.sqrt (tau i)) ≤ _
    exact h.trans_eq (by unfold redLength; ring)
  · intro delta hdelta
    obtain ⟨C, T, _, _, hcompare⟩ :=
      exists_ancientKappa_lCost_baseTime_mul_add_bounds F hdim hF hd hdelta
    refine ⟨C / 2, ?_⟩
    filter_upwards [htau.eventually_gt_atTop (max T 0)] with i hi
    have ht : T < tau i := lt_of_le_of_lt (le_max_left _ _) hi
    have hpos : 0 < tau i := lt_of_le_of_lt (le_max_right _ _) hi
    have h := div_le_div_of_nonneg_right ((hcompare (tau i) ht p (q i)).2)
      (by positivity : 0 ≤ 2 * Real.sqrt (tau i))
    change redLength F.S 0 p (q i) (tau i) ≤ _
    exact h.trans_eq (by ring)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
