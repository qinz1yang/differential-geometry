module

public import Mathlib.Analysis.Calculus.TangentCone.Real
public import DifferentialGeometry.Analysis.Parabolic.Bernstein.Reaction
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.AffineBarrier

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

theorem scalar_linear_reaction_bound_compact
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ) (T : ℝ) (hT : 0 < T)
    (X : ℝ → (x : M) → TangentSpace I x) (u : ℝ → M → ℝ)
    (a b A : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (htime : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hspace : ∀ t ∈ Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hinit : ∀ x : M, u 0 x ≤ A)
    (hheat : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      parabolicOperatorWithDrift G T X u t x ≤ a * u t x + b) :
    ∀ t ∈ Icc 0 T, ∀ x : M, u t x ≤ Real.exp (a * t) * (A + b * t) := by
  let F : ℝ → M → ℝ := fun t x => Real.exp (-a * t) * u t x
  have hscale : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-a * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hFtime : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt ℝ (fun s => F s x) (Icc 0 T) t :=
    fun t ht hp x => ((hscale.differentiable (by simp)) t).differentiableWithinAt.mul
      (htime t ht hp x)
  have hFsmooth : ∀ t ∈ Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (F t) :=
    fun t ht hp => contMDiff_const.mul (hspace t ht hp)
  have hFcont : ContinuousOn (fun p : ℝ × M => (A + b * p.1) - F p.1 p.2)
      (spacetimeSlab (M := M) T) := by
    have he : Continuous (fun p : ℝ × M => Real.exp (-a * p.1)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    exact (continuous_const.add (continuous_const.mul continuous_fst)).continuousOn.sub
      (he.continuousOn.mul hu)
  have hFbound : ∀ t ∈ Icc 0 T, ∀ x : M, F t x ≤ A + b * t := by
    apply scalar_subsolution_affine_bound G T X F A b hFcont hFtime
      (fun t ht hp x => (hFsmooth t ht hp).mdifferentiableAt (by simp))
      (fun t ht hp x => gradientFun_mdiffAt (G.metric t) (hFsmooth t ht hp) x)
    · intro x
      simpa only [F, mul_zero, Real.exp_zero, one_mul] using hinit x
    · intro t ht hp x
      have hid := parabolic_exp_rescale_identity G T a X u t ((uniqueDiffOn_Icc hT) t ht)
        (fun y => (hspace t ht hp).mdifferentiableAt (by simp)) x
        (gradientFun_mdiffAt (G.metric t) (hspace t ht hp) x) (htime t ht hp x)
        ((hscale.differentiable (by simp)) t).differentiableWithinAt
      change parabolicOperatorWithDrift G T X F t x = _ at hid
      rw [hid]
      have hsub : parabolicOperatorWithDrift G T X u t x - a * u t x ≤ b := by
        linarith [hheat t ht hp x]
      have hexp : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      exact (mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp hb)
  intro t ht x
  have h := mul_le_mul_of_nonneg_left (hFbound t ht x) (Real.exp_pos (a * t)).le
  have he : Real.exp (a * t) * F t x = u t x := by
    dsimp only [F]
    rw [← mul_assoc, ← Real.exp_add]
    simp only [neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  rwa [he] at h
end DifferentialGeometry.Analysis

end

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Analysis

def endpointTowerBound (c K T : ℝ) (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => K ^ 2
  | n + 1 =>
    let L := endpointTowerBound c K T A n
    let a := ((n + 2 : ℕ) : ℝ) * c * (K + L)
    L + Real.exp (a * T) * (A (n + 1) ^ 2 + a * T)

theorem endpointTowerBound_nonneg (c K T : ℝ) (A : ℕ → ℝ)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hT : 0 ≤ T) (n : ℕ) :
    0 ≤ endpointTowerBound c K T A n := by
  induction n with
  | zero => exact sq_nonneg K
  | succ n ih =>
    simp only [endpointTowerBound]
    positivity

theorem endpointTowerBound_mono_time (c K t T : ℝ) (A : ℕ → ℝ)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (ht : 0 ≤ t) (htT : t ≤ T) (N : ℕ) :
    endpointTowerBound c K t A N ≤ endpointTowerBound c K T A N := by
  have hT : 0 ≤ T := ht.trans htT
  induction N with
  | zero => exact le_rfl
  | succ n ih =>
      have hl := endpointTowerBound_nonneg c K t A hc hK ht n
      have hr := endpointTowerBound_nonneg c K T A hc hK hT n
      simp only [endpointTowerBound]
      gcongr

theorem endpoint_tower_reaction_le (w : ℕ → ℝ) (c K L : ℝ) (k : ℕ)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hw : ∀ j ≤ k, 0 ≤ w j) (hzero : w 0 ≤ K ^ 2)
    (hlower : ∀ j < k, w j ≤ L) :
    (∑ j ∈ Finset.range (k + 1),
      c * Real.sqrt (w j) * Real.sqrt (w (k - j)) * Real.sqrt (w k)) ≤
      ((k + 1 : ℕ) : ℝ) * c * (K + L) * (w k + 1) := by
  have hwk := hw k le_rfl
  have hs0 : Real.sqrt (w 0) ≤ K :=
    (Real.sqrt_le_sqrt hzero).trans_eq (Real.sqrt_sq hK)
  have hsq : Real.sqrt (w k) * Real.sqrt (w k) = w k := Real.mul_self_sqrt hwk
  have hboundary : Real.sqrt (w 0) * w k ≤ (K + L) * (w k + 1) := by
    apply (mul_le_mul_of_nonneg_right hs0 hwk).trans
    nlinarith [mul_nonneg hL hwk]
  have htop : Real.sqrt (w k) ≤ w k + 1 := by
    nlinarith [Real.sq_sqrt hwk, sq_nonneg (Real.sqrt (w k) - 1)]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      c * Real.sqrt (w j) * Real.sqrt (w (k - j)) * Real.sqrt (w k) ≤
        c * (K + L) * (w k + 1) := by
    have hjk : j ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    have hraw : Real.sqrt (w j) * Real.sqrt (w (k - j)) * Real.sqrt (w k) ≤
        (K + L) * (w k + 1) := by
      by_cases hj0 : j = 0
      · subst j
        simpa only [Nat.sub_zero, mul_assoc, hsq] using hboundary
      by_cases hjtop : j = k
      · subst j
        calc Real.sqrt (w k) * Real.sqrt (w (k - k)) * Real.sqrt (w k)
            = Real.sqrt (w 0) * (Real.sqrt (w k) * Real.sqrt (w k)) := by
              rw [Nat.sub_self]; ring
          _ ≤ (K + L) * (w k + 1) := by rw [hsq]; exact hboundary
      have hjlt : j < k := lt_of_le_of_ne hjk hjtop
      have hkjlt : k - j < k := by omega
      have hpair : Real.sqrt (w j) * Real.sqrt (w (k - j)) ≤ L := by
        nlinarith [Real.sq_sqrt (hw j hjk), Real.sq_sqrt (hw (k - j) (Nat.sub_le _ _)),
          sq_nonneg (Real.sqrt (w j) - Real.sqrt (w (k - j))),
          hlower j hjlt, hlower (k - j) hkjlt]
      calc Real.sqrt (w j) * Real.sqrt (w (k - j)) * Real.sqrt (w k)
          ≤ L * Real.sqrt (w k) := mul_le_mul_of_nonneg_right hpair (Real.sqrt_nonneg _)
        _ ≤ L * (w k + 1) := mul_le_mul_of_nonneg_left htop hL
        _ ≤ (K + L) * (w k + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hraw hc]
  calc (∑ j ∈ Finset.range (k + 1),
      c * Real.sqrt (w j) * Real.sqrt (w (k - j)) * Real.sqrt (w k))
      ≤ ∑ _j ∈ Finset.range (k + 1), c * (K + L) * (w k + 1) := Finset.sum_le_sum hterm
    _ = ((k + 1 : ℕ) : ℝ) * c * (K + L) * (w k + 1) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

theorem endpoint_tower_bound_compact
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ) (T : ℝ) (hT : 0 < T)
    (w : ℕ → ℝ → M → ℝ) (N : ℕ) (c K : ℝ) (A : ℕ → ℝ)
    (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hwnonneg : ∀ k ≤ N + 1, ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ w k t x)
    (hwzero : ∀ t ∈ Icc 0 T, ∀ x, w 0 t x ≤ K ^ 2)
    (hcont : ∀ k ≤ N, ContinuousOn (fun p : ℝ × M => w k p.1 p.2) (Icc 0 T ×ˢ univ))
    (htime : ∀ k ≤ N, ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      DifferentiableWithinAt ℝ (fun s => w k s x) (Icc 0 T) t)
    (hspace : ∀ k ≤ N, ∀ t ∈ Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (w k t))
    (hinit : ∀ k ≤ N, ∀ x, w k 0 x ≤ A k ^ 2)
    (hheat : ∀ k ≤ N, ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      parabolicOperatorWithDrift G T (fun _ _ => 0) (w k) t x ≤
        -2 * w (k + 1) t x + towerReactionSum w c k t x) :
    ∀ k ≤ N, ∀ t ∈ Icc 0 T, ∀ x, w k t x ≤ endpointTowerBound c K T A N := by
  have hlevels : ∀ n, n ≤ N → ∀ k ≤ n, ∀ t ∈ Icc 0 T, ∀ x,
      w k t x ≤ endpointTowerBound c K T A n := by
    intro n
    induction n with
    | zero =>
      intro _ k hk t ht x
      have he : k = 0 := by omega
      subst k
      exact hwzero t ht x
    | succ n ih =>
      intro hn
      let L := endpointTowerBound c K T A n
      let a := ((n + 2 : ℕ) : ℝ) * c * (K + L)
      have hL : 0 ≤ L := endpointTowerBound_nonneg c K T A hc hK hT.le n
      have ha : 0 ≤ a := by dsimp only [a]; positivity
      have hlower := ih (by omega : n ≤ N)
      have hlinear : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
          parabolicOperatorWithDrift G T (fun _ _ => 0) (w (n + 1)) t x ≤
            a * w (n + 1) t x + a := by
        intro t ht hp x
        have hr := endpoint_tower_reaction_le (fun j => w j t x) c K L (n + 1)
          hc hK hL (fun j hj => hwnonneg j (by omega) t ht x)
          (hwzero t ht x) (fun j hj => hlower j (by omega) t ht x)
        have hnext := hwnonneg (n + 1 + 1) (by omega) t ht x
        have he := hheat (n + 1) hn t ht hp x
        change towerReactionSum w c (n + 1) t x ≤ a * (w (n + 1) t x + 1) at hr
        nlinarith
      have hnew := scalar_linear_reaction_bound_compact G T hT (fun _ _ => 0)
        (w (n + 1)) a a (A (n + 1) ^ 2) ha ha (hcont (n + 1) hn)
        (htime (n + 1) hn) (hspace (n + 1) hn) (hinit (n + 1) hn) hlinear
      intro k hk t ht x
      have hlarge : 0 ≤ Real.exp (a * T) * (A (n + 1) ^ 2 + a * T) := by positivity
      change w k t x ≤ L + Real.exp (a * T) * (A (n + 1) ^ 2 + a * T)
      by_cases hkn : k ≤ n
      · exact (hlower k hkn t ht x).trans (le_add_of_nonneg_right hlarge)
      have he : k = n + 1 := by omega
      subst k
      apply (hnew t ht x).trans
      have hat : a * t ≤ a * T := mul_le_mul_of_nonneg_left ht.2 ha
      have hexp : Real.exp (a * t) ≤ Real.exp (a * T) := Real.exp_le_exp.mpr hat
      have hp : 0 ≤ A (n + 1) ^ 2 + a * t := add_nonneg (sq_nonneg _) (mul_nonneg ha ht.1)
      have hb := mul_le_mul hexp (add_le_add le_rfl hat) hp (Real.exp_pos _).le
      exact hb.trans (le_add_of_nonneg_left hL)
  exact hlevels N le_rfl
end DifferentialGeometry.Analysis
