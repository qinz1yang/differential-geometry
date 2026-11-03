module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic
public import DifferentialGeometry.Topology.MetricSpace.SegmentConcatenation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter BoundedContinuousFunction
open scoped Topology NNReal ENNReal

namespace Metric

section MetricSpace
variable {X : Type*} [MetricSpace X]

theorem dist_eq_mul_of_lipschitz_interval {L : ℝ≥0}
    (f : Icc (0 : ℝ) 1 → X) (hf : LipschitzWith L f)
    (hend : dist (f ⟨0, by norm_num⟩) (f ⟨1, by norm_num⟩) = (L : ℝ)) :
    ∀ s t, dist (f s) (f t) = (L : ℝ) * dist s t := by
  have hordered (s t : Icc (0 : ℝ) 1) (hst : (s : ℝ) ≤ t) :
      dist (f s) (f t) = (L : ℝ) * dist s t := by
    let z : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let o : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    have hzs := hf.dist_le_mul z s
    have hto := hf.dist_le_mul t o
    have hst' := hf.dist_le_mul s t
    change dist (f z) (f s) ≤ (L : ℝ) * |0 - (s : ℝ)| at hzs
    change dist (f t) (f o) ≤ (L : ℝ) * |(t : ℝ) - 1| at hto
    change dist (f s) (f t) ≤ (L : ℝ) * |(s : ℝ) - (t : ℝ)| at hst'
    rw [zero_sub, abs_neg, abs_of_nonneg s.property.1] at hzs
    rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)] at hto
    rw [abs_of_nonpos (sub_nonpos.mpr hst)] at hst'
    have htri₁ := dist_triangle (f z) (f s) (f o)
    have htri₂ := dist_triangle (f s) (f t) (f o)
    have hfull : dist (f z) (f o) = (L : ℝ) := hend
    rw [hfull] at htri₁
    change dist (f s) (f t) = (L : ℝ) * |(s : ℝ) - (t : ℝ)|
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith
  intro s t
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · exact hordered s t hst
  · calc
      _ = dist (f t) (f s) := dist_comm _ _
      _ = (L : ℝ) * dist t s := hordered t s hts
      _ = _ := by rw [dist_comm t s]

end MetricSpace

section PseudoEMetricSpace
variable {X : Type*} [PseudoEMetricSpace X]

theorem edist_of_minimizing_geodesic {x y : X} {γ : ℝ → X} {L : ℝ≥0}
    (hxy : edist x y = (L : ℝ≥0∞))
    (hγ : LipschitzOnWith L γ (Icc (0 : ℝ) 1))
    (_h0 : γ 0 = x) (_h1 : γ 1 = y)
    (hmin : ∀ t ∈ Icc (0 : ℝ) 1,
      edist x (γ t) = ENNReal.ofReal (t * (L : ℝ)) ∧
      edist (γ t) y = ENNReal.ofReal ((1 - t) * (L : ℝ))) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      edist (γ s) (γ t) = ENNReal.ofReal (|s - t| * (L : ℝ)) := by
  have hLnonneg : 0 ≤ (L : ℝ) := L.property
  have hfinite (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      edist (γ s) (γ t) ≠ ⊤ := by
    have hle := hγ hs ht
    have hst : edist s t ≠ ⊤ := by
      rw [edist_dist s t]
      exact ENNReal.ofReal_ne_top
    have hmul : (L : ℝ≥0∞) * edist s t ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hst
    exact ne_top_of_le_ne_top hmul hle
  have hordered (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (hst : s ≤ t) :
      edist (γ s) (γ t) = ENNReal.ofReal (|s - t| * (L : ℝ)) := by
    have hfin := hfinite s t hs ht
    have hupper : (edist (γ s) (γ t)).toReal ≤ |s - t| * (L : ℝ) := by
      have hle := hγ hs ht
      have hsttop : edist s t ≠ ⊤ := by
        rw [edist_dist s t]
        exact ENNReal.ofReal_ne_top
      have hmul : (L : ℝ≥0∞) * edist s t ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top hsttop
      have hmono := ENNReal.toReal_mono hmul hle
      rw [edist_dist s t, ENNReal.toReal_mul, ENNReal.coe_toReal,
        Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] at hmono
      simpa [mul_comm] using hmono
    have hxfin : edist x (γ s) ≠ ⊤ := by
      rw [(hmin s hs).1]
      exact ENNReal.ofReal_ne_top
    have hyfin : edist (γ t) y ≠ ⊤ := by
      rw [(hmin t ht).2]
      exact ENNReal.ofReal_ne_top
    have hsumfin : edist x (γ s) + edist (γ s) (γ t) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hxfin, hfin⟩
    have htri : edist x y ≤
        (edist x (γ s) + edist (γ s) (γ t)) + edist (γ t) y := by
      calc
        edist x y ≤ edist x (γ s) + edist (γ s) y := edist_triangle _ _ _
        _ ≤ edist x (γ s) + (edist (γ s) (γ t) + edist (γ t) y) :=
          add_le_add (le_refl _) (edist_triangle (γ s) (γ t) y)
        _ = (edist x (γ s) + edist (γ s) (γ t)) + edist (γ t) y := by
          rw [add_assoc]
    have hmono := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hsumfin, hyfin⟩) htri
    rw [ENNReal.toReal_add hsumfin hyfin, ENNReal.toReal_add hxfin hfin,
      hxy, ENNReal.coe_toReal, (hmin s hs).1, (hmin t ht).2,
      ENNReal.toReal_ofReal (mul_nonneg hs.1 hLnonneg),
      ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr ht.2) hLnonneg)] at hmono
    have hlower : (t - s) * (L : ℝ) ≤ (edist (γ s) (γ t)).toReal := by
      linarith
    have habs : |s - t| = t - s := by
      rw [abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    have hmain : (edist (γ s) (γ t)).toReal = |s - t| * (L : ℝ) := by
      rw [habs]
      exact le_antisymm (by simpa [habs] using hupper) hlower
    rw [← hmain, ENNReal.ofReal_toReal hfin]
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact hordered s t hs ht hst
  · rw [edist_comm, abs_sub_comm]
    exact hordered t s ht hs hts

end PseudoEMetricSpace

section MetricSpace
variable {X : Type*} [MetricSpace X]

theorem dist_of_minimizing_geodesic {x y : X} {γ : ℝ → X} {L : ℝ≥0}
    (hxy : dist x y = (L : ℝ))
    (hγ : LipschitzOnWith L γ (Icc (0 : ℝ) 1))
    (h0 : γ 0 = x) (h1 : γ 1 = y)
    (hmin : ∀ t ∈ Icc (0 : ℝ) 1,
      dist x (γ t) = t * dist x y ∧ dist (γ t) y = (1 - t) * dist x y) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y := by
  have hxyE : edist x y = (L : ℝ≥0∞) := by
    rw [edist_dist, hxy, ENNReal.ofReal_coe_nnreal]
  have hminE : ∀ t ∈ Icc (0 : ℝ) 1,
      edist x (γ t) = ENNReal.ofReal (t * (L : ℝ)) ∧
      edist (γ t) y = ENNReal.ofReal ((1 - t) * (L : ℝ)) := by
    intro t ht
    constructor
    · rw [edist_dist, (hmin t ht).1, hxy]
    · rw [edist_dist, (hmin t ht).2, hxy]
  have h := edist_of_minimizing_geodesic hxyE hγ h0 h1 hminE
  intro s hs t ht
  have hs' := h s hs t ht
  rw [edist_dist] at hs'
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (dist_nonneg)
    (mul_nonneg (abs_nonneg _) L.property)).mp hs'
  simpa [hxy, abs_sub_comm, mul_comm] using hreal

private theorem exists_dyadic_chain
    (hm : ∀ a b : X, ∃ m, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2)
    (n : ℕ) (a b : X) :
    ∃ f : ℕ → X, f 0 = a ∧ f (2 ^ n) = b ∧
      ∀ k < 2 ^ n, dist (f k) (f (k + 1)) ≤ dist a b * (1 / 2 : ℝ) ^ n := by
  induction n generalizing a b with
  | zero =>
    refine ⟨fun k => if k = 0 then a else b, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro k hk
      have hk0 : k = 0 := by simpa using hk
      simp [hk0]
  | succ n ih =>
    obtain ⟨m, ham, hmb⟩ := hm a b
    obtain ⟨f, hf0, hfend, hf⟩ := ih a m
    obtain ⟨g, hg0, hgend, hg⟩ := ih m b
    let N := 2 ^ n
    have hN : 0 < N := by dsimp [N]; positivity
    let F : ℕ → X := fun k => if k < N then f k else g (k - N)
    have hleft (k : ℕ) (hk : k ≤ N) : F k = f k := by
      by_cases hlt : k < N
      · simp [F, hlt]
      · have heq : k = N := by omega
        subst k
        simp [F, hg0, N, hfend]
    have hright (k : ℕ) (hk : N ≤ k) : F k = g (k - N) := by
      simp [F, not_lt.mpr hk]
    have hpow : 2 ^ (n + 1) = N + N := by simp [N, pow_succ, Nat.mul_two]
    refine ⟨F, ?_, ?_, ?_⟩
    · rw [hleft 0 (by omega), hf0]
    · rw [hpow, hright (N + N) (by omega)]
      simpa only [Nat.add_sub_cancel_left, N] using hgend
    · intro k hk
      rw [hpow] at hk
      by_cases hkN : k < N
      · rw [hleft k (by omega), hleft (k + 1) (by omega)]
        have hh := hf k hkN
        rw [ham] at hh
        have he : dist a b / 2 * (1 / 2 : ℝ) ^ n =
            dist a b * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
        exact hh.trans_eq he
      · rw [hright k (by omega), hright (k + 1) (by omega)]
        have hsub : k + 1 - N = (k - N) + 1 := by omega
        rw [hsub]
        have hh := hg (k - N) (by omega)
        rw [hmb] at hh
        have he : dist a b / 2 * (1 / 2 : ℝ) ^ n =
            dist a b * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
        exact hh.trans_eq he

private theorem chain_dist_le (f : ℕ → X) {N : ℕ} {δ : ℝ}
    (h : ∀ k < N, dist (f k) (f (k + 1)) ≤ δ) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ N) : dist (f i) (f j) ≤ (j - i : ℕ) * δ := by
  calc
    dist (f i) (f j) ≤ ∑ k ∈ Finset.Ico i j, δ :=
      dist_le_Ico_sum_of_dist_le hij (fun hki hkj => h _ (lt_of_lt_of_le hkj hj))
    _ = (j - i : ℕ) * δ := by simp

private theorem exists_unit_metric_segment_of_midpoints [ProperSpace X]
    (hm : ∀ a b : X, ∃ m, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2)
    (a b : X) :
    ∃ f : Icc (0 : ℝ) 1 → X, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t := by
  classical
  let D := dist a b
  let δ : ℕ → ℝ := fun n => D * (1 / 2 : ℝ) ^ n
  have hD : 0 ≤ D := dist_nonneg
  have hδ (n : ℕ) : 0 ≤ δ n := mul_nonneg hD (by positivity)
  have hprod (n : ℕ) : (2 ^ n : ℕ) * δ n = D := by
    dsimp only [δ]
    push_cast
    calc
      (2 : ℝ) ^ n * (D * (1 / 2 : ℝ) ^ n) =
          D * ((2 : ℝ) * (1 / 2)) ^ n := by rw [mul_pow]; ring
      _ = D := by norm_num
  choose c hc0 hcend hcstep using fun n => exists_dyadic_chain hm n a b
  let k (n : ℕ) (t : Icc (0 : ℝ) 1) : ℕ := ⌊(t : ℝ) * (2 ^ n : ℕ)⌋₊
  have hk (n : ℕ) (t : Icc (0 : ℝ) 1) : k n t ≤ 2 ^ n := by
    dsimp only [k]
    calc
      ⌊(t : ℝ) * (2 ^ n : ℕ)⌋₊ ≤ ⌊((2 ^ n : ℕ) : ℝ)⌋₊ :=
        Nat.floor_mono (by nlinarith [t.property.2, (show (0 : ℝ) ≤ (2 ^ n : ℕ) from Nat.cast_nonneg _)])
      _ = 2 ^ n := Nat.floor_natCast _
  let g (n : ℕ) (t : Icc (0 : ℝ) 1) := c n (k n t)
  have hball (n : ℕ) (t : Icc (0 : ℝ) 1) : g n t ∈ closedBall a D := by
    have hh := chain_dist_le (c n) (hcstep n) (Nat.zero_le (k n t)) (hk n t)
    rw [hc0 n] at hh
    have hh' : dist a (g n t) ≤ (k n t : ℝ) * δ n := by
      simpa only [g, δ, D, Nat.sub_zero] using hh
    change dist (g n t) a ≤ D
    rw [dist_comm]
    exact hh'.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk n t)) (hδ n)).trans_eq
      (hprod n))
  have hordered (n : ℕ) (s t : Icc (0 : ℝ) 1) (hst : (s : ℝ) ≤ t) :
      dist (g n s) (g n t) ≤ D * dist s t + δ n := by
    have hks : k n s ≤ k n t :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg (2 ^ n)))
    have hslo := Nat.lt_floor_add_one ((s : ℝ) * (2 ^ n : ℕ))
    have hthi := Nat.floor_le (mul_nonneg t.property.1 (Nat.cast_nonneg (2 ^ n)))
    have hdiff : (k n t : ℝ) - (k n s : ℝ) ≤
        ((t : ℝ) - (s : ℝ)) * (2 ^ n : ℕ) + 1 := by
      dsimp only [k]
      nlinarith only [hslo, hthi]
    have hstDist : dist s t = (t : ℝ) - (s : ℝ) := by
      change |(s : ℝ) - (t : ℝ)| = (t : ℝ) - (s : ℝ)
      rw [abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    have hh := chain_dist_le (c n) (hcstep n) hks (hk n t)
    rw [Nat.cast_sub hks] at hh
    change dist (g n s) (g n t) ≤ _ at hh
    rw [hstDist]
    calc
      dist (g n s) (g n t) ≤ ((k n t : ℝ) - (k n s : ℝ)) * δ n := hh
      _ ≤ (((t : ℝ) - (s : ℝ)) * (2 ^ n : ℕ) + 1) * δ n :=
        mul_le_mul_of_nonneg_right hdiff (hδ n)
      _ = ((t : ℝ) - (s : ℝ)) * ((2 ^ n : ℕ) * δ n) + δ n := by ring
      _ = D * ((t : ℝ) - (s : ℝ)) + δ n := by rw [hprod]; ring
  have hdist (n : ℕ) (s t : Icc (0 : ℝ) 1) :
      dist (g n s) (g n t) ≤ D * dist s t + δ n := by
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · exact hordered n s t hst
    · rw [dist_comm (g n s) (g n t), dist_comm s t]
      exact hordered n t s hts
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hcompact (t : Icc (0 : ℝ) 1) : ∃ x ∈ closedBall a D,
      Tendsto (fun n => g n t) U (𝓝 x) := by
    apply (isCompact_closedBall a D).ultrafilter_le_nhds
      (Ultrafilter.map (fun n => g n t) U)
    apply le_principal_iff.mpr
    change ∀ᶠ n in (U : Filter ℕ), g n t ∈ closedBall a D
    exact Eventually.of_forall (fun n => hball n t)
  choose F hFball hconv using hcompact
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, mul_zero] using (tendsto_const_nhds (x := D)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
  let L : ℝ≥0 := ⟨D, hD⟩
  have hLip : LipschitzWith L F := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have hh := le_of_tendsto_of_tendsto ((hconv s).dist (hconv t))
      (tendsto_const_nhds.add (hδlim.mono_left hU))
      (Eventually.of_forall (fun n => hdist n s t))
    change dist (F s) (F t) ≤ D * dist s t
    simpa only [add_zero] using hh
  have hzero : ∀ n, g n ⟨0, by norm_num⟩ = a := by
    intro n
    simpa only [g, k, zero_mul, Nat.floor_zero] using hc0 n
  have hone : ∀ n, g n ⟨1, by norm_num⟩ = b := by
    intro n
    simpa only [g, k, one_mul, Nat.floor_natCast] using hcend n
  have hFzero : F ⟨0, by norm_num⟩ = a :=
    tendsto_nhds_unique (hconv ⟨0, by norm_num⟩)
      (by simpa only [hzero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) U (𝓝 a)))
  have hFone : F ⟨1, by norm_num⟩ = b :=
    tendsto_nhds_unique (hconv ⟨1, by norm_num⟩)
      (by simpa only [hone] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => b) U (𝓝 b)))
  refine ⟨F, hLip.continuous, hFzero, hFone, ?_⟩
  apply dist_eq_mul_of_lipschitz_interval F hLip
  rw [hFzero, hFone]
  rfl

theorem exists_isometricSegment_of_midpoints [ProperSpace X]
    (hm : ∀ a b : X, ∃ m, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2)
    (a b : X) :
    ∃ γ : Icc (0 : ℝ) (dist a b) → X, Isometry γ ∧
      γ ⟨0, le_rfl, dist_nonneg⟩ = a ∧
      γ ⟨dist a b, dist_nonneg, le_rfl⟩ = b := by
  obtain ⟨f, _hf, hf0, hf1, hfd⟩ := exists_unit_metric_segment_of_midpoints hm a b
  exact exists_isometric_segment_of_dist_eq_mul hf0 hf1 hfd

theorem exists_isometricSegment_of_compact_lipschitz_curves
    {K : Set X} (hK : IsCompact K) {L : ℝ≥0} {p q : X} (hpq : dist p q = (L : ℝ))
    (c : ℕ → ℝ → X)
    (hc : ∀ n, ContinuousOn (c n) (Icc (0 : ℝ) 1))
    (hmem : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, c n s ∈ K)
    (hLip : ∀ n, LipschitzOnWith L (c n) (Icc (0 : ℝ) 1))
    (hp : Tendsto (fun n => c n 0) atTop (𝓝 p))
    (hq : Tendsto (fun n => c n 1) atTop (𝓝 q)) :
    ∃ f : Icc (0 : ℝ) 1 → X, Continuous f ∧
      f ⟨0, by norm_num⟩ = p ∧ f ⟨1, by norm_num⟩ = q ∧
      (∀ s, f s ∈ K) ∧ ∀ s t, dist (f s) (f t) = (L : ℝ) * dist s t := by
  let T := Icc (0 : ℝ) 1
  let F (n : ℕ) : T →ᵇ X :=
    BoundedContinuousFunction.mkOfCompact ⟨fun s => c n s, (hc n).domRestrict⟩
  have hLF (n : ℕ) : LipschitzWith L (F n) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    exact (lipschitzOnWith_iff_dist_le_mul.mp (hLip n)) a a.property b b.property
  let A := range F
  have hEA : Equicontinuous (fun f : A => ((f : T →ᵇ X) : T → X)) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ L
    intro f
    obtain ⟨n, hn⟩ := f.property
    rw [← hn]
    exact hLF n
  have hAcpt : IsCompact (closure A) := by
    apply BoundedContinuousFunction.arzela_ascoli K hK A
    · intro f s hf
      obtain ⟨n, rfl⟩ := hf
      exact hmem n s s.property
    · exact hEA
  obtain ⟨f, _hf, phi, hphi, hlim⟩ :=
    hAcpt.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have heval (s : T) : Tendsto (fun n => F (phi n) s) atTop (𝓝 (f s)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const s).continuous.tendsto f).comp hlim
  have hfl : LipschitzWith L f := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    exact le_of_tendsto ((heval a).dist (heval b))
      (Eventually.of_forall (fun n => (hLF (phi n)).dist_le_mul a b))
  have hzero : f ⟨0, by norm_num [T]⟩ = p :=
    tendsto_nhds_unique (heval ⟨0, by norm_num [T]⟩) (hp.comp hphi.tendsto_atTop)
  have hone : f ⟨1, by norm_num [T]⟩ = q :=
    tendsto_nhds_unique (heval ⟨1, by norm_num [T]⟩) (hq.comp hphi.tendsto_atTop)
  refine ⟨f, f.continuous, hzero, hone, ?_, ?_⟩
  · intro s
    exact hK.isClosed.mem_of_tendsto (heval s)
      (Eventually.of_forall (fun n => hmem (phi n) s s.property))
  · apply dist_eq_mul_of_lipschitz_interval f hfl
    rw [hzero, hone]
    exact hpq

end MetricSpace

end Metric
