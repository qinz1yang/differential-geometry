module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem dist_lt_and_coord_lt_of_affine_comparison {X : Type*} [PseudoMetricSpace X] {ρ : X → ℝ}
    (hρ : ∀ p, 0 < ρ p) {Λ Δ σc : ℝ} (hlip : LipschitzWith (Real.toNNReal Λ) ρ) (hΔ : 1 ≤ Δ)
    (hΛ : 0 ≤ Λ) (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    {ηi ηj ζj t : X → ℝ} {i j : X} (hself : ηj j = 0)
    (hηlip : ∀ y z, |ηj y - ηj z| ≤ max (1 + σc) 0 / ρ j * dist y z)
    (hplat : ∀ x ∈ ball j (100 * Δ * ρ j), |ηj x| ≤ 8 * Δ → t x / ρ x ≤ 8 * Δ → ζj x = 1)
    {q q' : X} (hq'i : dist q' i < 41 / 10 * Δ * ρ i) (hqq' : dist q q' < 42 / 10 * Δ * ρ i)
    (hη' : |ηi q' - ηi q| < Δ / 100) (ht' : t q' / ρ q' < Δ / 100)
    (htq : t q / ρ q ≤ 401 / 100 * Δ) {R : ℝ} (hR : R ≤ 2 * Δ) (hq'j : dist q' j < R * ρ j) :
    ζj q' = 1 ∧ q' ∈ ball i (20 * Δ * ρ i) ∧
      ∀ a θ c : ℝ, (a = 1 ∨ a = -1) → θ ≤ 1 / 100 →
        (∀ x ∈ ball i (20 * Δ * ρ i), |ρ j / ρ i * ηj x - (a * ηi x + c)| < θ) →
        dist q j < 7 * Δ * ρ j ∧ |ηj q| < 1001 / 1000 * R + 31 / 1000 * Δ ∧ ζj q = 1 := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hri := hρ i
  have hrj := hρ j
  have hκ : Δ * Λ ≤ 1 / 10 ^ 10 := by linarith only [hlam]
  have hq'j2 : dist q' j < 2 * Δ * ρ j := by
    exact lt_of_lt_of_le hq'j (mul_le_mul_of_nonneg_right hR hrj.le)
  have hij : dist i j < 41 / 10 * Δ * ρ i + 2 * Δ * ρ j := by
    have h := dist_triangle i q' j
    rw [dist_comm i q'] at h
    linarith only [h, hq'i, hq'j2]
  have hρij : |ρ j - ρ i| ≤ 41 / 10 * (Δ * Λ) * ρ i + 2 * (Δ * Λ) * ρ j := by
    have h1 := hlip.dist_le_mul j i
    rw [Real.coe_toNNReal _ hΛ, Real.dist_eq, dist_comm] at h1
    have h2 : Λ * dist i j ≤ Λ * (41 / 10 * Δ * ρ i + 2 * Δ * ρ j) :=
      mul_le_mul_of_nonneg_left hij.le hΛ
    linarith only [h1, h2]
  have hκi : (Δ * Λ) * ρ i ≤ 1 / 10 ^ 10 * ρ i := mul_le_mul_of_nonneg_right hκ hri.le
  have hκj : (Δ * Λ) * ρ j ≤ 1 / 10 ^ 10 * ρ j := mul_le_mul_of_nonneg_right hκ hrj.le
  have hr1 : 99 / 100 * ρ i ≤ ρ j := by
    linarith only [(abs_le.mp hρij).1, hκi, hκj, hri]
  have hlip' := hηlip q' j
  rw [hself, sub_zero] at hlip'
  have hmax : max (1 + σc) 0 ≤ 1001 / 1000 := max_le (by linarith only [hσc]) (by norm_num)
  have hcq' : |ηj q'| < 1001 / 1000 * R := by
    have h1 : max (1 + σc) 0 / ρ j * dist q' j ≤ 1001 / 1000 / ρ j * dist q' j :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmax hrj.le) dist_nonneg
    have h2 : 1001 / 1000 / ρ j * dist q' j < 1001 / 1000 / ρ j * (R * ρ j) :=
      mul_lt_mul_of_pos_left hq'j (by positivity)
    have h3 : 1001 / 1000 / ρ j * (R * ρ j) = 1001 / 1000 * R := by
      field_simp
    linarith only [hlip', h1, h2, h3]
  have hDj : 0 < Δ * ρ j := mul_pos hΔ0 hrj
  have hDi : 0 < Δ * ρ i := mul_pos hΔ0 hri
  have hq'jB : q' ∈ ball j (100 * Δ * ρ j) := by
    rw [mem_ball]
    linarith only [hq'j2, hDj]
  have hζq' : ζj q' = 1 := hplat q' hq'jB
    (by linarith only [hcq', hR, hΔ]) (by linarith only [ht', hΔ])
  have hq'D : q' ∈ ball i (20 * Δ * ρ i) := by
    rw [mem_ball]
    linarith only [hq'i, hDi]
  refine ⟨hζq', hq'D, fun a θ c ha hθ hEC => ?_⟩
  have hqD : q ∈ ball i (20 * Δ * ρ i) := by
    rw [mem_ball]
    have h := dist_triangle q q' i
    linarith only [h, hqq', hq'i, hDi]
  have h1 := hEC q hqD
  have h2 := hEC q' hq'D
  set sj := ρ j / ρ i with hsj
  have hsj99 : 99 / 100 ≤ sj := by
    rw [hsj, le_div_iff₀ hri]
    exact hr1
  have hdiff : sj * |ηj q - ηj q'| < 3 / 100 * Δ := by
    have hai : |a * ηi q - a * ηi q'| < Δ / 100 := by
      rcases ha with rfl | rfl
      · rw [one_mul, one_mul, abs_sub_comm]
        exact hη'
      · have he : -1 * ηi q - -1 * ηi q' = ηi q' - ηi q := by ring
        rw [he]
        exact hη'
    have hs0 : 0 ≤ sj := by linarith only [hsj99]
    rw [← abs_of_nonneg hs0, ← abs_mul, mul_sub]
    have h3 := abs_sub_le (sj * ηj q) (a * ηi q + c) (sj * ηj q')
    have h4 := abs_sub_le (a * ηi q + c) (a * ηi q' + c) (sj * ηj q')
    have h5 : (a * ηi q + c) - (a * ηi q' + c) = a * ηi q - a * ηi q' := by ring
    rw [h5] at h4
    rw [abs_sub_comm (a * ηi q' + c)] at h4
    linarith only [h3, h4, h1, h2, hai, hθ, hΔ]
  have hdiff' : |ηj q - ηj q'| < 31 / 1000 * Δ := by
    have h3 : 99 / 100 * |ηj q - ηj q'| ≤ sj * |ηj q - ηj q'| :=
      mul_le_mul_of_nonneg_right hsj99 (abs_nonneg _)
    linarith only [h3, hdiff, hΔ]
  have hcq : |ηj q| < 1001 / 1000 * R + 31 / 1000 * Δ := by
    have h3 := abs_sub_abs_le_abs_sub (ηj q) (ηj q')
    linarith only [h3, hcq', hdiff']
  have hqj : dist q j < 7 * Δ * ρ j := by
    have h3 := dist_triangle q q' j
    have h4 : 99 / 100 * (Δ * ρ i) ≤ Δ * ρ j := by
      have h := mul_le_mul_of_nonneg_left hr1 hΔ0.le
      linarith only [h]
    linarith only [h3, h4, hqq', hq'j2, hDj]
  have hqjB : q ∈ ball j (100 * Δ * ρ j) := by
    rw [mem_ball]
    linarith only [hqj, hDj]
  exact ⟨hqj, hcq, hplat q hqjB (by linarith only [hcq, hR, hΔ])
    (by linarith only [htq, hΔ])⟩

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis.Calculus

theorem lt_two_mul_of_local_comparison_emetric
    {X : Type*} [PseudoEMetricSpace X] {x : X} {ρ C M N : ℝ} {f : X → ℝ}
    (hf : ContinuousOn f (Metric.eball x (ENNReal.ofReal ρ))) (hC : 1 ≤ C) (hM : 0 < M)
    (hNM : N ≤ M) (hx : f x ≤ M) (hρ : 0 < ρ)
    (hρM : ρ ^ 2 * (2 * C * M) ≤ 1)
    (hball : IsPreconnected (Metric.eball x (ENNReal.ofReal ρ)))
    (hloc : ∀ y, edist x y < ENNReal.ofReal ρ → N < f y →
      ∃ U : Set X, IsOpen U ∧ y ∈ U ∧
        Metric.eball y (ENNReal.ofReal (Real.sqrt (f y))⁻¹) ⊆ U ∧
        ∀ z ∈ U, C⁻¹ * f y ≤ f z) :
    ∀ y, edist x y < ENNReal.ofReal ρ → f y < 2 * C * M := by
  set L : ℝ := 2 * C * M with hLdef
  have hL2 : 2 * M ≤ L := by rw [hLdef]; nlinarith
  have hLpos : 0 < L := by linarith
  have hNL : N < L := by linarith only [hNM, hM, hL2]
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hρs : ρ * Real.sqrt L ≤ 1 := by
    have h2 : (ρ * Real.sqrt L) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hLpos.le]
      exact hρM
    nlinarith [mul_nonneg hρ.le hsL.le]
  have hρL : ρ ≤ (Real.sqrt L)⁻¹ := by
    rw [← one_div, le_div_iff₀ hsL]
    exact hρs
  have hBopen : IsOpen (Metric.eball x (ENNReal.ofReal ρ)) := Metric.isOpen_eball
  have hxB : x ∈ Metric.eball x (ENNReal.ofReal ρ) := by
    rw [Metric.mem_eball, edist_self]
    exact ENNReal.ofReal_pos.mpr hρ
  have hFcont : Continuous (fun y : Metric.eball x (ENNReal.ofReal ρ) => f y) := hf.domRestrict
  have hBpre : PreconnectedSpace (Metric.eball x (ENNReal.ofReal ρ)) :=
    isPreconnected_iff_preconnectedSpace.mp hball
  have hmain : (univ : Set (Metric.eball x (ENNReal.ofReal ρ))) ⊆
      {y | f (y : X) < L} := by
    refine IsPreconnected.subset_of_closure_inter_subset
      (isPreconnected_univ (α := Metric.eball x (ENNReal.ofReal ρ)))
      (isOpen_lt hFcont continuous_const) ⟨⟨x, hxB⟩, mem_univ _, ?_⟩ ?_
    · change f x < L
      linarith
    · intro y hy
      have hyL : f (y : X) ≤ L := by
        have hclosed : IsClosed {z : Metric.eball x (ENNReal.ofReal ρ) | f (z : X) ≤ L} :=
          isClosed_le hFcont continuous_const
        have hsub : {z : Metric.eball x (ENNReal.ofReal ρ) | f (z : X) < L} ⊆
            {z | f (z : X) ≤ L} := fun z hz => show f (z : X) ≤ L from le_of_lt hz
        exact (closure_minimal hsub hclosed) hy.1
      by_contra hnot
      have hyEq : f (y : X) = L := le_antisymm hyL (not_lt.mp hnot)
      have hyB : edist x (y : X) < ENNReal.ofReal ρ := by
        have h := y.2
        rw [Metric.mem_eball] at h
        rwa [edist_comm] at h
      have hyN : N < f (y : X) := by
        rw [hyEq]
        exact hNL
      obtain ⟨U, hUopen, hyU, hballU, hUle⟩ := hloc (y : X) hyB hyN
      have hyx : edist x (y : X) < ENNReal.ofReal (Real.sqrt L)⁻¹ :=
        hyB.trans_le (ENNReal.ofReal_le_ofReal hρL)
      have hxU : x ∈ U := hballU (by
        rw [Metric.mem_eball, hyEq]
        exact hyx)
      have hfx : C⁻¹ * f (y : X) ≤ f x := hUle x hxU
      have hCL : C⁻¹ * L = 2 * M := by
        rw [hLdef]
        field_simp
      have hval : C⁻¹ * f (y : X) = 2 * M := by
        rw [hyEq, hCL]
      linarith
  intro y hy
  have hyB : y ∈ Metric.eball x (ENNReal.ofReal ρ) := by
    rw [Metric.mem_eball]
    rwa [edist_comm]
  exact hmain (mem_univ ⟨y, hyB⟩)

theorem lt_two_mul_of_local_comparison
    {X : Type*} [PseudoMetricSpace X] {x : X} {ρ C M N : ℝ} {f : X → ℝ}
    (hf : ContinuousOn f (Metric.ball x ρ)) (hC : 1 ≤ C) (hM : 0 < M)
    (hN : 0 ≤ N) (hNM : N ≤ M) (hx : f x ≤ M) (hρ : 0 < ρ)
    (hρM : ρ ^ 2 * (2 * C * M) ≤ 1) (hball : IsPreconnected (Metric.ball x ρ))
    (hloc : ∀ y, dist x y < ρ → N < f y →
      ∃ U : Set X, IsOpen U ∧ y ∈ U ∧
        Metric.ball y (Real.sqrt (f y))⁻¹ ⊆ U ∧
        ∀ z ∈ U, C⁻¹ * f y ≤ f z) :
    ∀ y, dist x y < ρ → f y < 2 * C * M := by
  have hballE : Metric.ball x ρ = Metric.eball x (ENNReal.ofReal ρ) := by
    ext y
    rw [Metric.mem_ball, Metric.mem_eball, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff hρ]
  have hfE : ContinuousOn f (Metric.eball x (ENNReal.ofReal ρ)) := by
    rwa [← hballE]
  have hball' : IsPreconnected (Metric.eball x (ENNReal.ofReal ρ)) := by
    rwa [← hballE]
  have hloc' : ∀ y, edist x y < ENNReal.ofReal ρ → N < f y →
      ∃ U : Set X, IsOpen U ∧ y ∈ U ∧
        Metric.eball y (ENNReal.ofReal (Real.sqrt (f y))⁻¹) ⊆ U ∧
        ∀ z ∈ U, C⁻¹ * f y ≤ f z := by
    intro y hy hyN
    have hdy : dist x y < ρ := by
      have h := hy
      rw [edist_dist] at h
      exact (ENNReal.ofReal_lt_ofReal_iff hρ).mp h
    obtain ⟨U, hU, hyU, hsub, hle⟩ := hloc y hdy hyN
    refine ⟨U, hU, hyU, ?_, hle⟩
    have hpos : 0 < (Real.sqrt (f y))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_le_of_lt hN hyN))
    have hEq : Metric.ball y (Real.sqrt (f y))⁻¹ =
        Metric.eball y (ENNReal.ofReal (Real.sqrt (f y))⁻¹) := by
      ext z
      rw [Metric.mem_ball, Metric.mem_eball, edist_dist,
        ENNReal.ofReal_lt_ofReal_iff hpos]
    rwa [hEq] at hsub
  have hres := lt_two_mul_of_local_comparison_emetric (x := x) (ρ := ρ) (C := C) (M := M)
    (N := N) (f := f) hfE hC hM hNM hx hρ hρM hball' hloc'
  intro y hy
  refine hres y ?_
  rw [edist_dist]
  exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hy

end DifferentialGeometry.Analysis.Calculus

end

section LocalExponentialComparison

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace DifferentialGeometry.Analysis

theorem continuousOn_of_local_exp_comparison (A : ℝ → ℝ) (T : ℝ)
    (h : ∀ t₀, T ≤ t₀ → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t, T ≤ t → |t - t₀| < δ →
      A t ≤ Real.exp ε * A t₀ ∧ A t₀ ≤ Real.exp ε * A t) :
    ContinuousOn A (Ici T) := by
  have key : ∀ (t₀ : ℝ), T ≤ t₀ → ∀ (ε : ℝ), 0 < ε →
      ∀ᶠ t in 𝓝[Ici T] t₀, A t ≤ Real.exp ε * A t₀ ∧ A t₀ ≤ Real.exp ε * A t := by
    intro t₀ ht₀ ε hε
    obtain ⟨δ, hδ, hδ'⟩ := h t₀ ht₀ ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun t hdist ht => ?_⟩
    rw [Real.dist_eq] at hdist
    exact hδ' t ht hdist
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a ha
    have hlim : Tendsto (fun ε : ℝ => Real.exp (-ε) * A t₀) (𝓝 0) (𝓝 (A t₀)) := by
      have h1 : Tendsto (fun ε : ℝ => Real.exp (-ε)) (𝓝 0) (𝓝 1) := by
        have := (Real.continuous_exp.comp continuous_neg).tendsto 0
        simpa [Function.comp_def] using this
      simpa using h1.mul_const (A t₀)
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), a < Real.exp (-ε) * A t₀ :=
      hlim.eventually (lt_mem_nhds ha)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
    have hε : 0 < δ / 2 := half_pos hδ
    have hεa : a < Real.exp (-(δ / 2)) * A t₀ := by
      apply hδ'
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact half_lt_self hδ
    refine (key t₀ ht₀ (δ / 2) hε).mono fun t ht => lt_of_lt_of_le hεa ?_
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact ht.2
  · intro b hb
    have hlim : Tendsto (fun ε : ℝ => Real.exp ε * A t₀) (𝓝 0) (𝓝 (A t₀)) := by
      have h1 : Tendsto (fun ε : ℝ => Real.exp ε) (𝓝 0) (𝓝 1) := by
        have := Real.continuous_exp.tendsto 0
        simpa using this
      simpa using h1.mul_const (A t₀)
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), Real.exp ε * A t₀ < b :=
      hlim.eventually (gt_mem_nhds hb)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
    have hε : 0 < δ / 2 := half_pos hδ
    have hεb : Real.exp (δ / 2) * A t₀ < b := by
      apply hδ'
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact half_lt_self hδ
    exact (key t₀ ht₀ (δ / 2) hε).mono fun t ht => lt_of_le_of_lt ht.1 hεb

end DifferentialGeometry.Analysis

end

end LocalExponentialComparison

section RelativeError

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

theorem quadratic_comparison_of_relative_error
    {a b epsilon : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hepsilon : 0 < epsilon)
    (herror : |b - a| ≤ epsilon / (1 + epsilon) * a) :
    b ≤ (1 + epsilon) ^ 2 * a ∧ a ≤ (1 + epsilon) ^ 2 * b := by
  have hL : 0 < 1 + epsilon := by linarith
  have hcoef : epsilon / (1 + epsilon) ≤ epsilon :=
    div_le_self hepsilon.le (by linarith)
  have hsq : 1 + epsilon ≤ (1 + epsilon) ^ 2 := by nlinarith
  have hupper : b ≤ (1 + epsilon) * a := by
    have hmul := mul_le_mul_of_nonneg_right hcoef ha
    have habs := (abs_le.mp herror).2
    nlinarith
  have hdivision : a / (1 + epsilon) = a - epsilon / (1 + epsilon) * a := by
    field_simp [ne_of_gt hL]
    ring
  have hlower : a ≤ (1 + epsilon) * b := by
    have hdiv : a / (1 + epsilon) ≤ b := by
      rw [hdivision]
      have habs := (abs_le.mp herror).1
      linarith
    simpa only [mul_comm] using (div_le_iff₀ hL).1 hdiv
  exact ⟨hupper.trans (mul_le_mul_of_nonneg_right hsq ha),
    hlower.trans (mul_le_mul_of_nonneg_right hsq hb)⟩

end DifferentialGeometry

end

end RelativeError
