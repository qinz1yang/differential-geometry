module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Semicontinuity.Basic
public import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

section QuadraticFormContinuityBody

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

open DifferentialGeometry.Geometry.Metric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def metricFiberDataOfBilinear
    (q : V →L[ℝ] V →L[ℝ] ℝ)
    (hq_symm : ∀ v w, q v w = q w v)
    (hq_pos : ∀ v, v ≠ 0 → 0 < q v v) :
    MetricFiberData V := by
  classical
  refine MetricFiberData.ofFlat
    { toFun := fun v => (q v).toLinearMap
      map_add' := ?_
      map_smul' := ?_ }
    ?_ hq_symm ?_
  · intro v w
    ext z
    exact congrArg (fun L : V →L[ℝ] ℝ => L z) (map_add q v w)
  · intro c v
    ext z
    exact congrArg (fun L : V →L[ℝ] ℝ => L z) (map_smul q c v)
  · intro v w h
    have hsub : q (v - w) = 0 := by
      ext z
      rw [map_sub, sub_apply]
      exact sub_eq_zero.mpr (congrArg (fun L : Module.Dual ℝ V => L z) h)
    have hzero : q (v - w) (v - w) = 0 := by
      simpa using congrArg (fun L : V →L[ℝ] ℝ => L (v - w)) hsub
    by_contra hne
    exact (ne_of_gt (hq_pos (v - w) (sub_ne_zero.mpr hne))) hzero
  · intro v
    by_cases hv : v = 0
    · subst v
      simp
    · exact (hq_pos v hv).le

private theorem metricFiberDataOfBilinear_inner
    (q : V →L[ℝ] V →L[ℝ] ℝ)
    (hq_symm : ∀ v w, q v w = q w v)
    (hq_pos : ∀ v, v ≠ 0 → 0 < q v v)
    (v w : V) :
    (metricFiberDataOfBilinear q hq_symm hq_pos).inner v w = q v w := rfl

theorem exists_Icc_quadraticForm_sub_le_of_continuousOn
    (q : V →L[ℝ] V →L[ℝ] ℝ)
    (hq_symm : ∀ v w, q v w = q w v)
    (hq_pos : ∀ v, v ≠ 0 → 0 < q v v)
    (g : ℝ → V →L[ℝ] V →L[ℝ] ℝ) {a b δ : ℝ}
    (hab : a < b) (hδ : 0 < δ)
    (hcont : ContinuousOn
      (fun p : ℝ × {v : V // q v v = 1} => g p.1 p.2.1 p.2.1)
      (Set.Ico a b ×ˢ Set.univ))
    (hga : g a = q) :
    ∃ T : ℝ, 0 < T ∧ a + T < b ∧
      ∀ t ∈ Set.Icc a (a + T), ∀ v, q v v = 1 →
        |g t v v - q v v| ≤ δ := by
  classical
  let Dq := metricFiberDataOfBilinear q hq_symm hq_pos
  let Ssub : Set V := {v : V | q v v = 1}
  let S := {v : V // q v v = 1}
  have hqcont : Continuous (fun v : V => q v v) := by continuity
  have hclosed : IsClosed Ssub := isClosed_eq hqcont continuous_const
  have hsub : Ssub ⊆ {v : V | Dq.inner v v ≤ 1} := by
    intro v hv
    change (metricFiberDataOfBilinear q hq_symm hq_pos).inner v v ≤ 1
    rw [metricFiberDataOfBilinear_inner]
    exact le_of_eq hv
  have hcompact : IsCompact Ssub :=
    (Dq.isCompact_inner_self_le 1).of_isClosed_subset hclosed hsub
  have hcompactS : IsCompact (Set.univ : Set S) :=
    isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp hcompact)
  let c := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  let F : ℝ × S → ℝ := fun p => g p.1 p.2.1 p.2.1
  have hcontK : ContinuousOn F (Set.Icc a c ×ˢ (Set.univ : Set S)) := by
    apply hcont.mono
    intro p hp
    exact ⟨⟨hp.1.1, lt_of_le_of_lt hp.1.2 hcb⟩, hp.2⟩
  have hcompactK : IsCompact (Set.Icc a c ×ˢ (Set.univ : Set S)) :=
    isCompact_Icc.prod hcompactS
  have hUnif : UniformContinuousOn F (Set.Icc a c ×ˢ (Set.univ : Set S)) :=
    hcompactK.uniformContinuousOn_of_continuous hcontK
  obtain ⟨η, hη, hηprop⟩ :=
    (Metric.uniformContinuousOn_iff.mp hUnif) δ hδ
  let T := min (η / 2) ((c - a) / 2)
  have hTpos : 0 < T := by
    dsimp [T]
    exact lt_min (half_pos hη) (half_pos (sub_pos.mpr hac))
  have hTη : T ≤ η / 2 := min_le_left _ _
  have hTc : T ≤ (c - a) / 2 := min_le_right _ _
  refine ⟨T, hTpos, ?_, ?_⟩
  · nlinarith [hcb, hTc]
  · intro t ht v hv
    let p : ℝ × S := (t, ⟨v, hv⟩)
    let p0 : ℝ × S := (a, ⟨v, hv⟩)
    have hp : p ∈ Set.Icc a c ×ˢ (Set.univ : Set S) := by
      exact ⟨⟨ht.1, by nlinarith [ht.2, hTc]⟩, trivial⟩
    have hp0 : p0 ∈ Set.Icc a c ×ˢ (Set.univ : Set S) := by
      exact ⟨⟨le_rfl, le_of_lt hac⟩, trivial⟩
    have hdist : dist p p0 < η := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        nlinarith [ht.2, hTη]
      · simpa [p, p0] using hη
    have hclose := hηprop p hp p0 hp0 hdist
    rw [Real.dist_eq] at hclose
    dsimp [F, p, p0] at hclose
    rw [hga] at hclose
    simpa using le_of_lt hclose

end DifferentialGeometry.Analysis.InnerProductSpace

end

end QuadraticFormContinuityBody

set_option autoImplicit false

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem convexOn_quadraticForm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E →L[ℝ] E) (hL : L.IsPositive) :
    ConvexOn ℝ univ (fun x => inner ℝ (L x) x) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hxy : 0 ≤ inner ℝ (L (x - y)) (x - y) := hL.inner_nonneg_left (x - y)
  have hsym : inner ℝ (L x) y = inner ℝ x (L y) := hL.inner_left_eq_inner_right x y
  have hid :
      inner ℝ (L (a • x + b • y)) (a • x + b • y) =
        a * inner ℝ (L x) x + b * inner ℝ (L y) y -
          a * b * inner ℝ (L (x - y)) (x - y) := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hsym, real_inner_comm x (L y)]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  change inner ℝ (L (a • x + b • y)) (a • x + b • y) ≤
    a * inner ℝ (L x) x + b * inner ℝ (L y) y
  rw [hid]
  have habpos : 0 ≤ a * b * inner ℝ (L (x - y)) (x - y) :=
    mul_nonneg (mul_nonneg ha hb) hxy
  linarith

theorem continuous_quadraticForm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E →L[ℝ] E) :
    Continuous (fun x => inner ℝ (L x) x) :=
  L.continuous.inner continuous_id

theorem lowerSemicontinuous_weakSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) (hc : Continuous f) :
    LowerSemicontinuous (fun x : WeakSpace ℝ E => f ((toWeakSpace ℝ E).symm x)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  let s : Set E := {x | f x ≤ r}
  have hsconv : Convex ℝ s := by
    simpa [s] using hf.convex_le r
  have hsclosed : IsClosed s :=
    isClosed_le hc continuous_const
  have himage : IsClosed ((toWeakSpace ℝ E) '' s) := by
    rw [← closure_eq_iff_isClosed]
    rw [← hsconv.toWeakSpace_closure ℝ, hsclosed.closure_eq]
  have heq :
      (fun x : WeakSpace ℝ E => f ((toWeakSpace ℝ E).symm x)) ⁻¹' Iic r =
        (toWeakSpace ℝ E) '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨(toWeakSpace ℝ E).symm x, hx, (toWeakSpace ℝ E).apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [s] using hy
  rw [heq]
  exact himage

theorem exists_quadraticForm_eq_one_of_quadratic_neg
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Q b : E → ℝ} (hQ : ∀ (a : ℝ) (v : E), Q (a • v) = a ^ 2 * Q v)
    (hb : ∀ (a : ℝ) (v : E), b (a • v) = a ^ 2 * b v)
    (hbpos : ∀ v : E, v ≠ 0 → 0 < b v)
    {v : E} (hv : Q v < 0) :
    ∃ u : E, b u = 1 ∧ Q u < 0 := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    have h := hQ 0 0
    rw [zero_smul, zero_pow (by norm_num), zero_mul] at h
    linarith
  have hbpos' : 0 < b v := hbpos v hv0
  have hs2 : Real.sqrt (b v) ^ 2 = b v := Real.sq_sqrt hbpos'.le
  have hspos : 0 < Real.sqrt (b v) := Real.sqrt_pos.2 hbpos'
  refine ⟨(Real.sqrt (b v))⁻¹ • v, ?_, ?_⟩
  · rw [hb, inv_pow, hs2]
    field_simp
  · rw [hQ, inv_pow, hs2]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hbpos') hv

theorem exists_inner_self_eq_one_of_quadratic_neg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : E → ℝ} (hQ : ∀ (a : ℝ) (v : E), Q (a • v) = a ^ 2 * Q v)
    {v : E} (hv : Q v < 0) :
    ∃ u : E, inner ℝ u u = 1 ∧ Q u < 0 :=
  exists_quadraticForm_eq_one_of_quadratic_neg hQ
    (fun a v => by
      rw [real_inner_smul_left, real_inner_smul_right]
      ring)
    (fun v hv => real_inner_self_pos.2 hv) hv

theorem exists_norm_sub_sq_le_of_quadraticForm_eq
    {H H₁ H₂ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H ≃ₗᵢ[ℝ] WithLp 2 (H₁ × H₂))
    {ε δ : ℝ} (hε : 0 < ε) {y : H}
    (hq : ‖(e y).fst‖ ^ 2 - ‖(e y).snd‖ ^ 2 = ε)
    (hV : ‖(e y).snd‖ ^ 2 ≤ δ) :
    ∃ y₀ : H, (e y₀).snd = 0 ∧
      ‖(e y₀).fst‖ ^ 2 - ‖(e y₀).snd‖ ^ 2 = ε ∧
      ‖y - y₀‖ ^ 2 ≤ δ + δ ^ 2 / (2 * ε) := by
  set u : H₁ := (e y).fst with hu
  set w : H₂ := (e y).snd with hw
  set t : ℝ := ‖w‖ ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have htδ : t ≤ δ := hV
  set s : ℝ := ‖u‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  have hs2 : s ^ 2 = ε + t := by
    rw [hs, ht, hu, hw]
    linarith only [hq]
  have hspos : 0 < s := by nlinarith only [hs0, hs2, hε, ht0]
  have hsge : Real.sqrt ε ≤ s := by
    have h := Real.sqrt_le_sqrt (by linarith only [hs2, ht0] : ε ≤ s ^ 2)
    simpa only [Real.sqrt_sq hs0, Real.sq_sqrt hε.le] using h
  set c : ℝ := Real.sqrt ε / s with hc
  have hcpos : 0 < c := by
    apply div_pos (Real.sqrt_pos.2 hε) hspos
  have hqy : e y = WithLp.toLp 2 (u, w) := by
    rw [← WithLp.toLp_ofLp 2 (e y)]
    congr 1
  refine ⟨e.symm (WithLp.toLp 2 (c • u, 0)), ?_, ?_, ?_⟩
  · simp only [LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_snd]
  · have hfst : (e (e.symm (WithLp.toLp 2 (c • u, 0)))).fst = c • u := by
      rw [LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst]
    have hsnd : (e (e.symm (WithLp.toLp 2 (c • u, 0)))).snd = 0 := by
      rw [LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_snd]
    have hfnorm : ‖(e (e.symm (WithLp.toLp 2 (c • u, 0)))).fst‖ ^ 2 = c ^ 2 * s ^ 2 := by
      rw [hfst, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos, mul_pow, ← hs]
    have hc2 : c ^ 2 * s ^ 2 = ε := by
      rw [hc, div_pow, Real.sq_sqrt hε.le]
      field_simp
    rw [hfnorm, hsnd, norm_zero, hc2]
    simp
  · have heq : e y - e (e.symm (WithLp.toLp 2 (c • u, 0))) =
        WithLp.toLp 2 (u - c • u, w) := by
      rw [LinearIsometryEquiv.apply_symm_apply, hqy]
      apply WithLp.ofLp_injective
      simp
    have hnorm : ‖y - e.symm (WithLp.toLp 2 (c • u, 0))‖ ^ 2 =
        ‖u - c • u‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [← e.norm_map, map_sub, heq, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst,
        WithLp.toLp_snd]
    rw [hnorm]
    have h1 : ‖u - c • u‖ = s - Real.sqrt ε := by
      rw [show u - c • u = (1 - c) • u by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, abs_of_nonneg, hs, hc]
      · field_simp
        nlinarith only [Real.sq_sqrt hε.le, hspos]
      · rw [sub_nonneg, hc]
        field_simp
        nlinarith only [hsge, hspos]
    rw [h1, ← ht]
    have hkey : (s - Real.sqrt ε) ^ 2 ≤ t ^ 2 / (4 * ε) := by
      have hden : 0 < s + Real.sqrt ε := by positivity
      have hdiff : s - Real.sqrt ε = t / (s + Real.sqrt ε) := by
        rw [eq_div_iff hden.ne']
        nlinarith only [hs2, Real.sq_sqrt hε.le]
      rw [hdiff, div_pow]
      have h4 : 4 * ε ≤ (s + Real.sqrt ε) ^ 2 := by
        have h2 : 2 * Real.sqrt ε ≤ s + Real.sqrt ε := by linarith only [hsge]
        have h3 : 0 ≤ 2 * Real.sqrt ε := by positivity
        have h5 := pow_le_pow_left₀ h3 h2 2
        rw [mul_pow, Real.sq_sqrt hε.le] at h5
        nlinarith only [h5]
      exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) h4
    have hfin : t ^ 2 / (4 * ε) ≤ t ^ 2 / (2 * ε) := by
      apply div_le_div_of_nonneg_left (sq_nonneg t) (by linarith only [hε]) (by linarith only [hε])
    have hsq : t ^ 2 / (2 * ε) ≤ δ ^ 2 / (2 * ε) := by
      apply div_le_div_of_nonneg_right ?_ (by linarith only [hε])
      exact pow_le_pow_left₀ ht0 htδ 2
    linarith only [hkey, hfin, hsq, htδ]

end DifferentialGeometry.Analysis.InnerProductSpace

namespace DifferentialGeometry.Analysis

theorem norm_sq_eq_eigenvalue_mul_norm_sq_of_inner_self_eq
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (R : H →L[ℝ] K) (T : H →L[ℝ] H) {φ : H} {μ : ℝ}
    (hR : inner ℝ (R φ) (R φ) = inner ℝ (T φ) φ)
    (hφ : T φ = μ • φ) :
    ‖R φ‖ ^ 2 = μ * ‖φ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (R φ), hR, hφ, inner_smul_left, real_inner_self_eq_norm_sq]
  simp

theorem norm_sq_eq_eigenvalue_mul_norm_sq_of_inner_eq
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (R : H →L[ℝ] K) (T : H →L[ℝ] H)
    (hR : ∀ x y : H, inner ℝ (R x) (R y) = inner ℝ (T x) y) {φ : H} {μ : ℝ}
    (hφ : T φ = μ • φ) :
    ‖R φ‖ ^ 2 = μ * ‖φ‖ ^ 2 :=
  norm_sq_eq_eigenvalue_mul_norm_sq_of_inner_self_eq R T (hR φ φ) hφ

end DifferentialGeometry.Analysis
