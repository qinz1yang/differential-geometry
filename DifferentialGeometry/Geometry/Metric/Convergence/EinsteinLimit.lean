module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Inner
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.PointedRicciConvergence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Metric.Convergence

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Static

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def ricciDefectSet (g : SmoothRiemannianMetric I M) (p : M) : Set ℝ :=
  {r : ℝ | ∃ v w : TangentSpace I p,
    g.inner p v v ≤ 1 ∧ g.inner p w w ≤ 1 ∧
      r = |2 * ricciTensor g p v w + g.inner p v w|}

theorem ricciDefectSet_bddAbove (g : SmoothRiemannianMetric I M) (p : M) :
    BddAbove (ricciDefectSet g p) := by
  set C : ℝ := (Module.finrank ℝ (TangentSpace I p) : ℝ) *
    Real.sqrt (normSq0S g p 2 (metricRicciAt g p)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hq : ∀ u : TangentSpace I p, |ricciTensor g p u u| ≤ C * g.inner p u u := by
    intro u
    rw [← metricRicciAt_apply_eq_ricciTensor]
    exact tensor02_quadForm_abs_le_normSq g (metricRicciAt g p) u
  refine ⟨2 * C + 1, ?_⟩
  rintro r ⟨v, w, hv, hw, rfl⟩
  have hsym := ricciTensor_symm g p v w
  have hgsym := g.symm p v w
  have hp := hq (v + w)
  have hm := hq (v - w)
  have hRp : ricciTensor g p (v + w) (v + w) =
      ricciTensor g p v v + ricciTensor g p v w + ricciTensor g p w v +
        ricciTensor g p w w := by
    simp only [map_add, add_apply]
    ring
  have hRm : ricciTensor g p (v - w) (v - w) =
      ricciTensor g p v v - ricciTensor g p v w - ricciTensor g p w v +
        ricciTensor g p w w := by
    simp only [map_sub, sub_apply]
    ring
  have hGp : g.inner p (v + w) (v + w) =
      g.inner p v v + g.inner p v w + g.inner p w v + g.inner p w w := by
    simp only [map_add, add_apply]
    ring
  have hGm : g.inner p (v - w) (v - w) =
      g.inner p v v - g.inner p v w - g.inner p w v + g.inner p w w := by
    simp only [map_sub, sub_apply]
    ring
  have h0p := metric_inner_self_nonneg g p (v + w)
  have h0m := metric_inner_self_nonneg g p (v - w)
  rw [hRp] at hp
  rw [hRm] at hm
  rw [hGp] at hp h0p
  rw [hGm] at hm h0m
  rw [hsym] at hp hm
  rw [← hgsym] at hp hm h0p h0m
  have hric : |ricciTensor g p w v| ≤ C := by
    rw [abs_le] at hp hm ⊢
    constructor <;> nlinarith
  have hinner : |g.inner p w v| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [hsym, hgsym]
  calc |2 * ricciTensor g p w v + g.inner p w v|
      ≤ |2 * ricciTensor g p w v| + |g.inner p w v| := abs_add_le _ _
    _ = 2 * |ricciTensor g p w v| + |g.inner p w v| := by rw [abs_mul, abs_two]
    _ ≤ 2 * C + 1 := by linarith

theorem ricciDefect_quad_le (g : SmoothRiemannianMetric I M) (p : M)
    (V : TangentSpace I p) :
    |2 * ricciTensor g p V V + g.inner p V V| ≤
      sSup (ricciDefectSet g p) * g.inner p V V := by
  by_cases hV : V = 0
  · subst hV
    simp
  have hpos : 0 < g.inner p V V := g.pos p V hV
  set c : ℝ := (Real.sqrt (g.inner p V V))⁻¹ with hc
  have hsq : Real.sqrt (g.inner p V V) ^ 2 = g.inner p V V := Real.sq_sqrt hpos.le
  have hsqpos : 0 < Real.sqrt (g.inner p V V) := Real.sqrt_pos.mpr hpos
  have hcc0 : c * c = (g.inner p V V)⁻¹ := by rw [hc, ← mul_inv, ← sq, hsq]
  have hcc : c * c * g.inner p V V = 1 := by rw [hcc0, inv_mul_cancel₀ hpos.ne']
  have hU : g.inner p (c • V) (c • V) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    linarith [hcc]
  have hmem : |2 * ricciTensor g p (c • V) (c • V) + g.inner p (c • V) (c • V)| ∈
      ricciDefectSet g p := ⟨c • V, c • V, hU.le, hU.le, rfl⟩
  have hle := le_csSup (ricciDefectSet_bddAbove g p) hmem
  have hexp : 2 * ricciTensor g p (c • V) (c • V) + g.inner p (c • V) (c • V) =
      (c * c) * (2 * ricciTensor g p V V + g.inner p V V) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hexp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c * c)] at hle
  have hinv : g.inner p V V = (c * c)⁻¹ := by
    rw [hcc0, inv_inv]
  have hcpos : 0 < c * c := by positivity
  calc |2 * ricciTensor g p V V + g.inner p V V|
      = (c * c)⁻¹ * ((c * c) * |2 * ricciTensor g p V V + g.inner p V V|) := by
        rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
    _ ≤ (c * c)⁻¹ * sSup (ricciDefectSet g p) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = sSup (ricciDefectSet g p) * g.inner p V V := by rw [hinv]; ring

private theorem scaled_ricciDefect_quad_le (g : SmoothRiemannianMetric I M) (p : M)
    (V : TangentSpace I p) {c : ℝ} (hc : 0 < c) (ε : ℝ)
    (hD : sSup (ricciDefectSet (scaleMetric c⁻¹ (inv_pos.mpr hc) g) p) ≤ ε) :
    |2 * ricciTensor g p V V + c⁻¹ * g.inner p V V| ≤
      ε * (c⁻¹ * g.inner p V V) := by
  let g' := scaleMetric c⁻¹ (inv_pos.mpr hc) g
  have hq := ricciDefect_quad_le g' p V
  have hnorm : g'.inner p V V = c⁻¹ * g.inner p V V := by
    dsimp only [g']
    rw [scaleMetric_inner]
  have hric : ricciTensor g' p V V = ricciTensor g p V V := by
    dsimp only [g']
    rw [ricciTensor_scaleMetric]
  rw [hnorm, hric] at hq
  exact hq.trans (mul_le_mul_of_nonneg_right hD
    (mul_nonneg (inv_pos.mpr hc).le (metric_inner_self_nonneg g p V)))

end Static

theorem ricci_eq_of_ricciDefect_tendsto_zero
    {c : ℝ} (hc : 0 < c)
    (X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I))
    (L : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (σ : ℕ → ℕ) (Φ : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps X L σ)
    (C : Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData Φ)
    (hcan : ∀ n, C.domain n = Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Φ n)
    (x : L.M)
    (hdef : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      sSup (ricciDefectSet (scaleMetric c⁻¹ (inv_pos.mpr hc)
        ((X.obj (σ n)).metric)) (Φ.map n x)) < ε) :
    ∀ v w : TangentSpace I x,
      ricciTensor L.metric x v w = -(1 / (2 * c)) * L.metric.inner x v w := by
  intro v w
  have hdiag : ∀ y : TangentSpace I x,
      ricciTensor L.metric x y y = -(1 / (2 * c)) * L.metric.inner x y y := by
    intro y
    let a : ℕ → ℝ := fun n => ricciTensor (X.obj (σ n)).metric (Φ.map n x)
      (mfderiv I I (Φ.map n) x y) (mfderiv I I (Φ.map n) x y)
    let b : ℕ → ℝ := fun n => (X.obj (σ n)).metric.inner (Φ.map n x)
      (mfderiv I I (Φ.map n) x y) (mfderiv I I (Φ.map n) x y)
    let A := ricciTensor L.metric x y y
    let B := L.metric.inner x y y
    have hB : 0 ≤ B := metric_inner_self_nonneg L.metric x y
    have ha : Tendsto a atTop (𝓝 A) :=
      Geometry.Curvature.pointedRicci_tendsto_of_metricCG_canonical_domains
        C hcan x y
    have hb : Tendsto b atTop (𝓝 B) := by
      apply Compactness.CheegerGromov.Pointed.Convergence.pointed_metric_inner_tendsto (Phi := Φ) _ x y y
      intro K hK
      simpa only [show C.domain = Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Φ from
        funext hcan] using C.converges K hK 0
    have hineq : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        |2 * a n + c⁻¹ * b n| ≤ ε * (c⁻¹ * b n) := by
      intro ε hε
      filter_upwards [hdef ε hε] with n hn
      exact scaled_ricciDefect_quad_le (X.obj (σ n)).metric (Φ.map n x)
        (mfderiv I I (Φ.map n) x y) hc ε hn.le
    have hlim : ∀ ε : ℝ, 0 < ε → |2 * A + c⁻¹ * B| ≤ ε * (c⁻¹ * B) := by
      intro ε hε
      exact le_of_tendsto_of_tendsto
        (((ha.const_mul 2).add (hb.const_mul c⁻¹)).abs)
        ((hb.const_mul c⁻¹).const_mul ε) (hineq ε hε)
    have hzero : 2 * A + c⁻¹ * B = 0 := by
      apply abs_nonpos_iff.mp
      apply le_of_forall_pos_lt_add
      intro ε hε
      have h1 := hlim (ε / (c⁻¹ * B + 1))
        (div_pos hε (add_pos_of_nonneg_of_pos
          (mul_nonneg (inv_pos.mpr hc).le hB) zero_lt_one))
      have h2 : ε / (c⁻¹ * B + 1) * (c⁻¹ * B) < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (add_pos_of_nonneg_of_pos
          (mul_nonneg (inv_pos.mpr hc).le hB) zero_lt_one)]
        nlinarith
      linarith
    change A = -(1 / (2 * c)) * B
    have hA : A = -(c⁻¹ * B) / 2 := by linarith
    rw [hA]
    field_simp [hc.ne']
  let Aform : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    (ricciTensor L.metric x).toBilinForm
  let Bform : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    (L.metric.inner x).toBilinForm
  have hAform : Aform.IsSymm := ⟨ricciTensor_symm L.metric x⟩
  have hBform : Bform.IsSymm := ⟨L.metric.symm x⟩
  have hform : Aform = (-(1 / (2 * c))) • Bform := by
    apply LinearMap.BilinForm.ext_of_isSymm hAform (hBform.smul _)
    intro y
    change ((ricciTensor L.metric x).toBilinForm) y y =
      (-(1 / (2 * c))) * (((L.metric.inner x).toBilinForm) y y)
    exact hdiag y
  have hpoint : Aform v w = ((-(1 / (2 * c))) • Bform) v w := by
    rw [hform]
  change ((ricciTensor L.metric x).toBilinForm) v w =
    (-(1 / (2 * c))) * (((L.metric.inner x).toBilinForm) v w)
  exact hpoint

end DifferentialGeometry.Geometry.Metric.Convergence
