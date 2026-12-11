module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import DifferentialGeometry.Analysis.Convex.Differentiability
public import DifferentialGeometry.Analysis.FunctionalAnalysis.ContinuousLinearMap.Interpolation

@[expose] public section

section ConvexSupConvolution

noncomputable section

open Set Filter
open scoped NNReal Topology

namespace DifferentialGeometry.Analysis.Convex

variable {X : Type*} [PseudoMetricSpace X]

def supConvolutionOn (s : Set X) (u : X → ℝ) (ε : ℝ) (x : X) : ℝ :=
  sSup ((fun y => u y - dist x y ^ 2 / (2 * ε)) '' s)

private theorem quadratic_penalty_bound {u : X → ℝ} {s : Set X} {K : ℝ≥0}
    (hu : LipschitzOnWith K u s) {ε : ℝ} (hε : 0 < ε) {x : X} (hx : x ∈ s)
    {y : X} (hy : y ∈ s) :
    u y - dist x y ^ 2 / (2 * ε) ≤ u x + ε * (K : ℝ) ^ 2 / 2 := by
  have h := hu.dist_le_mul y hy x hx
  rw [Real.dist_eq, dist_comm y x] at h
  have hval := (le_abs_self (u y - u x)).trans h
  have hquad : (K : ℝ) * dist x y - ε * (K : ℝ) ^ 2 / 2 ≤ dist x y ^ 2 / (2 * ε) := by
    apply (le_div_iff₀ (show 0 < 2 * ε by positivity)).mpr
    nlinarith [sq_nonneg (dist x y - ε * K)]
  linarith

theorem supConvolutionOn_sub_mem_Icc_of_lipschitzOnWith
    {u : X → ℝ} {s : Set X} {K : ℝ≥0} (hu : LipschitzOnWith K u s)
    {ε : ℝ} (hε : 0 < ε) {x : X} (hx : x ∈ s) :
    supConvolutionOn s u ε x - u x ∈ Icc 0 (ε * (K : ℝ) ^ 2 / 2) := by
  have hb : BddAbove ((fun y => u y - dist x y ^ 2 / (2 * ε)) '' s) := by
    refine ⟨u x + ε * (K : ℝ) ^ 2 / 2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact quadratic_penalty_bound hu hε hx hy
  have hlo : u x ≤ supConvolutionOn s u ε x := by
    have h := le_csSup hb (mem_image_of_mem (fun y => u y - dist x y ^ 2 / (2 * ε)) hx)
    simpa only [dist_self, sq, zero_mul, zero_div, sub_zero, supConvolutionOn] using h
  have hhi : supConvolutionOn s u ε x ≤ u x + ε * (K : ℝ) ^ 2 / 2 := by
    apply csSup_le (Nonempty.image _ ⟨x, hx⟩)
    rintro _ ⟨y, hy, rfl⟩
    exact quadratic_penalty_bound hu hε hx hy
  exact ⟨sub_nonneg.mpr hlo, by linarith⟩

theorem tendstoUniformlyOn_supConvolutionOn_of_lipschitzOnWith
    {X : Type*} [PseudoMetricSpace X] {u : X → ℝ} {s : Set X} {K : ℝ≥0}
    (hu : LipschitzOnWith K u s) :
    TendstoUniformlyOn (fun ε => supConvolutionOn s u ε) u (𝓝[>] (0 : ℝ)) s := by
  have ht : Tendsto (fun ε : ℝ => ε * (K : ℝ) ^ 2 / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun ε : ℝ => ε * (K : ℝ) ^ 2 / 2) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const hδ] with ε hε he x hx
  have hb := supConvolutionOn_sub_mem_Icc_of_lipschitzOnWith hu hε hx
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hb.1]
  exact hb.2.trans_lt he

theorem exists_supConvolutionOn_eq_of_isCompact
    {u : X → ℝ} {s : Set X} (hs : IsCompact s) (hne : s.Nonempty)
    (hu : UpperSemicontinuousOn u s) (ε : ℝ) (x : X) :
    ∃ y ∈ s, supConvolutionOn s u ε x = u y - dist x y ^ 2 / (2 * ε) := by
  have hc : Continuous (fun y => -(dist x y ^ 2 / (2 * ε))) := by fun_prop
  have hsc : UpperSemicontinuousOn (fun y => u y - dist x y ^ 2 / (2 * ε)) s := by
    simpa only [sub_eq_add_neg] using hu.add (hc.upperSemicontinuous.upperSemicontinuousOn s)
  obtain ⟨y, hy, hm⟩ := hsc.exists_isMaxOn hne hs
  refine ⟨y, hy, le_antisymm ?_ ?_⟩
  · exact csSup_le (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hm hz)
  · exact le_csSup (hsc.bddAbove_of_isCompact hs) (mem_image_of_mem _ hy)

theorem dist_le_of_supConvolutionOn_eq
    {u : X → ℝ} {s : Set X} {K : ℝ≥0} (hu : LipschitzOnWith K u s)
    {ε : ℝ} (hε : 0 < ε) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    (hmax : supConvolutionOn s u ε x = u y - dist x y ^ 2 / (2 * ε)) :
    dist x y ≤ 2 * ε * K := by
  have hlo := (supConvolutionOn_sub_mem_Icc_of_lipschitzOnWith hu hε hx).1
  rw [hmax] at hlo
  have h := hu.dist_le_mul y hy x hx
  rw [Real.dist_eq, dist_comm y x] at h
  have hval := (le_abs_self (u y - u x)).trans h
  have hpen : dist x y ^ 2 / (2 * ε) ≤ K * dist x y := by linarith
  have hmul := (div_le_iff₀ (show 0 < 2 * ε by positivity)).mp hpen
  by_cases hd : dist x y = 0
  · rw [hd]
    positivity
  · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne dist_nonneg (Ne.symm hd))).mp
    nlinarith [hmul]

private theorem bddAbove_quadratic_penalty
    {u : X → ℝ} {s : Set X} (hu : BddAbove (u '' s)) {ε : ℝ} (hε : 0 < ε) (x : X) :
    BddAbove ((fun y => u y - dist x y ^ 2 / (2 * ε)) '' s) := by
  obtain ⟨C, hC⟩ := hu
  refine ⟨C, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))).trans (hC (mem_image_of_mem u hy))

theorem convexOn_supConvolutionOn_add_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {s : Set E} (hs : s.Nonempty) (hu : BddAbove (u '' s))
    {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ univ (fun x => supConvolutionOn s u ε x + ‖x‖ ^ 2 / (2 * ε)) := by
  have hid (x y : E) : u y - dist x y ^ 2 / (2 * ε) + ‖x‖ ^ 2 / (2 * ε) =
      u y + inner ℝ x y / ε - ‖y‖ ^ 2 / (2 * ε) := by
    rw [dist_eq_norm, norm_sub_sq_real]
    field_simp
    ring
  have hle (x : E) {y : E} (hy : y ∈ s) :
      u y + inner ℝ x y / ε - ‖y‖ ^ 2 / (2 * ε) ≤
        supConvolutionOn s u ε x + ‖x‖ ^ 2 / (2 * ε) := by
    rw [← hid x y]
    exact add_le_add (le_csSup (bddAbove_quadratic_penalty hu hε x)
      (mem_image_of_mem _ hy)) le_rfl
  refine ⟨convex_univ, ?_⟩
  intro x hx z hz a b ha hb hab
  simp only [smul_eq_mul]
  apply le_sub_iff_add_le.mp
  apply csSup_le (hs.image _)
  rintro _ ⟨y, hy, rfl⟩
  have hlin : u y + inner ℝ (a • x + b • z) y / ε - ‖y‖ ^ 2 / (2 * ε) =
      a * (u y + inner ℝ x y / ε - ‖y‖ ^ 2 / (2 * ε)) +
        b * (u y + inner ℝ z y / ε - ‖y‖ ^ 2 / (2 * ε)) := by
    simp only [inner_add_left, real_inner_smul_left]
    calc
      _ = (a + b) * (u y - ‖y‖ ^ 2 / (2 * ε)) +
          a * (inner ℝ x y / ε) + b * (inner ℝ z y / ε) := by rw [hab]; ring
      _ = _ := by ring
  have hsum := add_le_add (mul_le_mul_of_nonneg_left (hle x hy) ha)
    (mul_le_mul_of_nonneg_left (hle z hy) hb)
  rw [← hlin, ← hid (a • x + b • z) y] at hsum
  linarith

theorem ae_second_order_taylor_supConvolutionOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} {s : Set E} (hs : s.Nonempty) (hu : BddAbove (u '' s))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (supConvolutionOn s u ε) x ∧
      ∃ B : E →L[ℝ] E →L[ℝ] ℝ, B.flip = B ∧
        (fun y => supConvolutionOn s u ε y - supConvolutionOn s u ε x -
          fderiv ℝ (supConvolutionOn s u ε) x (y - x) - (1 / 2 : ℝ) * B (y - x) (y - x))
          =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
  have hq : ContDiff ℝ 2 (fun z : E => ‖z‖ ^ 2 / (2 * ε)) :=
    (contDiff_norm_sq ℝ).div_const _
  have h := (convexOn_supConvolutionOn_add_norm_sq hs hu hε).alexandrov_sub_contDiffOn
    (μ := μ) hq.contDiffOn
  simpa only [Pi.sub_def, add_sub_cancel_right, interior_univ, MeasureTheory.Measure.restrict_univ] using h

theorem isLocalMax_sub_penalized_comp_of_supConvolutionOn
    {X : Type*} [PseudoMetricSpace X] {u φ : X → ℝ} {s : Set X}
    (hu : BddAbove (u '' s)) {ε : ℝ} (hε : 0 < ε) {x y : X}
    (hy : y ∈ interior s)
    (hmax : supConvolutionOn s u ε x = u y - dist x y ^ 2 / (2 * ε))
    (hφ : IsLocalMax (fun z => supConvolutionOn s u ε z - φ z) x)
    {T : X → X} (hT : ContinuousAt T y) (hTy : T y = x) :
    IsLocalMax (fun z => u z - φ (T z) - dist (T z) z ^ 2 / (2 * ε)) y := by
  have ht : Tendsto T (𝓝 y) (𝓝 x) := by
    simpa only [ContinuousAt, hTy] using hT
  filter_upwards [ht hφ, isOpen_interior.mem_nhds hy] with z hz hzmem
  have hb := bddAbove_quadratic_penalty hu hε (T z)
  have hle := le_csSup hb (mem_image_of_mem
    (fun w => u w - dist (T z) w ^ 2 / (2 * ε)) (interior_subset hzmem))
  change u z - dist (T z) z ^ 2 / (2 * ε) ≤ supConvolutionOn s u ε (T z) at hle
  change supConvolutionOn s u ε (T z) - φ (T z) ≤ supConvolutionOn s u ε x - φ x at hz
  change u z - φ (T z) - dist (T z) z ^ 2 / (2 * ε) ≤
    u y - φ (T y) - dist (T y) y ^ 2 / (2 * ε)
  rw [hTy]
  rw [hmax] at hz
  linarith

theorem isLocalMax_sub_translate_of_supConvolutionOn
    {E : Type*} [NormedAddCommGroup E] {u φ : E → ℝ} {s : Set E}
    (hu : BddAbove (u '' s)) {ε : ℝ} (hε : 0 < ε) {x y : E}
    (hy : y ∈ interior s)
    (hmax : supConvolutionOn s u ε x = u y - dist x y ^ 2 / (2 * ε))
    (hφ : IsLocalMax (fun z => supConvolutionOn s u ε z - φ z) x) :
    IsLocalMax (fun z => u z - φ (x + (z - y))) y := by
  have hT : ContinuousAt (fun z : E => x + (z - y)) y := by fun_prop
  have hTy : x + (y - y) = x := by simp
  have hlocal := isLocalMax_sub_penalized_comp_of_supConvolutionOn hu hε hy hmax hφ hT hTy
  have hdist (z : E) : dist (x + (z - y)) z = dist x y := by
    simp only [dist_eq_norm]
    congr 1
    abel
  filter_upwards [hlocal] with z hz
  change u z - φ (x + (z - y)) - dist (x + (z - y)) z ^ 2 / (2 * ε) ≤
    u y - φ (x + (y - y)) - dist (x + (y - y)) y ^ 2 / (2 * ε) at hz
  change u z - φ (x + (z - y)) ≤ u y - φ (x + (y - y))
  simp_rw [hdist] at hz
  linarith

theorem fderiv_eq_of_upper_test_supConvolutionOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u φ : E → ℝ} {s : Set E} (hu : BddAbove (u '' s))
    {ε : ℝ} (hε : 0 < ε) {x y : E} (hy : y ∈ s)
    (hmax : supConvolutionOn s u ε x = u y - dist x y ^ 2 / (2 * ε))
    (hφ : DifferentiableAt ℝ φ x)
    (hm : IsLocalMax (fun z => supConvolutionOn s u ε z - φ z) x) :
    fderiv ℝ φ x = ε⁻¹ • innerSL ℝ (y - x) := by
  have hmin : IsLocalMin (fun z => φ z + dist z y ^ 2 / (2 * ε)) x := by
    filter_upwards [hm] with z hz
    have hb := bddAbove_quadratic_penalty hu hε z
    have hle := le_csSup hb (mem_image_of_mem (fun w => u w - dist z w ^ 2 / (2 * ε)) hy)
    change u y - dist z y ^ 2 / (2 * ε) ≤ supConvolutionOn s u ε z at hle
    change supConvolutionOn s u ε z - φ z ≤ supConvolutionOn s u ε x - φ x at hz
    change φ x + dist x y ^ 2 / (2 * ε) ≤ φ z + dist z y ^ 2 / (2 * ε)
    rw [hmax] at hz
    linarith
  have hscalar : (2 * ε)⁻¹ * 2 = ε⁻¹ := by field_simp
  have hdq : HasFDerivAt (fun z : E => dist z y ^ 2 / (2 * ε))
      (ε⁻¹ • innerSL ℝ (x - y)) x := by
    have hd : HasFDerivAt (fun z : E => (2 * ε)⁻¹ * ‖z - y‖ ^ 2)
        (ε⁻¹ • innerSL ℝ (x - y)) x := by
      have h := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq.const_mul ((2 * ε)⁻¹)
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id,
        two_nsmul, ← two_smul ℝ, smul_smul, hscalar] using h
    convert hd using 1
    ext z
    rw [dist_eq_norm, div_eq_mul_inv, mul_comm]
  have hz := hmin.hasFDerivAt_eq_zero (hφ.hasFDerivAt.add hdq)
  rw [show y - x = -(x - y) by abel, map_neg, smul_neg]
  exact eq_neg_of_add_eq_zero_left hz

end DifferentialGeometry.Analysis.Convex

end
end ConvexSupConvolution

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis.Viscosity

open DifferentialGeometry.Analysis.Convex

theorem le_zero_of_upper_test_supConvolutionOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {s : Set E} {K : ℝ≥0} (hs : IsCompact s) (hu : LipschitzOnWith K u s)
    {ε : ℝ} (hε : 0 < ε) {x : E} (hx : Metric.closedBall x (2 * ε * K) ⊆ interior s)
    {H : ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ}
    (hH : ∀ p B, Monotone (fun r => H r p B))
    (hsub : ∀ y ∈ interior s, ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      IsLocalMax (fun z => u z - ψ z) y → H (u y) (fderiv ℝ ψ y) (fderiv ℝ (fderiv ℝ ψ) y) ≤ 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hm : IsLocalMax (fun z => supConvolutionOn s u ε z - φ z) x) :
    H (supConvolutionOn s u ε x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x) ≤ 0 := by
  have hxs : x ∈ s := interior_subset (hx (Metric.mem_closedBall_self (by positivity)))
  obtain ⟨y, hy, hmax⟩ := exists_supConvolutionOn_eq_of_isCompact hs ⟨x, hxs⟩
    hu.continuousOn.upperSemicontinuousOn ε x
  have hyi : y ∈ interior s := by
    apply hx
    rw [Metric.mem_closedBall, dist_comm]
    exact dist_le_of_supConvolutionOn_eq hu hε hxs hy hmax
  have hbound : BddAbove (u '' s) := hs.bddAbove_image hu.continuousOn
  have htest := isLocalMax_sub_translate_of_supConvolutionOn hbound hε hyi hmax hm
  have htranslate (z : E) : x + (z - y) = z + (x - y) := by abel
  simp_rw [htranslate] at htest
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun z => φ (z + (x - y))) :=
    hφ.comp (contDiff_id.add contDiff_const)
  have hle := hsub y hyi _ hsmooth htest
  have hxy : y + (x - y) = x := by abel
  have hD : fderiv ℝ (fun z => φ (z + (x - y))) y = fderiv ℝ φ x := by
    rw [DifferentialGeometry.Analysis.fderiv_translate φ (x - y) y
      (hφ.differentiable (by simp) _), hxy]
  have hDD : fderiv ℝ (fderiv ℝ (fun z => φ (z + (x - y)))) y =
      fderiv ℝ (fderiv ℝ φ) x := by
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    rw [DifferentialGeometry.Analysis.fderiv_fderiv_translate φ hφ2 (x - y) y, hxy]
  rw [hD, hDD] at hle
  apply le_trans (hH _ _ ?_) hle
  rw [hmax]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))

private theorem quadratic_penalty_derivatives
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : ℝ) (q v w : E) :
    fderiv ℝ (fun z : E => (2 * ε)⁻¹ * ‖z‖ ^ 2) q = ε⁻¹ • innerSL ℝ q ∧
    fderiv ℝ (fderiv ℝ (fun z : E => (2 * ε)⁻¹ * ‖z‖ ^ 2)) q v w =
      ε⁻¹ * inner ℝ v w := by
  have hscalar : (2 * ε)⁻¹ * 2 = ε⁻¹ := by simp [mul_inv_rev]
  have hd (p : E) : fderiv ℝ (fun z : E => (2 * ε)⁻¹ * ‖z‖ ^ 2) p = ε⁻¹ • innerSL ℝ p := by
    have h := (hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_mul ((2 * ε)⁻¹)
    simpa only [two_nsmul, ← two_smul ℝ, smul_smul, hscalar] using h.fderiv
  refine ⟨hd q, ?_⟩
  rw [funext hd]
  change fderiv ℝ (ε⁻¹ • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) q v w = _
  rw [ContinuousLinearMap.fderiv]
  rfl

theorem exists_affine_upper_test_of_supConvolutionOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u φ : E → ℝ} {s : Set E} (hu : BddAbove (u '' s))
    {ε : ℝ} (hε : 0 < ε) {x y : E} (hy : y ∈ interior s)
    (hmax : supConvolutionOn s u ε x = u y - dist x y ^ 2 / (2 * ε))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hm : IsLocalMax (fun z => supConvolutionOn s u ε z - φ z) x) (A : E →L[ℝ] E) :
    ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ IsLocalMax (fun z => u z - ψ z) y ∧
      fderiv ℝ ψ y = fderiv ℝ φ x ∧
      ∀ v w, fderiv ℝ (fderiv ℝ ψ) y v w =
        fderiv ℝ (fderiv ℝ φ) x (A v) (A w) + ε⁻¹ * inner ℝ (A v - v) (A w - w) := by
  let c := x - A y
  let B := A - ContinuousLinearMap.id ℝ E
  let q : E → ℝ := fun z => (2 * ε)⁻¹ * ‖z‖ ^ 2
  let f₁ : E → ℝ := fun z => φ (c + A z)
  let f₂ : E → ℝ := fun z => q (c + B z)
  let ψ : E → ℝ := fun z => f₁ z + f₂ z
  have hcA : c + A y = x := by simp [c]
  have hcB : c + B y = x - y := by simp [c, B]
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁ := hφ.comp (contDiff_const.add A.contDiff)
  have hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂ := hq.comp (contDiff_const.add B.contDiff)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hq2 : ContDiff ℝ 2 q := hq.of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hf₁2 : ContDiff ℝ 2 f₁ := hφ2.comp (contDiff_const.add A.contDiff)
  have hf₂2 : ContDiff ℝ 2 f₂ := hq2.comp (contDiff_const.add B.contDiff)
  have hD₁ (z : E) : fderiv ℝ f₁ z = (fderiv ℝ φ (c + A z)).comp A :=
    ((hφ.differentiable (by simp) _).hasFDerivAt.comp z (A.hasFDerivAt.const_add c)).fderiv
  have hD₂ (z : E) : fderiv ℝ f₂ z = (ε⁻¹ • innerSL ℝ (c + B z)).comp B := by
    have h := ((hq.differentiable (by simp) _).hasFDerivAt.comp z (B.hasFDerivAt.const_add c)).fderiv
    rw [(quadratic_penalty_derivatives ε (c + B z) 0 0).1] at h
    exact h
  have hDψ : fderiv ℝ ψ = fun z => fderiv ℝ f₁ z + fderiv ℝ f₂ z := by
    funext z
    exact fderiv_add (hf₁.differentiable (by simp) z) (hf₂.differentiable (by simp) z)
  refine ⟨ψ, hf₁.add hf₂, ?_, ?_, ?_⟩
  · have hT : ContinuousAt (fun z : E => c + A z) y := by fun_prop
    have hlocal := isLocalMax_sub_penalized_comp_of_supConvolutionOn hu hε hy hmax hm hT hcA
    have hcost (z : E) : dist (c + A z) z ^ 2 / (2 * ε) = q (c + B z) := by
      have heq : c + A z - z = c + B z := by simp [B]; abel
      rw [dist_eq_norm, heq, div_eq_mul_inv]
      dsimp [q]
      ring
    filter_upwards [hlocal] with z hz
    change u z - (f₁ z + f₂ z) ≤ u y - (f₁ y + f₂ y)
    simp_rw [hcost] at hz
    dsimp only [f₁, f₂]
    linarith
  · rw [hDψ]
    change fderiv ℝ f₁ y + fderiv ℝ f₂ y = fderiv ℝ φ x
    rw [hD₁, hD₂, hcA, hcB]
    have hgrad := fderiv_eq_of_upper_test_supConvolutionOn hu hε (interior_subset hy) hmax
      (hφ.differentiable (by simp) x) hm
    rw [hgrad]
    ext v
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
    change ε⁻¹ * inner ℝ (y - x) (A v) + ε⁻¹ * inner ℝ (x - y) (A v - v) =
      ε⁻¹ * inner ℝ (y - x) v
    simp only [inner_sub_left, inner_sub_right]
    ring
  · intro v w
    rw [hDψ]
    change fderiv ℝ (fderiv ℝ f₁ + fderiv ℝ f₂) y v w = _
    rw [fderiv_add ((hf₁2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)
      ((hf₂2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)]
    simp only [add_apply]
    change fderiv ℝ (fderiv ℝ (fun z => φ (c + A z))) y v w +
      fderiv ℝ (fderiv ℝ (fun z => q (c + B z))) y v w = _
    rw [DifferentialGeometry.Analysis.fderiv_fderiv_comp_affine A c y v w hφ2.contDiffAt,
      DifferentialGeometry.Analysis.fderiv_fderiv_comp_affine B c y v w hq2.contDiffAt,
      hcA, (quadratic_penalty_derivatives ε (c + B y) (B v) (B w)).2]
    rfl

theorem nondivergence_le_of_upper_test_supConvolutionOn
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {u φ : E → ℝ} {s : Set E} (hu : BddAbove (u '' s))
    {ε : ℝ} (hε : 0 < ε) {x y : E} (hy : y ∈ interior s)
    (hmax : supConvolutionOn s u ε x = u y - dist x y ^ 2 / (2 * ε))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hm : IsLocalMax (fun z => supConvolutionOn s u ε z - φ z) x)
    {σ : E → ι → E} {b : E → E} {c r : E → ℝ} (hc : 0 ≤ c y)
    (A : E →L[ℝ] E) (hA : ∀ i, A (σ y i) = σ x i)
    (hsub : ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      IsLocalMax (fun z => u z - ψ z) y →
      -(∑ i, fderiv ℝ (fderiv ℝ ψ) y (σ y i) (σ y i)) +
        fderiv ℝ ψ y (b y) + c y * u y ≤ r y) :
    -(∑ i, fderiv ℝ (fderiv ℝ φ) x (σ x i) (σ x i)) +
      fderiv ℝ φ x (b x) + c x * supConvolutionOn s u ε x ≤
        r y + ε⁻¹ * (∑ i, ‖σ x i - σ y i‖ ^ 2) +
          fderiv ℝ φ x (b x - b y) + (c x - c y) * supConvolutionOn s u ε x := by
  obtain ⟨ψ, hψ, hψmax, hD, hDD⟩ :=
    exists_affine_upper_test_of_supConvolutionOn hu hε hy hmax hφ hm A
  have h := hsub ψ hψ hψmax
  simp_rw [hDD, hD, hA, real_inner_self_eq_norm_sq] at h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hv : supConvolutionOn s u ε x ≤ u y := by
    rw [hmax]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))
  have hzeroth := mul_le_mul_of_nonneg_left hv hc
  rw [map_sub]
  nlinarith

theorem nondivergence_le_of_upper_test_supConvolutionOn_of_lipschitzOnWith
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {u : E → ℝ} {s : Set E} {K : ℝ≥0} (hs : IsCompact s) (hu : LipschitzOnWith K u s)
    {ε : ℝ} (hε : 0 < ε) {x : E} (hx : Metric.closedBall x (2 * ε * K) ⊆ interior s)
    {σ : E → ι → E} {b : E → E} {c r : E → ℝ}
    {Kσ : ι → ℝ≥0} {Kb Kc Kr : ℝ≥0} {M : ℝ}
    (hσ : ∀ i, LipschitzOnWith (Kσ i) (fun z => σ z i) s)
    (hb : LipschitzOnWith Kb b s) (hc : LipschitzOnWith Kc c s)
    (hr : LipschitzOnWith Kr r s) (hM : ∀ z ∈ s, |u z| ≤ M)
    (hcpos : ∀ z ∈ interior s, 0 ≤ c z)
    (hind : ∀ z ∈ interior s, LinearIndependent ℝ (σ z))
    (hsub : ∀ y ∈ interior s, ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      IsLocalMax (fun z => u z - ψ z) y →
      -(∑ i, fderiv ℝ (fderiv ℝ ψ) y (σ y i) (σ y i)) +
        fderiv ℝ ψ y (b y) + c y * u y ≤ r y)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hm : IsLocalMax (fun z => supConvolutionOn s u ε z - φ z) x) :
    -(∑ i, fderiv ℝ (fderiv ℝ φ) x (σ x i) (σ x i)) +
      fderiv ℝ φ x (b x) + c x * supConvolutionOn s u ε x ≤
        r x + ε * (4 * (K : ℝ) ^ 2 * (∑ i, (Kσ i : ℝ) ^ 2) +
          4 * Kb * (K : ℝ) ^ 2 + 2 * K * (Kc * M + Kr)) := by
  have hxs : x ∈ s := interior_subset (hx (Metric.mem_closedBall_self (by positivity)))
  obtain ⟨y, hy, hmax⟩ := exists_supConvolutionOn_eq_of_isCompact hs ⟨x, hxs⟩
    hu.continuousOn.upperSemicontinuousOn ε x
  have hdist := dist_le_of_supConvolutionOn_eq hu hε hxs hy hmax
  have hyi : y ∈ interior s := hx (by simpa only [Metric.mem_closedBall, dist_comm] using hdist)
  have hbound : BddAbove (u '' s) := hs.bddAbove_image hu.continuousOn
  obtain ⟨A, hA⟩ := (hind y hyi).exists_continuousLinearMap_apply_eq (σ x)
  have hle := nondivergence_le_of_upper_test_supConvolutionOn hbound hε hyi hmax hφ hm
    (hcpos y hyi) A hA (hsub y hyi)
  have hv : |supConvolutionOn s u ε x| ≤ M := by
    apply abs_le.mpr
    constructor
    · have hlow := (supConvolutionOn_sub_mem_Icc_of_lipschitzOnWith hu hε hxs).1
      have hmlo := (abs_le.mp (hM x hxs)).1
      linarith
    · rw [hmax]
      exact (sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))).trans
        ((le_abs_self _).trans (hM y hy))
  have hgrad : ‖fderiv ℝ φ x‖ ≤ 2 * K := by
    rw [fderiv_eq_of_upper_test_supConvolutionOn hbound hε hy hmax
      (hφ.differentiable (by simp) x) hm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hε), innerSL_apply_norm]
    rw [← dist_eq_norm, dist_comm]
    calc
      ε⁻¹ * dist x y ≤ ε⁻¹ * (2 * ε * K) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 2 * K := by field_simp
  have hdiff (i : ι) : ‖σ x i - σ y i‖ ≤ (Kσ i : ℝ) * (2 * ε * K) := by
    have h := (hσ i).dist_le_mul x hxs y hy
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdist (Kσ i).coe_nonneg)
  have hsum : ε⁻¹ * (∑ i, ‖σ x i - σ y i‖ ^ 2) ≤
      ε * (4 * (K : ℝ) ^ 2 * (∑ i, (Kσ i : ℝ) ^ 2)) := by
    calc
      _ ≤ ε⁻¹ * (∑ i, ((Kσ i : ℝ) * (2 * ε * K)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hdiff i) 2
      _ = _ := by
        simp_rw [mul_pow]
        rw [← Finset.sum_mul]
        field_simp
        ring
  have hbxy : ‖b x - b y‖ ≤ Kb * (2 * ε * K) := by
    have h := hb.dist_le_mul x hxs y hy
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdist Kb.coe_nonneg)
  have hdrift : fderiv ℝ φ x (b x - b y) ≤ ε * (4 * Kb * (K : ℝ) ^ 2) := by
    calc
      _ ≤ ‖fderiv ℝ φ x (b x - b y)‖ := le_abs_self _
      _ ≤ ‖fderiv ℝ φ x‖ * ‖b x - b y‖ := (fderiv ℝ φ x).le_opNorm _
      _ ≤ (2 * K) * (Kb * (2 * ε * K)) := mul_le_mul hgrad hbxy (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hcx : |c x - c y| ≤ Kc * (2 * ε * K) := by
    have h := hc.dist_le_mul x hxs y hy
    rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdist Kc.coe_nonneg)
  have hzero : (c x - c y) * supConvolutionOn s u ε x ≤ Kc * (2 * ε * K) * M := by
    calc
      _ ≤ |(c x - c y) * supConvolutionOn s u ε x| := le_abs_self _
      _ = |c x - c y| * |supConvolutionOn s u ε x| := abs_mul _ _
      _ ≤ _ := mul_le_mul hcx hv (abs_nonneg _) (by positivity)
  have hrxy : r y ≤ r x + Kr * (2 * ε * K) := by
    have hh := hr.dist_le_mul y hy x hxs
    rw [Real.dist_eq, dist_comm] at hh
    have hh' := (le_abs_self (r y - r x)).trans
      (hh.trans (mul_le_mul_of_nonneg_left hdist Kr.coe_nonneg))
    linarith
  linarith

end DifferentialGeometry.Analysis.Viscosity
