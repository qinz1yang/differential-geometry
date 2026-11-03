module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace DifferentialGeometry.Geometry.Comparison

def LocalGradientBound {M : Type*} (d : M → M → ℝ≥0∞) (f : M → ℝ) (x : M)
    (C qbar : ℝ) : Prop :=
  ∀ A : ℝ, max 1 qbar ≤ A → f x ≤ A →
    ∀ y : M, d x y < ENNReal.ofReal (C / Real.sqrt (2 * A)) → f y ≤ 6 * A

theorem tendsto_of_endpoint_blowup_along_minimizing_rays
    {M : ℕ → Type*} (d : ∀ n, M n → M n → ℝ≥0∞) (F : ∀ n, M n → ℝ)
    {C rho qbar : ℝ} (hC : 0 < C) (p : ∀ n, M n) (ell : ℕ → ℝ)
    (hell : Tendsto ell atTop (𝓝 rho)) (gamma : ∀ n, Ico 0 rho → M n)
    (f : Ico 0 rho → ℝ)
    (hdist : ∀ t : Ico 0 rho, ∀ᶠ n in atTop,
      d n (gamma n t) (p n) ≤ ENNReal.ofReal (ell n - t))
    (hf : ∀ t : Ico 0 rho,
      Tendsto (fun n => F n (gamma n t)) atTop (𝓝 (f t)))
    (htip : Tendsto (fun n => F n (p n)) atTop atTop)
    (hgrad : ∀ t : Ico 0 rho, ∀ᶠ n in atTop,
      LocalGradientBound (d n) (F n) (gamma n t) C qbar) :
    Tendsto f (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) atTop := by
  apply tendsto_atTop.mpr
  intro B
  let A := max qbar (max B 0) + 1
  have hA1 : 1 ≤ A := by
    have hb : (0 : ℝ) ≤ max qbar (max B 0) := (le_max_right B 0).trans (le_max_right _ _)
    dsimp only [A]
    linarith
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hqA : qbar ≤ A := by
    dsimp only [A]
    linarith [le_max_left qbar (max B 0)]
  have hBA : B < A := by
    dsimp only [A]
    linarith [(le_max_left B 0).trans (le_max_right qbar (max B 0))]
  let delta := C / Real.sqrt (2 * A)
  have hdelta : 0 < delta := div_pos hC (Real.sqrt_pos.mpr (by positivity))
  have hgap : Tendsto (fun t : Ico 0 rho => rho - (t : ℝ))
      (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := rho)).sub
      (tendsto_comap : Tendsto (Subtype.val : Ico 0 rho → ℝ) _ (𝓝 rho))
  filter_upwards [hgap.eventually (Iio_mem_nhds hdelta)] with t ht
  by_contra hnot
  have hft : f t < B := lt_of_not_ge hnot
  have hbound : ∀ᶠ n in atTop, F n (gamma n t) ≤ A :=
    (hf t).eventually (Iio_mem_nhds (hft.trans hBA)) |>.mono fun _ hn => hn.le
  have hremain : ∀ᶠ n in atTop, ell n - (t : ℝ) < delta :=
    (hell.sub_const (t : ℝ)).eventually (Iio_mem_nhds ht)
  have hhigh := htip.eventually_gt_atTop (6 * A)
  obtain ⟨n, hd, hb, hr, hg, hlarge⟩ :=
    ((hdist t).and (hbound.and (hremain.and ((hgrad t).and hhigh)))).exists
  have hnear : d n (gamma n t) (p n) < ENNReal.ofReal delta :=
    hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hdelta).mpr hr)
  exact hlarge.not_ge (hg A (max_le hA1 hqA) hb (p n) hnear)

end DifferentialGeometry.Geometry.Comparison
