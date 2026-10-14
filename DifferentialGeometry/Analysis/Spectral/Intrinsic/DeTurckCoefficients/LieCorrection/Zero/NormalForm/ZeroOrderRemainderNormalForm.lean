import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.Basic
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.Curvature
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.MetricDerivativeBlock
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.ConnectionSquareBlock
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.MixedBackgroundConnectionBlock
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.BackgroundDeTurckConnectionBlock
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.ZeroOrderCorrection
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.ZeroOrderVectorCorrection
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.FirstDerivativeRemainder

noncomputable section


open scoped BigOperators

namespace DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients.LieCorrectionZeroNormalForm

private lemma rz1_h1' {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b7, ig b7 b1 * dg j i b7 * f b1 b2 * gb b3 b4 b5 * ig b2 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a b * ig c r * ig d e) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  ring
private lemma rz1_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * (ig b0 b6 * ig b7 b1 * dg j b6 b7) *
      f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a b * ig c r * ig d e) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 *
    (ig b0 b6 * ig b7 b1 * dg j b6 b7) * f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b7, ig b7 b1 * dg j i b7 * f b1 b2 * gb b3 b4 b5 * ig b2 b5 *
        ig b3 b4) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl
      (fun x4 _ => Finset.sum_congr rfl (fun x5 _ => Finset.sum_comm))))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl
      (fun x4 _ => Finset.sum_congr rfl (fun x5 _ => Finset.sum_comm))))))]
    refine Finset.sum_congr rfl
      (fun b1 _ => Finset.sum_congr rfl
      (fun b2 _ => Finset.sum_congr rfl
      (fun b3 _ => Finset.sum_congr rfl
      (fun b4 _ => Finset.sum_congr rfl (fun b5 _ => Finset.sum_congr rfl (fun b7 _ => ?_))))))
    rw [show (∑ b6, ∑ b0, cg i b0 * (ig b0 b6 * ig b7 b1 * dg j b6 b7) * f b1 b2 * gb b3 b4 b5 * ig
      b2 b5 * ig b3 b4) = (∑ b6, ∑ b0, cg b0 i * ig b0 b6 *
      (ig b7 b1 * dg j b6 b7 * f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4)) from Finset.sum_congr
      rfl (fun b6 _ => Finset.sum_congr rfl (fun b0 _ => by rw [hcgs i b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b6 => ig b7 b1 * dg j b6 b7 * f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4) i
  rw [hstep]
  exact rz1_h1' ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j
private lemma rz1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * dig j a b * f b c * gb d e r * ig c r * ig d e) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a b * ig c r * ig d
        e)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * dig j a b * f b c * gb d e r * ig c r * ig d e)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * (-(∑ l, ∑ p, ig a l * ig p b * dg j l p)) * f b c * gb
        d e r * ig c r * ig d e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hdige j a b]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * (-(∑ l, ∑ p, ig a l * ig p b * dg j l p)) * f b
    c * gb d e r * ig c r * ig d e) =
      -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * (ig b0 b6 * ig b7 b1 * dg j b6 b7)
        * f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul,
      Finset.sum_neg_distrib]
    try ring
  have h3 : -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 *
    (ig b0 b6 * ig b7 b1 * dg j b6 b7) * f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a b * ig c r * ig d
        e)) := by
    exact congrArg Neg.neg (rz1_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
      hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
  exact (h1.trans h2).trans h3
private lemma rz2_h1' {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, (1 / 2 : ℝ) * dig j b1 b2 * f b1 b3 * gb b2 b4 i * ig b3 b4) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f a c * gb b d i * ig c d) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  ring
private lemma rz2_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, cg i b0 * dig j b1 b2 * f b1 b3 *
      ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b4 b5)) * ig b3 b4) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f a c * gb b d i * ig c d) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, cg i b0 * dig j b1 b2 * f b1 b3 *
    ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b4 b5)) * ig b3 b4) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, (1 / 2 : ℝ) * dig j b1 b2 * f b1 b3 * gb b2 b4 i * ig b3 b4) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
    refine Finset.sum_congr rfl
      (fun b1 _ => Finset.sum_congr rfl
      (fun b2 _ => Finset.sum_congr rfl (fun b3 _ => Finset.sum_congr rfl (fun b4 _ => ?_))))
    rw [show (∑ b5, ∑ b0, cg i b0 * dig j b1 b2 * f b1 b3 * ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b4 b5))
      * ig b3 b4) = (∑ b5, ∑ b0, cg b0 i * ig b0 b5 *
      ((1 / 2 : ℝ) * dig j b1 b2 * f b1 b3 * gb b2 b4 b5 * ig b3 b4)) from Finset.sum_congr rfl
      (fun b5 _ => Finset.sum_congr rfl (fun b0 _ => by rw [hcgs i b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b5 => (1 / 2 : ℝ) * dig j b1 b2 * f b1 b3 * gb b2 b4 b5 * ig b3 b4) i
  rw [hstep]
  exact rz2_h1' ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j
private lemma rz2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dig j b c * f b d * ga1 c e a * ig d e) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f a c * gb b d i * ig c d)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dig j b c * f b d * ga1 c e a * ig d e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dig j b c * f b d *
        ((1 / 2 : ℝ) * (∑ l, ig a l * gb c e l)) * ig d e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
    rw [hga1e c e a]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dig j b c * f b d *
    ((1 / 2 : ℝ) * (∑ l, ig a l * gb c e l)) * ig d e) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, cg i b0 * dig j b1 b2 * f b1 b3 *
        ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b4 b5)) * ig b3 b4 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, cg i b0 * dig j b1 b2 * f b1 b3 *
    ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b4 b5)) * ig b3 b4 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f a c * gb b d i * ig c d)) := by
    exact rz2_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz3_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * (ig b1 b5 * ig b6 b2 * dg j b5 b6) * f b1
      b3 * gbg b2 b4 b0 * ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [higs d b]
  try ring
private lemma rz3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dig j b c * f b d * gbg c e a * ig d e) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r
        * ig e s)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * dig j b c * f b d * gbg c e a * ig d e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * (-(∑ l, ∑ p, ig b l * ig p c * dg j l p)) * f b d * gbg c e
        a * ig d e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
    rw [hdige j b c]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg i a * (-(∑ l, ∑ p, ig b l * ig p c * dg j l p)) * f b d *
    gbg c e a * ig d e) =
      -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * (ig b1 b5 * ig b6 b2 * dg j b5 b6) * f
        b1 b3 * gbg b2 b4 b0 * ig b3 b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul,
      Finset.sum_neg_distrib]
    try ring
  have h3 : -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * (ig b1 b5 * ig b6 b2 * dg j b5 b6)
    * f b1 b3 * gbg b2 b4 b0 * ig b3 b4) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r
        * ig e s)) := by
    exact congrArg Neg.neg (rz3_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
      hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
  exact (h1.trans h2).trans h3
private lemma rz4_h1' {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, (1 / 2 : ℝ) * f b1 b2 * gb j b3 i * ga1 b4 b5 b3 * ig b1 b4 * ig
      b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb j e i * ig a c * ig b d) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  ring
private lemma rz4_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb j e i * ig a c * ig b d) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, (1 / 2 : ℝ) * f b1 b2 * gb j b3 i * ga1 b4 b5 b3 * ig b1 b4 *
        ig b2 b5) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
    refine Finset.sum_congr rfl
      (fun b1 _ => Finset.sum_congr rfl
      (fun b2 _ => Finset.sum_congr rfl
      (fun b3 _ => Finset.sum_congr rfl (fun b4 _ => Finset.sum_congr rfl (fun b5 _ => ?_)))))
    rw [show (∑ b6, ∑ b0, cg i b0 * f b1 b2 * ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * ga1 b4 b5 b3
      * ig b1 b4 * ig b2 b5) =
      (∑ b6, ∑ b0, cg b0 i * ig b0 b6 *
      ((1 / 2 : ℝ) * f b1 b2 * gb j b3 b6 * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5)) from
      Finset.sum_congr rfl (fun b6 _ => Finset.sum_congr rfl
      (fun b0 _ => by rw [hcgs i b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b6 => (1 / 2 : ℝ) * f b1 b2 * gb j b3 b6 * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5) i
  rw [hstep]
  exact rz4_h1' ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j
private lemma rz4 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d a * ga1 e r d * ig b e * ig c r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb j e i * ig a c * ig b
        d)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d a * ga1 e r d * ig b e * ig c r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb j d l)) * ga1
        e r d * ig b e * ig c r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hga1e j d a]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb j d l))
    * ga1 e r d * ig b e * ig c r) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb j e i * ig a c * ig b
        d)) := by
    exact rz4_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz5_h1' {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, (1 / 2 : ℝ) * f b1 b2 * gb j b3 i * gbg b4 b5 b3 * ig b1 b4 * ig
      b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb j c i * gbg d e c * ig a d * ig b e) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  ring
private lemma rz5_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb j c i * gbg d e c * ig a d * ig b e) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, (1 / 2 : ℝ) * f b1 b2 * gb j b3 i * gbg b4 b5 b3 * ig b1 b4 *
        ig b2 b5) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
    refine Finset.sum_congr rfl
      (fun b1 _ => Finset.sum_congr rfl
      (fun b2 _ => Finset.sum_congr rfl
      (fun b3 _ => Finset.sum_congr rfl (fun b4 _ => Finset.sum_congr rfl (fun b5 _ => ?_)))))
    rw [show (∑ b6, ∑ b0, cg i b0 * f b1 b2 * ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * gbg b4 b5 b3
      * ig b1 b4 * ig b2 b5) =
      (∑ b6, ∑ b0, cg b0 i * ig b0 b6 *
      ((1 / 2 : ℝ) * f b1 b2 * gb j b3 b6 * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5)) from
      Finset.sum_congr rfl (fun b6 _ => Finset.sum_congr rfl
      (fun b0 _ => by rw [hcgs i b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b6 => (1 / 2 : ℝ) * f b1 b2 * gb j b3 b6 * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5) i
  rw [hstep]
  exact rz5_h1' ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j
private lemma rz5 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d a * gbg e r d * ig b e * ig c r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb j c i * gbg d e c * ig a d * ig b
        e)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d a * gbg e r d * ig b e * ig c r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb j d l)) * gbg
        e r d * ig b e * ig c r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hga1e j d a]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb j d l))
    * gbg e r d * ig b e * ig c r) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b6 * gb j b3 b6)) * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb j c i * gbg d e c * ig a d * ig b
        e)) := by
    exact rz5_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz6_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b1 b6 * gb j b3 b6)) * ga1 b4 b5 b0 * ig b2 b4 * ig b3 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig b
        d * ig c s * ig e r) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hfs c b, higs r e]
  try ring
private lemma rz6 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d b * ga1 e r a * ig c e * ig d r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig
        b d * ig c s * ig e r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d b * ga1 e r a * ig c e * ig d r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig b l * gb j d l)) * ga1
        e r a * ig c e * ig d r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hga1e j d b]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig b l * gb j d l))
    * ga1 e r a * ig c e * ig d r) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b1 b6 * gb j b3 b6)) * ga1 b4 b5 b0 * ig b2 b4 * ig b3 b5 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b1 b6 * gb j b3 b6)) * ga1 b4 b5 b0 * ig b2 b4 * ig b3 b5 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig
        b d * ig c s * ig e r)) := by
    exact rz6_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz7_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b1 b6 * gb j b3 b6)) * gbg b4 b5 b0 * ig b2 b4 * ig b3 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig b
        e * ig c r * ig d s) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  ring
private lemma rz7 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d b * gbg e r a * ig c e * ig d r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig
        b e * ig c r * ig d s)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d b * gbg e r a * ig c e * ig d r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig b l * gb j d l)) * gbg
        e r a * ig c e * ig d r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hga1e j d b]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig b l * gb j d l))
    * gbg e r a * ig c e * ig d r) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b1 b6 * gb j b3 b6)) * gbg b4 b5 b0 * ig b2 b4 * ig b3 b5 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b1 b6 * gb j b3 b6)) * gbg b4 b5 b0 * ig b2 b4 * ig b3 b5 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig
        b e * ig c r * ig d s)) := by
    exact rz7_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz8_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b4 b6 * gb j b3 b6)) * ga1 b4 b5 b0 * ig b1 b3 * ig b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig b
        d * ig c r * ig e s) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hfs c b, hga1s e d a]
  try ring
private lemma rz8 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d e * ga1 e r a * ig b d * ig c r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig
        b d * ig c r * ig e s)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d e * ga1 e r a * ig b d * ig c r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig e l * gb j d l)) * ga1
        e r a * ig b d * ig c r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hga1e j d e]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig e l * gb j d l))
    * ga1 e r a * ig b d * ig c r) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b4 b6 * gb j b3 b6)) * ga1 b4 b5 b0 * ig b1 b3 * ig b2 b5 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b4 b6 * gb j b3 b6)) * ga1 b4 b5 b0 * ig b1 b3 * ig b2 b5 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig
        b d * ig c r * ig e s)) := by
    exact rz8_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz9_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b4 b6 * gb j b3 b6)) * gbg b4 b5 b0 * ig b1 b3 * ig b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig b
        d * ig c r * ig e s) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [higs s e, hgbgs s r a]
  try ring
private lemma rz9 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d e * gbg e r a * ig b d * ig c r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig
        b d * ig c r * ig e s)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ga1 j d e * gbg e r a * ig b d * ig c r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig e l * gb j d l)) * gbg
        e r a * ig b d * ig c r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hga1e j d e]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig e l * gb j d l))
    * gbg e r a * ig b d * ig c r) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b4 b6 * gb j b3 b6)) * gbg b4 b5 b0 * ig b1 b3 * ig b2 b5 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b4 b6 * gb j b3 b6)) * gbg b4 b5 b0 * ig b1 b3 * ig b2 b5 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig
        b d * ig c r * ig e s)) := by
    exact rz9_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz10_h1' {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 i * gb j b5 b6 * ig b1 b3
      * ig b2 b5 * ig b4 b6) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a c * ig b e *
        ig d r) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs b a, higs r d]
  try ring
private lemma rz10_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a c * ig b e *
        ig d r) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 i * gb j b5 b6 * ig b1
        b3 * ig b2 b5 * ig b4 b6) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl
      (fun x4 _ => Finset.sum_congr rfl (fun x5 _ => Finset.sum_comm))))))]
    refine Finset.sum_congr rfl
      (fun b1 _ => Finset.sum_congr rfl
      (fun b2 _ => Finset.sum_congr rfl
      (fun b3 _ => Finset.sum_congr rfl
      (fun b4 _ => Finset.sum_congr rfl (fun b5 _ => Finset.sum_congr rfl (fun b6 _ => ?_))))))
    rw [show (∑ b7, ∑ b0, cg i b0 * f b1 b2 * ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6
      * ig b1 b3 * ig b2 b5 * ig b4 b6) =
      (∑ b7, ∑ b0, cg b0 i * ig b0 b7 *
      ((1 / 2 : ℝ) * f b1 b2 * gb b3 b4 b7 * gb j b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6)) from
      Finset.sum_congr rfl (fun b7 _ => Finset.sum_congr rfl
      (fun b0 _ => by rw [hcgs i b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b7 => (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 b7 * gb j b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6)
      i
  rw [hstep]
  exact rz10_h1' ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j
private lemma rz10 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig b d * ig c r * ig
      e s) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a c * ig b e *
        ig d r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig b d * ig
    c r * ig e s) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb d e l))
        * gb j r s * ig b d * ig c r * ig e s) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl
      (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
    rw [hga1e d e a]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c *
    ((1 / 2 : ℝ) * (∑ l, ig a l * gb d e l)) * gb j r s * ig b d * ig c r * ig e s) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a c * ig b e *
        ig d r)) := by
    exact rz10_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz11_h1' {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 i * gb j b5 b6 * ig b1 b3
      * ig b2 b6 * ig b4 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a d * ig b e *
        ig c r) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs b a, higs r c]
  try ring
private lemma rz11_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a d * ig b e *
        ig c r) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 i * gb j b5 b6 * ig b1
        b3 * ig b2 b6 * ig b4 b5) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl
      (fun x4 _ => Finset.sum_congr rfl (fun x5 _ => Finset.sum_comm))))))]
    refine Finset.sum_congr rfl
      (fun b1 _ => Finset.sum_congr rfl
      (fun b2 _ => Finset.sum_congr rfl
      (fun b3 _ => Finset.sum_congr rfl
      (fun b4 _ => Finset.sum_congr rfl (fun b5 _ => Finset.sum_congr rfl (fun b6 _ => ?_))))))
    rw [show (∑ b7, ∑ b0, cg i b0 * f b1 b2 * ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6
      * ig b1 b3 * ig b2 b6 * ig b4 b5) =
      (∑ b7, ∑ b0, cg b0 i * ig b0 b7 *
      ((1 / 2 : ℝ) * f b1 b2 * gb b3 b4 b7 * gb j b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5)) from
      Finset.sum_congr rfl (fun b7 _ => Finset.sum_congr rfl
      (fun b0 _ => by rw [hcgs i b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b7 => (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 b7 * gb j b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5)
      i
  rw [hstep]
  exact rz11_h1' ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j
private lemma rz11 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig b d * ig c s * ig
      e r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a d * ig b e *
        ig c r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ga1 d e a * gb j r s * ig b d * ig
    c s * ig e r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb d e l))
        * gb j r s * ig b d * ig c s * ig e r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl
      (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
    rw [hga1e d e a]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c *
    ((1 / 2 : ℝ) * (∑ l, ig a l * gb d e l)) * gb j r s * ig b d * ig c s * ig e r) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg i b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb j b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a d * ig b e *
        ig c r)) := by
    exact rz11_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz12_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg j b4 b3 * gbg b5 b6 b0 * ig b1
      b3 * ig b2 b5 * ig b4 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hdgs2 j c b, hgbgs s r a, higs d b]
  try ring
private lemma rz12_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b3 b4 j * gbg b5 b6 b0 * ig b1
      b3 * ig b2 b5 * ig b4 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hdgs2 b c j, hgbgs s r a, higs d b]
  try ring
private lemma rz12_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b4 j b3 * gbg b5 b6 b0 * ig b1
      b3 * ig b2 b5 * ig b4 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b r * ig c d *
        ig e s) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hgbgs s r a, higs d c]
  try ring
private lemma rz12 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig b d * ig c r * ig
      e s) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b d * ig c r
        * ig e s)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b r * ig c
        d * ig e s)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig b d * ig
    c r * ig e s) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * (dg j e d + dg d e j - dg e j d) * gbg r
        s a * ig b d * ig c r * ig e s) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl
      (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
    rw [hgbe j d e]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * (dg j e d + dg d e j - dg e j d) *
    gbg r s a * ig b d * ig c r * ig e s) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg j b4 b3 * gbg b5 b6 b0 * ig
        b1 b3 * ig b2 b5 * ig b4 b6) +
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b3 b4 j * gbg b5 b6 b0 *
        ig b1 b3 * ig b2 b5 * ig b4 b6) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b4 j b3 * gbg b5 b6 b0 *
        ig b1 b3 * ig b2 b5 * ig b4 b6) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg j b4 b3 * gbg b5 b6 b0
    * ig b1 b3 * ig b2 b5 * ig b4 b6) +
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b3 b4 j * gbg b5 b6 b0 * ig b1
    b3 * ig b2 b5 * ig b4 b6) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b4 j b3 * gbg b5 b6 b0 * ig b1
    b3 * ig b2 b5 * ig b4 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b d * ig c r
        * ig e s)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b r * ig c
        d * ig e s)) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz12_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz12_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz12_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz13_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg j b4 b3 * gbg b5 b6 b0 * ig b1
      b4 * ig b2 b5 * ig b3 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hgbgs s r a, higs d b]
  try ring
private lemma rz13_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b3 b4 j * gbg b5 b6 b0 * ig b1
      b4 * ig b2 b5 * ig b3 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b r * ig c d *
        ig e s) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hdgs2 b c j, hgbgs s r a, higs d c]
  try ring
private lemma rz13_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b4 j b3 * gbg b5 b6 b0 * ig b1
      b4 * ig b2 b5 * ig b3 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hgbgs s r a, higs d b]
  try ring
private lemma rz13 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig b e * ig c r * ig
      d s) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b d * ig c
        r * ig e s))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b r * ig c d
        * ig e s) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * gb j d e * gbg r s a * ig b e * ig
    c r * ig d s) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * (dg j e d + dg d e j - dg e j d) * gbg r
        s a * ig b e * ig c r * ig d s) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl
      (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
    rw [hgbe j d e]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * f b c * (dg j e d + dg d e j - dg e j d) *
    gbg r s a * ig b e * ig c r * ig d s) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg j b4 b3 * gbg b5 b6 b0 * ig
        b1 b4 * ig b2 b5 * ig b3 b6) +
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b3 b4 j * gbg b5 b6 b0 *
        ig b1 b4 * ig b2 b5 * ig b3 b6) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b4 j b3 * gbg b5 b6 b0 *
        ig b1 b4 * ig b2 b5 * ig b3 b6) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg j b4 b3 * gbg b5 b6 b0
    * ig b1 b4 * ig b2 b5 * ig b3 b6) +
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b3 b4 j * gbg b5 b6 b0 * ig b1
    b4 * ig b2 b5 * ig b3 b6) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg i b0 * f b1 b2 * dg b4 j b3 * gbg b5 b6 b0 * ig b1
    b4 * ig b2 b5 * ig b3 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg j b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b d * ig c
        r * ig e s))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg i a * dg b j c * f d e * gbg r s a * ig b r * ig c d
        * ig e s) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz13_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz13_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz13_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz14_h1' {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b7, ig b7 b1 * dg i j b7 * f b1 b2 * gb b3 b4 b5 * ig b2 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a b * ig c r * ig d e) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  ring
private lemma rz14_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg j b0 * (ig b0 b6 * ig b7 b1 * dg i b6 b7) *
      f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a b * ig c r * ig d e) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg j b0 *
    (ig b0 b6 * ig b7 b1 * dg i b6 b7) * f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b7, ig b7 b1 * dg i j b7 * f b1 b2 * gb b3 b4 b5 * ig b2 b5 *
        ig b3 b4) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl
      (fun x4 _ => Finset.sum_congr rfl (fun x5 _ => Finset.sum_comm))))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl
      (fun x4 _ => Finset.sum_congr rfl (fun x5 _ => Finset.sum_comm))))))]
    refine Finset.sum_congr rfl
      (fun b1 _ => Finset.sum_congr rfl
      (fun b2 _ => Finset.sum_congr rfl
      (fun b3 _ => Finset.sum_congr rfl
      (fun b4 _ => Finset.sum_congr rfl (fun b5 _ => Finset.sum_congr rfl (fun b7 _ => ?_))))))
    rw [show (∑ b6, ∑ b0, cg j b0 * (ig b0 b6 * ig b7 b1 * dg i b6 b7) * f b1 b2 * gb b3 b4 b5 * ig
      b2 b5 * ig b3 b4) = (∑ b6, ∑ b0, cg b0 j * ig b0 b6 *
      (ig b7 b1 * dg i b6 b7 * f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4)) from Finset.sum_congr
      rfl (fun b6 _ => Finset.sum_congr rfl (fun b0 _ => by rw [hcgs j b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b6 => ig b7 b1 * dg i b6 b7 * f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4) j
  rw [hstep]
  exact rz14_h1' ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j
private lemma rz14 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * dig i a b * f b c * gb d e r * ig c r * ig d e) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a b * ig c r * ig d
        e)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * dig i a b * f b c * gb d e r * ig c r * ig d e)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * (-(∑ l, ∑ p, ig a l * ig p b * dg i l p)) * f b c * gb
        d e r * ig c r * ig d e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hdige i a b]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * (-(∑ l, ∑ p, ig a l * ig p b * dg i l p)) * f b
    c * gb d e r * ig c r * ig d e) =
      -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg j b0 * (ig b0 b6 * ig b7 b1 * dg i b6 b7)
        * f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul,
      Finset.sum_neg_distrib]
    try ring
  have h3 : -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg j b0 *
    (ig b0 b6 * ig b7 b1 * dg i b6 b7) * f b1 b2 * gb b3 b4 b5 * ig b2 b5 * ig b3 b4) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a b * ig c r * ig d
        e)) := by
    exact congrArg Neg.neg (rz14_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
      hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
  exact (h1.trans h2).trans h3
private lemma rz15_h1' {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, (1 / 2 : ℝ) * dig i b1 b2 * f b1 b3 * gb b2 b4 j * ig b3 b4) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f a c * gb b d j * ig c d) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  ring
private lemma rz15_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, cg j b0 * dig i b1 b2 * f b1 b3 *
      ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b4 b5)) * ig b3 b4) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f a c * gb b d j * ig c d) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, cg j b0 * dig i b1 b2 * f b1 b3 *
    ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b4 b5)) * ig b3 b4) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, (1 / 2 : ℝ) * dig i b1 b2 * f b1 b3 * gb b2 b4 j * ig b3 b4) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
    refine Finset.sum_congr rfl
      (fun b1 _ => Finset.sum_congr rfl
      (fun b2 _ => Finset.sum_congr rfl (fun b3 _ => Finset.sum_congr rfl (fun b4 _ => ?_))))
    rw [show (∑ b5, ∑ b0, cg j b0 * dig i b1 b2 * f b1 b3 * ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b4 b5))
      * ig b3 b4) = (∑ b5, ∑ b0, cg b0 j * ig b0 b5 *
      ((1 / 2 : ℝ) * dig i b1 b2 * f b1 b3 * gb b2 b4 b5 * ig b3 b4)) from Finset.sum_congr rfl
      (fun b5 _ => Finset.sum_congr rfl (fun b0 _ => by rw [hcgs j b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b5 => (1 / 2 : ℝ) * dig i b1 b2 * f b1 b3 * gb b2 b4 b5 * ig b3 b4) j
  rw [hstep]
  exact rz15_h1' ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j
private lemma rz15 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dig i b c * f b d * ga1 c e a * ig d e) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f a c * gb b d j * ig c d)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dig i b c * f b d * ga1 c e a * ig d e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dig i b c * f b d *
        ((1 / 2 : ℝ) * (∑ l, ig a l * gb c e l)) * ig d e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
    rw [hga1e c e a]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dig i b c * f b d *
    ((1 / 2 : ℝ) * (∑ l, ig a l * gb c e l)) * ig d e) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, cg j b0 * dig i b1 b2 * f b1 b3 *
        ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b4 b5)) * ig b3 b4 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, cg j b0 * dig i b1 b2 * f b1 b3 *
    ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b4 b5)) * ig b3 b4 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f a c * gb b d j * ig c d)) := by
    exact rz15_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz16_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * (ig b1 b5 * ig b6 b2 * dg i b5 b6) * f b1
      b3 * gbg b2 b4 b0 * ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg i b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [higs d b]
  try ring
private lemma rz16 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dig i b c * f b d * gbg c e a * ig d e) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg i b c * f d e * gbg r s a * ig b d * ig c r
        * ig e s)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * dig i b c * f b d * gbg c e a * ig d e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * (-(∑ l, ∑ p, ig b l * ig p c * dg i l p)) * f b d * gbg c e
        a * ig d e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
    rw [hdige i b c]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, cg j a * (-(∑ l, ∑ p, ig b l * ig p c * dg i l p)) * f b d *
    gbg c e a * ig d e) =
      -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * (ig b1 b5 * ig b6 b2 * dg i b5 b6) * f
        b1 b3 * gbg b2 b4 b0 * ig b3 b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul,
      Finset.sum_neg_distrib]
    try ring
  have h3 : -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * (ig b1 b5 * ig b6 b2 * dg i b5 b6)
    * f b1 b3 * gbg b2 b4 b0 * ig b3 b4) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg i b c * f d e * gbg r s a * ig b d * ig c r
        * ig e s)) := by
    exact congrArg Neg.neg (rz16_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
      hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
  exact (h1.trans h2).trans h3
private lemma rz17_h1' {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, (1 / 2 : ℝ) * f b1 b2 * gb i b3 j * ga1 b4 b5 b3 * ig b1 b4 * ig
      b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb i e j * ig a c * ig b d) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  ring
private lemma rz17_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b6 * gb i b3 b6)) * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb i e j * ig a c * ig b d) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b6 * gb i b3 b6)) * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, (1 / 2 : ℝ) * f b1 b2 * gb i b3 j * ga1 b4 b5 b3 * ig b1 b4 *
        ig b2 b5) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
    refine Finset.sum_congr rfl
      (fun b1 _ => Finset.sum_congr rfl
      (fun b2 _ => Finset.sum_congr rfl
      (fun b3 _ => Finset.sum_congr rfl (fun b4 _ => Finset.sum_congr rfl (fun b5 _ => ?_)))))
    rw [show (∑ b6, ∑ b0, cg j b0 * f b1 b2 * ((1 / 2 : ℝ) * (ig b0 b6 * gb i b3 b6)) * ga1 b4 b5 b3
      * ig b1 b4 * ig b2 b5) =
      (∑ b6, ∑ b0, cg b0 j * ig b0 b6 *
      ((1 / 2 : ℝ) * f b1 b2 * gb i b3 b6 * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5)) from
      Finset.sum_congr rfl (fun b6 _ => Finset.sum_congr rfl
      (fun b0 _ => by rw [hcgs j b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b6 => (1 / 2 : ℝ) * f b1 b2 * gb i b3 b6 * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5) j
  rw [hstep]
  exact rz17_h1' ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j
private lemma rz17 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d a * ga1 e r d * ig b e * ig c r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb i e j * ig a c * ig b
        d)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d a * ga1 e r d * ig b e * ig c r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb i d l)) * ga1
        e r d * ig b e * ig c r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hga1e i d a]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb i d l))
    * ga1 e r d * ig b e * ig c r) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b0 b6 * gb i b3 b6)) * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b6 * gb i b3 b6)) * ga1 b4 b5 b3 * ig b1 b4 * ig b2 b5 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb i e j * ig a c * ig b
        d)) := by
    exact rz17_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz18_h1' {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, (1 / 2 : ℝ) * f b1 b2 * gb i b3 j * gbg b4 b5 b3 * ig b1 b4 * ig
      b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb i c j * gbg d e c * ig a d * ig b e) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  ring
private lemma rz18_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b6 * gb i b3 b6)) * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb i c j * gbg d e c * ig a d * ig b e) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b6 * gb i b3 b6)) * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, (1 / 2 : ℝ) * f b1 b2 * gb i b3 j * gbg b4 b5 b3 * ig b1 b4 *
        ig b2 b5) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
    refine Finset.sum_congr rfl
      (fun b1 _ => Finset.sum_congr rfl
      (fun b2 _ => Finset.sum_congr rfl
      (fun b3 _ => Finset.sum_congr rfl (fun b4 _ => Finset.sum_congr rfl (fun b5 _ => ?_)))))
    rw [show (∑ b6, ∑ b0, cg j b0 * f b1 b2 * ((1 / 2 : ℝ) * (ig b0 b6 * gb i b3 b6)) * gbg b4 b5 b3
      * ig b1 b4 * ig b2 b5) =
      (∑ b6, ∑ b0, cg b0 j * ig b0 b6 *
      ((1 / 2 : ℝ) * f b1 b2 * gb i b3 b6 * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5)) from
      Finset.sum_congr rfl (fun b6 _ => Finset.sum_congr rfl
      (fun b0 _ => by rw [hcgs j b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b6 => (1 / 2 : ℝ) * f b1 b2 * gb i b3 b6 * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5) j
  rw [hstep]
  exact rz18_h1' ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j
private lemma rz18 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d a * gbg e r d * ig b e * ig c r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb i c j * gbg d e c * ig a d * ig b
        e)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d a * gbg e r d * ig b e * ig c r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb i d l)) * gbg
        e r d * ig b e * ig c r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hga1e i d a]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb i d l))
    * gbg e r d * ig b e * ig c r) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b0 b6 * gb i b3 b6)) * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b6 * gb i b3 b6)) * gbg b4 b5 b3 * ig b1 b4 * ig b2 b5 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb i c j * gbg d e c * ig a d * ig b
        e)) := by
    exact rz18_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz19_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b1 b6 * gb i b3 b6)) * ga1 b4 b5 b0 * ig b2 b4 * ig b3 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * ga1 d e a * gb i r s * ig b
        d * ig c s * ig e r) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hfs c b, higs r e]
  try ring
private lemma rz19 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d b * ga1 e r a * ig c e * ig d r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * ga1 d e a * gb i r s * ig
        b d * ig c s * ig e r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d b * ga1 e r a * ig c e * ig d r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ((1 / 2 : ℝ) * (∑ l, ig b l * gb i d l)) * ga1
        e r a * ig c e * ig d r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hga1e i d b]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ((1 / 2 : ℝ) * (∑ l, ig b l * gb i d l))
    * ga1 e r a * ig c e * ig d r) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b1 b6 * gb i b3 b6)) * ga1 b4 b5 b0 * ig b2 b4 * ig b3 b5 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b1 b6 * gb i b3 b6)) * ga1 b4 b5 b0 * ig b2 b4 * ig b3 b5 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * ga1 d e a * gb i r s * ig
        b d * ig c s * ig e r)) := by
    exact rz19_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz20_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b1 b6 * gb i b3 b6)) * gbg b4 b5 b0 * ig b2 b4 * ig b3 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * gb i d e * gbg r s a * ig b
        e * ig c r * ig d s) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  ring
private lemma rz20 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d b * gbg e r a * ig c e * ig d r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * gb i d e * gbg r s a * ig
        b e * ig c r * ig d s)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d b * gbg e r a * ig c e * ig d r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ((1 / 2 : ℝ) * (∑ l, ig b l * gb i d l)) * gbg
        e r a * ig c e * ig d r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hga1e i d b]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ((1 / 2 : ℝ) * (∑ l, ig b l * gb i d l))
    * gbg e r a * ig c e * ig d r) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b1 b6 * gb i b3 b6)) * gbg b4 b5 b0 * ig b2 b4 * ig b3 b5 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b1 b6 * gb i b3 b6)) * gbg b4 b5 b0 * ig b2 b4 * ig b3 b5 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * gb i d e * gbg r s a * ig
        b e * ig c r * ig d s)) := by
    exact rz20_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz21_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b4 b6 * gb i b3 b6)) * ga1 b4 b5 b0 * ig b1 b3 * ig b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * ga1 d e a * gb i r s * ig b
        d * ig c r * ig e s) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hfs c b, hga1s e d a]
  try ring
private lemma rz21 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d e * ga1 e r a * ig b d * ig c r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * ga1 d e a * gb i r s * ig
        b d * ig c r * ig e s)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d e * ga1 e r a * ig b d * ig c r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ((1 / 2 : ℝ) * (∑ l, ig e l * gb i d l)) * ga1
        e r a * ig b d * ig c r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hga1e i d e]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ((1 / 2 : ℝ) * (∑ l, ig e l * gb i d l))
    * ga1 e r a * ig b d * ig c r) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b4 b6 * gb i b3 b6)) * ga1 b4 b5 b0 * ig b1 b3 * ig b2 b5 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b4 b6 * gb i b3 b6)) * ga1 b4 b5 b0 * ig b1 b3 * ig b2 b5 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * ga1 d e a * gb i r s * ig
        b d * ig c r * ig e s)) := by
    exact rz21_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz22_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b4 b6 * gb i b3 b6)) * gbg b4 b5 b0 * ig b1 b3 * ig b2 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * gb i d e * gbg r s a * ig b
        d * ig c r * ig e s) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [higs s e, hgbgs s r a]
  try ring
private lemma rz22 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d e * gbg e r a * ig b d * ig c r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * gb i d e * gbg r s a * ig
        b d * ig c r * ig e s)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ga1 i d e * gbg e r a * ig b d * ig c r)
    =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ((1 / 2 : ℝ) * (∑ l, ig e l * gb i d l)) * gbg
        e r a * ig b d * ig c r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hga1e i d e]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, cg j a * f b c * ((1 / 2 : ℝ) * (∑ l, ig e l * gb i d l))
    * gbg e r a * ig b d * ig c r) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b4 b6 * gb i b3 b6)) * gbg b4 b5 b0 * ig b1 b3 * ig b2 b5 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b4 b6 * gb i b3 b6)) * gbg b4 b5 b0 * ig b1 b3 * ig b2 b5 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * gb i d e * gbg r s a * ig
        b d * ig c r * ig e s)) := by
    exact rz22_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz23_h1' {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 j * gb i b5 b6 * ig b1 b3
      * ig b2 b5 * ig b4 b6) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a c * ig b e *
        ig d r) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs b a, higs r d]
  try ring
private lemma rz23_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg j b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb i b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a c * ig b e *
        ig d r) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg j b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb i b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 j * gb i b5 b6 * ig b1
        b3 * ig b2 b5 * ig b4 b6) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl
      (fun x4 _ => Finset.sum_congr rfl (fun x5 _ => Finset.sum_comm))))))]
    refine Finset.sum_congr rfl
      (fun b1 _ => Finset.sum_congr rfl
      (fun b2 _ => Finset.sum_congr rfl
      (fun b3 _ => Finset.sum_congr rfl
      (fun b4 _ => Finset.sum_congr rfl (fun b5 _ => Finset.sum_congr rfl (fun b6 _ => ?_))))))
    rw [show (∑ b7, ∑ b0, cg j b0 * f b1 b2 * ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb i b5 b6
      * ig b1 b3 * ig b2 b5 * ig b4 b6) =
      (∑ b7, ∑ b0, cg b0 j * ig b0 b7 *
      ((1 / 2 : ℝ) * f b1 b2 * gb b3 b4 b7 * gb i b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6)) from
      Finset.sum_congr rfl (fun b7 _ => Finset.sum_congr rfl
      (fun b0 _ => by rw [hcgs j b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b7 => (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 b7 * gb i b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6)
      j
  rw [hstep]
  exact rz23_h1' ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j
private lemma rz23 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * ga1 d e a * gb i r s * ig b d * ig c r * ig
      e s) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a c * ig b e *
        ig d r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * ga1 d e a * gb i r s * ig b d * ig
    c r * ig e s) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb d e l))
        * gb i r s * ig b d * ig c r * ig e s) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl
      (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
    rw [hga1e d e a]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c *
    ((1 / 2 : ℝ) * (∑ l, ig a l * gb d e l)) * gb i r s * ig b d * ig c r * ig e s) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg j b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb i b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg j b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb i b5 b6 * ig b1 b3 * ig b2 b5 * ig b4 b6 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a c * ig b e *
        ig d r)) := by
    exact rz23_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz24_h1' {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 j * gb i b5 b6 * ig b1 b3
      * ig b2 b6 * ig b4 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a d * ig b e *
        ig c r) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs b a, higs r c]
  try ring
private lemma rz24_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg j b0 * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb i b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a d * ig b e *
        ig c r) := by
  have hstep : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg j b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb i b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5) =
      (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 j * gb i b5 b6 * ig b1
        b3 * ig b2 b6 * ig b4 b5) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
    rw [Finset.sum_congr rfl
      (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
      (fun x1 _ => Finset.sum_congr rfl
      (fun x2 _ => Finset.sum_congr rfl
      (fun x3 _ => Finset.sum_congr rfl
      (fun x4 _ => Finset.sum_congr rfl (fun x5 _ => Finset.sum_comm))))))]
    refine Finset.sum_congr rfl
      (fun b1 _ => Finset.sum_congr rfl
      (fun b2 _ => Finset.sum_congr rfl
      (fun b3 _ => Finset.sum_congr rfl
      (fun b4 _ => Finset.sum_congr rfl (fun b5 _ => Finset.sum_congr rfl (fun b6 _ => ?_))))))
    rw [show (∑ b7, ∑ b0, cg j b0 * f b1 b2 * ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb i b5 b6
      * ig b1 b3 * ig b2 b6 * ig b4 b5) =
      (∑ b7, ∑ b0, cg b0 j * ig b0 b7 *
      ((1 / 2 : ℝ) * f b1 b2 * gb b3 b4 b7 * gb i b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5)) from
      Finset.sum_congr rfl (fun b7 _ => Finset.sum_congr rfl
      (fun b0 _ => by rw [hcgs j b0]; try ring))]
    exact inverse_metric_contraction ig cg hcol
      (fun b7 => (1 / 2 : ℝ) * f b1 b2 * gb b3 b4 b7 * gb i b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5)
      j
  rw [hstep]
  exact rz24_h1' ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j
private lemma rz24 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * ga1 d e a * gb i r s * ig b d * ig c s * ig
      e r) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a d * ig b e *
        ig c r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * ga1 d e a * gb i r s * ig b d * ig
    c s * ig e r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb d e l))
        * gb i r s * ig b d * ig c s * ig e r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl
      (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
    rw [hga1e d e a]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c *
    ((1 / 2 : ℝ) * (∑ l, ig a l * gb d e l)) * gb i r s * ig b d * ig c s * ig e r) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg j b0 * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb i b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ b7, cg j b0 * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b7 * gb b3 b4 b7)) * gb i b5 b6 * ig b1 b3 * ig b2 b6 * ig b4 b5 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a d * ig b e *
        ig c r)) := by
    exact rz24_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz25_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg i b4 b3 * gbg b5 b6 b0 * ig b1
      b3 * ig b2 b5 * ig b4 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg i b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hdgs2 i c b, hgbgs s r a, higs d b]
  try ring
private lemma rz25_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg b3 b4 i * gbg b5 b6 b0 * ig b1
      b3 * ig b2 b5 * ig b4 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg b i c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hdgs2 b c i, hgbgs s r a, higs d b]
  try ring
private lemma rz25_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg b4 i b3 * gbg b5 b6 b0 * ig b1
      b3 * ig b2 b5 * ig b4 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg b i c * f d e * gbg r s a * ig b r * ig c d *
        ig e s) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hgbgs s r a, higs d c]
  try ring
private lemma rz25 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * gb i d e * gbg r s a * ig b d * ig c r * ig
      e s) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg i b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg b i c * f d e * gbg r s a * ig b d * ig c r
        * ig e s)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg b i c * f d e * gbg r s a * ig b r * ig c
        d * ig e s)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * gb i d e * gbg r s a * ig b d * ig
    c r * ig e s) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * (dg i e d + dg d e i - dg e i d) * gbg r
        s a * ig b d * ig c r * ig e s) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl
      (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
    rw [hgbe i d e]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * (dg i e d + dg d e i - dg e i d) *
    gbg r s a * ig b d * ig c r * ig e s) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg i b4 b3 * gbg b5 b6 b0 * ig
        b1 b3 * ig b2 b5 * ig b4 b6) +
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg b3 b4 i * gbg b5 b6 b0 *
        ig b1 b3 * ig b2 b5 * ig b4 b6) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg b4 i b3 * gbg b5 b6 b0 *
        ig b1 b3 * ig b2 b5 * ig b4 b6) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg i b4 b3 * gbg b5 b6 b0
    * ig b1 b3 * ig b2 b5 * ig b4 b6) +
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg b3 b4 i * gbg b5 b6 b0 * ig b1
    b3 * ig b2 b5 * ig b4 b6) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg b4 i b3 * gbg b5 b6 b0 * ig b1
    b3 * ig b2 b5 * ig b4 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg i b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg b i c * f d e * gbg r s a * ig b d * ig c r
        * ig e s)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg b i c * f d e * gbg r s a * ig b r * ig c
        d * ig e s)) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz25_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz25_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz25_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz26_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg i b4 b3 * gbg b5 b6 b0 * ig b1
      b4 * ig b2 b5 * ig b3 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg i b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hgbgs s r a, higs d b]
  try ring
private lemma rz26_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg b3 b4 i * gbg b5 b6 b0 * ig b1
      b4 * ig b2 b5 * ig b3 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg b i c * f d e * gbg r s a * ig b r * ig c d *
        ig e s) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hdgs2 b c i, hgbgs s r a, higs d c]
  try ring
private lemma rz26_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg b4 i b3 * gbg b5 b6 b0 * ig b1
      b4 * ig b2 b5 * ig b3 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg b i c * f d e * gbg r s a * ig b d * ig c r *
        ig e s) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl
    (fun x3 _ => Finset.sum_congr rfl (fun x4 _ => Finset.sum_comm)))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
  rw [hgbgs s r a, higs d b]
  try ring
private lemma rz26 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * gb i d e * gbg r s a * ig b e * ig c r * ig
      d s) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg i b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg b i c * f d e * gbg r s a * ig b d * ig c
        r * ig e s))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg b i c * f d e * gbg r s a * ig b r * ig c d
        * ig e s) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * gb i d e * gbg r s a * ig b e * ig
    c r * ig d s) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * (dg i e d + dg d e i - dg e i d) * gbg r
        s a * ig b e * ig c r * ig d s) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl
      (fun e _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)))))))
    rw [hgbe i d e]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * f b c * (dg i e d + dg d e i - dg e i d) *
    gbg r s a * ig b e * ig c r * ig d s) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg i b4 b3 * gbg b5 b6 b0 * ig
        b1 b4 * ig b2 b5 * ig b3 b6) +
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg b3 b4 i * gbg b5 b6 b0 *
        ig b1 b4 * ig b2 b5 * ig b3 b6) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg b4 i b3 * gbg b5 b6 b0 *
        ig b1 b4 * ig b2 b5 * ig b3 b6) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg i b4 b3 * gbg b5 b6 b0
    * ig b1 b4 * ig b2 b5 * ig b3 b6) +
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg b3 b4 i * gbg b5 b6 b0 * ig b1
    b4 * ig b2 b5 * ig b3 b6) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, cg j b0 * f b1 b2 * dg b4 i b3 * gbg b5 b6 b0 * ig b1
    b4 * ig b2 b5 * ig b3 b6) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg i b c * f d e * gbg r s a * ig b d * ig c r *
        ig e s)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg b i c * f d e * gbg r s a * ig b d * ig c
        r * ig e s))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, cg j a * dg b i c * f d e * gbg r s a * ig b r * ig c d
        * ig e s) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz26_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz26_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz26_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz27_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b3 b5 b4 * ig b0 b1 * ig b2 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * dg b c d * f e r * ig a e * ig b c * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 b d c, higs r d]
  try ring
private lemma rz27_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b4 b5 b3 * ig b0 b1 * ig b2 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * dg b c d * f e r * ig a e * ig b c * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 b d c, higs r d, higs c b]
  try ring
private lemma rz27_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b5 b3 b4 * ig b0 b1 * ig b2 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * dg b c d * f e r * ig a e * ig b r * ig c d) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs r b]
  try ring
private lemma rz27 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a b * ig c r * ig d e) =
      ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * dg b c d * f e r * ig a e * ig b c * ig d
        r))
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * dg b c d * f e r * ig a e * ig b r * ig c
        d)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a b * ig c r * ig d e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * (dg d r e + dg e r d - dg r d e) * ig a b *
        ig c r * ig d e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe d e r]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * (dg d r e + dg e r d - dg r d e) * ig
    a b * ig c r * ig d e) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b3 b5 b4 * ig b0 b1 * ig b2 b5 *
        ig b3 b4) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b4 b5 b3 * ig b0
        b1 * ig b2 b5 * ig b3 b4) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b5 b3 b4 * ig b0 b1 * ig b2 b5
        * ig b3 b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b3 b5 b4 * ig b0 b1 * ig
    b2 b5 * ig b3 b4) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b4 b5 b3 * ig
    b0 b1 * ig b2 b5 * ig b3 b4) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b5 b3 b4 * ig b0 b1 * ig b2 b5 *
    ig b3 b4) =
      ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * dg b c d * f e r * ig a e * ig b c * ig d
        r))
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * dg b c d * f e r * ig a e * ig b r * ig c
        d)) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz27_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz27_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz27_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz28_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b3 b5 b4 * ig b0 b1 * ig b2 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * dg b c d * f e r * ig a e * ig b c * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 b d c, higs r d]
  try ring
private lemma rz28_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b4 b5 b3 * ig b0 b1 * ig b2 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * dg b c d * f e r * ig a e * ig b c * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 b d c, higs r d, higs c b]
  try ring
private lemma rz28_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b5 b3 b4 * ig b0 b1 * ig b2 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * dg b c d * f e r * ig a e * ig b r * ig c d) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs r b]
  try ring
private lemma rz28 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a b * ig c r * ig d e) =
      ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * dg b c d * f e r * ig a e * ig b c * ig d
        r))
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * dg b c d * f e r * ig a e * ig b r * ig c
        d)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a b * ig c r * ig d e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * (dg d r e + dg e r d - dg r d e) * ig a b *
        ig c r * ig d e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe d e r]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * (dg d r e + dg e r d - dg r d e) * ig
    a b * ig c r * ig d e) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b3 b5 b4 * ig b0 b1 * ig b2 b5 *
        ig b3 b4) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b4 b5 b3 * ig b0
        b1 * ig b2 b5 * ig b3 b4) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b5 b3 b4 * ig b0 b1 * ig b2 b5
        * ig b3 b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b3 b5 b4 * ig b0 b1 * ig
    b2 b5 * ig b3 b4) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b4 b5 b3 * ig
    b0 b1 * ig b2 b5 * ig b3 b4) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b5 b3 b4 * ig b0 b1 * ig b2 b5 *
    ig b3 b4) =
      ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * dg b c d * f e r * ig a e * ig b c * ig d
        r))
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * dg b c d * f e r * ig a e * ig b r * ig c
        d)) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz28_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz28_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz28_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz29_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 *
      ((1 / 2 : ℝ) * (ig b0 b5 * gb b3 b4 b5)) * ig b1 b3 * ig b2 b4) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d *
        ig c e) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  ring
private lemma rz29 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * ga1 d e a * ig b d * ig c e) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d *
        ig c e)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * ga1 d e a * ig b d * ig c e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb d e l)) * ig b d
        * ig c e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
    rw [hga1e d e a]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * ((1 / 2 : ℝ) * (∑ l, ig a l * gb d e l)) *
    ig b d * ig c e) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 *
        ((1 / 2 : ℝ) * (ig b0 b5 * gb b3 b4 b5)) * ig b1 b3 * ig b2 b4 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 *
    ((1 / 2 : ℝ) * (ig b0 b5 * gb b3 b4 b5)) * ig b1 b3 * ig b2 b4 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d *
        ig c e)) := by
    exact rz29_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz30_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b3 b5 b4 * ig b0 b1 * ig b2 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * dg b c d * f e r * ig a e * ig b c * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 b d c, higs r d]
  try ring
private lemma rz30_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b4 b5 b3 * ig b0 b1 * ig b2 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * dg b c d * f e r * ig a e * ig b c * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 b d c, higs r d, higs c b]
  try ring
private lemma rz30_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b5 b3 b4 * ig b0 b1 * ig b2 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * dg b c d * f e r * ig a e * ig b r * ig c d) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs r b]
  try ring
private lemma rz30 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a b * ig c r * ig d e) =
      ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * dg b c d * f e r * ig a e * ig b c * ig d
        r))
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * dg b c d * f e r * ig a e * ig b r * ig c
        d)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a b * ig c r * ig d e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * (dg d r e + dg e r d - dg r d e) * ig a b *
        ig c r * ig d e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe d e r]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * (dg d r e + dg e r d - dg r d e) * ig
    a b * ig c r * ig d e) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b3 b5 b4 * ig b0 b1 * ig b2 b5 *
        ig b3 b4) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b4 b5 b3 * ig b0
        b1 * ig b2 b5 * ig b3 b4) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b5 b3 b4 * ig b0 b1 * ig b2 b5
        * ig b3 b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b3 b5 b4 * ig b0 b1 * ig
    b2 b5 * ig b3 b4) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b4 b5 b3 * ig
    b0 b1 * ig b2 b5 * ig b3 b4) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b5 b3 b4 * ig b0 b1 * ig b2 b5 *
    ig b3 b4) =
      ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * dg b c d * f e r * ig a e * ig b c * ig d
        r))
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * dg b c d * f e r * ig a e * ig b r * ig c
        d)) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz30_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz30_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz30_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz31_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b3 b5 b4 * ig b0 b5 * ig b1 b3 *
      ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * dg b c d * f e r * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs e b, higs r d]
  try ring
private lemma rz31_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b4 b5 b3 * ig b0 b5 * ig b1 b3 *
      ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * dg b c d * f e r * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs r e, higs r d, higs e b]
  try ring
private lemma rz31_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b5 b3 b4 * ig b0 b5 * ig b1 b3 *
      ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * dg b c d * f e r * ig a b * ig c e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs e c, higs r d]
  try ring
private lemma rz31 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d * ig c e) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * dg b c d * f e r * ig a b * ig c e * ig d r))
      + ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * dg b c d * f e r * ig a c * ig b e * ig
        d r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d * ig c e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * (dg d r e + dg e r d - dg r d e) * ig a r *
        ig b d * ig c e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe d e r]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * (dg d r e + dg e r d - dg r d e) * ig
    a r * ig b d * ig c e) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b3 b5 b4 * ig b0 b5 * ig b1 b3 *
        ig b2 b4) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b4 b5 b3 * ig b0
        b5 * ig b1 b3 * ig b2 b4) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b5 b3 b4 * ig b0 b5 * ig b1 b3
        * ig b2 b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b3 b5 b4 * ig b0 b5 * ig
    b1 b3 * ig b2 b4) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b4 b5 b3 * ig
    b0 b5 * ig b1 b3 * ig b2 b4) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i j * f b1 b2 * dg b5 b3 b4 * ig b0 b5 * ig b1 b3 *
    ig b2 b4) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * dg b c d * f e r * ig a b * ig c e * ig d r))
      + ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * dg b c d * f e r * ig a c * ig b e * ig
        d r)) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz31_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz31_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz31_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz32_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, (1 / 2 : ℝ) * (dig i b2 b3 * gb b0 b1 b3) * f j b2 * ig b0 b1) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j a * gb c d b * ig c d) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  ring
private lemma rz32_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, (1 / 2 : ℝ) * (ig b2 b3 * dgb i b0 b1 b3) * f j b2 * ig b0 b1) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dgb i a b c * f j d * ig a b * ig c d) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  rw [higs d c]
  try ring
private lemma rz32 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, dga1 i a b c * f j c * ig a b) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dgb i a b c * f j d * ig a b * ig c d))
      + ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j a * gb c d b * ig c d)) := by
  have h1 : (∑ a, ∑ b, ∑ c, dga1 i a b c * f j c * ig a b) =
      (∑ a, ∑ b, ∑ c, (1 / 2 : ℝ) * (∑ l, (dig i c l * gb a b l + ig c l * dgb i a b l)) * f j c *
        ig a b) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_)))
    rw [hdga1e i a b c]
  have h2 : (∑ a, ∑ b, ∑ c, (1 / 2 : ℝ) * (∑ l, (dig i c l * gb a b l + ig c l * dgb i a b l)) * f j
    c * ig a b) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, (1 / 2 : ℝ) * (dig i b2 b3 * gb b0 b1 b3) * f j b2 * ig b0 b1) +
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, (1 / 2 : ℝ) * (ig b2 b3 * dgb i b0 b1 b3) * f j b2 * ig b0
        b1) := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul,
      Finset.sum_add_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, (1 / 2 : ℝ) * (dig i b2 b3 * gb b0 b1 b3) * f j b2 * ig b0 b1)
    + (∑ b0, ∑ b1, ∑ b2, ∑ b3, (1 / 2 : ℝ) * (ig b2 b3 * dgb i b0 b1 b3) * f j b2 * ig b0 b1) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dgb i a b c * f j d * ig a b * ig c d))
      + ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j a * gb c d b * ig c d)) := by
    refine (congrArg₂ (fun x y : ℝ => x + y)
      (rz32_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
      (rz32_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j)).trans ?_
    ac_rfl
  exact (h1.trans h2).trans h3
private lemma rz33_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, (1 / 2 : ℝ) * (dig j b2 b3 * gb b0 b1 b3) * f i b2 * ig b0 b1) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f i a * gb c d b * ig c d) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  ring
private lemma rz33_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, (1 / 2 : ℝ) * (ig b2 b3 * dgb j b0 b1 b3) * f i b2 * ig b0 b1) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dgb j a b c * f i d * ig a b * ig c d) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  rw [higs d c]
  try ring
private lemma rz33 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, dga1 j a b c * f i c * ig a b) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dgb j a b c * f i d * ig a b * ig c d))
      + ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f i a * gb c d b * ig c d)) := by
  have h1 : (∑ a, ∑ b, ∑ c, dga1 j a b c * f i c * ig a b) =
      (∑ a, ∑ b, ∑ c, (1 / 2 : ℝ) * (∑ l, (dig j c l * gb a b l + ig c l * dgb j a b l)) * f i c *
        ig a b) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_)))
    rw [hdga1e j a b c]
  have h2 : (∑ a, ∑ b, ∑ c, (1 / 2 : ℝ) * (∑ l, (dig j c l * gb a b l + ig c l * dgb j a b l)) * f i
    c * ig a b) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, (1 / 2 : ℝ) * (dig j b2 b3 * gb b0 b1 b3) * f i b2 * ig b0 b1) +
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, (1 / 2 : ℝ) * (ig b2 b3 * dgb j b0 b1 b3) * f i b2 * ig b0
        b1) := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul,
      Finset.sum_add_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, (1 / 2 : ℝ) * (dig j b2 b3 * gb b0 b1 b3) * f i b2 * ig b0 b1)
    + (∑ b0, ∑ b1, ∑ b2, ∑ b3, (1 / 2 : ℝ) * (ig b2 b3 * dgb j b0 b1 b3) * f i b2 * ig b0 b1) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dgb j a b c * f i d * ig a b * ig c d))
      + ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f i a * gb c d b * ig c d)) := by
    refine (congrArg₂ (fun x y : ℝ => x + y)
      (rz33_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
      (rz33_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j)).trans ?_
    ac_rfl
  exact (h1.trans h2).trans h3
private lemma rz34_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ig b0 b3 * ig b4 b1 * dg i b3 b4 * f j b2 * ga0 b0 b1 b2) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i a b * f j c * ga0 d e c * ig a d * ig b e) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  rw [higs d a]
  try ring
private lemma rz34 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, dig i a b * f j c * ga0 a b c) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i a b * f j c * ga0 d e c * ig a d * ig b e)) := by
  have h1 : (∑ a, ∑ b, ∑ c, dig i a b * f j c * ga0 a b c) =
      (∑ a, ∑ b, ∑ c, (-(∑ l, ∑ p, ig a l * ig p b * dg i l p)) * f j c * ga0 a b c) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_)))
    rw [hdige i a b]
  have h2 : (∑ a, ∑ b, ∑ c, (-(∑ l, ∑ p, ig a l * ig p b * dg i l p)) * f j c * ga0 a b c) =
      -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ig b0 b3 * ig b4 b1 * dg i b3 b4 * f j b2 * ga0 b0 b1
        b2) := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.sum_mul, neg_mul,
      Finset.sum_neg_distrib]
    try ring
  have h3 : -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ig b0 b3 * ig b4 b1 * dg i b3 b4 * f j b2 * ga0 b0 b1
    b2) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i a b * f j c * ga0 d e c * ig a d * ig b e)) := by
    exact congrArg Neg.neg (rz34_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
      hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
  exact (h1.trans h2).trans h3
private lemma rz35_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, dig i b0 b1 * f j b2 * ((1 / 2 : ℝ) * (ig b2 b3 * gb b0 b1 b3))) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j c * gb a b d * ig c d) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  ring
private lemma rz35 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, dig i a b * f j c * ga1 a b c) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j c * gb a b d * ig c d)) := by
  have h1 : (∑ a, ∑ b, ∑ c, dig i a b * f j c * ga1 a b c) =
      (∑ a, ∑ b, ∑ c, dig i a b * f j c * ((1 / 2 : ℝ) * (∑ l, ig c l * gb a b l))) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_)))
    rw [hga1e a b c]
  have h2 : (∑ a, ∑ b, ∑ c, dig i a b * f j c * ((1 / 2 : ℝ) * (∑ l, ig c l * gb a b l))) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, dig i b0 b1 * f j b2 * ((1 / 2 : ℝ) * (ig b2 b3 * gb b0 b1 b3)) := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, dig i b0 b1 * f j b2 * ((1 / 2 : ℝ) * (ig b2 b3 * gb b0 b1 b3))
    =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f j c * gb a b d * ig c d)) := by
    exact rz35_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz36_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ig b0 b4 * ig b5 b1 * dg i b4 b5 * f b0 b2 * gb b1 b3 j *
      ig b2 b3) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs c a]
  try ring
private lemma rz36 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f a c * gb b d j * ig c d) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d
        r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, dig i a b * f a c * gb b d j * ig c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, (-(∑ l, ∑ p, ig a l * ig p b * dg i l p)) * f a c * gb b d j * ig c
        d) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
    rw [hdige i a b]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, (-(∑ l, ∑ p, ig a l * ig p b * dg i l p)) * f a c * gb b d j * ig c
    d) =
      -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ig b0 b4 * ig b5 b1 * dg i b4 b5 * f b0 b2 * gb b1 b3 j
        * ig b2 b3) := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.sum_mul, neg_mul,
      Finset.sum_neg_distrib]
    try ring
  have h3 : -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ig b0 b4 * ig b5 b1 * dg i b4 b5 * f b0 b2 * gb b1
    b3 j * ig b2 b3) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d
        r)) := by
    exact congrArg Neg.neg (rz36_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
      hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
  exact (h1.trans h2).trans h3
private lemma rz37_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i b0 b1 * f b2 b3 * dg b4 j b5 * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg c j d * f e r * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 i b a, higs r d]
  try ring
private lemma rz37_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i b0 b1 * f b2 b3 * dg b5 j b4 * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg c j d * f e r * ig a d * ig b e * ig c r) := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 i b a, higs r c]
  try ring
private lemma rz37_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i b0 b1 * f b2 b3 * dg j b4 b5 * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg j c d * f e r * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 i b a, higs r d]
  try ring
private lemma rz37 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d r) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg j c d * f e r * ig a c * ig b e * ig d r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg c j d * f e r * ig a c * ig b e * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg c j d * f e r * ig a d * ig b e * ig c r) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * (dg e j r + dg r j e - dg j e r) * ig a c *
        ig b e * ig d r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe e r j]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * (dg e j r + dg r j e - dg j e r) * ig
    a c * ig b e * ig d r) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i b0 b1 * f b2 b3 * dg b4 j b5 * ig b0 b2 * ig b1 b4 *
        ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i b0 b1 * f b2 b3 * dg b5 j b4 * ig b0
        b2 * ig b1 b4 * ig b3 b5) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i b0 b1 * f b2 b3 * dg j b4 b5 * ig b0 b2 * ig b1 b4
        * ig b3 b5) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i b0 b1 * f b2 b3 * dg b4 j b5 * ig b0 b2 * ig
    b1 b4 * ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i b0 b1 * f b2 b3 * dg b5 j b4 * ig
    b0 b2 * ig b1 b4 * ig b3 b5) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i b0 b1 * f b2 b3 * dg j b4 b5 * ig b0 b2 * ig b1 b4 *
    ig b3 b5) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg j c d * f e r * ig a c * ig b e * ig d r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg c j d * f e r * ig a c * ig b e * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg c j d * f e r * ig a d * ig b e * ig c r) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz37_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz37_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz37_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz38_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ig b0 b3 * ig b4 b1 * dg j b3 b4 * f i b2 * ga0 b0 b1 b2) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j a b * f i c * ga0 d e c * ig a d * ig b e) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  rw [higs d a]
  try ring
private lemma rz38 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, dig j a b * f i c * ga0 a b c) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j a b * f i c * ga0 d e c * ig a d * ig b e)) := by
  have h1 : (∑ a, ∑ b, ∑ c, dig j a b * f i c * ga0 a b c) =
      (∑ a, ∑ b, ∑ c, (-(∑ l, ∑ p, ig a l * ig p b * dg j l p)) * f i c * ga0 a b c) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_)))
    rw [hdige j a b]
  have h2 : (∑ a, ∑ b, ∑ c, (-(∑ l, ∑ p, ig a l * ig p b * dg j l p)) * f i c * ga0 a b c) =
      -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ig b0 b3 * ig b4 b1 * dg j b3 b4 * f i b2 * ga0 b0 b1
        b2) := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.sum_mul, neg_mul,
      Finset.sum_neg_distrib]
    try ring
  have h3 : -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ig b0 b3 * ig b4 b1 * dg j b3 b4 * f i b2 * ga0 b0 b1
    b2) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j a b * f i c * ga0 d e c * ig a d * ig b e)) := by
    exact congrArg Neg.neg (rz38_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
      hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
  exact (h1.trans h2).trans h3
private lemma rz39_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, dig j b0 b1 * f i b2 * ((1 / 2 : ℝ) * (ig b2 b3 * gb b0 b1 b3))) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f i c * gb a b d * ig c d) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  ring
private lemma rz39 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, dig j a b * f i c * ga1 a b c) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f i c * gb a b d * ig c d)) := by
  have h1 : (∑ a, ∑ b, ∑ c, dig j a b * f i c * ga1 a b c) =
      (∑ a, ∑ b, ∑ c, dig j a b * f i c * ((1 / 2 : ℝ) * (∑ l, ig c l * gb a b l))) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_)))
    rw [hga1e a b c]
  have h2 : (∑ a, ∑ b, ∑ c, dig j a b * f i c * ((1 / 2 : ℝ) * (∑ l, ig c l * gb a b l))) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, dig j b0 b1 * f i b2 * ((1 / 2 : ℝ) * (ig b2 b3 * gb b0 b1 b3)) := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, dig j b0 b1 * f i b2 * ((1 / 2 : ℝ) * (ig b2 b3 * gb b0 b1 b3))
    =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f i c * gb a b d * ig c d)) := by
    exact rz39_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz40_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ig b0 b4 * ig b5 b1 * dg j b4 b5 * f b0 b2 * gb b1 b3 i *
      ig b2 b3) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * f c d * gb e r i * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs c a]
  try ring
private lemma rz40 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f a c * gb b d i * ig c d) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * f c d * gb e r i * ig a c * ig b e * ig d
        r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, dig j a b * f a c * gb b d i * ig c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, (-(∑ l, ∑ p, ig a l * ig p b * dg j l p)) * f a c * gb b d i * ig c
        d) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
    rw [hdige j a b]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, (-(∑ l, ∑ p, ig a l * ig p b * dg j l p)) * f a c * gb b d i * ig c
    d) =
      -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ig b0 b4 * ig b5 b1 * dg j b4 b5 * f b0 b2 * gb b1 b3 i
        * ig b2 b3) := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.sum_mul, neg_mul,
      Finset.sum_neg_distrib]
    try ring
  have h3 : -(∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ig b0 b4 * ig b5 b1 * dg j b4 b5 * f b0 b2 * gb b1
    b3 i * ig b2 b3) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * f c d * gb e r i * ig a c * ig b e * ig d
        r)) := by
    exact congrArg Neg.neg (rz40_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
      hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
  exact (h1.trans h2).trans h3
private lemma rz41_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j b0 b1 * f b2 b3 * dg b4 i b5 * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * dg c i d * f e r * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 j b a, higs r d]
  try ring
private lemma rz41_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j b0 b1 * f b2 b3 * dg b5 i b4 * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * dg c i d * f e r * ig a d * ig b e * ig c r) := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 j b a, higs r c]
  try ring
private lemma rz41_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j b0 b1 * f b2 b3 * dg i b4 b5 * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg j c d * f e r * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 j d c, hfs r e, higs c a, higs e b]
  try ring
private lemma rz41 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * f c d * gb e r i * ig a c * ig b e * ig d r) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg j c d * f e r * ig a c * ig b e * ig d r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * dg c i d * f e r * ig a c * ig b e * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * dg c i d * f e r * ig a d * ig b e * ig c r) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * f c d * gb e r i * ig a c * ig b e * ig d r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * f c d * (dg e i r + dg r i e - dg i e r) * ig a c *
        ig b e * ig d r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe e r i]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * f c d * (dg e i r + dg r i e - dg i e r) * ig
    a c * ig b e * ig d r) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j b0 b1 * f b2 b3 * dg b4 i b5 * ig b0 b2 * ig b1 b4 *
        ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j b0 b1 * f b2 b3 * dg b5 i b4 * ig b0
        b2 * ig b1 b4 * ig b3 b5) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j b0 b1 * f b2 b3 * dg i b4 b5 * ig b0 b2 * ig b1 b4
        * ig b3 b5) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j b0 b1 * f b2 b3 * dg b4 i b5 * ig b0 b2 * ig
    b1 b4 * ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j b0 b1 * f b2 b3 * dg b5 i b4 * ig
    b0 b2 * ig b1 b4 * ig b3 b5) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j b0 b1 * f b2 b3 * dg i b4 b5 * ig b0 b2 * ig b1 b4 *
    ig b3 b5) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg j c d * f e r * ig a c * ig b e * ig d r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * dg c i d * f e r * ig a c * ig b e * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * dg c i d * f e r * ig a d * ig b e * ig c r) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz41_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz41_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz41_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz42_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * ((1 / 2 : ℝ) * (ig b1 b4 * gb j b3 b4)) *
      ig b2 b3) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f i a * ga0 b c a * gb j d e * ig b d * ig c e) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  rw [hga0s c b a]
  try ring
private lemma rz42 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, f i a * ga0 b c a * ga1 j d b * ig c d) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f i a * ga0 b c a * gb j d e * ig b d * ig c
        e)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, f i a * ga0 b c a * ga1 j d b * ig c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, f i a * ga0 b c a * ((1 / 2 : ℝ) * (∑ l, ig b l * gb j d l)) * ig c
        d) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
    rw [hga1e j d b]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, f i a * ga0 b c a * ((1 / 2 : ℝ) * (∑ l, ig b l * gb j d l)) * ig c
    d) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * ((1 / 2 : ℝ) * (ig b1 b4 * gb j b3 b4))
        * ig b2 b3 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 *
    ((1 / 2 : ℝ) * (ig b1 b4 * gb j b3 b4)) * ig b2 b3 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f i a * ga0 b c a * gb j d e * ig b d * ig c
        e)) := by
    exact rz42_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz43_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * dg j b4 b3 * ig b1 b3 * ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j a b * f i c * ga0 d e c * ig a d * ig b e) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  rw [hdgs2 j b a, higs d a, higs e b]
  try ring
private lemma rz43_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * dg b3 b4 j * ig b1 b3 * ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a j b * f i c * ga0 d e c * ig a d * ig b e) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  rw [hdgs2 a b j, higs d a, higs e b]
  try ring
private lemma rz43_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * dg b4 j b3 * ig b1 b3 * ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a j b * f i c * ga0 d e c * ig a d * ig b e) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  rw [hga0s e d c, higs e b, higs d a]
  try ring
private lemma rz43 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f i a * ga0 b c a * gb j d e * ig b d * ig c e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j a b * f i c * ga0 d e c * ig a d * ig b e) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f i a * ga0 b c a * gb j d e * ig b d * ig c e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f i a * ga0 b c a * (dg j e d + dg d e j - dg e j d) * ig b d * ig c
        e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
    rw [hgbe j d e]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f i a * ga0 b c a * (dg j e d + dg d e j - dg e j d) * ig b d
    * ig c e) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * dg j b4 b3 * ig b1 b3 * ig b2 b4) +
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * dg b3 b4 j * ig b1 b3 * ig b2 b4) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * dg b4 j b3 * ig b1 b3 * ig b2
        b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * dg j b4 b3 * ig b1 b3 * ig b2 b4)
    + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * dg b3 b4 j * ig b1 b3 * ig b2 b4) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f i b0 * ga0 b1 b2 b0 * dg b4 j b3 * ig b1 b3 * ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j a b * f i c * ga0 d e c * ig a d * ig b e) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz43_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz43_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz43_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz44_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f j b0 * ga0 b1 b2 b0 * ((1 / 2 : ℝ) * (ig b1 b4 * gb i b3 b4)) *
      ig b2 b3) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f j a * ga0 b c a * gb i d e * ig b d * ig c e) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  rw [hga0s c b a]
  try ring
private lemma rz44 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, f j a * ga0 b c a * ga1 i d b * ig c d) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f j a * ga0 b c a * gb i d e * ig b d * ig c
        e)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, f j a * ga0 b c a * ga1 i d b * ig c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, f j a * ga0 b c a * ((1 / 2 : ℝ) * (∑ l, ig b l * gb i d l)) * ig c
        d) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
    rw [hga1e i d b]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, f j a * ga0 b c a * ((1 / 2 : ℝ) * (∑ l, ig b l * gb i d l)) * ig c
    d) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f j b0 * ga0 b1 b2 b0 * ((1 / 2 : ℝ) * (ig b1 b4 * gb i b3 b4))
        * ig b2 b3 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f j b0 * ga0 b1 b2 b0 *
    ((1 / 2 : ℝ) * (ig b1 b4 * gb i b3 b4)) * ig b2 b3 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f j a * ga0 b c a * gb i d e * ig b d * ig c
        e)) := by
    exact rz44_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz45_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f j b0 * ga0 b1 b2 b0 * dg i b4 b3 * ig b1 b3 * ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i a b * f j c * ga0 d e c * ig a d * ig b e) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  rw [hdgs2 i b a, higs d a, higs e b]
  try ring
private lemma rz45_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f j b0 * ga0 b1 b2 b0 * dg b3 b4 i * ig b1 b3 * ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i b * f j c * ga0 d e c * ig a d * ig b e) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  rw [hdgs2 a b i, higs d a, higs e b]
  try ring
private lemma rz45_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f j b0 * ga0 b1 b2 b0 * dg b4 i b3 * ig b1 b3 * ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i b * f j c * ga0 d e c * ig a d * ig b e) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  rw [hga0s e d c, higs e b, higs d a]
  try ring
private lemma rz45 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f j a * ga0 b c a * gb i d e * ig b d * ig c e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i a b * f j c * ga0 d e c * ig a d * ig b e) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f j a * ga0 b c a * gb i d e * ig b d * ig c e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f j a * ga0 b c a * (dg i e d + dg d e i - dg e i d) * ig b d * ig c
        e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
    rw [hgbe i d e]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f j a * ga0 b c a * (dg i e d + dg d e i - dg e i d) * ig b d
    * ig c e) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f j b0 * ga0 b1 b2 b0 * dg i b4 b3 * ig b1 b3 * ig b2 b4) +
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f j b0 * ga0 b1 b2 b0 * dg b3 b4 i * ig b1 b3 * ig b2 b4) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f j b0 * ga0 b1 b2 b0 * dg b4 i b3 * ig b1 b3 * ig b2
        b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f j b0 * ga0 b1 b2 b0 * dg i b4 b3 * ig b1 b3 * ig b2 b4)
    + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f j b0 * ga0 b1 b2 b0 * dg b3 b4 i * ig b1 b3 * ig b2 b4) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f j b0 * ga0 b1 b2 b0 * dg b4 i b3 * ig b1 b3 * ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i a b * f j c * ga0 d e c * ig a d * ig b e) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz45_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz45_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz45_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz46_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * ((1 / 2 : ℝ) * (ig b0 b4 * gb i j b4)) * ga1 b2 b3 b1 *
      ig b2 b3) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d a * gb i j e * ig b e * ig c d) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  rw [hfs b a]
  try ring
private lemma rz46 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b * ga1 i j a * ga1 c d b * ig c d) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d a * gb i j e * ig b e * ig c
        d)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, f a b * ga1 i j a * ga1 c d b * ig c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, f a b * ((1 / 2 : ℝ) * (∑ l, ig a l * gb i j l)) * ga1 c d b * ig c
        d) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
    rw [hga1e i j a]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, f a b * ((1 / 2 : ℝ) * (∑ l, ig a l * gb i j l)) * ga1 c d b * ig c
    d) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * ((1 / 2 : ℝ) * (ig b0 b4 * gb i j b4)) * ga1 b2 b3 b1
        * ig b2 b3 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * ((1 / 2 : ℝ) * (ig b0 b4 * gb i j b4)) * ga1 b2
    b3 b1 * ig b2 b3 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d a * gb i j e * ig b e * ig c
        d)) := by
    exact rz46_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz47_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b3 b5)) * gb i j
      b4 * ig b1 b4 * ig b2 b3) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i j c * gb d e r * ig a c * ig b r *
        ig d e) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs b a]
  try ring
private lemma rz47 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d a * gb i j e * ig b e * ig c d) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i j c * gb d e r * ig a c * ig b r *
        ig d e)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d a * gb i j e * ig b e * ig c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ((1 / 2 : ℝ) * (∑ l, ig a l * gb c d l)) * gb i j e * ig b e
        * ig c d) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
    rw [hga1e c d a]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ((1 / 2 : ℝ) * (∑ l, ig a l * gb c d l)) * gb i j e *
    ig b e * ig c d) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b3 b5)) * gb i
        j b4 * ig b1 b4 * ig b2 b3 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * ((1 / 2 : ℝ) * (ig b0 b5 * gb b2 b3 b5)) *
    gb i j b4 * ig b1 b4 * ig b2 b3 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i j c * gb d e r * ig a c * ig b r *
        ig d e)) := by
    exact rz47_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz48_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * ((1 / 2 : ℝ) * (ig b4 b5 * gb b2 b3 b5)) * gb i
      b4 j * ig b0 b2 * ig b1 b3) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c j * gb d e r * ig a d * ig b e *
        ig c r) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  ring
private lemma rz48 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb i e j * ig a c * ig b d) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c j * gb d e r * ig a d * ig b e *
        ig c r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb i e j * ig a c * ig b d) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ((1 / 2 : ℝ) * (∑ l, ig e l * gb c d l)) * gb i e j * ig a c
        * ig b d) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
    rw [hga1e c d e]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ((1 / 2 : ℝ) * (∑ l, ig e l * gb c d l)) * gb i e j *
    ig a c * ig b d) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * ((1 / 2 : ℝ) * (ig b4 b5 * gb b2 b3 b5)) * gb i
        b4 j * ig b0 b2 * ig b1 b3 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * ((1 / 2 : ℝ) * (ig b4 b5 * gb b2 b3 b5)) *
    gb i b4 j * ig b0 b2 * ig b1 b3 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c j * gb d e r * ig a d * ig b e *
        ig c r)) := by
    exact rz48_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz49_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * ((1 / 2 : ℝ) * (ig b4 b5 * gb b2 b3 b5)) * gb j
      b4 i * ig b0 b2 * ig b1 b3) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c i * gb d e r * ig a d * ig b e *
        ig c r) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  ring
private lemma rz49 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb j e i * ig a c * ig b d) =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c i * gb d e r * ig a d * ig b e *
        ig c r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ga1 c d e * gb j e i * ig a c * ig b d) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ((1 / 2 : ℝ) * (∑ l, ig e l * gb c d l)) * gb j e i * ig a c
        * ig b d) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
    rw [hga1e c d e]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * ((1 / 2 : ℝ) * (∑ l, ig e l * gb c d l)) * gb j e i *
    ig a c * ig b d) =
      ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * ((1 / 2 : ℝ) * (ig b4 b5 * gb b2 b3 b5)) * gb j
        b4 i * ig b0 b2 * ig b1 b3 := by
    simp (config := { maxSteps := 10000000 }) only
      [Finset.mul_sum, Finset.sum_mul,
      ]
    try ring
  have h3 : ∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * ((1 / 2 : ℝ) * (ig b4 b5 * gb b2 b3 b5)) *
    gb j b4 i * ig b0 b2 * ig b1 b3 =
      ((1 / 2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c i * gb d e r * ig a d * ig b e *
        ig c r)) := by
    exact rz49_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j
  exact (h1.trans h2).trans h3
private lemma rz50_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i b2 j * gb b3 b4 b5 * ig b0 b2 * ig b1 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a b * ig c r * ig d e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 i a j, higs b a]
  try ring
private lemma rz50_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j b2 i * gb b3 b4 b5 * ig b0 b2 * ig b1 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a b * ig c r * ig d e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 j a i, higs b a]
  try ring
private lemma rz50_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 i j * gb b3 b4 b5 * ig b0 b2 * ig b1 b5 *
      ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a b * ig c r * ig d e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs b a]
  try ring
private lemma rz50 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i j c * gb d e r * ig a c * ig b r * ig d e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a b * ig c r * ig d e)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a b * ig c r * ig d e)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a b * ig c r * ig d
        e)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i j c * gb d e r * ig a c * ig b r * ig d e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg i c j + dg j c i - dg c i j) * gb d e r * ig a c *
        ig b r * ig d e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe i j c]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg i c j + dg j c i - dg c i j) * gb d e r * ig
    a c * ig b r * ig d e) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i b2 j * gb b3 b4 b5 * ig b0 b2 * ig b1 b5 *
        ig b3 b4) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j b2 i * gb b3 b4 b5 * ig b0
        b2 * ig b1 b5 * ig b3 b4) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 i j * gb b3 b4 b5 * ig b0 b2 * ig b1 b5
        * ig b3 b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i b2 j * gb b3 b4 b5 * ig b0 b2 * ig
    b1 b5 * ig b3 b4) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j b2 i * gb b3 b4 b5 * ig
    b0 b2 * ig b1 b5 * ig b3 b4) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 i j * gb b3 b4 b5 * ig b0 b2 * ig b1 b5 *
    ig b3 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a b * ig c r * ig d e)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a b * ig c r * ig d e)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a b * ig c r * ig d
        e)) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz50_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz50_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz50_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz51_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i j b2 * gb b3 b4 b5 * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a r * ig b d * ig c e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  ring
private lemma rz51_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 j i * gb b3 b4 b5 * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d * ig c e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 a j i]
  try ring
private lemma rz51_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j i b2 * gb b3 b4 b5 * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a r * ig b d * ig c e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  ring
private lemma rz51 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c j * gb d e r * ig a d * ig b e * ig c r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a r * ig b d * ig c e)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a r * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d * ig c e) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c j * gb d e r * ig a d * ig b e * ig c r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg i j c + dg c j i - dg j i c) * gb d e r * ig a d *
        ig b e * ig c r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe i c j]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg i j c + dg c j i - dg j i c) * gb d e r * ig
    a d * ig b e * ig c r) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i j b2 * gb b3 b4 b5 * ig b0 b3 * ig b1 b4 *
        ig b2 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 j i * gb b3 b4 b5 * ig b0
        b3 * ig b1 b4 * ig b2 b5) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j i b2 * gb b3 b4 b5 * ig b0 b3 * ig b1 b4
        * ig b2 b5) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i j b2 * gb b3 b4 b5 * ig b0 b3 * ig
    b1 b4 * ig b2 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 j i * gb b3 b4 b5 * ig
    b0 b3 * ig b1 b4 * ig b2 b5) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j i b2 * gb b3 b4 b5 * ig b0 b3 * ig b1 b4 *
    ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a r * ig b d * ig c e)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a r * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d * ig c e) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz51_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz51_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz51_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz52_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b3 b5 b4 * ig b0 b5 * ig b1 b3 *
      ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * dg b c d * f e r * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs e b, higs r d]
  try ring
private lemma rz52_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b4 b5 b3 * ig b0 b5 * ig b1 b3 *
      ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * dg b c d * f e r * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs r e, higs r d, higs e b]
  try ring
private lemma rz52_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b5 b3 b4 * ig b0 b5 * ig b1 b3 *
      ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * dg b c d * f e r * ig a b * ig c e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs e c, higs r d]
  try ring
private lemma rz52 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a r * ig b d * ig c e) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * dg b c d * f e r * ig a b * ig c e * ig d r))
      + ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * dg b c d * f e r * ig a c * ig b e * ig
        d r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a r * ig b d * ig c e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * (dg d r e + dg e r d - dg r d e) * ig a r *
        ig b d * ig c e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe d e r]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * (dg d r e + dg e r d - dg r d e) * ig
    a r * ig b d * ig c e) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b3 b5 b4 * ig b0 b5 * ig b1 b3 *
        ig b2 b4) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b4 b5 b3 * ig b0
        b5 * ig b1 b3 * ig b2 b4) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b5 b3 b4 * ig b0 b5 * ig b1 b3
        * ig b2 b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b3 b5 b4 * ig b0 b5 * ig
    b1 b3 * ig b2 b4) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b4 b5 b3 * ig
    b0 b5 * ig b1 b3 * ig b2 b4) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg i j b0 * f b1 b2 * dg b5 b3 b4 * ig b0 b5 * ig b1 b3 *
    ig b2 b4) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * dg b c d * f e r * ig a b * ig c e * ig d r))
      + ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * dg b c d * f e r * ig a c * ig b e * ig
        d r)) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz52_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz52_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz52_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz53_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b3 b5 b4 * ig b0 b5 * ig b1 b3 *
      ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * dg b c d * f e r * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs e b, higs r d]
  try ring
private lemma rz53_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b4 b5 b3 * ig b0 b5 * ig b1 b3 *
      ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * dg b c d * f e r * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs r e, higs r d, higs e b]
  try ring
private lemma rz53_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b5 b3 b4 * ig b0 b5 * ig b1 b3 *
      ig b2 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * dg b c d * f e r * ig a b * ig c e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs e c, higs r d]
  try ring
private lemma rz53 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a r * ig b d * ig c e) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * dg b c d * f e r * ig a b * ig c e * ig d r))
      + ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * dg b c d * f e r * ig a c * ig b e * ig
        d r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a r * ig b d * ig c e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * (dg d r e + dg e r d - dg r d e) * ig a r *
        ig b d * ig c e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe d e r]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * (dg d r e + dg e r d - dg r d e) * ig
    a r * ig b d * ig c e) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b3 b5 b4 * ig b0 b5 * ig b1 b3 *
        ig b2 b4) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b4 b5 b3 * ig b0
        b5 * ig b1 b3 * ig b2 b4) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b5 b3 b4 * ig b0 b5 * ig b1 b3
        * ig b2 b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b3 b5 b4 * ig b0 b5 * ig
    b1 b3 * ig b2 b4) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b4 b5 b3 * ig
    b0 b5 * ig b1 b3 * ig b2 b4) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg j i b0 * f b1 b2 * dg b5 b3 b4 * ig b0 b5 * ig b1 b3 *
    ig b2 b4) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * dg b c d * f e r * ig a b * ig c e * ig d r))
      + ((2 : ℝ) * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * dg b c d * f e r * ig a c * ig b e * ig
        d r)) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz53_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz53_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz53_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz54_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg i j b2 * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i j a * f b c * gbg d e a * ig b d * ig c e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  ring
private lemma rz54_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg b2 j i * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * gbg d e a * ig b d * ig c e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  rw [hdgs2 a j i]
  try ring
private lemma rz54_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg j i b2 * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j i a * f b c * gbg d e a * ig b d * ig c e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  ring
private lemma rz54 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb i c j * gbg d e c * ig a d * ig b e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i j a * f b c * gbg d e a * ig b d * ig c e)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j i a * f b c * gbg d e a * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * gbg d e a * ig b d * ig c e) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb i c j * gbg d e c * ig a d * ig b e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * (dg i j c + dg c j i - dg j i c) * gbg d e c * ig a d * ig b
        e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
    rw [hgbe i c j]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * (dg i j c + dg c j i - dg j i c) * gbg d e c * ig a d
    * ig b e) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg i j b2 * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) +
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg b2 j i * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg j i b2 * gbg b3 b4 b2 * ig b0 b3 * ig b1
        b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg i j b2 * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4)
    + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg b2 j i * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg j i b2 * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i j a * f b c * gbg d e a * ig b d * ig c e)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j i a * f b c * gbg d e a * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * gbg d e a * ig b d * ig c e) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz54_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz54_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz54_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz55_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i b3 b2 * gb b4 b5 j * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 i b a, hgbs r e j, higs c a]
  try ring
private lemma rz55_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 b3 i * gb b4 b5 j * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 a b i, hgbs r e j, higs c a]
  try ring
private lemma rz55_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b3 i b2 * gb b4 b5 j * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a e * ig b c * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hgbs r e j, higs c b]
  try ring
private lemma rz55 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a c * ig b e * ig d r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a c * ig b e * ig d r)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a e * ig b c * ig d
        r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a c * ig b e * ig d r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg i d c + dg c d i - dg d i c) * gb e r j * ig a c *
        ig b e * ig d r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe i c d]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg i d c + dg c d i - dg d i c) * gb e r j * ig
    a c * ig b e * ig d r) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i b3 b2 * gb b4 b5 j * ig b0 b2 * ig b1 b4 *
        ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 b3 i * gb b4 b5 j * ig b0
        b2 * ig b1 b4 * ig b3 b5) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b3 i b2 * gb b4 b5 j * ig b0 b2 * ig b1 b4
        * ig b3 b5) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i b3 b2 * gb b4 b5 j * ig b0 b2 * ig
    b1 b4 * ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 b3 i * gb b4 b5 j * ig
    b0 b2 * ig b1 b4 * ig b3 b5) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b3 i b2 * gb b4 b5 j * ig b0 b2 * ig b1 b4 *
    ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a c * ig b e * ig d r)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a e * ig b c * ig d
        r)) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz55_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz55_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz55_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz56_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg b4 j b5 * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a e * ig b c * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs r d]
  try ring
private lemma rz56_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg b5 j b4 * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a e * ig b d * ig c r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs r c]
  try ring
private lemma rz56_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg j b4 b5 * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * dg c i d * f e r * ig a d * ig b e * ig c r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs r e, higs d a, higs e b]
  try ring
private lemma rz56 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a c * ig b e * ig d r) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * dg c i d * f e r * ig a d * ig b e * ig c r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a e * ig b c * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a e * ig b d * ig c r) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a c * ig b e * ig d r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * (dg e j r + dg r j e - dg j e r) * ig a c *
        ig b e * ig d r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe e r j]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * (dg e j r + dg r j e - dg j e r) * ig
    a c * ig b e * ig d r) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg b4 j b5 * ig b0 b2 * ig b1 b4 *
        ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg b5 j b4 * ig b0
        b2 * ig b1 b4 * ig b3 b5) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg j b4 b5 * ig b0 b2 * ig b1 b4
        * ig b3 b5) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg b4 j b5 * ig b0 b2 * ig
    b1 b4 * ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg b5 j b4 * ig
    b0 b2 * ig b1 b4 * ig b3 b5) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg j b4 b5 * ig b0 b2 * ig b1 b4 *
    ig b3 b5) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * dg c i d * f e r * ig a d * ig b e * ig c r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a e * ig b c * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a e * ig b d * ig c r) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz56_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz56_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz56_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz57_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg b4 j b5 * ig b0 b4 * ig b1 b2 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs r d]
  try ring
private lemma rz57_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg b5 j b4 * ig b0 b4 * ig b1 b2 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a d * ig b e * ig c r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [higs r c]
  try ring
private lemma rz57_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg j b4 b5 * ig b0 b4 * ig b1 b2 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * dg c i d * f e r * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs r e, higs c a, higs e b]
  try ring
private lemma rz57 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a e * ig b c * ig d r) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * dg c i d * f e r * ig a c * ig b e * ig d r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a c * ig b e * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a d * ig b e * ig c r) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a e * ig b c * ig d r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * (dg e j r + dg r j e - dg j e r) * ig a e *
        ig b c * ig d r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe e r j]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * (dg e j r + dg r j e - dg j e r) * ig
    a e * ig b c * ig d r) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg b4 j b5 * ig b0 b4 * ig b1 b2 *
        ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg b5 j b4 * ig b0
        b4 * ig b1 b2 * ig b3 b5) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg j b4 b5 * ig b0 b4 * ig b1 b2
        * ig b3 b5) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg b4 j b5 * ig b0 b4 * ig
    b1 b2 * ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg b5 j b4 * ig
    b0 b4 * ig b1 b2 * ig b3 b5) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 i b1 * f b2 b3 * dg j b4 b5 * ig b0 b4 * ig b1 b2 *
    ig b3 b5) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * dg c i d * f e r * ig a c * ig b e * ig d r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a c * ig b e * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a d * ig b e * ig c r) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz57_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz57_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz57_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz58_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i b3 b2 * gb b4 b5 j * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hgbs r e j, higs c a]
  try ring
private lemma rz58_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 b3 i * gb b4 b5 j * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a e * ig b c * ig d r) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 a b i, hgbs r e j, higs c b]
  try ring
private lemma rz58_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b3 i b2 * gb b4 b5 j * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hgbs r e j, higs c a]
  try ring
private lemma rz58 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a d * ig b e * ig c r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d r)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a c * ig b e * ig d r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a e * ig b c * ig d r) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb i c d * gb e r j * ig a d * ig b e * ig c r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg i d c + dg c d i - dg d i c) * gb e r j * ig a d *
        ig b e * ig c r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe i c d]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg i d c + dg c d i - dg d i c) * gb e r j * ig
    a d * ig b e * ig c r) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i b3 b2 * gb b4 b5 j * ig b0 b3 * ig b1 b4 *
        ig b2 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 b3 i * gb b4 b5 j * ig b0
        b3 * ig b1 b4 * ig b2 b5) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b3 i b2 * gb b4 b5 j * ig b0 b3 * ig b1 b4
        * ig b2 b5) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i b3 b2 * gb b4 b5 j * ig b0 b3 * ig
    b1 b4 * ig b2 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 b3 i * gb b4 b5 j * ig
    b0 b3 * ig b1 b4 * ig b2 b5) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b3 i b2 * gb b4 b5 j * ig b0 b3 * ig b1 b4 *
    ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * f c d * gb e r j * ig a c * ig b e * ig d r)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a c * ig b e * ig d r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * f c d * gb e r j * ig a e * ig b c * ig d r) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz58_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz58_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz58_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz59_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j i b2 * gb b3 b4 b5 * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a r * ig b d * ig c e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  ring
private lemma rz59_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 i j * gb b3 b4 b5 * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d * ig c e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  ring
private lemma rz59_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i j b2 * gb b3 b4 b5 * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a r * ig b d * ig c e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  ring
private lemma rz59 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c i * gb d e r * ig a d * ig b e * ig c r) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a r * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a r * ig b d * ig c e)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d * ig c e) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c i * gb d e r * ig a d * ig b e * ig c r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg j i c + dg c i j - dg i j c) * gb d e r * ig a d *
        ig b e * ig c r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe j c i]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg j i c + dg c i j - dg i j c) * gb d e r * ig
    a d * ig b e * ig c r) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j i b2 * gb b3 b4 b5 * ig b0 b3 * ig b1 b4 *
        ig b2 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 i j * gb b3 b4 b5 * ig b0
        b3 * ig b1 b4 * ig b2 b5) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i j b2 * gb b3 b4 b5 * ig b0 b3 * ig b1 b4
        * ig b2 b5) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j i b2 * gb b3 b4 b5 * ig b0 b3 * ig
    b1 b4 * ig b2 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 i j * gb b3 b4 b5 * ig
    b0 b3 * ig b1 b4 * ig b2 b5) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg i j b2 * gb b3 b4 b5 * ig b0 b3 * ig b1 b4 *
    ig b2 b5) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i j a * f b c * gb d e r * ig a r * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j i a * f b c * gb d e r * ig a r * ig b d * ig c e)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i j * f b c * gb d e r * ig a r * ig b d * ig c e) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz59_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz59_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz59_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz60_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg j i b2 * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j i a * f b c * gbg d e a * ig b d * ig c e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  ring
private lemma rz60_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg b2 i j * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * gbg d e a * ig b d * ig c e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  ring
private lemma rz60_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (_higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg i j b2 * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i j a * f b c * gbg d e a * ig b d * ig c e) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
  ring
private lemma rz60 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb j c i * gbg d e c * ig a d * ig b e) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i j a * f b c * gbg d e a * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j i a * f b c * gbg d e a * ig b d * ig c e)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * gbg d e a * ig b d * ig c e) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * gb j c i * gbg d e c * ig a d * ig b e) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * (dg j i c + dg c i j - dg i j c) * gbg d e c * ig a d * ig b
        e) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_)))))
    rw [hgbe j c i]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b * (dg j i c + dg c i j - dg i j c) * gbg d e c * ig a d
    * ig b e) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg j i b2 * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) +
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg b2 i j * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg i j b2 * gbg b3 b4 b2 * ig b0 b3 * ig b1
        b4) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg j i b2 * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4)
    + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg b2 i j * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, f b0 b1 * dg i j b2 * gbg b3 b4 b2 * ig b0 b3 * ig b1 b4) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg i j a * f b c * gbg d e a * ig b d * ig c e))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg j i a * f b c * gbg d e a * ig b d * ig c e)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, dg a i j * f b c * gbg d e a * ig b d * ig c e) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz60_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz60_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz60_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz61_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j b3 b2 * gb b4 b5 i * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * f c d * gb e r i * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 j b a, hgbs r e i, higs c a]
  try ring
private lemma rz61_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 b3 j * gb b4 b5 i * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 a b j, hgbs r e i, higs c a]
  try ring
private lemma rz61_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b3 j b2 * gb b4 b5 i * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a e * ig b c * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hgbs r e i, higs c b]
  try ring
private lemma rz61 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a c * ig b e * ig d r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * f c d * gb e r i * ig a c * ig b e * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a c * ig b e * ig d r)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a e * ig b c * ig d
        r)) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a c * ig b e * ig d r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg j d c + dg c d j - dg d j c) * gb e r i * ig a c *
        ig b e * ig d r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe j c d]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg j d c + dg c d j - dg d j c) * gb e r i * ig
    a c * ig b e * ig d r) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j b3 b2 * gb b4 b5 i * ig b0 b2 * ig b1 b4 *
        ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 b3 j * gb b4 b5 i * ig b0
        b2 * ig b1 b4 * ig b3 b5) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b3 j b2 * gb b4 b5 i * ig b0 b2 * ig b1 b4
        * ig b3 b5) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j b3 b2 * gb b4 b5 i * ig b0 b2 * ig
    b1 b4 * ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 b3 j * gb b4 b5 i * ig
    b0 b2 * ig b1 b4 * ig b3 b5) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b3 j b2 * gb b4 b5 i * ig b0 b2 * ig b1 b4 *
    ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * f c d * gb e r i * ig a c * ig b e * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a c * ig b e * ig d r)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a e * ig b c * ig d
        r)) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz61_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz61_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz61_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz62_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg b4 i b5 * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a d * ig b e * ig c r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs r e, higs d a, higs e b]
  try ring
private lemma rz62_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg b5 i b4 * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a e * ig b d * ig c r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs r e, higs d b, higs e a]
  try ring
private lemma rz62_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg i b4 b5 * ig b0 b2 * ig b1 b4 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg c j d * f e r * ig a d * ig b e * ig c r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs r e, higs d a, higs e b]
  try ring
private lemma rz62 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a c * ig b e * ig d r) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg c j d * f e r * ig a d * ig b e * ig c r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a d * ig b e * ig c r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a e * ig b d * ig c r) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a c * ig b e * ig d r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * (dg e i r + dg r i e - dg i e r) * ig a c *
        ig b e * ig d r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe e r i]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * (dg e i r + dg r i e - dg i e r) * ig
    a c * ig b e * ig d r) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg b4 i b5 * ig b0 b2 * ig b1 b4 *
        ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg b5 i b4 * ig b0
        b2 * ig b1 b4 * ig b3 b5) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg i b4 b5 * ig b0 b2 * ig b1 b4
        * ig b3 b5) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg b4 i b5 * ig b0 b2 * ig
    b1 b4 * ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg b5 i b4 * ig
    b0 b2 * ig b1 b4 * ig b3 b5) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg i b4 b5 * ig b0 b2 * ig b1 b4 *
    ig b3 b5) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg c j d * f e r * ig a d * ig b e * ig c r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a d * ig b e * ig c r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a e * ig b d * ig c r) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz62_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz62_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz62_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz63_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg b4 i b5 * ig b0 b4 * ig b1 b2 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs r e, higs c a, higs e b]
  try ring
private lemma rz63_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg b5 i b4 * ig b0 b4 * ig b1 b2 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a e * ig b c * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs r e, higs c b, higs e a]
  try ring
private lemma rz63_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (_hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg i b4 b5 * ig b0 b4 * ig b1 b2 *
      ig b3 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg c j d * f e r * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hfs r e, higs c a, higs e b]
  try ring
private lemma rz63 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a e * ig b c * ig d r) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg c j d * f e r * ig a c * ig b e * ig d r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a c * ig b e * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a e * ig b c * ig d r) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a e * ig b c * ig d r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * (dg e i r + dg r i e - dg i e r) * ig a e *
        ig b c * ig d r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe e r i]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * (dg e i r + dg r i e - dg i e r) * ig
    a e * ig b c * ig d r) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg b4 i b5 * ig b0 b4 * ig b1 b2 *
        ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg b5 i b4 * ig b0
        b4 * ig b1 b2 * ig b3 b5) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg i b4 b5 * ig b0 b4 * ig b1 b2
        * ig b3 b5) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg b4 i b5 * ig b0 b4 * ig
    b1 b2 * ig b3 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg b5 i b4 * ig
    b0 b4 * ig b1 b2 * ig b3 b5) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, dg b0 j b1 * f b2 b3 * dg i b4 b5 * ig b0 b4 * ig b1 b2 *
    ig b3 b5) =
      (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg i a b * dg c j d * f e r * ig a c * ig b e * ig d r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a c * ig b e * ig d r)
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a i b * dg c j d * f e r * ig a e * ig b c * ig d r) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz63_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz63_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz63_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3
private lemma rz64_h1 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j b3 b2 * gb b4 b5 i * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * f c d * gb e r i * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hgbs r e i, higs c a]
  try ring
private lemma rz64_h2 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 b3 j * gb b4 b5 i * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a e * ig b c * ig d r) := by
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hdgs2 a b j, hgbs r e i, higs c b]
  try ring
private lemma rz64_h3 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (_hcgs : ∀ a b, cg a b = cg b a) (_hfs : ∀ a b, f a b = f b a)
    (_hdgs2 : ∀ m a b, dg m a b = dg m b a) (_hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (_hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (_hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (_hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (_hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (_hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k)
      (_hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (_hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (_hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (_hdigs : ∀ m a b, dig m a b = dig m b a)
    (_hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (_hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (_hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (_hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (_hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (_hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b3 j b2 * gb b4 b5 i * ig b0 b3 * ig b1 b4 *
      ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a c * ig b e * ig d r) := by
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl (fun x1 _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_comm)]
  rw [Finset.sum_congr rfl
    (fun x0 (_ : x0 ∈ Finset.univ) => Finset.sum_congr rfl
    (fun x1 _ => Finset.sum_congr rfl
    (fun x2 _ => Finset.sum_congr rfl (fun x3 _ => Finset.sum_comm))))]
  refine Finset.sum_congr rfl
    (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl
    (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
  rw [hgbs r e i, higs c a]
  try ring
private lemma rz64 {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a d * ig b e * ig c r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * f c d * gb e r i * ig a c * ig b e * ig d r)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a c * ig b e * ig d r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a e * ig b c * ig d r) := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * gb j c d * gb e r i * ig a d * ig b e * ig c r) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg j d c + dg c d j - dg d j c) * gb e r i * ig a d *
        ig b e * ig c r) := by
    refine Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl
      (fun b _ => Finset.sum_congr rfl
      (fun c _ => Finset.sum_congr rfl
      (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun r _ => ?_))))))
    rw [hgbe j c d]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f a b * (dg j d c + dg c d j - dg d j c) * gb e r i * ig
    a d * ig b e * ig c r) =
      (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j b3 b2 * gb b4 b5 i * ig b0 b3 * ig b1 b4 *
        ig b2 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 b3 j * gb b4 b5 i * ig b0
        b3 * ig b1 b4 * ig b2 b5) -
        (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b3 j b2 * gb b4 b5 i * ig b0 b3 * ig b1 b4
        * ig b2 b5) := by
    simp (config := { maxSteps := 10000000 }) only
      [mul_add, add_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    try ring
  have h3 : (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg j b3 b2 * gb b4 b5 i * ig b0 b3 * ig
    b1 b4 * ig b2 b5) + (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b2 b3 j * gb b4 b5 i * ig
    b0 b3 * ig b1 b4 * ig b2 b5) -
    (∑ b0, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, f b0 b1 * dg b3 j b2 * gb b4 b5 i * ig b0 b3 * ig b1 b4 *
    ig b2 b5) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg j a b * f c d * gb e r i * ig a c * ig b e * ig d r)
      + (-(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a c * ig b e * ig d r))
      + (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, dg a j b * f c d * gb e r i * ig a e * ig b c * ig d r) := by
    refine (congrArg₂ (fun x y : ℝ => x - y)
      (congrArg₂ (fun x y : ℝ => x + y)
        (rz64_h1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
      hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
      hdige hgbe hdgbe i j)
        (rz64_h2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs
      hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e
      hdga1e hdige hgbe hdgbe i j))
      (rz64_h3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb
      higs hcgs hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol
      hga1e hdga1e hdige hgbe hdgbe i j)).trans ?_
    ring
  exact (h1.trans h2).trans h3

theorem lie_correction_zero_normal_form {n : ℕ} (ig cg f : Fin n → Fin n → ℝ)
    (dg dig ga0 ga1 gbg gb f3 : Fin n → Fin n → Fin n → ℝ)
    (ddg dga0 dga1 dgbg dgb : Fin n → Fin n → Fin n → Fin n → ℝ) (higs : ∀ a b, ig a b = ig b a)
    (hcgs : ∀ a b, cg a b = cg b a) (hfs : ∀ a b, f a b = f b a)
    (hdgs2 : ∀ m a b, dg m a b = dg m b a) (hga0s : ∀ a b k, ga0 a b k = ga0 b a k)
    (hga1s : ∀ a b k, ga1 a b k = ga1 b a k) (hgbgs : ∀ a b k, gbg a b k = gbg b a k)
    (hdga0s : ∀ m a b k, dga0 m a b k = dga0 m b a k)
    (hdga1s : ∀ m a b k, dga1 m a b k = dga1 m b a k)
    (hdgbgs : ∀ m a b k, dgbg m a b k = dgbg m b a k) (hddgs : ∀ m k a b, ddg m k a b = ddg m k b a)
    (hf3s : ∀ m a b, f3 m a b = f3 m b a) (hgbs : ∀ a b l, gb a b l = gb b a l)
    (hdgbs : ∀ m a b l, dgb m a b l = dgb m b a l) (hdigs : ∀ m a b, dig m a b = dig m b a)
    (hcol : ∀ l e, (∑ k, cg k e * ig k l) = if l = e then (1 : ℝ) else 0)
    (hga1e : ∀ a b k, ga1 a b k = (1 / 2 : ℝ) * ∑ l, ig k l * gb a b l)
    (hdga1e : ∀ m a b k, dga1 m a b k = (1 / 2 : ℝ) * ∑ l,
    (dig m k l * gb a b l + ig k l * dgb m a b l))
    (hdige : ∀ m a b, dig m a b = -∑ p, ∑ q, ig a p * ig q b * dg m p q)
    (hgbe : ∀ a b l, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgbe : ∀ m a b l, dgb m a b l = ddg m a l b + ddg m b l a - ddg m l a b) (i j : Fin n) :
    zeroOrderVectorCorrection ig cg f dig ga1 gbg dga1 dgbg i j
      + connectionDifferenceInsertion ig dig ga1 ga0 gbg dga1 dga0 f i j
      + connectionDifferenceQuadraticBlock ig cg ga1 ga0 f i j
      + (2 : ℝ) * (mixedConnectionHalfBlock ig cg ga1 ga0 gbg f i j + mixedConnectionHalfBlock ig cg ga1 ga0 gbg f j i)
      + curvatureContractionBlock ig ga0 dga0 f i j
    = zeroOrderCorrection ig cg f dg dig ga1 gbg gb dga1 dgbg dgb i j
      - (t2F ig ga0 dga0 f f3 i j - tpfF ig ga0 f3 i j)
      - firstDerivativeRemainder ig cg f ga0 ga1 gbg i j := by
  rw [connectionDifferenceInsertion_decomposition (ig := ig) (dg := dg) (gb := gb) (dig := dig) (ga1 := ga1) (ga0 := ga0) (gbg := gbg)
    (dga1 := dga1) (dga0 := dga0) (f := f) hgbe hdgs2 hga1e hga0s i j]
  rw [connectionDifferenceQuadraticBlock_eq (ig := ig) (cg := cg) (dg := dg) (gb := gb) (ga1 := ga1) (ga0 := ga0) (f := f) hcol
    higs hcgs hgbe hdgs2 hga1e hga0s i j]
  rw [mixedBackgroundHalfBlock_eq (ig := ig) (cg := cg) (dg := dg) (gb := gb) (ga1 := ga1) (ga0 := ga0) (gbg := gbg)
    (f := f) hcol higs hcgs hgbe hdgs2 hga1e hga0s hgbgs i j]
  rw [mixedBackgroundHalfBlock_eq (ig := ig) (cg := cg) (dg := dg) (gb := gb) (ga1 := ga1) (ga0 := ga0) (gbg := gbg)
    (f := f) hcol higs hcgs hgbe hdgs2 hga1e hga0s hgbgs j i]
  linear_combination (zero_order_vector_correction_normal_form ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
    hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige
    hgbe hdgbe i j) + (metric_derivative_block_normal_form ig f dig ga0 ga1 dga0 dga1 hfs i j) + (connection_square_block_normal_form ig f ga0 ga1 hfs i j) +
    (2 : ℝ) * (mixed_background_connection_block_normal_form ig cg f ga0 ga1 gbg higs hcgs hga1s hgbgs i j) + (2 : ℝ) *
    (mixed_background_connection_block_normal_form_swap ig cg f ga0 ga1 gbg higs hcgs hga1s hgbgs i j) +
    (background_deTurck_connection_block_normal_form ig f ga0 ga1 gbg hfs hga0s hga1s i j) +
    (curvature_contraction_block_normal_form (ig := ig) (ga0 := ga0) (dga0 := dga0) (f := f) higs hga0s hdga0s i j) -
    (zero_order_correction_normal_form ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) +
    (nf_t2h (ig := ig) (ga0 := ga0) (dga0 := dga0) (f := f) (f3 := f3) higs hga0s hdga0s hfs i j) +
    (first_derivative_remainder_normal_form ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) +
    (1 / 2 : ℝ) * (rz1 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2
    hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe
    hdgbe i j) + (2 : ℝ) * (rz2 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) - (2 : ℝ) *
    (rz3 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) -
    (rz4 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) +
    (rz5 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) +
    (2 : ℝ) * (rz6 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j) - (2 : ℝ) * (rz7 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
    hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige
    hgbe hdgbe i j) + (2 : ℝ) *
    (rz8 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) -
    (2 : ℝ) * (rz9 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j) + (rz10 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j) + (rz11 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j) - (rz12 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j) - (rz13 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s
    hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe
    i j) + (1 / 2 : ℝ) * (rz14 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs
    hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige
    hgbe hdgbe i j) + (2 : ℝ) *
    (rz15 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) -
    (2 : ℝ) * (rz16 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2
    hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe
    hdgbe i j) - (rz17 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2
    hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe
    hdgbe i j) + (rz18 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2
    hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe
    hdgbe i j) + (2 : ℝ) * (rz19 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) - (2 : ℝ) *
    (rz20 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) +
    (2 : ℝ) * (rz21 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2
    hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe
    hdgbe i j) - (2 : ℝ) * (rz22 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) + (rz23 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) + (rz24 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) - (rz25 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) - (rz26 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) + (rz29 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) - (rz32 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) - (rz33 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) + (rz34 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) - (rz35 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) + (rz36 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) + (rz38 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) - (rz39 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) + (rz40 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) + (2 : ℝ) *
    (rz42 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) +
    (rz43 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) +
    (2 : ℝ) * (rz44 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2
    hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe
    hdgbe i j) + (rz45 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2
    hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe
    hdgbe i j) + (2 : ℝ) * (rz46 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) + (rz47 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs
    hfs hdgs2 hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e
    hdige hgbe hdgbe i j) - (1 / 2 : ℝ) *
    (rz48 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) -
    (1 / 2 : ℝ) * (rz49 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2
    hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe
    hdgbe i j) + (1 / 2 : ℝ) *
    (rz50 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) -
    (1 / 4 : ℝ) * (rz51 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2
    hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe
    hdgbe i j) + (1 / 2 : ℝ) *
    (rz54 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) +
    (1 / 2 : ℝ) * (rz55 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2
    hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe
    hdgbe i j) + (1 / 2 : ℝ) *
    (rz58 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) -
    (1 / 4 : ℝ) * (rz59 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2
    hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe
    hdgbe i j) + (1 / 2 : ℝ) *
    (rz60 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j) +
    (1 / 2 : ℝ) * (rz61 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2
    hga0s hga1s hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe
    hdgbe i j) + (1 / 2 : ℝ) *
    (rz64 ig cg f dg dig ga0 ga1 gbg gb f3 ddg dga0 dga1 dgbg dgb higs hcgs hfs hdgs2 hga0s hga1s
    hgbgs hdga0s hdga1s hdgbgs hddgs hf3s hgbs hdgbs hdigs hcol hga1e hdga1e hdige hgbe hdgbe i j)

end DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients.LieCorrectionZeroNormalForm
