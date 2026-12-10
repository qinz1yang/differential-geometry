module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.FirstScaleEverywhere
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarBinding
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFiniteCurvature
public import DifferentialGeometry.Analysis.Integration.Measure.SliceVolume
public import DifferentialGeometry.Geometry.Hyperbolic.CuspTorusArea
public import DifferentialGeometry.Geometry.Hyperbolic.CuspVolume
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspBallSandwich
public import DifferentialGeometry.Analysis.Asymptotics.ExponentialBounds
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.StandingSequence
public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.ModelVolumeBounds
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Covering
public import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.ScalarSmoothing
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

public section

set_option autoImplicit false

noncomputable section

section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem boundary_curvature_and_volume_bounds :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
      (K : ℕ) (δ : ℝ), 2 ≤ K → 0 ≤ δ → δ ≤ δStar → NearlyCuspidalBoundary W g K δ →
      (∀ p, distanceToBoundary W g p ≤ ENNReal.ofReal 10 →
        1 ≤ Curvature.CurvatureRadius.curvatureRadius g p ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
          DifferentialGeometry.Geometry.Measure.ballVolume g p a ≤ ENNReal.ofReal (1000 * δ ^ 2 * a)) ∧
      (ConnectedSpace W.Carrier → ∀ p, distanceToBoundary W g p < ⊤ ∧
        Curvature.CurvatureRadius.curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3) :=
  boundary_curvature_and_volume_bounds_of_pinching cusp_sectional_pinching

end DifferentialGeometry.Geometry.Collapse
end

section
open Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

theorem torus_halfProduct_volume_div_cube_antitone (Hc : HyperbolicCusp) (x : Topology.Torus)
    {z₁ s b : ℝ} (hz₁ : 0 ≤ z₁) (hs : 0 < s) (hsb : s ≤ b) :
    let F : ℝ → ℝ := fun r =>
      ((@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
        (riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric) volume)
        {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧ (p.2 - z₁) ^ 2 +
          (riemannianEDistOf Hc.torusMetric x p.1).toReal ^ 2 < r ^ 2}).toReal
    F b / b ^ 3 ≤ F s / s ^ 3 := by
  intro F
  have hb : 0 < b := hs.trans_le hsb
  have hFb := torus_halfProduct_volume_eq Hc x (z₁ := z₁) hb.le
  have hFs := torus_halfProduct_volume_eq Hc x (z₁ := z₁) hs.le
  simp only at hFb hFs
  change F b = _ at hFb
  change F s = _ at hFs
  rw [hFb, hFs]
  exact torus_halfBall_div_cube_antitone Hc x hz₁ hs hsb

end DifferentialGeometry.Geometry.Collapse
end

section
open Set MeasureTheory Function
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal Real

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}

theorem exp_three_mul_four_hundredths_le : Real.exp (3 * (4 / 100)) ≤ 25 / 22 := by
  have h := Real.add_one_le_exp (-(3 * (4 / 100)))
  have hpos := Real.exp_pos (3 * (4 / 100))
  have hmul : Real.exp (3 * (4 / 100)) * Real.exp (-(3 * (4 / 100))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

theorem cusp_collar_constant_lt (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) :
    Real.exp (3 * (4 / 100)) * ((1 + δ) / (1 - δ)) ^ 3 < 3 / 2 := by
  have hq0 : 0 ≤ (1 + δ) / (1 - δ) := div_nonneg (by linarith) (by linarith)
  have hq : (1 + δ) / (1 - δ) ≤ 1001 / 999 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hq3 : ((1 + δ) / (1 - δ)) ^ 3 ≤ (1001 / 999) ^ 3 := pow_le_pow_left₀ hq0 hq 3
  calc Real.exp (3 * (4 / 100)) * ((1 + δ) / (1 - δ)) ^ 3
      ≤ 25 / 22 * (1001 / 999) ^ 3 :=
        mul_le_mul exp_three_mul_four_hundredths_le hq3 (pow_nonneg hq0 3) (by norm_num)
    _ < 3 / 2 := by norm_num

theorem NearlyCuspidalBoundary.collar_comparison (B : NearlyCuspidalBoundary W g K δ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) {q : W.Carrier}
    (hq : distanceToBoundary W g q ≤ ENNReal.ofReal (1 / 100)) {s b : ℝ} (hs : 0 < s)
    (hsb : s ≤ b) (hb : b ≤ 1 / 100) :
    DifferentialGeometry.Geometry.Measure.ballVolume g q b * ENNReal.ofReal (s ^ 3) ≤
      ENNReal.ofReal (Real.exp (3 * (4 / 100)) * ((1 + δ) / (1 - δ)) ^ 3 * b ^ 3) *
        DifferentialGeometry.Geometry.Measure.ballVolume g q s := by
  obtain ⟨i, x, z₁, hz₁0, -, -, hsand⟩ := B.ball_sandwich hδ0 hδ hq
  have hb0 : 0 < b := hs.trans_le hsb
  obtain ⟨-, hVb⟩ := hsand b hb0 hb
  obtain ⟨hVs, -⟩ := hsand s hs (hsb.trans hb)
  set gT := (B.collar i).cusp.torusMetric with hgT
  set F : ℝ → ℝ := fun r =>
    ((@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _ (riemannianVolumeMeasure torusModel Topology.Torus gT) volume)
      {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧ (p.2 - z₁) ^ 2 +
        (riemannianEDistOf gT x p.1).toReal ^ 2 < r ^ 2}).toReal with hF
  set lm : ℝ := Real.sqrt ((1 - δ) * Real.exp (-(4 / 100))) with hlm
  set lp : ℝ := Real.sqrt (1 + δ) with hlp
  change (DifferentialGeometry.Geometry.Measure.ballVolume g q b).toReal ≤ lp ^ 3 * F (b / lm) at hVb
  change lm ^ 3 * F (s / lp) ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g q s).toReal at hVs
  have hδ1 : δ < 1 := by linarith
  have hlp2 : lp ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
  have hlppos : 0 < lp := Real.sqrt_pos.mpr (by linarith)
  have hlm2 : lm ^ 2 = (1 - δ) * Real.exp (-(4 / 100)) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (Real.exp_pos _).le)
  have hlmpos : 0 < lm := Real.sqrt_pos.mpr (mul_pos (by linarith) (Real.exp_pos _))
  have hlmlp : lm ≤ lp := by
    apply Real.sqrt_le_sqrt
    have : Real.exp (-(4 / 100)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith
  set C : ℝ := Real.exp (3 * (4 / 100)) * ((1 + δ) / (1 - δ)) ^ 3 with hC
  have hC6 : C * lm ^ 6 = lp ^ 6 := by
    have h6 : lm ^ 6 = (lm ^ 2) ^ 3 := by ring
    have h6' : lp ^ 6 = (lp ^ 2) ^ 3 := by ring
    have he : Real.exp (-(4 / 100)) ^ 3 * Real.exp (3 * (4 / 100)) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    have h1δ : (1 - δ) ≠ 0 := by linarith
    rw [h6, h6', hlm2, hlp2, hC, div_pow, mul_pow]
    generalize Real.exp (3 * (4 / 100)) = E1 at he ⊢
    generalize Real.exp (-(4 / 100)) = E2 at he ⊢
    have hc : (1 + δ) ^ 3 / (1 - δ) ^ 3 * (1 - δ) ^ 3 = (1 + δ) ^ 3 :=
      div_mul_cancel₀ _ (pow_ne_zero 3 h1δ)
    calc E1 * ((1 + δ) ^ 3 / (1 - δ) ^ 3) * ((1 - δ) ^ 3 * E2 ^ 3)
        = ((1 + δ) ^ 3 / (1 - δ) ^ 3 * (1 - δ) ^ 3) * (E2 ^ 3 * E1) := by ring
      _ = (1 + δ) ^ 3 := by rw [hc, he, mul_one]
  have hsl : 0 < s / lp := div_pos hs hlppos
  have hsbl : s / lp ≤ b / lm :=
    (div_le_div_of_nonneg_left hs.le hlmpos hlmlp).trans (div_le_div_of_nonneg_right hsb hlmpos.le)
  have hanti : F (b / lm) / (b / lm) ^ 3 ≤ F (s / lp) / (s / lp) ^ 3 :=
    torus_halfProduct_volume_div_cube_antitone (B.collar i).cusp x hz₁0 hsl hsbl
  have hX0 : 0 ≤ F (s / lp) := ENNReal.toReal_nonneg
  have hVs0 : 0 ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g q s).toReal := ENNReal.toReal_nonneg
  have hreal : (DifferentialGeometry.Geometry.Measure.ballVolume g q b).toReal * s ^ 3 ≤ C * b ^ 3 * (DifferentialGeometry.Geometry.Measure.ballVolume g q s).toReal := by
    have hY : F (b / lm) * s ^ 3 ≤ F (s / lp) * lp ^ 3 * b ^ 3 / lm ^ 3 := by
      have hbl : 0 < b / lm := div_pos hb0 hlmpos
      rw [div_le_div_iff₀ (pow_pos hbl 3) (pow_pos hsl 3)] at hanti
      rw [le_div_iff₀ (pow_pos hlmpos 3)]
      have e1 : F (b / lm) * (s / lp) ^ 3 * (lp ^ 3 * lm ^ 3) = F (b / lm) * s ^ 3 * lm ^ 3 := by
        field_simp
      have e2 : F (s / lp) * (b / lm) ^ 3 * (lp ^ 3 * lm ^ 3) = F (s / lp) * lp ^ 3 * b ^ 3 := by
        field_simp
      have hscaled := mul_le_mul_of_nonneg_right hanti
        (mul_nonneg (pow_nonneg hlppos.le 3) (pow_nonneg hlmpos.le 3))
      rwa [e1, e2] at hscaled
    have hX : F (s / lp) ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g q s).toReal / lm ^ 3 := by
      rw [le_div_iff₀ (pow_pos hlmpos 3), mul_comm]
      exact hVs
    calc (DifferentialGeometry.Geometry.Measure.ballVolume g q b).toReal * s ^ 3 ≤ lp ^ 3 * F (b / lm) * s ^ 3 :=
          mul_le_mul_of_nonneg_right hVb (by positivity)
      _ = lp ^ 3 * (F (b / lm) * s ^ 3) := by ring
      _ ≤ lp ^ 3 * (F (s / lp) * lp ^ 3 * b ^ 3 / lm ^ 3) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ lp ^ 3 * ((DifferentialGeometry.Geometry.Measure.ballVolume g q s).toReal / lm ^ 3 * lp ^ 3 * b ^ 3 / lm ^ 3) := by
          gcongr
      _ = lp ^ 6 / lm ^ 6 * b ^ 3 * (DifferentialGeometry.Geometry.Measure.ballVolume g q s).toReal := by
          field_simp
      _ = C * b ^ 3 * (DifferentialGeometry.Geometry.Measure.ballVolume g q s).toReal := by
          rw [← hC6]
          field_simp
  have hfin : IsFiniteMeasure (riemannianVolumeMeasure W.model W.Carrier g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := W.model) (M := W.Carrier) g
  have htop : ∀ r, DifferentialGeometry.Geometry.Measure.ballVolume g q r ≠ ⊤ := fun r => measure_ne_top _ _
  have hC0 : 0 ≤ C * b ^ 3 := by positivity
  rw [← ENNReal.ofReal_toReal (htop b), ← ENNReal.ofReal_toReal (htop s),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal hreal

end DifferentialGeometry.Geometry.Collapse
end

section
open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem ballVolume_toReal_mul_cube_le_exp_half_of_distanceToBoundary (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) (q : W.Carrier) {s R : ℝ} (hs : 0 < s)
    (hsR : s ≤ R) (hdepth : ENNReal.ofReal R < distanceToBoundary W g q)
    (hsec : ∀ y ∈ riemannianBallOf g q R, Comparison.SectionalBoundedBelowAt g y (-((4 * R) ^ 2)⁻¹)) :
    (DifferentialGeometry.Geometry.Measure.ballVolume g q R).toReal * s ^ 3 ≤ Real.exp (1 / 2) * R ^ 3 * (DifferentialGeometry.Geometry.Measure.ballVolume g q s).toReal := by
  have hR : 0 < R := hs.trans_le hsR
  set κ : ℝ := ((4 * R) ^ 2)⁻¹ with hκdef
  have hκ : 0 ≤ κ := inv_nonneg.mpr (sq_nonneg _)
  have hBG := Comparison.Volume.BishopGromovBoundaryBuffer.localBishopGromov_real_cross_of_distanceToBoundary W g q hκ hs hsR hdepth hsec
  have hVs : euclideanUnitBallVolume 3 * s ^ 3 ≤ modelVolume (-κ) 3 s :=
    Comparison.Volume.sectionalThree_euclidean_le_model hκ hs.le
  have hVR : modelVolume (-κ) 3 R ≤ euclideanUnitBallVolume 3 * R ^ 3 * Real.exp (1 / 2) := by
    have hq : 0 ≤ (4 * R)⁻¹ := inv_nonneg.mpr (by positivity)
    have h :=
      DifferentialGeometry.Geometry.Comparison.modelVolume_neg_sq_le_euclidean_mul_exp
        (n := 3) (by norm_num) hq hR.le
    have hκq : κ = (4 * R)⁻¹ ^ 2 := by rw [hκdef, inv_pow]
    have hexp : 2 * (4 * R)⁻¹ * R = 1 / 2 := by
      field_simp
      ring
    rwa [hκq, ← hexp]
  have hc := euclideanUnitBallVolume_pos 3
  have hX : 0 ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g q R).toReal := ENNReal.toReal_nonneg
  have hY : 0 ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g q s).toReal := ENNReal.toReal_nonneg
  have key : euclideanUnitBallVolume 3 * ((DifferentialGeometry.Geometry.Measure.ballVolume g q R).toReal * s ^ 3) ≤
      euclideanUnitBallVolume 3 * (Real.exp (1 / 2) * R ^ 3 * (DifferentialGeometry.Geometry.Measure.ballVolume g q s).toReal) := by
    calc euclideanUnitBallVolume 3 * ((DifferentialGeometry.Geometry.Measure.ballVolume g q R).toReal * s ^ 3)
        = (DifferentialGeometry.Geometry.Measure.ballVolume g q R).toReal * (euclideanUnitBallVolume 3 * s ^ 3) := by ring
      _ ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g q R).toReal * modelVolume (-κ) 3 s :=
          mul_le_mul_of_nonneg_left hVs hX
      _ ≤ modelVolume (-κ) 3 R * (DifferentialGeometry.Geometry.Measure.ballVolume g q s).toReal := hBG
      _ ≤ (euclideanUnitBallVolume 3 * R ^ 3 * Real.exp (1 / 2)) * (DifferentialGeometry.Geometry.Measure.ballVolume g q s).toReal :=
          mul_le_mul_of_nonneg_right hVR hY
      _ = euclideanUnitBallVolume 3 * (Real.exp (1 / 2) * R ^ 3 * (DifferentialGeometry.Geometry.Measure.ballVolume g q s).toReal) := by
          ring
  exact le_of_mul_le_mul_left key hc

theorem NearlyCuspidalBoundary.firstVolumeScale_sub_le {W : CompactCarrier.{u}}
    [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000)
    (hcoll : boundaryVolumeCollapsed W g δ)
    (hnear : ∀ p, distanceToBoundary W g p ≤ ENNReal.ofReal 10 →
      1 ≤ CurvatureRadius.curvatureRadius g p ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
        DifferentialGeometry.Geometry.Measure.ballVolume g p a ≤ ENNReal.ofReal (1000 * δ ^ 2 * a))
    (hfar : ∀ p, CurvatureRadius.curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3)
    {Λ w n : ℝ} (hΛ : 0 < Λ) (hw : 0 < w) (hwc : w < euclideanThreeUnitBallVolume / 4)
    (hn : 3 ≤ n) (hnS : 2 * (1 + 2 / Λ) < n) (hnw : n⁻¹ ≤ w / (2 * (1 + 2 / Λ) ^ 3))
    (hδn : δ * (16 * n ^ 4) ≤ 1)
    (hδa : 1000 * δ ^ 2 < w / (2 * (1 + 2 / Λ) ^ 3) * ((1 / 100) / (2 * (1 + 2 / Λ))) ^ 2)
    (p q : W.Carrier) :
    Comparison.Volume.firstVolumeScale g p w - Λ / 2 * (riemannianEDistOf g p q).toReal ≤
      Comparison.Volume.firstVolumeScale g q (w / (2 * (1 + 2 / Λ) ^ 3)) := by
  set S := 1 + 2 / Λ with hSdef
  set w' := w / (2 * S ^ 3) with hw'def
  set a := (1 / 100) / (2 * S) with hadef
  have h2Λ : 0 < 2 / Λ := div_pos two_pos hΛ
  have hS1 : 1 < S := by linarith only [h2Λ]
  have hS0 : 0 < S := zero_lt_one.trans hS1
  have hS3 : 1 < 2 * S ^ 3 := by linarith only [one_le_pow₀ (n := 3) hS1.le]
  have hw' : 0 < w' := div_pos hw (zero_lt_one.trans hS3)
  have hw'w : w' < w := div_lt_self hw hS3
  have hw2 : w = 2 * S ^ 3 * w' := by
    rw [hw'def]
    field_simp
  have hw'c : w' < euclideanThreeUnitBallVolume / 4 := hw'w.trans hwc
  obtain ⟨hl, hVl, -⟩ := firstVolumeScale_spec_everywhere W g p hw hwc
  obtain ⟨hu, hVu, -⟩ := firstVolumeScale_spec_everywhere W g q hw' hw'c
  set l := Comparison.Volume.firstVolumeScale g p w
  set u := Comparison.Volume.firstVolumeScale g q w'
  set d := (riemannianEDistOf g p q).toReal
  by_contra hfail
  have hfail' : u < l - Λ / 2 * d := lt_of_not_ge hfail
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hΛd : Λ / 2 * d < l := by linarith only [hfail', hu]
  have hul : u < l :=
    hfail'.trans_le (sub_le_self _ (mul_nonneg (div_pos hΛ two_pos).le hd0))
  have hdS : d < S * l - l := by
    have h1 : S * l - l = 2 / Λ * l := by rw [hSdef]; ring
    have h2 : d * Λ = 2 * (Λ / 2 * d) := by ring
    rw [h1, div_mul_eq_mul_div, lt_div_iff₀ hΛ]
    linarith only [hΛd, h2]
  have hSl0 : 0 < S * l := mul_pos hS0 hl
  have huSl : u ≤ S * l := hul.le.trans (le_mul_of_one_le_left hl.le hS1.le)
  have hdfin : riemannianEDistOf g p q ≠ ⊤ := riemannianEDistOf_ne_top g p q
  have hdeq : riemannianEDistOf g p q = ENNReal.ofReal d := (ENNReal.ofReal_toReal hdfin).symm
  have hincl1 : riemannianBallOf g p l ⊆ riemannianBallOf g q (S * l) := by
    intro y hy
    change riemannianEDistOf g p y < ENNReal.ofReal l at hy
    change riemannianEDistOf g q y < ENNReal.ofReal (S * l)
    calc riemannianEDistOf g q y ≤ riemannianEDistOf g q p + riemannianEDistOf g p y :=
          riemannianEDistOf_triangle g q p y
      _ < ENNReal.ofReal d + ENNReal.ofReal l := by
          rw [riemannianEDistOf_comm g q p, hdeq]
          exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hy
      _ = ENNReal.ofReal (d + l) := (ENNReal.ofReal_add hd0 hl.le).symm
      _ ≤ ENNReal.ofReal (S * l) := ENNReal.ofReal_le_ofReal (by linarith only [hdS])
  have hVSl : w * l ^ 3 ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g q (S * l)).toReal := by
    rw [← hVl]
    exact ENNReal.toReal_mono (Comparison.Volume.ballVolume_ne_top g q _) (MeasureTheory.measure_mono hincl1)
  have hstand :=
    ofReal_two_mul_firstVolumeScale_lt_curvatureRadius_of_boundary_data W g hn hδ0 hδn hcoll
      hnear p
  have hn0 : 0 < n := by linarith only [hn]
  have hlr : l ≤ Comparison.Volume.firstVolumeScale g p n⁻¹ :=
    Comparison.Volume.firstVolumeScale_anti_of_le g p (inv_pos.mpr hn0) (hnw.trans hw'w.le)
  have h4 : 4 * (S * l) ≤ 2 * n * Comparison.Volume.firstVolumeScale g p n⁻¹ := by
    linarith only [mul_lt_mul_of_pos_right hnS hl,
      mul_le_mul_of_nonneg_left hlr (mul_nonneg two_pos.le hn0.le)]
  have hR4 : ENNReal.ofReal (4 * (S * l)) < CurvatureRadius.curvatureRadius g p :=
    (ENNReal.ofReal_le_ofReal h4).trans_lt hstand
  have hfinal : ∀ C : ℝ, C < 2 →
      (DifferentialGeometry.Geometry.Measure.ballVolume g q (S * l)).toReal * u ^ 3 ≤ C * (S * l) ^ 3 * (DifferentialGeometry.Geometry.Measure.ballVolume g q u).toReal →
        False := by
    intro C hC h
    rw [hVu] at h
    have h1 : w * l ^ 3 * u ^ 3 ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g q (S * l)).toReal * u ^ 3 :=
      mul_le_mul_of_nonneg_right hVSl (by positivity)
    have hP : 0 < S ^ 3 * l ^ 3 * u ^ 3 * w' := by positivity
    have h2 : 2 * (S ^ 3 * l ^ 3 * u ^ 3 * w') ≤ C * (S ^ 3 * l ^ 3 * u ^ 3 * w') := by
      calc 2 * (S ^ 3 * l ^ 3 * u ^ 3 * w') = w * l ^ 3 * u ^ 3 := by rw [hw2]; ring
        _ ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g q (S * l)).toReal * u ^ 3 := h1
        _ ≤ C * (S * l) ^ 3 * (w' * u ^ 3) := h
        _ = C * (S ^ 3 * l ^ 3 * u ^ 3 * w') := by ring
    have h3 := le_of_mul_le_mul_right h2 hP
    exact not_lt_of_ge h3 hC
  rcases lt_or_ge (ENNReal.ofReal (S * l)) (distanceToBoundary W g q) with hint | hnearq
  · have hincl2 : riemannianBallOf g q (S * l) ⊆ riemannianBallOf g p (4 * (S * l)) := by
      intro y hy
      change riemannianEDistOf g q y < ENNReal.ofReal (S * l) at hy
      change riemannianEDistOf g p y < ENNReal.ofReal (4 * (S * l))
      calc riemannianEDistOf g p y ≤ riemannianEDistOf g p q + riemannianEDistOf g q y :=
            riemannianEDistOf_triangle g p q y
        _ < ENNReal.ofReal d + ENNReal.ofReal (S * l) := by
            rw [hdeq]
            exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hy
        _ = ENNReal.ofReal (d + S * l) := (ENNReal.ofReal_add hd0 hSl0.le).symm
        _ ≤ ENNReal.ofReal (4 * (S * l)) := ENNReal.ofReal_le_ofReal (by linarith only [hdS, hl, hSl0])
    have hsec := CurvatureRadius.sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius g
      (by positivity : (0 : ℝ) < 4 * (S * l)) hR4.le
    exact hfinal (Real.exp (1 / 2)) DifferentialGeometry.Analysis.exp_half_lt_two
      (ballVolume_toReal_mul_cube_le_exp_half_of_distanceToBoundary W g q hu huSl hint
        fun y hy => hsec y (hincl2 hy))
  · have hDp : distanceToBoundary W g p ≤ ENNReal.ofReal (S * l + d) := by
      refine (distanceToBoundary_le_add W g p q).trans ?_
      rw [hdeq, ENNReal.ofReal_add hSl0.le hd0]
      exact add_le_add hnearq le_rfl
    have hDp10 : distanceToBoundary W g p ≤ ENNReal.ofReal 10 := by
      by_contra h10
      have h10' : ENNReal.ofReal 10 < distanceToBoundary W g p := lt_of_not_ge h10
      have hfin : distanceToBoundary W g p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hDp
      set D := (distanceToBoundary W g p).toReal
      have hDeq : distanceToBoundary W g p = ENNReal.ofReal D := (ENNReal.ofReal_toReal hfin).symm
      have hRp := hR4.trans_le (hfar p)
      rw [hDeq] at h10' hDp hRp
      have hD10 : 10 < D := (ENNReal.ofReal_lt_ofReal_iff'.mp h10').1
      have hDle : D ≤ S * l + d := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hDp
      rw [← ENNReal.ofReal_add (by linarith only [hD10]) (by norm_num)] at hRp
      have h43 : 4 * (S * l) < D + 3 := (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hD10])).mp hRp
      linarith only [hD10, hDle, h43, hdS, hl]
    obtain ⟨-, hvolp⟩ := hnear p hDp10
    have ha : 0 < a := by positivity
    have ha1 : a ≤ 1 := by
      rw [hadef, div_le_one (by positivity)]
      linarith only [hS1]
    have hrw' : Comparison.Volume.firstVolumeScale g p w' < a :=
      Comparison.Volume.firstVolumeScale_lt_of_ballVolume_le_linear g p ha hw' (hvolp a ha ha1) hδa
    have hlw' : l ≤ Comparison.Volume.firstVolumeScale g p w' := Comparison.Volume.firstVolumeScale_anti_of_le g p hw' hw'w.le
    have hSa : S * a = 1 / 200 := by
      rw [hadef]
      field_simp
      norm_num
    have hSl : S * l ≤ 1 / 100 := by
      linarith only [hSa, mul_lt_mul_of_pos_left (hlw'.trans_lt hrw') hS0]
    have hq : distanceToBoundary W g q ≤ ENNReal.ofReal (1 / 100) :=
      hnearq.trans (ENNReal.ofReal_le_ofReal hSl)
    have hQ := B.collar_comparison hδ0 hδ hq hu huSl hSl
    have hC := cusp_collar_constant_lt hδ0 hδ
    have hq0 : 0 ≤ (1 + δ) / (1 - δ) := div_nonneg (by linarith only [hδ0]) (by linarith only [hδ])
    have hC0 : 0 ≤ Real.exp (3 * (4 / 100)) * ((1 + δ) / (1 - δ)) ^ 3 * (S * l) ^ 3 := by
      positivity
    refine hfinal (Real.exp (3 * (4 / 100)) * ((1 + δ) / (1 - δ)) ^ 3) (by linarith only [hC]) ?_
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Comparison.Volume.ballVolume_ne_top g q u)) hQ
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hu.le 3),
      ENNReal.toReal_ofReal hC0] at hreal

theorem H_envelope :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (δ : ℝ),
      2 ≤ K → 0 ≤ δ → δ ≤ δStar → NearlyCuspidalBoundary W g K δ →
      boundaryVolumeCollapsed W g δ →
      ∀ {Λ w n : ℝ}, 0 < Λ → 0 < w → w < euclideanThreeUnitBallVolume / 4 →
        3 ≤ n → 2 * (1 + 2 / Λ) < n → n⁻¹ ≤ w / (2 * (1 + 2 / Λ) ^ 3) →
        δ * (16 * n ^ 4) ≤ 1 →
        1000 * δ ^ 2 < w / (2 * (1 + 2 / Λ) ^ 3) * ((1 / 100) / (2 * (1 + 2 / Λ))) ^ 2 →
        ∀ p q : W.Carrier, Comparison.Volume.firstVolumeScale g p w - Λ / 2 * (riemannianEDistOf g p q).toReal ≤
          Comparison.Volume.firstVolumeScale g q (w / (2 * (1 + 2 / Λ) ^ 3)) := by
  obtain ⟨δG, hδG, hG⟩ := boundary_curvature_and_volume_bounds.{u}
  refine ⟨min δG (1 / 1000), lt_min hδG (by norm_num), ?_⟩
  intro W _ g K δ hK hδ0 hδ B hcoll Λ w n hΛ hw hwc hn hnS hnw hδn hδa p q
  obtain ⟨hnear, hfar⟩ := hG W g K δ hK hδ0 (hδ.trans (min_le_left _ _)) B
  exact B.firstVolumeScale_sub_le hδ0 (hδ.trans (min_le_right _ _)) hcoll hnear
    (fun p => (hfar ‹_› p).2) hΛ hw hwc hn hnS hnw hδn hδa p q

end DifferentialGeometry.Geometry.Collapse
end

section
open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem eventually_thousand_mul_boundaryCounterexampleRatio_sq_lt {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 1000 * boundaryCounterexampleRatio δ₀ n ^ 2 < c := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (1000 / c))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hbig := hN.trans_le hnN
  rw [max_lt_iff] at hbig
  obtain ⟨h1, hcn⟩ := hbig
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast h1.le
  have hδpos := boundaryCounterexampleRatio_pos hδ₀ hn1
  have hmul := boundaryCounterexampleRatio_mul_le δ₀ hn1
  have hn4 : (n : ℝ) ≤ n ^ 4 := le_self_pow₀ h1.le (by norm_num)
  have hδn : boundaryCounterexampleRatio δ₀ n * n ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hn4 hδpos.le]
  have hδ1 : boundaryCounterexampleRatio δ₀ n ≤ 1 := by nlinarith
  have hcn' : 1000 < c * n := by
    rw [div_lt_iff₀ hc] at hcn
    linarith
  have hsq : boundaryCounterexampleRatio δ₀ n ^ 2 * n ≤ 1 := by nlinarith
  nlinarith

theorem eventually_boundaryCounterexampleRatio_tail {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {Λ w : ℝ}
    (hΛ : 0 < Λ) (hw : 0 < w) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ (n : ℝ) ∧ 2 * (1 + 2 / Λ) < n ∧
      (n : ℝ)⁻¹ ≤ w / (2 * (1 + 2 / Λ) ^ 3) ∧ 0 ≤ boundaryCounterexampleRatio δ₀ n ∧
      boundaryCounterexampleRatio δ₀ n * (16 * (n : ℝ) ^ 4) ≤ 1 ∧
      1000 * boundaryCounterexampleRatio δ₀ n ^ 2 <
        w / (2 * (1 + 2 / Λ) ^ 3) * ((1 / 100) / (2 * (1 + 2 / Λ))) ^ 2 := by
  have hw' : 0 < w / (2 * (1 + 2 / Λ) ^ 3) := div_pos hw (by positivity)
  have hwa : 0 < w / (2 * (1 + 2 / Λ) ^ 3) * ((1 / 100) / (2 * (1 + 2 / Λ))) ^ 2 := by
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max 3 (2 * (1 + 2 / Λ)))
    (w / (2 * (1 + 2 / Λ) ^ 3))⁻¹)
  filter_upwards [eventually_ge_atTop N,
    eventually_thousand_mul_boundaryCounterexampleRatio_sq_lt hδ₀ hwa] with n hn hsmall
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hbig := hN.trans_le hnN
  simp only [max_lt_iff] at hbig
  obtain ⟨⟨h3, h2S⟩, hw'n⟩ := hbig
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  refine ⟨h3.le, h2S, ?_, (boundaryCounterexampleRatio_pos hδ₀ hn1).le,
    boundaryCounterexampleRatio_mul_le δ₀ hn1, hsmall⟩
  rw [inv_le_comm₀ hn0 hw']
  exact hw'n.le

theorem H_envelope_eventually :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K →
      ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier),
        (∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ n)) →
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ n)) →
        ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 4 →
          ∀ᶠ n : ℕ in atTop, ∀ p q : (W n).Carrier,
            Comparison.Volume.firstVolumeScale (g n) p w - Λ / 2 * (riemannianEDistOf (g n) p q).toReal ≤
              Comparison.Volume.firstVolumeScale (g n) q (w / (2 * (1 + 2 / Λ) ^ 3)) := by
  obtain ⟨δStar, hδStar, hH⟩ := H_envelope.{u}
  refine ⟨δStar, hδStar, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK W _ g B hcoll Λ w hΛ hw hwc
  filter_upwards [eventually_boundaryCounterexampleRatio_tail hδ₀ hΛ hw] with n hn
  obtain ⟨h3, h2S, hnw, hδ0, hδn, hδa⟩ := hn
  exact hH (W n) (g n) K _ hK hδ0 ((boundaryCounterexampleRatio_le δ₀ n).trans hδ₀S) (B n)
    (hcoll n) hΛ hw hwc h3 h2S hnw hδn hδa

end DifferentialGeometry.Geometry.Collapse
end

section
open Set
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem H_smooth_scale :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (δ : ℝ),
      2 ≤ K → 0 ≤ δ → δ ≤ δStar → NearlyCuspidalBoundary W g K δ →
      boundaryVolumeCollapsed W g δ →
      ∀ {Λ w n : ℝ}, 0 < Λ → 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 4 →
        3 ≤ n → 2 * (1 + 2 / Λ) < n → n⁻¹ ≤ w / (2 * (1 + 2 / Λ) ^ 3) →
        δ * (16 * n ^ 4) ≤ 1 →
        1000 * δ ^ 2 < w / (2 * (1 + 2 / Λ) ^ 3) * ((1 / 100) / (2 * (1 + 2 / Λ))) ^ 2 →
        ∃ ρ : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ p, 0 < ρ p) ∧
          (∀ p, Comparison.Volume.firstVolumeScale g p w / 2 ≤ ρ p ∧
            ρ p ≤ 2 * Comparison.Volume.firstVolumeScale g p (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
          ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y := by
  obtain ⟨δStar, hδStar, hH⟩ := H_envelope.{u}
  refine ⟨δStar, hδStar, ?_⟩
  intro W _ g K δ hK hδ0 hδ B hcoll Λ w n hΛ hw hwc hn hnS hnw hδn hδa
  exact exists_smooth_scale_of_envelope W g hΛ
    (fun p => firstVolumeScale_pos_everywhere W g p hw hwc)
    (hH W g K δ hK hδ0 hδ B hcoll hΛ hw hwc hn hnS hnw hδn hδa)

theorem NearlyCuspidalBoundary.lt_of_le_two_mul_firstVolumeScale {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100) {w' ε : ℝ} (hw' : 0 < w')
    (hε : 0 < ε) (hδε : 1000 * δ ^ 2 < w' * min (1 / 2) (ε / 4) ^ 2)
    {ρ : W.Carrier → ℝ} (hρ : ∀ p, ρ p ≤ 2 * Comparison.Volume.firstVolumeScale g p w') (i : Fin B.count)
    {p : CuspHalfSpace} (hp : p.2.val 0 ≤ 96) :
    ρ ((B.collar i).toFun p) < ε := by
  set a := min (1 / 2 : ℝ) (ε / 4)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have haε : a ≤ ε / 4 := min_le_right _ _
  have hvol := B.ballVolume_le_thousand hδ i hp ha1
  have hr := Comparison.Volume.firstVolumeScale_lt_of_ballVolume_le_linear g ((B.collar i).toFun p) ha hw' hvol hδε
  have h := hρ ((B.collar i).toFun p)
  linarith

theorem exists_smooth_scale_with_small_collar_values :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (δ : ℝ),
      2 ≤ K → 0 ≤ δ → δ ≤ δStar → ∀ B : NearlyCuspidalBoundary W g K δ,
      boundaryVolumeCollapsed W g δ →
      ∀ {Λ w n : ℝ}, 0 < Λ → 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 4 →
        3 ≤ n → 2 * (1 + 2 / Λ) < n → n⁻¹ ≤ w / (2 * (1 + 2 / Λ) ^ 3) →
        δ * (16 * n ^ 4) ≤ 1 →
        1000 * δ ^ 2 < w / (2 * (1 + 2 / Λ) ^ 3) * ((1 / 100) / (2 * (1 + 2 / Λ))) ^ 2 →
        ∃ ρ : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ p, 0 < ρ p) ∧
          (∀ p, Comparison.Volume.firstVolumeScale g p w / 2 ≤ ρ p ∧
            ρ p ≤ 2 * Comparison.Volume.firstVolumeScale g p (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
          (∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y) ∧
          ∀ ε > 0, 1000 * δ ^ 2 < w / (2 * (1 + 2 / Λ) ^ 3) * min (1 / 2) (ε / 4) ^ 2 →
            ∀ (i : Fin B.count) (p : CuspHalfSpace), p.2.val 0 ≤ 96 →
              ρ ((B.collar i).toFun p) < ε := by
  obtain ⟨δStar, hδStar, hS⟩ := H_smooth_scale.{u}
  refine ⟨min δStar (1 / 100), lt_min hδStar (by norm_num), ?_⟩
  intro W _ g K δ hK hδ0 hδ B hcoll Λ w n hΛ hw hwc hn hnS hnw hδn hδa
  obtain ⟨ρ, hsmooth, hpos, hbounds, hlip⟩ :=
    hS W g K δ hK hδ0 (hδ.trans (min_le_left _ _)) B hcoll hΛ hw hwc hn hnS hnw hδn hδa
  have hw' : 0 < w / (2 * (1 + 2 / Λ) ^ 3) := by positivity
  refine ⟨ρ, hsmooth, hpos, hbounds, hlip, fun ε hε hδε i p hp => ?_⟩
  exact B.lt_of_le_two_mul_firstVolumeScale (hδ.trans (min_le_right _ _)) hw' hε hδε
    (fun p => (hbounds p).2) i hp

end DifferentialGeometry.Geometry.Collapse
end

section
open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem eventually_exists_smooth_firstVolumeScale_between :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K →
      ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ n)),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ n)) →
        ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 4 →
          ∃ ρ : ∀ n, (W n).Carrier → ℝ,
            (∀ᶠ n in atTop, ContMDiff (W n).model 𝓘(ℝ, ℝ) ∞ (ρ n) ∧ (∀ p, 0 < ρ n p) ∧
              (∀ p, Comparison.Volume.firstVolumeScale (g n) p w / 2 ≤ ρ n p ∧
                ρ n p ≤ 2 * Comparison.Volume.firstVolumeScale (g n) p (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
              ∀ x y, ENNReal.ofReal |ρ n x - ρ n y| ≤
                ENNReal.ofReal Λ * riemannianEDistOf (g n) x y) ∧
            ∀ ε > 0, ∀ᶠ n in atTop, ∀ (i : Fin (B n).count) (p : CuspHalfSpace),
              p.2.val 0 ≤ 96 → ρ n (((B n).collar i).toFun p) < ε := by
  obtain ⟨δStar, hδStar, hS⟩ := H_smooth_scale.{u}
  refine ⟨min δStar (1 / 100), lt_min hδStar (by norm_num), ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK W _ g B hcoll Λ w hΛ hw hwc
  have hw' : 0 < w / (2 * (1 + 2 / Λ) ^ 3) := by positivity
  have hδle (n : ℕ) : boundaryCounterexampleRatio δ₀ n ≤ min δStar (1 / 100) :=
    (boundaryCounterexampleRatio_le δ₀ n).trans hδ₀S
  have hex : ∀ n : ℕ, ∃ ρ : (W n).Carrier → ℝ,
      (3 ≤ (n : ℝ) ∧ 2 * (1 + 2 / Λ) < n ∧ (n : ℝ)⁻¹ ≤ w / (2 * (1 + 2 / Λ) ^ 3) ∧
        0 ≤ boundaryCounterexampleRatio δ₀ n ∧
        boundaryCounterexampleRatio δ₀ n * (16 * (n : ℝ) ^ 4) ≤ 1 ∧
        1000 * boundaryCounterexampleRatio δ₀ n ^ 2 <
          w / (2 * (1 + 2 / Λ) ^ 3) * ((1 / 100) / (2 * (1 + 2 / Λ))) ^ 2) →
      ContMDiff (W n).model 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ p, 0 < ρ p) ∧
        (∀ p, Comparison.Volume.firstVolumeScale (g n) p w / 2 ≤ ρ p ∧
          ρ p ≤ 2 * Comparison.Volume.firstVolumeScale (g n) p (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
        ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf (g n) x y := by
    intro n
    by_cases htail : 3 ≤ (n : ℝ) ∧ 2 * (1 + 2 / Λ) < n ∧
        (n : ℝ)⁻¹ ≤ w / (2 * (1 + 2 / Λ) ^ 3) ∧ 0 ≤ boundaryCounterexampleRatio δ₀ n ∧
        boundaryCounterexampleRatio δ₀ n * (16 * (n : ℝ) ^ 4) ≤ 1 ∧
        1000 * boundaryCounterexampleRatio δ₀ n ^ 2 <
          w / (2 * (1 + 2 / Λ) ^ 3) * ((1 / 100) / (2 * (1 + 2 / Λ))) ^ 2
    · obtain ⟨h3, h2S, hnw, hδ0, hδn, hδa⟩ := htail
      obtain ⟨ρ, hρ⟩ := hS (W n) (g n) K _ hK hδ0 ((hδle n).trans (min_le_left _ _)) (B n)
        (hcoll n) hΛ hw hwc h3 h2S hnw hδn hδa
      exact ⟨ρ, fun _ => hρ⟩
    · exact ⟨fun _ => 0, fun h => absurd h htail⟩
  choose ρ hρ using hex
  refine ⟨ρ, ?_, fun ε hε => ?_⟩
  · filter_upwards [eventually_boundaryCounterexampleRatio_tail hδ₀ hΛ hw] with n hn
    exact hρ n hn
  · have hc : 0 < w / (2 * (1 + 2 / Λ) ^ 3) * min (1 / 2) (ε / 4) ^ 2 :=
      mul_pos hw' (pow_pos (lt_min (by norm_num) (by positivity)) 2)
    filter_upwards [eventually_boundaryCounterexampleRatio_tail hδ₀ hΛ hw,
      eventually_thousand_mul_boundaryCounterexampleRatio_sq_lt hδ₀ hc] with n hn hsmall
    intro i p hp
    exact (B n).lt_of_le_two_mul_firstVolumeScale ((hδle n).trans (min_le_right _ _)) hw' hε
      hsmall (fun p => ((hρ n hn).2.2.1 p).2) i hp

end DifferentialGeometry.Geometry.Collapse
end

section
open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem collar_pinching_and_volume_bounds :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
      (K : ℕ) (δ : ℝ), 2 ≤ K → 0 ≤ δ → δ ≤ δStar → ∀ B : NearlyCuspidalBoundary W g K δ,
      (∀ (i : Fin B.count), ∀ q ∈ cuspDomain, q.2.val 0 ≤ 98 →
        ∀ u w : TangentSpace W.model ((B.collar i).toFun q),
          -(1 / 2) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2) ≤
              metricRm04StandardAt g ((B.collar i).toFun q) u w w u ∧
            metricRm04StandardAt g ((B.collar i).toFun q) u w w u ≤
              -(1 / 8) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2)) ∧
      (∀ (i : Fin B.count), ∀ q ∈ cuspDomain,
        (∀ u : TangentSpace W.model ((B.collar i).toFun q),
          |(show ℝ from mfderiv W.model 𝓘(ℝ, ℝ)
            (fun y => (Function.invFunOn (B.collar i).toFun cuspDomain y).2.val 0)
            ((B.collar i).toFun q) u)| ≤ 1.01 * Real.sqrt (g.inner _ u u)) ∧
        ∃ u : TangentSpace W.model ((B.collar i).toFun q),
          (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ)
            (fun y => (Function.invFunOn (B.collar i).toFun cuspDomain y).2.val 0)
            ((B.collar i).toFun q) u) = 1 ∧ Real.sqrt (g.inner _ u u) ≤ 1.01) ∧
      (∀ (i : Fin B.count) (p : CuspHalfSpace), p.2.val 0 ≤ 96 →
        (∀ r : ℝ, r ≤ 1 → riemannianBallOf g ((B.collar i).toFun p) r ⊆
            (B.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 98}) ∧
        (∀ r : ℝ, r ≤ 1 →
          DifferentialGeometry.Geometry.Measure.ballVolume g ((B.collar i).toFun p) r ≤ ENNReal.ofReal (1000 * δ ^ 2 * r)) ∧
        1 ≤ CurvatureRadius.curvatureRadius g ((B.collar i).toFun p) ∧
          CurvatureRadius.curvatureRadius g ((B.collar i).toFun p) < 3) ∧
      (∀ p, distanceToBoundary W g p ≤ ENNReal.ofReal 10 →
        ∃ i, ∃ x : Topology.Torus, ∃ z₁ : ℝ, 0 ≤ z₁ ∧ z₁ < 11 ∧
          (B.collar i).toFun (x, halfSpaceOneLift z₁) = p) ∧
      (ConnectedSpace W.Carrier → ∀ p, distanceToBoundary W g p < ⊤ ∧
        CurvatureRadius.curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3) ∧
      (∀ (i : Fin B.count) (x y : Topology.Torus),
        riemannianEDistOf (B.collar i).cusp.torusMetric x y ≤ ENNReal.ofReal (2 * δ)) ∧
      ∀ i : Fin B.count, (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure torusModel Topology.Torus
        (B.collar i).cusp.torusMetric univ).toReal ≤ 4 * Real.pi * δ ^ 2 := by
  obtain ⟨δG, hδG, hG⟩ := boundary_curvature_and_volume_bounds.{u}
  obtain ⟨δ₁, hδ₁, hpin⟩ := cusp_sectional_pinching.{u}
  refine ⟨min (min δG δ₁) (1 / 100), lt_min (lt_min hδG hδ₁) (by norm_num), ?_⟩
  intro W g K δ hK hδ0 hδ B
  have hδG' : δ ≤ δG := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₁' : δ ≤ δ₁ := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδc : δ ≤ 1 / 100 := hδ.trans (min_le_right _ _)
  have hpinB := fun i q hq hq98 u w =>
    hpin W g K δ _ (B.collar i) hK hδ0 hδ₁' q hq hq98 u w
  refine ⟨hpinB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i q hq
    exact (B.collar i).height_invFunOn_differential_bounds_of_le_hundredth hδc hq
  · intro i p hp
    refine ⟨?_, ?_, (B.collar i).curvatureRadius_mem_Ico hδc (hpinB i) hp⟩
    · intro r hr
      exact (B.collar i).riemannianBallOf_subset_image_height_lt hδc hp hr
    · intro r hr
      exact B.ballVolume_le_thousand hδc i hp hr
  · intro p hp
    exact B.exists_collar_height_lt_eleven hδc hp
  · exact (hG W g K δ hK hδ0 hδG' B).2
  · intro i x y
    exact B.torus_riemannianEDistOf_le_two_mul hδc i x y
  · intro i
    exact B.torus_area_le_four_pi_mul_sq hδc i

theorem standing_inequality_and_derivative_bounds :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
      (K : ℕ) (δ : ℝ), 2 ≤ K → 0 ≤ δ → δ ≤ δStar → NearlyCuspidalBoundary W g K δ →
      boundaryVolumeCollapsed W g δ → ∀ {A : ℝ → ℝ}, curvatureDerivativesControlled g K A δ →
      ∀ {n : ℝ}, 3 ≤ n → δ * (16 * n ^ 4) ≤ 1 → ∀ p : W.Carrier,
        ENNReal.ofReal (2 * n * Comparison.Volume.firstVolumeScale g p n⁻¹) < CurvatureRadius.curvatureRadius g p ∧
        ∀ {C w : ℝ}, C < n → n⁻¹ ≤ w → w < euclideanThreeUnitBallVolume →
          ∀ k ≤ K, ∀ q ∈ riemannianBallOf g p (C * Comparison.Volume.firstVolumeScale g p w),
            curvatureDerivativeNorm g k q ≤
              boundaryDerivativeConstant A K C w * (Comparison.Volume.firstVolumeScale g p w ^ (k + 2))⁻¹ := by
  obtain ⟨δG, hδG, hG⟩ := boundary_curvature_and_volume_bounds.{u}
  refine ⟨δG, hδG, ?_⟩
  intro W g K δ hK hδ0 hδ B hcoll A hderiv n hn hδn p
  have hstand := ofReal_two_mul_firstVolumeScale_lt_curvatureRadius_of_boundary_data W g hn hδ0
    hδn hcoll (hG W g K δ hK hδ0 hδ B).1 p
  have hn4 : 0 ≤ n ^ 4 := pow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3) hn) 4
  have hδn' : δ * n ^ 4 ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (show n ^ 4 ≤ 16 * n ^ 4 by
        calc n ^ 4 = n ^ 4 * 1 := (mul_one _).symm
          _ ≤ n ^ 4 * 16 := mul_le_mul_of_nonneg_left (by norm_num : (1 : ℝ) ≤ 16) hn4
          _ = 16 * n ^ 4 := mul_comm _ _)
      hδ0).trans hδn
  refine ⟨hstand, ?_⟩
  intro C w hCn hwn hwc
  exact curvatureDerivativeNorm_le_on_firstVolumeScale_ball g hderiv
    (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hn) hδn' hstand hCn hwn hwc

theorem row_counterexample :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K → ∀ (A : ℝ → ℝ)
      (W : ℕ → CompactCarrier.{u}) (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier),
      (∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ n)) →
      (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ n)) →
      (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ n)) →
      ∀ n : ℕ, 3 ≤ n → ∀ p : (W n).Carrier,
        ENNReal.ofReal (2 * n * Comparison.Volume.firstVolumeScale (g n) p (n : ℝ)⁻¹) < CurvatureRadius.curvatureRadius (g n) p ∧
        ∀ {C w : ℝ}, C < n → (n : ℝ)⁻¹ ≤ w → w < euclideanThreeUnitBallVolume →
          ∀ k ≤ K, ∀ q ∈ riemannianBallOf (g n) p (C * Comparison.Volume.firstVolumeScale (g n) p w),
            curvatureDerivativeNorm (g n) k q ≤
              boundaryDerivativeConstant A K C w * (Comparison.Volume.firstVolumeScale (g n) p w ^ (k + 2))⁻¹ := by
  obtain ⟨δS, hδS, h4⟩ := standing_inequality_and_derivative_bounds.{u}
  refine ⟨δS, hδS, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK A W g B hcoll hder n hn p
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  exact h4 (W n) (g n) K _ hK (boundaryCounterexampleRatio_pos hδ₀ hn1).le
    ((boundaryCounterexampleRatio_le δ₀ n).trans hδ₀S) (B n) (hcoll n) (hder n)
    (by exact_mod_cast hn) (boundaryCounterexampleRatio_mul_le δ₀ hn1) p

theorem toReal_curvatureRadius_le_of_le_add_three (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) {p : W.Carrier} {D : ℝ} (hD : 0 ≤ D)
    (hd : distanceToBoundary W g p = ENNReal.ofReal D)
    (hR : CurvatureRadius.curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3) :
    CurvatureRadius.curvatureRadius g p ≠ ⊤ ∧ (CurvatureRadius.curvatureRadius g p).toReal ≤ D + 3 := by
  rw [hd, ← ENNReal.ofReal_add hD (by norm_num)] at hR
  have htop : CurvatureRadius.curvatureRadius g p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR
  refine ⟨htop, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hR
  rwa [ENNReal.toReal_ofReal (by linarith)] at h

theorem two_mul_firstVolumeScale_lt_toReal_of_standing (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) (p : W.Carrier) {n w' : ℝ} (hn : 0 < n)
    (hstand : ENNReal.ofReal (2 * n * Comparison.Volume.firstVolumeScale g p n⁻¹) < CurvatureRadius.curvatureRadius g p)
    (hwn : n⁻¹ ≤ w') (htop : CurvatureRadius.curvatureRadius g p ≠ ⊤) :
    2 * n * Comparison.Volume.firstVolumeScale g p w' < (CurvatureRadius.curvatureRadius g p).toReal := by
  have hle := Comparison.Volume.firstVolumeScale_anti_of_le g p (inv_pos.mpr hn) hwn
  have h0 := Comparison.Volume.firstVolumeScale_nonneg g p n⁻¹
  have hlt := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop).mp hstand
  nlinarith

theorem clauses_of_scale :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (δ : ℝ),
      2 ≤ K → 0 ≤ δ → δ ≤ δStar → NearlyCuspidalBoundary W g K δ →
      boundaryVolumeCollapsed W g δ → ∀ {A : ℝ → ℝ}, curvatureDerivativesControlled g K A δ →
      (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ {n w' : ℝ}, 3 ≤ n → δ * (16 * n ^ 4) ≤ 1 → n⁻¹ ≤ w' →
        w' < euclideanThreeUnitBallVolume →
      ∀ (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p), (∀ p, ρ p ≤ 2 * Comparison.Volume.firstVolumeScale g p w') →
      ∀ p : W.Carrier,
        w' / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g p (ρ p)).toReal / ρ p ^ 3 ∧
        (∀ y ∈ riemannianBallOf (normalizedCenterMetric g (ρ p) (hρ p)) p (n / 4),
          Comparison.SectionalBoundedBelowAt (normalizedCenterMetric g (ρ p) (hρ p)) y
            (-((n / 4) ^ 2)⁻¹)) ∧
        (∀ R, 0 < R → 2 * R + 2 < n → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (normalizedCenterMetric g (ρ p) (hρ p)) p R,
            curvatureDerivativeNorm (normalizedCenterMetric g (ρ p) (hρ p)) k y ≤
              (2 : ℝ) ^ (K + 2) * boundaryDerivativeConstant A K (2 * R + 2) w') ∧
        (0 < distanceToBoundary W g p →
          n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
            (distanceToBoundary W g p).toReal / ρ p) ∧
        (ENNReal.ofReal 10 < distanceToBoundary W g p →
          n / 2 < (distanceToBoundary W g p).toReal / ρ p ∧
          ∀ b : ℝ, b ≤ n / 2 →
            riemannianBallOf g p (b * ρ p) ⊆ W.model.interior W.Carrier) := by
  obtain ⟨δS, hδS, h4⟩ := standing_inequality_and_derivative_bounds.{u}
  obtain ⟨δG, hδG, hG⟩ := boundary_curvature_and_volume_bounds.{u}
  refine ⟨min δS δG, lt_min hδS hδG, ?_⟩
  intro W _ g K δ hK hδ0 hδ B hcoll A hderiv hA n w' hn hδn hwn hwc ρ hρ hρu p
  have hnpos : 0 < n := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hn
  have hstand := (h4 W g K δ hK hδ0 (hδ.trans (min_le_left _ _)) B hcoll hderiv hn hδn p).1
  have hn4 : 0 ≤ n ^ 4 := pow_nonneg hnpos.le 4
  have hδn' : δ * n ^ 4 ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (show n ^ 4 ≤ 16 * n ^ 4 by
        calc n ^ 4 = n ^ 4 * 1 := (mul_one _).symm
          _ ≤ n ^ 4 * 16 := mul_le_mul_of_nonneg_left (by norm_num : (1 : ℝ) ≤ 16) hn4
          _ = 16 * n ^ 4 := mul_comm _ _)
      hδ0).trans hδn
  obtain ⟨hdtop, hR⟩ := (hG W g K δ hK hδ0 (hδ.trans (min_le_right _ _)) B).2 ‹_› p
  have hdeq : distanceToBoundary W g p = ENNReal.ofReal (distanceToBoundary W g p).toReal :=
    (ENNReal.ofReal_toReal hdtop.ne).symm
  have hD0 : 0 ≤ (distanceToBoundary W g p).toReal := ENNReal.toReal_nonneg
  obtain ⟨hRtop, hRD⟩ := toReal_curvatureRadius_le_of_le_add_three W g hD0 hdeq hR
  have h2nu := two_mul_firstVolumeScale_lt_toReal_of_standing W g p hnpos hstand hwn hRtop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (volume_lower_at_modified_scale_of_standing_everywhere W g p (by linarith) hwn (hρ p)
      (hρu p)).2
  · exact normalizedCenterMetric_sectional_of_standing g p hnpos hstand hwn (hρ p) (hρu p)
  · exact normalizedCenterMetric_derivative_bounds_of_standing g p hderiv hA (by linarith) hδn'
      hstand hwn hwc (hρ p) (hρu p)
  · intro hd
    have hD : 0 < (distanceToBoundary W g p).toReal := by
      rw [hdeq] at hd
      exact ENNReal.ofReal_pos.mp hd
    exact mul_div_add_three_lt_distance_div_scale hD hRD h2nu (hρ p) (hρu p)
  · intro hd
    have hD : 10 < (distanceToBoundary W g p).toReal := by
      rw [hdeq] at hd
      exact (ENNReal.ofReal_lt_ofReal_iff'.mp hd).1
    refine ⟨half_lt_distance_div_scale hD hRD h2nu (hρ p) (hρu p), ?_⟩
    intro b hb
    have hst : ENNReal.ofReal (2 * n * Comparison.Volume.firstVolumeScale g p w') < CurvatureRadius.curvatureRadius g p :=
      (ENNReal.ofReal_lt_iff_lt_toReal
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hnpos.le)
          (Comparison.Volume.firstVolumeScale_nonneg g p w')) hRtop).mpr h2nu
    exact riemannianBallOf_scaled_subset_interior W g hd hR hst (hρ p) (hρu p) hb

theorem exists_smooth_firstVolumeScale_between_and_normalizedCenterMetric_bounds :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (δ : ℝ),
      2 ≤ K → 0 ≤ δ → δ ≤ δStar → ∀ B : NearlyCuspidalBoundary W g K δ,
      boundaryVolumeCollapsed W g δ → ∀ {A : ℝ → ℝ}, curvatureDerivativesControlled g K A δ →
      (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ {Λ w n : ℝ}, 0 < Λ → 0 < w → w < euclideanThreeUnitBallVolume / 4 →
        3 ≤ n → 2 * (1 + 2 / Λ) < n → n⁻¹ ≤ w / (2 * (1 + 2 / Λ) ^ 3) →
        δ * (16 * n ^ 4) ≤ 1 →
        1000 * δ ^ 2 < w / (2 * (1 + 2 / Λ) ^ 3) * ((1 / 100) / (2 * (1 + 2 / Λ))) ^ 2 →
        ∃ ρ : W.Carrier → ℝ, ∃ hρ : ∀ p, 0 < ρ p, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ ρ ∧
          (∀ p, Comparison.Volume.firstVolumeScale g p w / 2 ≤ ρ p ∧
            ρ p ≤ 2 * Comparison.Volume.firstVolumeScale g p (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
          (∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y) ∧
          (∀ ε > 0, 1000 * δ ^ 2 < w / (2 * (1 + 2 / Λ) ^ 3) * min (1 / 2) (ε / 4) ^ 2 →
            ∀ (i : Fin B.count) (p : CuspHalfSpace), p.2.val 0 ≤ 96 →
              ρ ((B.collar i).toFun p) < ε) ∧
          ∀ p : W.Carrier,
            w / (2 * (1 + 2 / Λ) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
                (DifferentialGeometry.Geometry.Measure.ballVolume g p (ρ p)).toReal / ρ p ^ 3 ∧
            (∀ y ∈ riemannianBallOf (normalizedCenterMetric g (ρ p) (hρ p)) p (n / 4),
              Comparison.SectionalBoundedBelowAt (normalizedCenterMetric g (ρ p) (hρ p)) y
                (-((n / 4) ^ 2)⁻¹)) ∧
            (∀ R, 0 < R → 2 * R + 2 < n → ∀ k ≤ K,
              ∀ y ∈ riemannianBallOf (normalizedCenterMetric g (ρ p) (hρ p)) p R,
                curvatureDerivativeNorm (normalizedCenterMetric g (ρ p) (hρ p)) k y ≤
                  (2 : ℝ) ^ (K + 2) * boundaryDerivativeConstant A K (2 * R + 2)
                    (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
            (0 < distanceToBoundary W g p →
              n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
                (distanceToBoundary W g p).toReal / ρ p) ∧
            (ENNReal.ofReal 10 < distanceToBoundary W g p →
              n / 2 < (distanceToBoundary W g p).toReal / ρ p ∧
              ∀ b : ℝ, b ≤ n / 2 →
                riemannianBallOf g p (b * ρ p) ⊆ W.model.interior W.Carrier) := by
  obtain ⟨δH, hδH, hH⟩ := exists_smooth_scale_with_small_collar_values.{u}
  obtain ⟨δC, hδC, hC⟩ := clauses_of_scale.{u}
  refine ⟨min δH δC, lt_min hδH hδC, ?_⟩
  intro W _ g K δ hK hδ0 hδ B hcoll A hderiv hA Λ w n hΛ hw hwc hn h2S hnw hδn hδa
  obtain ⟨ρ, hsm, hpos, hbd, hlip, hcol⟩ := hH W g K δ hK hδ0 (hδ.trans (min_le_left _ _)) B
    hcoll hΛ hw hwc hn h2S hnw hδn hδa
  have hS : 1 < 2 * (1 + 2 / Λ) ^ 3 := by
    have h1 : 1 ≤ 1 + 2 / Λ := le_add_of_nonneg_right (div_nonneg (by norm_num) hΛ.le)
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
      (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 2) (one_le_pow₀ (n := 3) h1))
  have hw'c : w / (2 * (1 + 2 / Λ) ^ 3) < euclideanThreeUnitBallVolume :=
    (div_lt_self hw hS).trans (hwc.trans_le
      (div_le_self CurvatureRadius.euclideanThreeUnitBallVolume_pos.le (by norm_num : (1 : ℝ) ≤ 4)))
  refine ⟨ρ, hpos, hsm, hbd, hlip, hcol, ?_⟩
  exact hC W g K δ hK hδ0 (hδ.trans (min_le_right _ _)) B hcoll hderiv hA hn hδn hnw hw'c
    ρ hpos fun p => (hbd p).2

theorem row_eventually :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K → ∀ (A : ℝ → ℝ),
      (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ n)),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ n)) →
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ n)) →
        ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < euclideanThreeUnitBallVolume / 4 →
          ∃ ρ : ∀ n, (W n).Carrier → ℝ,
            (∀ᶠ n : ℕ in atTop, ∃ hρ : ∀ p, 0 < ρ n p,
              ContMDiff (W n).model 𝓘(ℝ, ℝ) ∞ (ρ n) ∧
              (∀ p, Comparison.Volume.firstVolumeScale (g n) p w / 2 ≤ ρ n p ∧
                ρ n p ≤ 2 * Comparison.Volume.firstVolumeScale (g n) p (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
              (∀ x y, ENNReal.ofReal |ρ n x - ρ n y| ≤
                ENNReal.ofReal Λ * riemannianEDistOf (g n) x y) ∧
              ∀ p : (W n).Carrier,
                w / (2 * (1 + 2 / Λ) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
                    (DifferentialGeometry.Geometry.Measure.ballVolume (g n) p (ρ n p)).toReal / ρ n p ^ 3 ∧
                (∀ y ∈ riemannianBallOf (normalizedCenterMetric (g n) (ρ n p) (hρ p)) p
                    ((n : ℝ) / 4),
                  Comparison.SectionalBoundedBelowAt (normalizedCenterMetric (g n) (ρ n p) (hρ p)) y
                    (-(((n : ℝ) / 4) ^ 2)⁻¹)) ∧
                (∀ R : ℝ, 0 < R → 2 * R + 2 < n → ∀ k ≤ K,
                  ∀ y ∈ riemannianBallOf (normalizedCenterMetric (g n) (ρ n p) (hρ p)) p R,
                    curvatureDerivativeNorm (normalizedCenterMetric (g n) (ρ n p) (hρ p)) k y ≤
                      (2 : ℝ) ^ (K + 2) * boundaryDerivativeConstant A K (2 * R + 2)
                        (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
                (0 < distanceToBoundary (W n) (g n) p →
                  n * (distanceToBoundary (W n) (g n) p).toReal /
                      ((distanceToBoundary (W n) (g n) p).toReal + 3) <
                    (distanceToBoundary (W n) (g n) p).toReal / ρ n p) ∧
                (ENNReal.ofReal 10 < distanceToBoundary (W n) (g n) p →
                  (n : ℝ) / 2 < (distanceToBoundary (W n) (g n) p).toReal / ρ n p ∧
                  ∀ b : ℝ, b ≤ (n : ℝ) / 2 →
                    riemannianBallOf (g n) p (b * ρ n p) ⊆
                      (W n).model.interior (W n).Carrier)) ∧
            ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (i : Fin (B n).count) (p : CuspHalfSpace),
              p.2.val 0 ≤ 96 → ρ n (((B n).collar i).toFun p) < ε := by
  obtain ⟨δH, hδH, hH⟩ := eventually_exists_smooth_firstVolumeScale_between.{u}
  obtain ⟨δC, hδC, hC⟩ := clauses_of_scale.{u}
  refine ⟨min δH δC, lt_min hδH hδC, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK A hA W _ g B hcoll hder Λ w hΛ hw hwc
  obtain ⟨ρ, hev, hcol⟩ := hH hδ₀ (hδ₀S.trans (min_le_left _ _)) K hK W g B hcoll hΛ hw hwc
  refine ⟨ρ, ?_, hcol⟩
  have hS : 1 < 2 * (1 + 2 / Λ) ^ 3 := by
    have h1 : 1 ≤ 1 + 2 / Λ := le_add_of_nonneg_right (div_nonneg (by norm_num) hΛ.le)
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
      (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 2) (one_le_pow₀ (n := 3) h1))
  have hw'c : w / (2 * (1 + 2 / Λ) ^ 3) < euclideanThreeUnitBallVolume :=
    (div_lt_self hw hS).trans (hwc.trans_le
      (div_le_self CurvatureRadius.euclideanThreeUnitBallVolume_pos.le (by norm_num : (1 : ℝ) ≤ 4)))
  filter_upwards [hev, eventually_boundaryCounterexampleRatio_tail hδ₀ hΛ hw] with n hn htail
  obtain ⟨hsm, hpos, hbd, hlip⟩ := hn
  obtain ⟨h3, -, hnw, hδ0, hδn, -⟩ := htail
  refine ⟨hpos, hsm, hbd, hlip, ?_⟩
  exact hC (W n) (g n) K _ hK hδ0
    ((boundaryCounterexampleRatio_le δ₀ n).trans (hδ₀S.trans (min_le_right _ _))) (B n)
    (hcoll n) (hder n) hA h3 hδn hnw hw'c (ρ n) hpos fun p => (hbd p).2

theorem zeroBall_bounds_of_scale :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
      (K : ℕ) (δ : ℝ), 2 ≤ K → 0 ≤ δ → δ ≤ δStar → ∀ B : NearlyCuspidalBoundary W g K δ,
      boundaryVolumeCollapsed W g δ →
      ∀ {n w' : ℝ}, 3 ≤ n → δ * (16 * n ^ 4) ≤ 1 → n⁻¹ ≤ w' →
      ∀ ρ : W.Carrier → ℝ, (∀ p, 0 < ρ p) → (∀ p, ρ p ≤ 2 * Comparison.Volume.firstVolumeScale g p w') →
      ∀ (i : Fin B.count) (q : CuspHalfSpace), q.2.val 0 ≤ 98 →
      ∀ (z : W.Carrier) {R₀ V : ℝ}, (B.collar i).toFun q ∈ riemannianBallOf g z R₀ →
        R₀ ≤ V * ρ z → V < n →
        CurvatureRadius.curvatureRadius g z < 3 ∧ ρ z < 3 / n ∧ R₀ < 3 * V / n := by
  obtain ⟨δG, hδG, hG⟩ := boundary_curvature_and_volume_bounds.{u}
  obtain ⟨δ₁, hδ₁, hpin⟩ := cusp_sectional_pinching.{u}
  refine ⟨min δG δ₁, lt_min hδG hδ₁, ?_⟩
  intro W g K δ hK hδ0 hδ B hcoll n w' hn hδn hwn ρ hρ hρu i q hq z R₀ V hx hR₀ hVn
  have hnpos : 0 < n := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hn
  have hstand := ofReal_two_mul_firstVolumeScale_lt_curvatureRadius_of_boundary_data W g hn hδ0
    hδn hcoll (hG W g K δ hK hδ0 (hδ.trans (min_le_left _ _)) B).1 z
  have hle := Comparison.Volume.firstVolumeScale_anti_of_le g z (inv_pos.mpr hnpos) hwn
  have hscale : ENNReal.ofReal (n * ρ z) < CurvatureRadius.curvatureRadius g z := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans_lt hstand
    have h1 : ρ z ≤ 2 * Comparison.Volume.firstVolumeScale g z n⁻¹ :=
      (hρu z).trans (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2))
    have h2 : n * (2 * Comparison.Volume.firstVolumeScale g z n⁻¹) = 2 * n * Comparison.Volume.firstVolumeScale g z n⁻¹ := by
      ring
    exact (mul_le_mul_of_nonneg_left h1 hnpos.le).trans (le_of_eq h2)
  have hqd : q ∈ cuspDomain := lt_of_le_of_lt hq (by norm_num [cuspDepth])
  obtain ⟨v, w, hgram⟩ := exists_carrier_gram_pos W g ((B.collar i).toFun q)
  exact zeroBall_small_of_negative_plane g hx hR₀ (hρ z) hVn hscale v w hgram
    (hpin W g K δ _ (B.collar i) hK hδ0 (hδ.trans (min_le_right _ _)) q hqd hq v w).2

end DifferentialGeometry.Geometry.Collapse
end

section
open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem curvatureRadius_mem_Icc_one_thirteen_of_distanceToBoundary_le_ten :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (δ : ℝ), 2 ≤ K → 0 ≤ δ →
      δ ≤ δStar → NearlyCuspidalBoundary W g K δ → ∀ p,
        distanceToBoundary W g p ≤ ENNReal.ofReal 10 →
          1 ≤ Curvature.CurvatureRadius.curvatureRadius g p ∧ Curvature.CurvatureRadius.curvatureRadius g p ≤ ENNReal.ofReal 13 := by
  obtain ⟨δS, hδS, h1⟩ := collar_pinching_and_volume_bounds.{u}
  refine ⟨δS, hδS, ?_⟩
  intro W hW g K δ hK hδ0 hδ B p hp
  obtain ⟨-, -, hball, hloc, hc, -, -⟩ := h1 W g K δ hK hδ0 hδ B
  obtain ⟨i, x, z₁, hz0, hz11, hpx⟩ := hloc p hp
  have hz : (x, halfSpaceOneLift z₁).2.val 0 ≤ 96 := by
    change max z₁ 0 ≤ 96
    exact max_le (by linarith) (by norm_num)
  have hR1 := (hball i (x, halfSpaceOneLift z₁) hz).2.2.1
  rw [hpx] at hR1
  refine ⟨hR1, ((hc hW p).2).trans ?_⟩
  calc distanceToBoundary W g p + ENNReal.ofReal 3
      ≤ ENNReal.ofReal 10 + ENNReal.ofReal 3 := add_le_add hp le_rfl
    _ = ENNReal.ofReal 13 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

theorem eventually_two_mul_firstVolumeScale_lt_curvatureRadius :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K → ∀ (A : ℝ → ℝ)
      (W : ℕ → CompactCarrier.{u}) (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier),
      (∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ n)) →
      (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ n)) →
      (∀ n, Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ n)) →
      ∀ᶠ n : ℕ in atTop, ∀ p : (W n).Carrier,
        ENNReal.ofReal (2 * n * Comparison.Volume.firstVolumeScale (g n) p (n : ℝ)⁻¹) <
          Curvature.CurvatureRadius.curvatureRadius (g n) p := by
  obtain ⟨δS, hδS, h4⟩ := row_counterexample.{u}
  refine ⟨δS, hδS, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK A W g B hcoll hder
  filter_upwards [eventually_ge_atTop 3] with n hn p
  exact (h4 hδ₀ hδ₀S K hK A W g B hcoll hder n hn p).1

theorem eventually_scaled_ball_subset_interior_of_distanceToBoundary_gt_ten :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K → ∀ (A : ℝ → ℝ),
      (∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier),
        (∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ n)) →
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ n)) →
        (∀ n, Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ n)) →
        ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 4 → ∀ b : ℝ,
          ∃ ρ : ∀ n, (W n).Carrier → ℝ, ∀ᶠ n : ℕ in atTop, (∀ p, 0 < ρ n p) ∧
            ∀ p : (W n).Carrier, ENNReal.ofReal 10 < distanceToBoundary (W n) (g n) p →
              riemannianBallOf (g n) p (b * ρ n p) ⊆ (W n).model.interior (W n).Carrier := by
  obtain ⟨δS, hδS, h6⟩ := row_eventually.{u}
  refine ⟨δS, hδS, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK A hA W _ g B hcoll hder Λ w hΛ hw hwc b
  obtain ⟨ρ, hev, -⟩ := h6 hδ₀ hδ₀S K hK A hA W g B hcoll hder hΛ hw hwc
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * b)
  refine ⟨ρ, (hev.and (eventually_ge_atTop N)).mono ?_⟩
  intro n hn
  obtain ⟨hρn, -, -, -, hD⟩ := hn.1
  refine ⟨hρn, fun p hp => ((hD p).2.2.2.2 hp).2 b ?_⟩
  have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn.2
  linarith only [hN, hn']

theorem zeroBall_radius_lt_hundredth :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
      (K : ℕ) (δ : ℝ), 2 ≤ K → 0 ≤ δ → δ ≤ δStar → ∀ B : NearlyCuspidalBoundary W g K δ,
      boundaryVolumeCollapsed W g δ →
      ∀ {n w' : ℝ}, 3 ≤ n → δ * (16 * n ^ 4) ≤ 1 → n⁻¹ ≤ w' →
      ∀ ρ : W.Carrier → ℝ, (∀ p, 0 < ρ p) → (∀ p, ρ p ≤ 2 * Comparison.Volume.firstVolumeScale g p w') →
      ∀ (i : Fin B.count) (q : CuspHalfSpace), q.2.val 0 ≤ 98 →
      ∀ (z : W.Carrier) {R₀ V : ℝ}, 0 ≤ V → 300 * V < n →
        (B.collar i).toFun q ∈ riemannianBallOf g z R₀ → R₀ ≤ V * ρ z → R₀ < 1 / 100 := by
  obtain ⟨δS, hδS, h5⟩ := zeroBall_bounds_of_scale.{u}
  refine ⟨δS, hδS, ?_⟩
  intro W g K δ hK hδ0 hδ B hcoll n w' hn hδn hwn ρ hρ hρu i q hq z R₀ V hV hVn hx hR₀
  have hnpos : 0 < n := by linarith
  have hVn' : V < n := by linarith
  have h := (h5 W g K δ hK hδ0 hδ B hcoll hn hδn hwn ρ hρ hρu i q hq z hx hR₀ hVn').2.2
  have h3 : 3 * V / n ≤ 1 / 100 := by
    rw [div_le_iff₀ hnpos]
    linarith
  linarith

end DifferentialGeometry.Geometry.Collapse
end
