module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Covering
public import DifferentialGeometry.Analysis.Asymptotics.ExponentialBounds
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarComparison
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarStatementG
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.StandingSequence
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
public import DifferentialGeometry.Geometry.Comparison.Volume.ModelVolumeBounds
public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem ballVolume_toReal_mul_cube_le_exp_half_of_distanceToBoundary (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) (q : W.Carrier) {s R : ℝ} (hs : 0 < s)
    (hsR : s ≤ R) (hdepth : ENNReal.ofReal R < distanceToBoundary W g q)
    (hsec : ∀ y ∈ riemannianBallOf g q R, SectionalBoundedBelowAt g y (-((4 * R) ^ 2)⁻¹)) :
    (ballVolume g q R).toReal * s ^ 3 ≤ Real.exp (1 / 2) * R ^ 3 * (ballVolume g q s).toReal := by
  have hR : 0 < R := hs.trans_le hsR
  set κ : ℝ := ((4 * R) ^ 2)⁻¹ with hκdef
  have hκ : 0 ≤ κ := inv_nonneg.mpr (sq_nonneg _)
  have hBG := localBishopGromov_real_cross_of_distanceToBoundary W g q hκ hs hsR hdepth hsec
  have hVs : euclideanUnitBallVolume 3 * s ^ 3 ≤ modelVolume (-κ) 3 s :=
    sectionalThree_euclidean_le_model hκ hs.le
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
  have hX : 0 ≤ (ballVolume g q R).toReal := ENNReal.toReal_nonneg
  have hY : 0 ≤ (ballVolume g q s).toReal := ENNReal.toReal_nonneg
  have key : euclideanUnitBallVolume 3 * ((ballVolume g q R).toReal * s ^ 3) ≤
      euclideanUnitBallVolume 3 * (Real.exp (1 / 2) * R ^ 3 * (ballVolume g q s).toReal) := by
    calc euclideanUnitBallVolume 3 * ((ballVolume g q R).toReal * s ^ 3)
        = (ballVolume g q R).toReal * (euclideanUnitBallVolume 3 * s ^ 3) := by ring
      _ ≤ (ballVolume g q R).toReal * modelVolume (-κ) 3 s :=
          mul_le_mul_of_nonneg_left hVs hX
      _ ≤ modelVolume (-κ) 3 R * (ballVolume g q s).toReal := hBG
      _ ≤ (euclideanUnitBallVolume 3 * R ^ 3 * Real.exp (1 / 2)) * (ballVolume g q s).toReal :=
          mul_le_mul_of_nonneg_right hVR hY
      _ = euclideanUnitBallVolume 3 * (Real.exp (1 / 2) * R ^ 3 * (ballVolume g q s).toReal) := by
          ring
  exact le_of_mul_le_mul_left key hc

theorem NearlyCuspidalBoundary.firstVolumeScale_sub_le {W : CompactCarrier.{u}}
    [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000)
    (hcoll : boundaryVolumeCollapsed W g δ)
    (hnear : ∀ p, distanceToBoundary W g p ≤ ENNReal.ofReal 10 →
      1 ≤ curvatureRadius g p ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
        ballVolume g p a ≤ ENNReal.ofReal (1000 * δ ^ 2 * a))
    (hfar : ∀ p, curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3)
    {Λ w n : ℝ} (hΛ : 0 < Λ) (hw : 0 < w) (hwc : w < euclideanThreeUnitBallVolume / 4)
    (hn : 3 ≤ n) (hnS : 2 * (1 + 2 / Λ) < n) (hnw : n⁻¹ ≤ w / (2 * (1 + 2 / Λ) ^ 3))
    (hδn : δ * (16 * n ^ 4) ≤ 1)
    (hδa : 1000 * δ ^ 2 < w / (2 * (1 + 2 / Λ) ^ 3) * ((1 / 100) / (2 * (1 + 2 / Λ))) ^ 2)
    (p q : W.Carrier) :
    firstVolumeScale g p w - Λ / 2 * (riemannianEDistOf g p q).toReal ≤
      firstVolumeScale g q (w / (2 * (1 + 2 / Λ) ^ 3)) := by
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
  set l := firstVolumeScale g p w
  set u := firstVolumeScale g q w'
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
  have hVSl : w * l ^ 3 ≤ (ballVolume g q (S * l)).toReal := by
    rw [← hVl]
    exact ENNReal.toReal_mono (ballVolume_ne_top g q _) (MeasureTheory.measure_mono hincl1)
  have hstand :=
    ofReal_two_mul_firstVolumeScale_lt_curvatureRadius_of_boundary_data W g hn hδ0 hδn hcoll
      hnear p
  have hn0 : 0 < n := by linarith only [hn]
  have hlr : l ≤ firstVolumeScale g p n⁻¹ :=
    firstVolumeScale_anti_of_le g p (inv_pos.mpr hn0) (hnw.trans hw'w.le)
  have h4 : 4 * (S * l) ≤ 2 * n * firstVolumeScale g p n⁻¹ := by
    linarith only [mul_lt_mul_of_pos_right hnS hl,
      mul_le_mul_of_nonneg_left hlr (mul_nonneg two_pos.le hn0.le)]
  have hR4 : ENNReal.ofReal (4 * (S * l)) < curvatureRadius g p :=
    (ENNReal.ofReal_le_ofReal h4).trans_lt hstand
  have hfinal : ∀ C : ℝ, C < 2 →
      (ballVolume g q (S * l)).toReal * u ^ 3 ≤ C * (S * l) ^ 3 * (ballVolume g q u).toReal →
        False := by
    intro C hC h
    rw [hVu] at h
    have h1 : w * l ^ 3 * u ^ 3 ≤ (ballVolume g q (S * l)).toReal * u ^ 3 :=
      mul_le_mul_of_nonneg_right hVSl (by positivity)
    have hP : 0 < S ^ 3 * l ^ 3 * u ^ 3 * w' := by positivity
    have h2 : 2 * (S ^ 3 * l ^ 3 * u ^ 3 * w') ≤ C * (S ^ 3 * l ^ 3 * u ^ 3 * w') := by
      calc 2 * (S ^ 3 * l ^ 3 * u ^ 3 * w') = w * l ^ 3 * u ^ 3 := by rw [hw2]; ring
        _ ≤ (ballVolume g q (S * l)).toReal * u ^ 3 := h1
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
    have hsec := sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius g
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
    have hrw' : firstVolumeScale g p w' < a :=
      firstVolumeScale_lt_of_ballVolume_le_linear g p ha hw' (hvolp a ha ha1) hδa
    have hlw' : l ≤ firstVolumeScale g p w' := firstVolumeScale_anti_of_le g p hw' hw'w.le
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
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ballVolume_ne_top g q u)) hQ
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
        ∀ p q : W.Carrier, firstVolumeScale g p w - Λ / 2 * (riemannianEDistOf g p q).toReal ≤
          firstVolumeScale g q (w / (2 * (1 + 2 / Λ) ^ 3)) := by
  obtain ⟨δG, hδG, hG⟩ := boundary_curvature_and_volume_bounds.{u}
  refine ⟨min δG (1 / 1000), lt_min hδG (by norm_num), ?_⟩
  intro W _ g K δ hK hδ0 hδ B hcoll Λ w n hΛ hw hwc hn hnS hnw hδn hδa p q
  obtain ⟨hnear, hfar⟩ := hG W g K δ hK hδ0 (hδ.trans (min_le_left _ _)) B
  exact B.firstVolumeScale_sub_le hδ0 (hδ.trans (min_le_right _ _)) hcoll hnear
    (fun p => (hfar ‹_› p).2) hΛ hw hwc hn hnS hnw hδn hδa p q

end DifferentialGeometry.Geometry.Collapse
