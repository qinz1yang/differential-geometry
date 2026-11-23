module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.HdistCondAnySeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SecondScaleSelection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ShallowContracts
public import DifferentialGeometry.Analysis.Order.ENNRealMargin

@[expose] public section
section x_descaf_design_110_05

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Neck (SpatialCanonicalWitness)

namespace ObservedHistory

theorem selection_of_bad_sequence_retained_half {Kh : ℕ → ObservedHistory.{u}}
    (q : ℕ → CutoffParameters)
    {eps C1 C2 C1' C2' : ℝ} (hC1 : C1 ≤ C1') (hC2 : C2 ≤ C2')
    {Ctime Ctime' : ℝ≥0} (hCtime : Ctime ≤ Ctime')
    (hanti : ∀ n, AntitoneOn (q n).neckRadius (Ici 0))
    (hcanonical : ∀ n (v : Icc (0 : ℝ) (Kh n).horizon) (z : ((Kh n).stageAt v).Carrier),
      ((q n).neckRadius v ^ 2)⁻¹ < metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
      ∃ W : SpatialCanonicalWitness ((Kh n).stageMetric ((Kh n).activeStage v) v) eps C1 C2 z,
        W.capTubeHasNeckChart eps)
    (hderivative : ∀ n (v : Icc (0 : ℝ) (Kh n).horizon) (z : ((Kh n).stageAt v).Carrier),
      (Kh n).time ((Kh n).activeStage v) < (v : ℝ) → (v : ℝ) < (Kh n).horizon →
      ((q n).neckRadius v ^ 2)⁻¹ < metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
      |derivWithin (fun t => metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) t) z)
        (Iic (v : ℝ)) v| ≤
        Ctime * metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z ^ 2)
    (Tn : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (r : ℕ → ℝ) (A : ℝ) (hr : ∀ n, 0 < r n) (hA : 0 < A)
    (aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (haSeed : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (x : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (hx : ∀ n, x n ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n))
      (pT n) (A * r n))
    (hR : ∀ n, 0 < metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n)) (x n))
    (hbad : ∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' (Tn n) (x n))
    (hdiv : Tendsto (fun n => metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (Tn n))
      (Tn n)) (x n) * r n ^ 2) atTop atTop) :
    ∃ (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier)
      (R : ℕ → ℝ) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n) (L : ℕ → ℝ),
      ((∀ n, R n = metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)) ∧
      (∀ n, 0 < R n) ∧
      (∀ n, metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n)) (x n) ≤
        R n) ∧
      (∀ n, R n ≤ ((q n).neckRadius (Tn n) ^ 2)⁻¹) ∧
      Tendsto L atTop atTop ∧
      (∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' (σ n) (y n)) ∧
      (∀ n, ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
        ∀ z : ((Kh n).stageAt v).Carrier,
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
              ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
                ((Kh n).activeStage_mono (hvs.trans (hsT n)))) z ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)) →
          4 * R n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
          (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z) ∧
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n) ∧
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) - T / R n) ∧
      Tendsto (fun n => R n * ((σ n : ℝ) - ((Tn n : ℝ) - r n ^ 2 / 2))) atTop atTop ∧
      Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop) ∧
      (∀ n, L n = Real.sqrt (metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (Tn n))
        (Tn n)) (x n) * r n ^ 2) / 8) ∧
      (∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) - L n ^ 2 / R n) ∧
      (∀ n, y n ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
        ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
          ((Kh n).activeStage_mono (hsT n))) ((A + 1) * r n)) := by
  obtain ⟨σ, y, R, hsT, has, L, ⟨hRdef, hQ, hRQ, hQρ, hL, hsel, hgood, hwin, hwin', htend, h200⟩,
    hLdef, hroom, hball⟩ :=
    selection_of_bad_sequence_retained q hC1 hC2 hCtime hanti hcanonical hderivative Tn pT r A
      hr hA aSeed haT haSeed seedTrace x hx hR hbad hdiv
  have hL0 : ∀ n, 0 ≤ L n := fun n => by
    rw [hLdef n]
    positivity
  have hRpos : ∀ n, 0 < R n := hQ
  refine ⟨σ, y, R, hsT, has, fun n => L n / 2,
    ⟨hRdef, hQ, hRQ, hQρ, hL.atTop_div_const (by norm_num), hsel, fun n => ?_, hwin, hwin', htend,
      h200⟩, fun n => ?_, fun n => ?_, hball⟩
  · exact hgood_mono (Kh n) (aSeed n) (Tn n) (σ n) (haT n) (hsT n) (has n) (seedTrace n)
      (y n) (hRpos n).le (div_nonneg (hL0 n) zero_le_two) (half_le_self (hL0 n)) (hgood n)
  · change L n / 2 = _
    rw [hLdef n]
    ring
  · have hsq : (L n / 2) ^ 2 ≤ L n ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (hL0 n) zero_le_two) (half_le_self (hL0 n)) 2
    have hdiv' : (L n / 2) ^ 2 / R n ≤ L n ^ 2 / R n := div_le_div_of_nonneg_right hsq (hRpos n).le
    change (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) - (L n / 2) ^ 2 / R n
    linarith [hroom n]

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end x_descaf_design_110_05

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

section CgSlot

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

theorem secondScale_thresholdCg {Cg R q η S : ℝ} (hη : 0 < η) (hR : 0 ≤ R)
    (hq : max 1 (Cg / η) * R ≤ q) (hS : η * q ≤ S) : Cg * R ≤ S := by
  have h1 : Cg / η * R ≤ q := (mul_le_mul_of_nonneg_right (le_max_right _ _) hR).trans hq
  have h2 : η * (Cg / η * R) ≤ η * q := mul_le_mul_of_nonneg_left h1 hη.le
  have h3 : η * (Cg / η * R) = Cg * R := by field_simp
  linarith

variable {Kh : ℕ → ObservedHistory.{u}} {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon}
  {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
  {pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier}
  {seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
    ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n)}
  {y : ∀ n, ((Kh n).stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ} {Ctime : ℝ≥0}

theorem hgood_secondScaleCg (Cg : ℝ) (hR : ∀ n, 0 < R n) (hL : Tendsto L atTop atTop)
    (hgood : HgoodCg Cg Kh Tn aSeed σ haT hsT has pT seedTrace y R L eps C1 C2 Ctime) :
    SecondScaleCg Cg Kh Tn aSeed σ haT hsT has pT seedTrace y R L eps C1 C2 Ctime := by
  intro T K η hη
  filter_upwards [hL.eventually_ge_atTop (max (max 1 (T + max K 0)) (2 * max K 0))] with n hLn
  intro q hq s has' hsσ x hsT' hx v hav hvs hvK z hz hRz
  have hRn := hR n
  have hRq : R n ≤ q :=
    le_trans (le_mul_of_one_le_left hRn.le (le_max_left _ _)) hq
  have hL1 : 1 ≤ L n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLn
  have hTK : T + max K 0 ≤ L n ^ 2 := by
    have h1 : T + max K 0 ≤ L n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLn
    nlinarith
  have hKL : 2 * max K 0 ≤ L n := le_trans (le_max_right _ _) hLn
  have htime : (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) :=
    secondScale_time hRn hRq hTK hsT' hvK
  refine hgood n v hav (hvs.trans hsσ) htime z ?_ (secondScale_thresholdCg hη hRn.le hq hRz)
  calc riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
        ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
          ((Kh n).activeStage_mono ((hvs.trans hsσ).trans (hsT n)))) z
      ≤ (riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
            ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
              ((Kh n).activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / 2 / Real.sqrt (R n))) + ENNReal.ofReal (K / Real.sqrt q) :=
        hz.trans (add_le_add hx le_rfl)
    _ ≤ riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
          ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
            ((Kh n).activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / Real.sqrt (R n)) := by
        rw [add_assoc]
        exact add_le_add le_rfl (secondScale_margin hRn hRq hKL)

theorem secondScaleCg_eight (hR : ∀ n, 0 < R n) (hL : Tendsto L atTop atTop)
    (h : HgoodCg 8 Kh Tn aSeed σ haT hsT has pT seedTrace y R L eps C1 C2 Ctime) :
    SecondScaleCg 8 Kh Tn aSeed σ haT hsT has pT seedTrace y R L eps C1 C2 Ctime :=
  hgood_secondScaleCg 8 hR hL h

theorem SecondScaleCg.mono {Cg Cg' : ℝ} (hCg : Cg ≤ Cg') (hR : ∀ n, 0 ≤ R n)
    (h : SecondScaleCg Cg Kh Tn aSeed σ haT hsT has pT seedTrace y R L eps C1 C2 Ctime) :
    SecondScaleCg Cg' Kh Tn aSeed σ haT hsT has pT seedTrace y R L eps C1 C2 Ctime := by
  intro T K η hη
  filter_upwards [h T K η hη] with n hn
  intro q hq
  exact hn q (le_trans (mul_le_mul_of_nonneg_right
    (max_le_max le_rfl (div_le_div_of_nonneg_right hCg hη.le)) (hR n)) hq)

theorem secondScaleCg_eight_of_four (hR : ∀ n, 0 < R n) (hL : Tendsto L atTop atTop)
    (h : HgoodCg 4 Kh Tn aSeed σ haT hsT has pT seedTrace y R L eps C1 C2 Ctime) :
    SecondScaleCg 8 Kh Tn aSeed σ haT hsT has pT seedTrace y R L eps C1 C2 Ctime :=
  secondScaleCg_eight hR hL (hgoodCg_eight_of_four (fun n => (hR n).le) h)

end CgSlot

section Cg8Literal

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

theorem hasSpatialCanonicalTimeControl_of_secondScale_eight_mul_scalar (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hL : Tendsto L atTop atTop) {eps C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
      (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Kh n).stageAt v).Carrier,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        8 * R n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
        (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z) :
    ∀ T K η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∀ q : ℝ, max 1 (8 / η) * R n ≤ q →
      ∀ (s : Icc (0 : ℝ) (Kh n).horizon) (has' : aSeed n ≤ s) (hsσ : s ≤ σ n)
        (x : ((Kh n).stageAt s).Carrier),
        (σ n : ℝ) - T / R n ≤ (s : ℝ) →
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage s) s)
            ((seedTrace n).point ((Kh n).activeStage s) ((Kh n).activeStage_mono has')
              ((Kh n).activeStage_mono (hsσ.trans (hsT n)))) x ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ s),
        (s : ℝ) - K / q ≤ (v : ℝ) →
      ∀ z : ((Kh n).stageAt v).Carrier,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono ((hvs.trans hsσ).trans (hsT n)))) z ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage s) s)
              ((seedTrace n).point ((Kh n).activeStage s) ((Kh n).activeStage_mono has')
                ((Kh n).activeStage_mono (hsσ.trans (hsT n)))) x +
            ENNReal.ofReal (K / Real.sqrt q) →
        η * q ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
        (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z :=
  hgood_secondScaleCg (Kh := Kh) (Tn := Tn) (aSeed := aSeed) (σ := σ) (haT := haT)
    (hsT := hsT) (has := has) (pT := pT) (seedTrace := seedTrace) (y := y) (R := R) (L := L)
    (eps := eps) (C1 := C1) (C2 := C2) (Ctime := Ctime) 8 hR hL hgood

end Cg8Literal

section Consumer

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Neck (SpatialCanonicalWitness)

theorem hgood_secondScale_Cg8_of_selection {Kh : ℕ → ObservedHistory.{u}}
    (q : ℕ → CutoffParameters)
    {eps C1 C2 C1' C2' : ℝ} (hC1 : C1 ≤ C1') (hC2 : C2 ≤ C2')
    {Ctime Ctime' : ℝ≥0} (hCtime : Ctime ≤ Ctime')
    (hanti : ∀ n, AntitoneOn (q n).neckRadius (Ici 0))
    (hcanonical : ∀ n (v : Icc (0 : ℝ) (Kh n).horizon) (z : ((Kh n).stageAt v).Carrier),
      ((q n).neckRadius v ^ 2)⁻¹ < metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
      ∃ W : SpatialCanonicalWitness ((Kh n).stageMetric ((Kh n).activeStage v) v) eps C1 C2 z,
        W.capTubeHasNeckChart eps)
    (hderivative : ∀ n (v : Icc (0 : ℝ) (Kh n).horizon) (z : ((Kh n).stageAt v).Carrier),
      (Kh n).time ((Kh n).activeStage v) < (v : ℝ) → (v : ℝ) < (Kh n).horizon →
      ((q n).neckRadius v ^ 2)⁻¹ < metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
      |derivWithin (fun t => metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) t) z)
        (Iic (v : ℝ)) v| ≤
        Ctime * metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z ^ 2)
    (Tn : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (r : ℕ → ℝ) (A : ℝ) (hr : ∀ n, 0 < r n) (hA : 0 < A)
    (aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (haSeed : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (x : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (hx : ∀ n, x n ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n))
      (pT n) (A * r n))
    (hR : ∀ n, 0 < metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n)) (x n))
    (hbad : ∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' (Tn n) (x n))
    (hdiv : Tendsto (fun n => metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (Tn n))
      (Tn n)) (x n) * r n ^ 2) atTop atTop) :
    ∃ (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier)
      (R : ℕ → ℝ) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n) (L : ℕ → ℝ),
      (∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' (σ n) (y n)) ∧
      Tendsto L atTop atTop ∧
      HgoodCg 8 Kh Tn aSeed σ haT hsT has pT seedTrace y R L eps C1' C2' Ctime' ∧
      SecondScaleCg 8 Kh Tn aSeed σ haT hsT has pT seedTrace y R L eps C1' C2' Ctime' := by
  obtain ⟨σ, y, R, hsT, has, L, ⟨-, hRpos, -, -, hL, hsel, hgood, -⟩, -⟩ :=
    selection_of_bad_sequence_retained_half q hC1 hC2 hCtime hanti hcanonical hderivative Tn
      pT r A hr hA aSeed haT haSeed seedTrace x hx hR hbad hdiv
  have h4 : HgoodCg 4 Kh Tn aSeed σ haT hsT has pT seedTrace y R L eps C1' C2' Ctime' :=
    hgood
  have h8 := hgoodCg_eight_of_four (fun n => (hRpos n).le) h4
  exact ⟨σ, y, R, hsT, has, L, hsel, hL, h8, secondScaleCg_eight hRpos hL h8⟩

end Consumer

section SliceWire

open Set Function Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open Perelman.CanonicalNeighborhood

variable {Kh : ℕ → ObservedHistory.{u}} {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon}
  {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
  {pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier}
  {seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
    ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n)}
  {y : ∀ n, ((Kh n).stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ} {Ctime : ℝ≥0}

theorem sliceLocalization_of_hdistC {Lp Ls : ℕ → ℝ} (hR : ∀ᶠ n in atTop, 0 < R n)
    (hLp : Tendsto Lp atTop atTop) (hgap : ∀ c : ℝ, ∀ᶠ n in atTop, Lp n + c ≤ Ls n)
    (hdistC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvs) x,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (Lp n / Real.sqrt (R n))) :
    SliceLocalization Kh Tn aSeed σ haT hsT has pT seedTrace y R Ls := by
  intro Dd hDd φ hφ σ' hσ' Dw hDw T K hT hK htr
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hT0 : 0 < T := by linarith
  filter_upwards [hdistC φ hφ Dw T K hDw hT0 hK htr, hφt.eventually hR,
    hφt.eventually (hLp.eventually_ge_atTop 0), hφt.eventually (hgap Dd)]
    with n hn hRn hLpn hgapn
  intro x₁ hx₁ v hav hvt hv tr₁ w hw
  have hvT : (σ n : ℝ) - T / R n ≤ v := by
    have h1 : -σ' / R n ≤ T / R n := div_le_div_of_nonneg_right hT.le (le_of_lt hRn)
    have h2 : -σ' / R n = -(σ' / R n) := neg_div _ _
    rw [hv]
    linarith
  exact Analysis.Order.forall_of_forall_two_mul_scale hLpn hDd.le (Real.sqrt_nonneg _) hgapn
    (riemannianEDistOf_triangle _ _ _ _) (hn x₁ hx₁ v hav hvt hvT tr₁) hw.le

theorem sliceLocalization_of_hdistC_half (hR : ∀ᶠ n in atTop, 0 < R n)
    (hL : Tendsto L atTop atTop)
    (hdistC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvs) x,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n))) :
    SliceLocalization Kh Tn aSeed σ haT hsT has pT seedTrace y R (fun n => L n / 2) := by
  refine sliceLocalization_of_hdistC (Lp := fun n => L n / 4) hR
    (hL.atTop_div_const (by norm_num)) (fun c => ?_) hdistC
  filter_upwards [hL.eventually_ge_atTop (4 * c)] with n hn
  show L n / 4 + c ≤ L n / 2
  linarith

theorem hgood_slice_of_localization {Cg : ℝ} {Ls : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (hL : Tendsto L atTop atTop) (hLs : ∀ n, Ls n ≤ L n)
    (hloc : SliceLocalization Kh Tn aSeed σ haT hsT has pT seedTrace y R Ls)
    (hgood : HgoodCg Cg Kh Tn aSeed σ haT hsT has pT seedTrace y R L eps C1 C2 Ctime) :
    ∀ Dd : ℝ, 0 < Dd → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ σ' : ℝ, σ' < 0 → ∀ Dw : ℝ, 0 < Dw → ∀ T K : ℝ, -σ' < T → 0 ≤ K →
      (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * Dw / Real.sqrt (R n))
        (T / R n) (K * R n)) →
      ∀ᶠ n in map φ atTop,
      ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ v : Icc (0 : ℝ) (Kh n).horizon, aSeed n ≤ v → ∀ hvt : v ≤ σ n,
        (v : ℝ) = σ n + σ' / R n →
      ∀ tr₁ : BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvt) x₁,
      ∀ w : ((Kh n).stageAt v).Carrier,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            (tr₁.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) w <
          ENNReal.ofReal (Dd / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) w →
        (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime v w := by
  intro Dd hDd φ hφ σ' hσ' Dw hDw T K hT hK htr
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  filter_upwards [hloc Dd hDd φ hφ σ' hσ' Dw hDw T K hT hK htr,
    hφt.eventually (hL.eventually_ge_atTop (max T 1))] with n hn hLn
  intro x₁ hx₁ v hav hvt hv tr₁ w hw hCg
  have hRn := hR n
  have hL1 : 1 ≤ L n := le_trans (le_max_right _ _) hLn
  have hTL : T ≤ L n ^ 2 := by
    have h1 : T ≤ L n := le_trans (le_max_left _ _) hLn
    nlinarith
  have htime : (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) := by
    have h1 : T / R n ≤ L n ^ 2 / R n := div_le_div_of_nonneg_right hTL hRn.le
    have h2 : -σ' / R n ≤ T / R n := div_le_div_of_nonneg_right hT.le hRn.le
    have h3 : -σ' / R n = -(σ' / R n) := neg_div _ _
    rw [hv]
    linarith
  have hdist := (hn x₁ hx₁ v hav hvt hv tr₁ w hw).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (hLs n) (Real.sqrt_nonneg _))))
  exact hgood n v hav hvt htime w hdist hCg

end SliceWire

end ObservedHistory

section ProducerWire

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

theorem sliceInput1_of_tracedCond :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (K : ℕ → RetainedCoreHistory.{u}) (j : ∀ n, Fin (K n).eventCount) (t : ℕ → ℝ)
      (_hjt : ∀ n, (K n).time (j n).castSucc < t n) (_htj : ∀ n, t n < (K n).time (j n).succ),
    let Kh : ℕ → ObservedHistory.{u} := fun n => (K n).toHistory
    ∀ (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier)
      (R r L : ℕ → ℝ) (Tn aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
      (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
      (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
      (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
        ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n)),
      (∀ n, (σ n : ℝ) ≤ t n) →
      (∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ)) → (∀ n, 2 * r n ^ 2 < (Tn n : ℝ)) →
      (∀ᶠ n in atTop, 0 < R n) → Tendsto L atTop atTop →
      (∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) (r n)) →
      (∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2) →
      Tendsto (fun n => R n * r n ^ 2) atTop atTop →
      ∀ {a₀ : ℝ}, 0 ≤ a₀ →
      (∀ n (τ' : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt τ').Carrier),
        InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (a₀ + τ') x) →
    ∀ (q : ℕ → CutoffParameters) (T₀ : ℕ → ℝ)
      (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        GeometricCutoffRecord (K n).toHistory i (q n)),
      (∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
        ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n, (q n).modelAccuracy ≤ ε₀) → (∀ n, 2 ≤ (q n).modelOrder) →
      (∀ n, StandardCap.transitionEnd + 10 < (q n).modelRadius) →
      (∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
        ∀ (i : Fin (K n).eventCount) (_hij : i.val < (j n).val) (hi : T₀ n ≤ (K n).time i.succ) b,
          (σ n : ℝ) - T / R n < (K n).time i.succ →
          2 * max (3 / (r n / 100) ^ 2) (C * R n) < ((recordsK n i hi).static b).neck.scale) →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - T / R n) →
    ObservedHistory.SliceLocalization Kh Tn aSeed σ haT hsT has pT seedTrace y R
      (fun n => L n / 2) := by
  obtain ⟨ε₀, hε₀, hprod⟩ := hdistC_of_traced_anySeed.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro K j t hjt htj Kh σ y R r L Tn aSeed haT hsT has pT seedTrace hσt hhalf htime hR hL hsmall
    hclock hRr a₀ ha₀ hpin q T₀ recordsK hcanK hacc hm hDm hsepWK hT₀
  refine ObservedHistory.sliceLocalization_of_hdistC_half hR hL ?_
  intro φ hφ D T Kc hD hT hKc htr
  exact hprod K j t hjt htj σ y R r (fun n => L n / 4) Tn aSeed haT hsT has pT seedTrace hσt hhalf
    htime hR (hL.atTop_div_const (by norm_num)) hsmall hclock hRr ha₀ hpin q T₀ recordsK hcanK
    hacc hm hDm hsepWK hT₀ φ hφ D T Kc hD hT hKc htr

end ProducerWire

end DifferentialGeometry.RicciFlow.Surgery.Topology
