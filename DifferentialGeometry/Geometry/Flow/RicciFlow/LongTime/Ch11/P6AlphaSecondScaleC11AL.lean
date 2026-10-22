import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SelectionRetainedP6R2

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)

namespace ObservedHistory

theorem hgood_mono_C11AL (H : ObservedHistory.{u}) {eps C1 C2 : ℝ} {Ctime : ℝ≥0}
    (aSeed T σ : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ T) (hsT : σ ≤ T) (has : aSeed ≤ σ)
    {p : (H.stageAt T).Carrier}
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) p)
    (y : (H.stageAt σ).Carrier) {R L L' : ℝ} (hR : 0 ≤ R) (hL' : 0 ≤ L') (hLL : L' ≤ L)
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        4 * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L' ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L' / Real.sqrt R) →
        4 * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z := by
  intro v hav hvs hv z hz hRz
  have hsq : L' ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hL' hLL 2
  have htime : (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) :=
    le_trans (sub_le_sub_left (div_le_div_of_nonneg_right hsq hR) _) hv
  refine hgood v hav hvs htime z (hz.trans ?_) hRz
  exact add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hLL (Real.sqrt_nonneg R)))

theorem secondScale_time_C11AL {R q L T K σ s v : ℝ} (hR : 0 < R) (hRq : R ≤ q)
    (hTK : T + max K 0 ≤ L ^ 2) (hs : σ - T / R ≤ s) (hv : s - K / q ≤ v) :
    σ - L ^ 2 / R ≤ v := by
  have hq : 0 < q := hR.trans_le hRq
  have hKq : K / q ≤ max K 0 / R :=
    (div_le_div_of_nonneg_right (le_max_left K 0) hq.le).trans
      (div_le_div_of_nonneg_left (le_max_right K 0) hR hRq)
  have hsum : T / R + max K 0 / R ≤ L ^ 2 / R := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hTK hR.le
  linarith

theorem secondScale_margin_C11AL {R q L K : ℝ} (hR : 0 < R) (hRq : R ≤ q)
    (hKL : 2 * max K 0 ≤ L) :
    ENNReal.ofReal (L / 2 / Real.sqrt R) + ENNReal.ofReal (K / Real.sqrt q) ≤
      ENNReal.ofReal (L / Real.sqrt R) := by
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hsq : Real.sqrt R ≤ Real.sqrt q := Real.sqrt_le_sqrt hRq
  have hK0 : 0 ≤ max K 0 := le_max_right K 0
  have hL0 : 0 ≤ L := le_trans (by positivity) hKL
  have h1 : K / Real.sqrt q ≤ max K 0 / Real.sqrt R :=
    (div_le_div_of_nonneg_right (le_max_left K 0) (Real.sqrt_nonneg q)).trans
      (div_le_div_of_nonneg_left hK0 hsR hsq)
  calc ENNReal.ofReal (L / 2 / Real.sqrt R) + ENNReal.ofReal (K / Real.sqrt q)
      ≤ ENNReal.ofReal (L / 2 / Real.sqrt R) + ENNReal.ofReal (max K 0 / Real.sqrt R) :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal h1)
    _ = ENNReal.ofReal (L / 2 / Real.sqrt R + max K 0 / Real.sqrt R) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (L / Real.sqrt R) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hsR.le
        linarith

theorem secondScale_threshold_C11AL {R q η S : ℝ} (hη : 0 < η) (hR : 0 ≤ R)
    (hq : max 1 (4 / η) * R ≤ q) (hS : η * q ≤ S) : 4 * R ≤ S := by
  have h1 : 4 / η * R ≤ q := (mul_le_mul_of_nonneg_right (le_max_right _ _) hR).trans hq
  have h2 : η * (4 / η * R) ≤ η * q := mul_le_mul_of_nonneg_left h1 hη.le
  have h3 : η * (4 / η * R) = 4 * R := by field_simp
  linarith

theorem hgood_secondScale_C11AL (Kh : ℕ → ObservedHistory.{u})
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
        4 * R n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
        (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z) :
    ∀ T K η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∀ q : ℝ, max 1 (4 / η) * R n ≤ q →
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
        (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z := by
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
    secondScale_time_C11AL hRn hRq hTK hsT' hvK
  refine hgood n v hav (hvs.trans hsσ) htime z ?_ (secondScale_threshold_C11AL hη hRn.le hq hRz)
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
        exact add_le_add le_rfl (secondScale_margin_C11AL hRn hRq hKL)

theorem hgood_secondScale_of_selection_C11AL {Kh : ℕ → ObservedHistory.{u}}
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
      ∀ T K η : ℝ, 0 < η → ∀ᶠ n in atTop,
        ∀ qh : ℝ, max 1 (4 / η) * R n ≤ qh →
        ∀ (s : Icc (0 : ℝ) (Kh n).horizon) (has' : aSeed n ≤ s) (hsσ : s ≤ σ n)
          (xs : ((Kh n).stageAt s).Carrier),
          (σ n : ℝ) - T / R n ≤ (s : ℝ) →
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage s) s)
              ((seedTrace n).point ((Kh n).activeStage s) ((Kh n).activeStage_mono has')
                ((Kh n).activeStage_mono (hsσ.trans (hsT n)))) xs ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
        ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ s),
          (s : ℝ) - K / qh ≤ (v : ℝ) →
        ∀ z : ((Kh n).stageAt v).Carrier,
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
              ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
                ((Kh n).activeStage_mono ((hvs.trans hsσ).trans (hsT n)))) z ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage s) s)
                ((seedTrace n).point ((Kh n).activeStage s) ((Kh n).activeStage_mono has')
                  ((Kh n).activeStage_mono (hsσ.trans (hsT n)))) xs +
              ENNReal.ofReal (K / Real.sqrt qh) →
          η * qh ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
          (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z := by
  obtain ⟨σ, y, R, hsT, has, L, ⟨-, hRpos, -, -, hL, hsel, hgood, -⟩, -⟩ :=
    selection_of_bad_sequence_retained_P6R2 q hC1 hC2 hCtime hanti hcanonical hderivative Tn pT
      r A hr hA aSeed haT haSeed seedTrace x hx hR hbad hdiv
  exact ⟨σ, y, R, hsT, has, L, hsel, hL,
    hgood_secondScale_C11AL Kh Tn aSeed σ haT hsT has pT seedTrace y R L hRpos hL hgood⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
