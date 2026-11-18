module

public import DifferentialGeometry.Analysis.Order.Monotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaSeedReducedVolumeWide
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.HsmallSeedScale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.RecordsCoarsen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.ProfileAlign

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem localKappaWideScaledSupply_clamp {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr : ℝ → ℝ}
    (h : LocalKappaWideScaledSupply F δ α nr) :
    LocalKappaWideScaledSupply F δ α (fun s => nr (max s 0)) := by
  intro A L hA hL
  obtain ⟨κ, hκ, hK⟩ := h A L hA hL
  refine ⟨κ, hκ, ?_⟩
  intro n H t p r hr hacc hsmall hvol hscale x hx ρ' hlow hup hball
  have hmax : max (t : ℝ) 0 = t := max_eq_left t.2.1
  exact hK n t p r hr hacc hsmall hvol (by simpa only [hmax] using hscale) x hx ρ'
    (by simpa only [hmax] using hlow) hup hball

theorem hsmallSeed_of_wideScaledSupply (ε C1 C2 : ℝ) (P : OrientedThreeStage.{u}) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {A : ℝ}, 0 < A →
      CollarWindowSupply.{u} q → ModelConstraintsSupply q εProf.{u} →
      q.modelAccuracy ≤ ε₀ →
      ∀ records : CutoffRecords F q, CanonicalWindowsSupply records →
      AntitoneOn q.delta (Ici 0) → AntitoneOn q.neckRadius (Ici 0) →
      HistoryCanonicalSupply F q.neckRadius ε C1 C2 →
      LocalKappaWideScaledSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius →
      ∃ κ' : ℝ, 0 < κ' ∧ ∃ T : ℝ, 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) →
          2 * r ^ 2 < (t : ℝ) →
          hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
          ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
            (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
          ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
            (H.activeStage_mono haT) p,
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
            (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) → q.neckRadius v ≤ r →
          ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
            (A * r),
          ∀ ρ' : ℝ, 0 < ρ' → ρ' < q.neckRadius v / 100 → ρ' < r / 100 →
            H.isParabolicallyRmControlledBall v x ρ' →
            ENNReal.ofReal (κ' * ρ' ^ 3) ≤
              ballVolume (H.stageMetric (H.activeStage v) v) x ρ' := by
  obtain ⟨N, hN, hdeg⟩ := DifferentialGeometry.RicciFlow.LongTime.exists_uniform_stageDegreeBound.{u} P
  obtain ⟨ε₀, hε₀, hE⟩ := hsmall_of_wide_window_late_seedScale.{u}
    (4 * StandardCap.transitionEnd + 6) le_rfl ε C1 C2 N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro g F q A hA hP3 hprof hq records hwin hδanti hρanti hcanon hwide
  have hD : 4 * StandardCap.transitionEnd + 6 ≤ q.modelRadius :=
    four_transitionEnd_le_modelRadius hP3
  have hS7 := largerBallAccuracySupply_diagonal q hδanti
  obtain ⟨c, c', hc, hc', hHI, hlow⟩ := history_hamiltonIvey_and_scalar_lower_bound_of_records records
  have hcomp := invSq_le_scalar_of_hamiltonIvey (nr := q.neckRadius) (M := q.neckRadius 0)
    (q.neckRadius_pos 0 le_rfl) (fun s hs => hρanti (Set.mem_Ici.mpr le_rfl) hs hs) hc hc' hHI hlow
  obtain ⟨T₀, hcan⟩ := hcan_late_of_canonicalSupply hρanti hcanon hcomp
  obtain ⟨κ, hκ, hW⟩ := wideWindowScaled_of_wideScaled hS7
    (localKappaWideScaledSupply_clamp hwide) hA
  obtain ⟨κ', hκ', T, hT, hK⟩ := hE (nr := fun s => q.neckRadius (max s 0))
    (M := q.neckRadius 0) hA hκ (DifferentialGeometry.Analysis.Order.antitoneOn_max_zero_le hρanti) hW
    (hcapS_restrict_of_records records hwin hq hprof.2.1 hD)
    ⟨T₀, by
      intro n H v v' hT0 hv'v w s hs hsnr hvs hcont
      have hmax : max (v : ℝ) 0 = v := max_eq_left v.2.1
      exact hcan n v v' hT0 hv'v w s hs (by simpa only [hmax] using hsnr) hvs hcont⟩
    (hdeg F)
  refine ⟨κ', hκ', T, hT, ?_⟩
  intro n H t p r hTt hr hsm hvol aSeed haT hclock seedTrace v hav hvt hv hnrv x hx ρ' hρ' hρnr hρr
    hball
  have hmax : max (v : ℝ) 0 = v := max_eq_left v.2.1
  exact hK n t p r hTt hr hsm hvol aSeed haT hclock seedTrace v hav hvt hv
    (by simpa only [hmax] using hnrv) x hx ρ' hρ' (by simpa only [hmax] using hρnr) hρr hball

def epsilon0ScaleSeed (ε C1 C2 : ℝ) (P : OrientedThreeStage.{u}) : ℝ :=
  (hsmallSeed_of_wideScaledSupply.{u} ε C1 C2 P).choose

theorem epsilon0ScaleSeed_pos (ε C1 C2 : ℝ) (P : OrientedThreeStage.{u}) :
    0 < epsilon0ScaleSeed ε C1 C2 P :=
  (hsmallSeed_of_wideScaledSupply.{u} ε C1 C2 P).choose_spec.1

end DifferentialGeometry.RicciFlow.LongTime
