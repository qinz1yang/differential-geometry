module

public import DifferentialGeometry.Analysis.Estimates.ScaleArithmetic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialWitnessCeilingBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelLocalCanonicalCutoffSupplyFromWindowEstimates

public section


set_option autoImplicit false

noncomputable section
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6CoarseC_eq p6FineEta p6FineEta_pos p6FineEta_le)


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime (coarseSpatialWitnessCeiling one_le_coarseSpatialWitnessCeiling coarseCanonicalConstant_le_coarseSpatialWitnessCeiling)

theorem localGap_of_canonical_cutoff {η₁ : ℝ} (hη : 0 < η₁) (hη' : η₁ < 1 / 11) :
    0 < DifferentialGeometry.RicciFlow.LongTime.spatialWitnessTimeCeiling.{u} η₁ ∧ 1 ≤ DifferentialGeometry.RicciFlow.LongTime.spatialWitnessCeiling.{u} η₁ ∧ ∀ Ctime₀ : ℝ≥0,
    ∃ (Cb Rn ζ δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ),
      (∀ n, 0 < Cb n ∧ Cb n ≤ 1 / ((n : ℝ) + 1) ^ 2) ∧
      (∀ n, 0 < ζ n ∧ ζ n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n, 0 < δ₀ n ∧ δ₀ n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ Rn n) ∧ (∀ n : ℕ, n + 2 ≤ m₀ n) ∧
    ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
      {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
      {C1₁ C2₁ : ℝ} {Ctime₁ : ℝ≥0},
      DifferentialGeometry.RicciFlow.LongTime.spatialWitnessCeiling.{u} η₁ ≤ C1₁ → DifferentialGeometry.RicciFlow.LongTime.spatialWitnessCeiling.{u} η₁ ≤ C2₁ →
        DifferentialGeometry.RicciFlow.LongTime.spatialWitnessTimeCeiling.{u} η₁ ≤ Ctime₁ →
    (AntitoneOn q.neckRadius (Ici 0)) →
    (Tendsto q.delta atTop (𝓝 0)) →
    ∀ (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q),
    (∀ (D ε : ℝ) (m : ℕ), 0 < ε → ∃ T : ℝ, ∀ k, ∃ p : Surgery.Topology.CutoffParameters,
      p.delta = q.delta ∧ p.neckRadius = q.neckRadius ∧ p.fixed = q.fixed ∧
      p.recenterConstant = q.recenterConstant ∧ D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ε ∧
      m ≤ p.modelOrder ∧ ∃ rs : ∀ i : Fin (F.tower.history k).eventCount,
        T ≤ (F.tower.history k).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (F.tower.history k).toHistory i p,
      (∀ i hi b, DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow ((rs i hi).static b)) ∧
      ∀ i hi, (rs i hi).nominalRadius = (records k i).nominalRadius ∧
        (rs i hi).delta = (records k i).delta ∧
        (rs i hi).order = (records k i).order ∧
        (∀ α, HEq ((rs i hi).neck α) ((records k i).neck α)) ∧
        (∀ b, ((rs i hi).static b).neck.scale = ((records k i).static b).neck.scale) ∧
        ∀ (b) (z : Topology.Manifold.ThreeBall),
          ((rs i hi).static b).inclusion (((rs i hi).static b).witness.cap z) =
            ((records k i).static b).inclusion (((records k i).static b).witness.cap z)) →
    (DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime₀) →
    ∀ {a₀ : ℝ}, 0 < a₀ →
    (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
    ∃ Tmin : ℕ → ℝ, ∀ {T₀ Qt : ℕ → ℝ}, (∀ n, Tmin n ≤ T₀ n) →
    windowNoncollapsingTransfer F q ε C1 C2 Ctime a₀ T₀ Qt η₁ C1₁ C2₁ Ctime₁ →
    eventSlabNoncollapsing F q ε C1 C2 Ctime a₀ T₀ Qt η₁ C1₁ C2₁ Ctime₁ →
    windowMetricComparison F q ε C1 C2 Ctime a₀ T₀ Qt Cb η₁ C1₁ C2₁ Ctime₁ →
    LongTime.LocalCanonicalCutoffSupply.localCanonicalCutoffSupplyWithSpatialCeilings F q η₁ C1₁ C2₁ Ctime₁ ε C1 C2 Ctime T₀ Qt := by
  obtain ⟨hCtHN, hCs, hG9⟩ := Surgery.Topology.RetainedCoreHistory.spatialWitnessCeiling_spec.{u} hη hη'
  generalize DifferentialGeometry.RicciFlow.LongTime.spatialWitnessTimeCeiling.{u} η₁ = CtHN at hCtHN hG9 ⊢
  generalize DifferentialGeometry.RicciFlow.LongTime.spatialWitnessCeiling.{u} η₁ = Cs at hCs hG9 ⊢
  refine ⟨hCtHN, hCs, fun Ctime₀ => ?_⟩
  obtain ⟨Cb, Rn, ζ, δ₀, m₀, hCbb, hζb, hδb, hRnb, hm₀b, hmain⟩ := hG9 Ctime₀
  refine ⟨Cb, Rn, ζ, δ₀, m₀, hCbb, hζb, hδb, hRnb, hm₀b, ?_⟩
  intro P g F q ε C1 C2 Ctime C1₁ C2₁ Ctime₁ hC1 hC2 hCt hanti hδq records hP5L hTD a₀ ha₀ hHI
  refine ⟨Classical.choose (LongTime.diagonalPack_nom (H := F.tower.history) records Cb Rn ζ δ₀ m₀
    hCbb (fun n => (hζb n).1) (fun n => (hδb n).1) ha₀ (fun _ => 0) hP5L hδq hanti),
    fun {T₀ Qt} hT₀' hJ11F8 hJ15F8 hOpenF8J => ?_⟩
  obtain ⟨Phi, hPhi, hphi⟩ :=
    Surgery.Topology.exists_admissiblePinchingFunction_phiAlmostNonnegative_of_fixedHamiltonIveyRegion.{u}
      (a₀ := 1) one_pos
  intro A hA ind Ho Tno pTo r hr hlate htime hsmallo hvolo c hc K Kh Tn pT aSeed haT hclock h1
    hsm hT₀l seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hroomT hradii
    hQρ hroom hball hdistσ hfin hlt
  obtain ⟨hK, hJ16, hdistQ, hclosGF⟩ :=
    hOpenF8J A hA ind Tno pTo r hr hlate htime hsmallo hvolo aSeed haT hclock h1 hsm
    hT₀l    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hroomT hradii hQρ
    hroom hball hdistσ hfin hlt
  obtain ⟨p, recordsK, hcan, hδo, hacco, hrado, hordo, -, hJ8, -, -, -⟩ :=
    Classical.choose_spec (LongTime.diagonalPack_nom (H := F.tower.history) records
      Cb Rn ζ δ₀ m₀ hCbb
      (fun n => (hζb n).1) (fun n => (hδb n).1) ha₀ (fun _ => 0) hP5L hδq hanti) T₀ hT₀' ind
  have hδ : ∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
      q.delta ((Ho n).time i.succ) ≤ 1 / ((n : ℝ) + 1) :=
    fun n i hi => (hδo n i hi).trans (hδb n).2
  have hacc : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) :=
    fun n => (hacco n).trans (hζb n).2
  have hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius := fun n => (hRnb n).trans (hrado n)
  have hord : ∀ n : ℕ, n + 2 ≤ (p n).modelOrder := fun n => (hm₀b n).trans (hordo n)
  have hJ6' := hK p recordsK hcan hδ hacc hrad hord hJ8
  have hJ6 : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) *
      max (((n : ℝ) + 1) / c n) (max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹) ≤
      ((recordsK n i hi).static b).neck.scale := fun n i hi b =>
    (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_trans (by have := hc n; positivity) (le_max_left _ _))).trans (hJ6' n i hi b)
  have hQs : ∀ n : ℕ, 0 < c n * max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹ :=
    fun n => mul_pos (hc n) (lt_of_lt_of_le (by have := hc n; positivity) (le_max_left _ _))
  have hbirthK : ∀ n i hi b, c n * max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹ ≤
      Cb n * (((Ho n).recordsKRescale (hc n) (recordsK n) i hi).static b).neck.scale := by
    intro n i hi b
    have h := (Ho n).hscaleK_rescale (hc n) (recordsK n) (hJ6' n) i hi b
    refine DifferentialGeometry.Analysis.le_mul_of_inv_le_of_mul_le (hCbb n).1 (le_max_right ((n : ℝ) + 1) _) (hQs n).le ?_
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (le_trans zero_le_one (le_trans (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        (le_max_left _ _)))).trans h
  have hCWS := hmain hC1 hC2 hCt (K := K) (Tn := fun n => (Tn n : ℝ)) σ y hfin
    (fun n => hsT n) (Q := fun n => c n * max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹)
    (T₀ := fun n => max 1 (T₀ n / c n)) (p := fun n => (p n).rescale (c n) (hc n))
    (pF := fun n => q.rescale (c n) (hc n))
    (recordsK := fun n => (Ho n).recordsKRescale (hc n) (recordsK n))
    (fun n i => (records (ind n) i).rescale (c n) (hc n)) (a₀ := fun n => a₀ / c n)
    (fun n => (Ho n).inFixedHamiltonIveyRegion_rescale (hc n) (hHI (ind n)))
    (fun n => (Ho n).hcanK_rescale (hc n) (recordsK n) (hcan n))
    (fun n => (Ho n).hδF_rescale (hc n) (hδo n)) hacco hrado hordo hQs
    (fun n => (Ho n).eventSlabsDerivT_rescale (hc n)
      (DifferentialGeometry.RicciFlow.LongTime.incoming_slab_derivative_bound_of_time_derivative_supply hTD le_rfl hanti (fun t ht => q.neckRadius_pos t ht)
        ind (fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹)
        (fun n => (Tno n : ℝ)) (fun _ => le_max_right _ _) n))
    (fun n hK => (Ho n).derivativeBoundBefore_finalSlab_min_rescale (hc n)
      (tK := (Tno n : ℝ))
      (fun hK' => DifferentialGeometry.RicciFlow.LongTime.finalSlabDerivT_of_supply hTD le_rfl (ind n)
        (fun _ ht0 htK => DifferentialGeometry.Analysis.Order.inv_sq_le_of_antitoneOn hanti
          (fun t ht => q.neckRadius_pos t ht) (le_max_right _ _) ht0 htK.le) hK') hK)
    hbirthK (fun n => (Ho n).hbirthA_rescale (hc n) (recordsK n) (hJ8 n)) hsel
  obtain ⟨κd, hκd, hvolO⟩ :=
    hJ11F8 A hA ind Tno pTo r hr hlate htime hsmallo hvolo aSeed haT hclock h1 hsm
    hT₀l    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hroomT hradii hQρ
    hroom hball hdistσ hfin hlt
    p recordsK hcan hδ hacc hrad hord hJ8 hJ6
  obtain ⟨κ, ρV, hκ, hρV, hκR, hκRF⟩ :=
    hJ15F8 A hA ind Tno pTo r hr hlate htime hsmallo hvolo aSeed haT hclock h1 hsm
    hT₀l    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hroomT hradii hQρ
    hroom hball hdistσ hfin hlt
    p recordsK hcan hδ hacc hrad hord hJ8 hJ6
  have hpin : ∀ n (τ' : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt τ').Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (0 + τ') x :=
    fun n => (Ho n).toHistory.hpin_rescale (hc n) (records (ind n)) ha₀ (hHI (ind n))
  have hpinL : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon), v ≤ σ n → (σ n : ℝ) - T / R n ≤ v →
      ∀ x : ((Kh n).stageAt v).Carrier, ∃ a : ℝ, 1 ≤ a ∧
        Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage v) v) a x := by
    intro T hT
    filter_upwards [hwin T hT] with n hn
    intro v _ hv x
    exact ⟨0 + (v : ℝ), by linarith [h1 n], hpin n v x⟩
  have hR1 : ∀ n, 1 ≤ R n := fun n => by
    have := hRr n
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hRr1 : Tendsto (fun n => R n * (fun _ : ℕ => (1 : ℝ)) n ^ 2) atTop atTop := by
    simp only [one_pow, mul_one]
    exact tendsto_atTop_mono hRr (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlateR : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, 1 ≤ R n * ((σ n : ℝ) - T / R n) := by
    intro T hT
    filter_upwards [hwin T hT] with n hn
    have ha1 : (1 : ℝ) ≤ (σ n : ℝ) - T / R n := (h1 n).trans hn
    calc (1 : ℝ) ≤ R n * 1 := by linarith [hR1 n]
      _ ≤ R n * ((σ n : ℝ) - T / R n) := mul_le_mul_of_nonneg_left ha1 (by linarith [hR1 n])
  have hclosG := hclosG_of_firstExit Kh Tn aSeed σ haT hsT has pT seedTrace y R L hRpos
    (fun _ => 1) hL hsm hclock hRr1 hwin hlateR le_rfl hpin hJ16
  refine ⟨Ctime₀, Phi, fun n => c n * max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹,
    fun n => max 1 (T₀ n / c n), fun n => (p n).rescale (c n) (hc n),
    fun n => q.rescale (c n) (hc n), fun n => (Ho n).recordsKRescale (hc n) (recordsK n),
    fun n => a₀ / c n, ⟨fun n i => (records (ind n) i).rescale (c n) (hc n)⟩, hPhi,
    fun n => (Ho n).inFixedHamiltonIveyRegion_rescale (hc n) (hHI (ind n)),
    fun n => (Ho n).hcanK_rescale (hc n) (recordsK n) (hcan n),
    fun n => (Ho n).hδF_rescale (hc n) (hδ n), hacc, hrad, hord,
    fun n => (Ho n).hscaleK_rescale (hc n) (recordsK n) (hJ6 n),
    Eventually.of_forall fun n => (Ho n).hbirthA_rescale (hc n) (recordsK n) (hJ8 n),
    fun n i => (Ho n).toHistory.phiAlmostNonnegative_rescale hphi (hc n) (records (ind n)) ha₀
      (hHI (ind n)) (le_max_left _ _) i,
    fun n hK => (Ho n).phiAlmostNonnegative_finalSlab_rescale hphi (hc n) (records (ind n))
      ha₀ (hHI (ind n)) (le_max_left _ _) hK,
    fun n => (Ho n).eventSlabsDerivT_rescale (hc n)
      (DifferentialGeometry.RicciFlow.LongTime.incoming_slab_derivative_bound_of_time_derivative_supply hTD le_rfl hanti (fun t ht => q.neckRadius_pos t ht)
        ind (fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹)
        (fun n => (Tno n : ℝ)) (fun _ => le_max_right _ _) n),
    fun n hK => (Ho n).derivativeBoundBefore_finalSlab_min_rescale (hc n)
      (tK := (Tno n : ℝ))
      (fun hK' => DifferentialGeometry.RicciFlow.LongTime.finalSlabDerivT_of_supply hTD le_rfl (ind n)
        (fun _ ht0 htK => DifferentialGeometry.Analysis.Order.inv_sq_le_of_antitoneOn hanti
          (fun t ht => q.neckRadius_pos t ht) (le_max_right _ _) ht0 htK.le) hK') hK,
    fun n => max_le (h1 n) (by rw [div_le_iff₀ (hc n)]; linarith [hT₀l n]),
    hCWS, ⟨κd, hκd, LongTime.hvolK_of_orig (Ho := Ho) (c := c) hc σ y R hRpos hvolO⟩,
    ⟨1, one_pos, hpinL⟩, hdistQ, ⟨κ, ρV, hκ, hρV, hκR, hκRF⟩, hclosG, hclosGF⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
