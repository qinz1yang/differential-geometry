import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DistanceDistortion
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6SLTLocalProdP6SP
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsePrefix.Basic

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem ObservedHistory.stay_slab_of_top_P6SP {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (H : ObservedHistory.{u}) {Tn aSeed σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn)
    (hsT : σ ≤ Tn) (has : aSeed ≤ σ) {pT : (H.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (y : (H.stageAt σ).Carrier) {R L Lc : ℝ} (hR : 0 < R)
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
        Cg * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (j : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ j.castSucc)
    (h2 : j.castSucc ≤ H.activeStage Tn) (x : (H.stage j.castSucc).Carrier)
    {τ v M ℓ K : ℝ} (hτ1 : H.time j.castSucc < τ) (hτv : τ ≤ v) (hv2 : v < H.time j.succ)
    (haτ : (aSeed : ℝ) ≤ τ) (hvσ : v ≤ σ) (hLτ : (σ : ℝ) - L ^ 2 / R ≤ τ)
    (hM : 0 < M) (hCgM : Cg * R ≤ M) (hC2 : 1 ≤ C2')
    (hxv : (H.event j).incoming.flow.scalar v x ≤ M)
    (hbud : (Ctime' : ℝ) * M * (v - τ) ≤ 1 / 2)
    (hℓ : 0 < ℓ) (hℓM : ℓ ^ 2 * (2 * C2' * (2 * M)) ≤ 1) (hℓr : ℓ ≤ r / 50)
    (hKℓ : K * ℓ ^ 2 ≤ 1) (hKr : 1 / r ^ 2 ≤ K)
    (hKC : 2 * Real.sqrt 3 * (2 * C2' / 2 + max (2 * C2') (2 * Real.exp 4)) * (2 * M) ≤ K)
    (hMτ : 1 ≤ 2 * M * τ)
    (hLc : Lc / Real.sqrt R + ℓ ≤ L / Real.sqrt R) (hLc0 : 0 ≤ Lc)
    (hmargin : riemannianEDistOf ((H.event j).incoming.flow.base.metric v)
        (seedTrace.point j.castSucc h1 h2) x + ENNReal.ofReal ((8 / ℓ) * (v - τ)) <
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / Real.sqrt R))
    (s : Icc (0 : ℝ) H.horizon) (hs : (s : ℝ) ∈ Icc τ v) (hav : aSeed ≤ s) (hvs : s ≤ σ)
    (x' : (H.stageAt s).Carrier) (hx' : HEq x' x) :
    riemannianEDistOf (H.stageMetric (H.activeStage s) s)
        (seedTrace.point (H.activeStage s) (H.activeStage_mono hav)
          (H.activeStage_mono (hvs.trans hsT))) x' ≤
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y +
        ENNReal.ofReal (L / Real.sqrt R) := by
  have hd := H.hdistL_of_witness haT hsT has hsmall hclock seedTrace ha₀ hpin y hR hgood j
    h1 h2 x hτ1 hτv hv2 haτ hvσ hLτ hM hCgM hC2 hxv hbud hℓ hℓM hℓr hKℓ hKr hKC hMτ hLc hLc0
    hmargin s hs
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have h3 : ENNReal.ofReal ((8 / ℓ) * (v - s)) ≤ ENNReal.ofReal ((8 / ℓ) * (v - τ)) :=
    ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (by linarith [hs.1]) (div_nonneg (by norm_num) hℓ.le))
  have h4 : ENNReal.ofReal (Lc / Real.sqrt R) ≤ ENNReal.ofReal (L / Real.sqrt R) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hinc : riemannianEDistOf ((H.event j).incoming.flow.base.metric s)
      (seedTrace.point j.castSucc h1 h2) x ≤
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (L / Real.sqrt R) :=
    calc _ ≤ _ := hd
      _ ≤ riemannianEDistOf ((H.event j).incoming.flow.base.metric v)
            (seedTrace.point j.castSucc h1 h2) x + ENNReal.ofReal ((8 / ℓ) * (v - τ)) :=
          add_le_add le_rfl h3
      _ ≤ _ := hmargin.le
      _ ≤ _ := add_le_add le_rfl h4
  have hact : H.activeStage s = j.castSucc :=
    H.activeStage_eq_of_slab j s (hτ1.le.trans hs.1) (hs.2.trans_lt hv2)
  have hsd := DifferentialGeometry.RicciFlow.Surgery.Topology.trace_point_heq_of_index_eq seedTrace hact (H.activeStage_mono hav)
    (H.activeStage_mono (hvs.trans hsT)) h1 h2
  exact (edist_stage_eq j hact s _ x' _ x hsd hx').trans_le hinc

theorem ObservedHistory.slabDeriv_prefix_of_slab_top_P6SP {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {Cg : ℝ} (K : RetainedCoreHistory.{u}) (k : Fin (K.eventCount + 1))
    {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn)
    (has : aSeed ≤ σ) {pT : (K.toHistory.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt t).Carrier),
      InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage t) t)
        (a₀ + t) x)
    (y : (K.toHistory.stageAt σ).Carrier) {R L Lc : ℝ} (hR : 0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (i : Fin (K.prefixAt k).eventCount)
    (h1 : K.toHistory.activeStage aSeed ≤ (Fin.castLE (Nat.le_of_lt_succ k.isLt) i).castSucc)
    (h2 : (Fin.castLE (Nat.le_of_lt_succ k.isLt) i).castSucc ≤ K.toHistory.activeStage Tn)
    (x : ((K.prefixAt k).toHistory.stage i.castSucc).Carrier)
    {τ v M ℓ Kc : ℝ} (hτ1 : (K.prefixAt k).time i.castSucc < τ) (hτv : τ ≤ v)
    (hv2 : v < (K.prefixAt k).time i.succ)
    (haτ : (aSeed : ℝ) ≤ τ) (hvσ : v ≤ σ) (hLτ : (σ : ℝ) - L ^ 2 / R ≤ τ)
    (hM : 0 < M) (hCgM : Cg * R ≤ M) (hC2 : 1 ≤ C2')
    (hxv : ((K.prefixAt k).toHistory.event i).incoming.flow.scalar v x ≤ M)
    (hbud : (Ctime' : ℝ) * M * (v - τ) ≤ 1 / 2)
    (hℓ : 0 < ℓ) (hℓM : ℓ ^ 2 * (2 * C2' * (2 * M)) ≤ 1) (hℓr : ℓ ≤ r / 50)
    (hKℓ : Kc * ℓ ^ 2 ≤ 1) (hKr : 1 / r ^ 2 ≤ Kc)
    (hKC : 2 * Real.sqrt 3 * (2 * C2' / 2 + max (2 * C2') (2 * Real.exp 4)) * (2 * M) ≤ Kc)
    (hMτ : 1 ≤ 2 * M * τ)
    (hLc : Lc / Real.sqrt R + ℓ ≤ L / Real.sqrt R) (hLc0 : 0 ≤ Lc)
    (hmargin : riemannianEDistOf (((K.prefixAt k).toHistory.event i).incoming.flow.base.metric v)
        (seedTrace.point (Fin.castLE (Nat.le_of_lt_succ k.isLt) i).castSucc h1 h2) x +
          ENNReal.ofReal ((8 / ℓ) * (v - τ)) <
      riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / Real.sqrt R))
    (s : Icc (0 : ℝ) K.toHistory.horizon) (hs : (s : ℝ) ∈ Icc τ v) (hav : aSeed ≤ s)
    (hvs : s ≤ σ)
    (hq : Cg * R < ((K.prefixAt k).toHistory.event i).incoming.flow.scalar s x) :
    |derivWithin (fun w => ((K.prefixAt k).toHistory.event i).incoming.flow.scalar w x)
        (Iic (s : ℝ)) s| ≤
      Ctime' * ((K.prefixAt k).toHistory.event i).incoming.flow.scalar s x ^ 2 :=
  slabDeriv_prefix_of_hgood_stay K k haT hsT has seedTrace y R L hgood i x s hav hvs
    (hτ1.trans_le hs.1) (hs.2.trans_lt hv2) (hLτ.trans hs.1)
    (fun x' hx' => K.toHistory.stay_slab_of_top_P6SP haT hsT has hsmall hclock seedTrace ha₀ hpin
      y hR hgood (Fin.castLE (Nat.le_of_lt_succ k.isLt) i) h1 h2 x hτ1 hτv hv2 haτ hvσ hLτ hM hCgM
      hC2 hxv hbud hℓ hℓM hℓr hKℓ hKr hKC hMτ hLc hLc0 hmargin s hs hav hvs x' hx') hq

end DifferentialGeometry.RicciFlow.Surgery.Topology
