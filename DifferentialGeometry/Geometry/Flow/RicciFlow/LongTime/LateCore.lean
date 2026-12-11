module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialCanonicalSelection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargerBallCanonicalSupply

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def CanonicalLateCore
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (ε C1 C2 : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ K1 T : ℝ, 0 < K1 ∧ 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory
      ∀ (t : Icc (0 : ℝ) H.horizon)
        (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) →
        2 * r ^ 2 < (t : ℝ) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ y ∈ riemannianBallOf
            (H.stageMetric (H.activeStage t) t) p (A * r),
          K1 * (r ^ 2)⁻¹ ≤
            metricScalarAt (H.stageMetric (H.activeStage t) t) y →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
              (H.stageMetric (H.activeStage t) t) ε C1 C2 y,
            W.capTubeHasNeckChart ε

theorem canonicalLateCore_iff_largerBallCanonicalLateSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ} :
    CanonicalLateCore F ε C1 C2 ↔ largerBallCanonicalLateSupply F ε C1 C2 :=
  Iff.rfl

theorem lateCoreAt_mono {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 A A' : ℝ}
    (h : LargerBallCanonicalLateAt F ε C1 C2 A') (hA : 0 < A) (hAA : A ≤ A') :
    LargerBallCanonicalLateAt F ε C1 C2 A := by
  obtain ⟨K₁, T, hK₁, hT, hB⟩ := h
  refine ⟨K₁, T, hK₁, hT, fun n t p r hTt ht hs hv y hy hK => ?_⟩
  have hv' : ENNReal.ofReal (A'⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
      ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage t) t) p r := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hv
    have hr : 0 < r := hs.1
    have : A'⁻¹ ≤ A⁻¹ := inv_anti₀ hA hAA
    have h3 : 0 < r ^ 3 := by positivity
    nlinarith
  have hr : 0 < r := hs.1
  exact hB n t p r hTt ht hs hv' y (riemannianBallOf_mono _ _ (by nlinarith) hy) hK

theorem stageDerivative_aux (K : RetainedCoreHistory.{u}) {ρ : ℝ → ℝ} {Ctime : ℝ≥0}
    (h1 : ∀ (j : Fin K.eventCount) (y : (K.stage j.castSucc).Carrier) (t : ℝ),
      t ∈ Ioo (K.time j.castSucc) (K.time j.succ) →
      (ρ t ^ 2)⁻¹ < (K.toHistory.event j).incoming.flow.scalar t y →
      |derivWithin (fun v => (K.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
        Ctime * (K.toHistory.event j).incoming.flow.scalar t y ^ 2)
    (h2 : ∀ (h : K.time (Fin.last K.eventCount) < K.horizon)
      (y : (K.stage (Fin.last K.eventCount)).Carrier) (t : ℝ),
      t ∈ Ioo (K.time (Fin.last K.eventCount)) K.horizon →
      (ρ t ^ 2)⁻¹ < (K.finalSlab h).flow.scalar t y →
      |derivWithin (fun v => (K.finalSlab h).flow.scalar v y) (Iic t) t| ≤
        Ctime * (K.finalSlab h).flow.scalar t y ^ 2)
    (m : Fin (K.eventCount + 1)) (v : ℝ) (hvm : v ∈ K.toHistory.stageDomain m)
    (hlo : K.time m < v) (hhi : v < K.horizon) (z : (K.stage m).Carrier)
    (hR : (ρ v ^ 2)⁻¹ < metricScalarAt (K.toHistory.stageMetric m v) z) :
    |derivWithin (fun t => metricScalarAt (K.toHistory.stageMetric m t) z) (Iic v) v| ≤
      Ctime * metricScalarAt (K.toHistory.stageMetric m v) z ^ 2 := by
  induction m using Fin.lastCases with
  | last =>
    have hlt : K.time (Fin.last K.eventCount) < K.horizon := hlo.trans hhi
    have hfun : ∀ t, metricScalarAt (K.toHistory.stageMetric (Fin.last K.eventCount) t) z =
        (K.finalSlab hlt).flow.scalar t z := fun t => by
      simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, hlt, ↓reduceDIte]
      rfl
    simp only [hfun] at hR ⊢
    exact h2 hlt z v ⟨hlo, hhi⟩ hR
  | cast j =>
    have hv2 : v < K.time j.succ := by
      simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc, mem_Ico] at hvm
      exact hvm.2
    have hfun : ∀ t, metricScalarAt (K.toHistory.stageMetric j.castSucc t) z =
        (K.toHistory.event j).incoming.flow.scalar t z := fun t => by
      rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
      rfl
    simp only [hfun] at hR ⊢
    exact h1 j z v ⟨hlo, hv2⟩ hR

theorem stageDerivative_of_timeDerivativeSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {Ctime : ℝ≥0}
    (h : TimeDerivativeSupply F ρ Ctime) (n : ℕ)
    (v : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
    (z : ((F.tower.history n).toHistory.stageAt v).Carrier)
    (hlo : (F.tower.history n).toHistory.time ((F.tower.history n).toHistory.activeStage v) <
      (v : ℝ))
    (hhi : (v : ℝ) < (F.tower.history n).toHistory.horizon)
    (hR : (ρ v ^ 2)⁻¹ < metricScalarAt ((F.tower.history n).toHistory.stageMetric
      ((F.tower.history n).toHistory.activeStage v) v) z) :
    |derivWithin (fun t => metricScalarAt ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage v) t) z) (Iic (v : ℝ)) v| ≤
      Ctime * metricScalarAt ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage v) v) z ^ 2 :=
  stageDerivative_aux (F.tower.history n) (h.1 n) (h.2 n) _ v
    (((F.tower.history n).toHistory.mem_stageDomain_iff v _).mpr rfl) hlo hhi z hR

theorem lateCoreAt_of_selected {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hcan : HistoryCanonicalSupply F q.neckRadius ε C1 C2)
    (hder : TimeDerivativeSupply F q.neckRadius Ctime)
    {A : ℝ} (hA : 1 < A)
    (hP6 : ∀ (ind : ℕ → ℕ),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k => (F.tower.history (ind k)).toHistory
      ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier)
        (r : ℕ → ℝ), (∀ k, 0 < r k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tn k : ℝ)) →
        (∀ k, 2 * r k ^ 2 < (Tn k : ℝ)) →
        (∀ k, hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) (r k)) →
        (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume ((Kh k).stageMetric ((Kh k).activeStage (Tn k)) (Tn k)) (pT k) (r k)) →
      ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
        (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - r k ^ 2) →
      ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
          ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
        (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
        (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
        (∀ k, R k = metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
        (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k * r k ^ 2) →
        Tendsto L atTop atTop →
        (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
        (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
          (σ k : ℝ) - L k ^ 2 / R k ≤ (v : ℝ) →
          ∀ z : ((Kh k).stageAt v).Carrier,
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                  ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                  ((seedTrace k).point ((Kh k).activeStage (σ k))
                    ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                ENNReal.ofReal (L k / Real.sqrt (R k)) →
            4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
            (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
        (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
        (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - r k ^ 2 / 2 ≤ (σ k : ℝ) - T / R k) →
        Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - r k ^ 2 / 2))) atTop atTop →
        Tendsto (fun k => r k / 200 * Real.sqrt (R k)) atTop atTop → False) :
    ∃ K₁ T : ℝ, 0 < K₁ ∧ 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
          K₁ * (r ^ 2)⁻¹ ≤ metricScalarAt (H.stageMetric (H.activeStage t) t) y →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage t) t) ε C1 C2 y,
            W.capTubeHasNeckChart ε := by
  by_contra hcon
  have hk : ∀ k : ℕ, ∃ (n : ℕ) (t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
      (p : ((F.tower.history n).toHistory.stageAt t).Carrier) (r : ℝ)
      (x : ((F.tower.history n).toHistory.stageAt t).Carrier),
      (k : ℝ) + 1 ≤ (t : ℝ) ∧ 2 * r ^ 2 < (t : ℝ) ∧
      hasSmallParabolicCurvature (F.tower.history n).toHistory t p r ∧
      ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage t) t) p r ∧
      x ∈ riemannianBallOf ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage t) t) p (A * r) ∧
      ((k : ℝ) + 1) * (r ^ 2)⁻¹ ≤ metricScalarAt ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage t) t) x ∧
      ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage t) t) ε C1 C2 x,
        W.capTubeHasNeckChart ε := by
    intro k
    by_contra hk
    refine hcon ⟨(k : ℝ) + 1, (k : ℝ) + 1, by positivity, by positivity, ?_⟩
    intro n _ t p r hT ht hs hv x hx hK
    by_contra hW
    exact hk ⟨n, t, p, r, x, hT, ht, hs, hv, hx, hK, hW⟩
  choose ind Tn pT r x hlate htime hsmall hvol hx hK hW using hk
  have hr : ∀ k, 0 < r k := fun k => (hsmall k).1
  have hseed : ∀ k, ∃ (a : Icc (0 : ℝ) (F.tower.history (ind k)).toHistory.horizon)
      (hat : a ≤ Tn k), (a : ℝ) = (Tn k : ℝ) - r k ^ 2 ∧
      Nonempty (BackwardPointTrace (F.tower.history (ind k)).toHistory
        ((F.tower.history (ind k)).toHistory.activeStage a)
        ((F.tower.history (ind k)).toHistory.activeStage (Tn k))
        ((F.tower.history (ind k)).toHistory.activeStage_mono hat) (pT k)) := fun k => by
    obtain ⟨hrk, a, hat, ha, htr⟩ := hsmall k
    have hp : pT k ∈ riemannianBallOf ((F.tower.history (ind k)).toHistory.stageMetric
        ((F.tower.history (ind k)).toHistory.activeStage (Tn k)) (Tn k)) (pT k) (r k) := by
      change riemannianEDistOf _ (pT k) (pT k) < ENNReal.ofReal (r k)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hrk
    obtain ⟨tr, -⟩ := htr (pT k) hp
    exact ⟨a, hat, ha, ⟨tr⟩⟩
  choose aSeed haT hclock hst using hseed
  have hRx : ∀ k : ℕ, (k : ℝ) + 1 ≤ metricScalarAt ((F.tower.history (ind k)).toHistory.stageMetric
      ((F.tower.history (ind k)).toHistory.activeStage (Tn k)) (Tn k)) (x k) * r k ^ 2 := by
    intro k
    have h2 : 0 < r k ^ 2 := by have := hr k; positivity
    have := mul_le_mul_of_nonneg_right (hK k) h2.le
    rwa [mul_assoc, inv_mul_cancel₀ h2.ne', mul_one] at this
  have hRpos0 : ∀ k, 0 < metricScalarAt ((F.tower.history (ind k)).toHistory.stageMetric
      ((F.tower.history (ind k)).toHistory.activeStage (Tn k)) (Tn k)) (x k) := by
    intro k
    have h2 : 0 < r k ^ 2 := by have := hr k; positivity
    have : 0 < ((k : ℝ) + 1) * (r k ^ 2)⁻¹ := by positivity
    exact this.trans_le (hK k)
  have hdiv : Tendsto (fun k => metricScalarAt ((F.tower.history (ind k)).toHistory.stageMetric
      ((F.tower.history (ind k)).toHistory.activeStage (Tn k)) (Tn k)) (x k) * r k ^ 2)
      atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ => (by linarith [hRx k] : (k : ℝ) ≤ _))
      tendsto_natCast_atTop_atTop
  have hsel := EventData.ObservedHistory.selection_of_bad_sequence
    (Kh := fun k => (F.tower.history (ind k)).toHistory) (fun _ => q) le_rfl le_rfl le_rfl
    (fun _ => hanti) (fun k => hcan (ind k))
    (fun k v z hlo hhi hR =>
      stageDerivative_of_timeDerivativeSupply hder (ind k) v z hlo hhi hR)
    Tn pT r A hr (zero_lt_one.trans hA) aSeed haT hclock (fun k => (hst k).some) x hx hRpos0
    (fun k hG => hW k hG.1) hdiv
  obtain ⟨σ, y, R, hsT, has, L, hRdef, hRpos, hRle, -, hL, hbad, hgood, hwin, hwin', hroom,
    hradii⟩ := hsel
  have hRr : ∀ k : ℕ, (k : ℝ) + 1 ≤ R k * r k ^ 2 := fun k => by
    have h2 : 0 ≤ r k ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_right (hRle k) h2
    linarith [hRx k]
  exact hP6 ind Tn pT r hr hlate htime hsmall hvol aSeed haT hclock (fun k => (hst k).some) σ y R
    hsT has L hRdef hRpos hRr hL hbad hgood hwin hwin' hroom hradii

theorem canonicalLateCore_of_selected {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hcan : HistoryCanonicalSupply F q.neckRadius ε C1 C2)
    (hder : TimeDerivativeSupply F q.neckRadius Ctime)
    (hP6 : ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k => (F.tower.history (ind k)).toHistory
      ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier)
        (r : ℕ → ℝ), (∀ k, 0 < r k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tn k : ℝ)) →
        (∀ k, 2 * r k ^ 2 < (Tn k : ℝ)) →
        (∀ k, hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) (r k)) →
        (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume ((Kh k).stageMetric ((Kh k).activeStage (Tn k)) (Tn k)) (pT k) (r k)) →
      ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
        (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - r k ^ 2) →
      ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
          ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
        (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
        (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
        (∀ k, R k = metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
        (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k * r k ^ 2) →
        Tendsto L atTop atTop →
        (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
        (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
          (σ k : ℝ) - L k ^ 2 / R k ≤ (v : ℝ) →
          ∀ z : ((Kh k).stageAt v).Carrier,
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                  ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                  ((seedTrace k).point ((Kh k).activeStage (σ k))
                    ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                ENNReal.ofReal (L k / Real.sqrt (R k)) →
            4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
            (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
        (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
        (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - r k ^ 2 / 2 ≤ (σ k : ℝ) - T / R k) →
        Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - r k ^ 2 / 2))) atTop atTop →
        Tendsto (fun k => r k / 200 * Real.sqrt (R k)) atTop atTop → False) :
    CanonicalLateCore F ε C1 C2 := by
  intro A hA
  have hA2 : 1 < max A 2 := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  exact lateCoreAt_mono (lateCoreAt_of_selected hanti hcan hder hA2 (hP6 _ hA2)) hA
    (le_max_left _ _)

end DifferentialGeometry.RicciFlow.LongTime
