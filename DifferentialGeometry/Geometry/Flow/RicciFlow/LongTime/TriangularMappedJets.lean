module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StagePointedSeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedSecondaryJets

public section
section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_prepared_time_mapped_jets
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
      ∀ Afac : ℝ, 1 < Afac → ∃ H0 L0 : ℝ, 4 ≤ H0 ∧ 3 ≤ L0 ∧
        ∀ d0 Δ γ : ℝ, 0 ≤ d0 → 0 < Δ → 0 < γ → d0 + Δ + γ ≤ Afac →
        ∃ θ K0 : ℝ, ∃ J : ℕ → ℝ, 0 < θ ∧ 0 < K0 ∧ (∀ m, 1 ≤ J m) ∧
        ∀ χ : ℝ, 0 < χ → ∀ rho dAnchor : ℝ, 0 < rho → 0 ≤ dAnchor →
          dAnchor + rho / Real.sqrt (χ * H0) + 1 / Real.sqrt H0 ≤ d0 →
        ∀ idx : ℕ → ℕ,
        let H := fun i => (F.tower.history (idx i)).toHistory
        ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon)
          (p : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
          (∀ i, 0 < r i) → Tendsto (fun i => (t i : ℝ)) atTop atTop →
          (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
          (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
          (∀ i, ENNReal.ofReal (Afac⁻¹ * r i ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
          (∀ i, q.neckRadius (t i) ≤ r i) →
        ∀ anchor : ∀ i, ((H i).stageAt (t i)).Carrier,
          (∀ i, riemannianEDistOf ((H i).stageMetric ((H i).activeStage (t i)) (t i))
            (p i) (anchor i) ≤ ENNReal.ofReal (dAnchor * r i)) →
        ∀ (Qbase : ℕ → ℝ) (hQbase : ∀ i, 0 < Qbase i),
          (∀ i, Qbase i = (χ * H0) * (r i ^ 2)⁻¹) →
        let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
          { obj := fun i =>
              { M := ((H i).stageAt (t i)).Carrier
                basepoint := anchor i
                metric := scaleMetric (Qbase i) (hQbase i)
                  ((H i).stageMetric ((H i).activeStage (t i)) (t i)) } }
        ∀ (f : ℕ → ℕ), StrictMono f →
        ∀ (Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
          (Phi : Convergence.PointedRiemannianConvergenceMaps X Pl f) (M : Convergence.MetricConvergenceData Phi),
          (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n) →
        ∀ z : Pl.M,
          riemannianEDistOf Pl.metric Pl.basepoint z < ENNReal.ofReal rho →
          L0 ≤ χ * metricScalarAt Pl.metric z →
        ∀ᶠ n in atTop,
          let Hn := H (f n)
          let tn := t (f n)
          let y := Phi.map n z
          let Rn := metricScalarAt (Hn.stageMetric (Hn.activeStage tn) tn) y
          0 < Rn ∧ Hn.isTracedRegion tn y (Real.sqrt Rn)⁻¹ (θ / Rn) (K0 * Rn) ∧
            ∀ (hRn : 0 < Rn) (m : ℕ),
            ∀ w ∈ riemannianBallOf (Hn.stageMetric (Hn.activeStage tn) tn) y
              (1 / (2 * Real.sqrt Rn)),
              CurvatureOperator.Derivatives.curvDerivNorm m
                (scaleMetric Rn hRn (Hn.stageMetric (Hn.activeStage tn) tn)) w ≤ J m := by
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_prepared_time_secondary_jets P g
  refine ⟨ε₀, hε₀, ?_⟩
  intro pBase Γf ε C1 C2 Ctime S F q hTower hdiag hacc hrad hord hb Afac hA
  obtain ⟨H0, L0, hH0, hL0, hmainA⟩ :=
    hmain S F q hTower hdiag hacc hrad hord hb Afac hA
  refine ⟨H0, L0, hH0, hL0, ?_⟩
  intro d0 Δ γ hd0 hΔ hγ hbuffer
  obtain ⟨θ, K0, J, hθ, hK0, hJ, hmainL⟩ := hmainA d0 Δ γ hd0 hΔ hγ hbuffer
  refine ⟨θ, K0, J, hθ, hK0, hJ, ?_⟩
  intro χ hχ rho dAnchor hrho hdAnchor hfit idx H t p r hr htendsto htime hsmall
    hvol hguard anchor hanchor Qbase hQbase hscale X f hf Pl Phi M hcanonical z hz hlevel
  have hHpos : 0 < H0 := by linarith only [hH0]
  let Ps := fun i => (H i).stageAt (t i)
  let gs : ∀ i, (Ps i).Metric :=
    fun i => (H i).stageMetric ((H i).activeStage (t i)) (t i)
  let L : ℝ := χ * metricScalarAt Pl.metric z
  have hL : L0 ≤ L := hlevel
  have hL3 : 3 ≤ L := hL0.trans hL
  obtain ⟨T₀, _hT₀, hmainN⟩ := hmainL L hL
  have hdist := eventually_stage_pointed_seed_distance
    (P := Ps) (g := gs) (Qbase := Qbase) (hQbase := hQbase)
    (anchor := anchor) (f := f) (Pl := Pl) (F := Phi)
    (M := M) (hcanonical := hcanonical) (p := p) (r := r) (hr := hr)
    (Hbase := χ * H0) (dAnchor := dAnchor) (rho := rho)
    (hHbase := mul_pos hχ hHpos) (hdAnchor := hdAnchor)
    (hscale := hscale) (hanchor := hanchor) (z := z) (hz := hz)
  have hband := eventually_stage_pointed_auxiliary_scalar_band
    (P := Ps) (g := gs) (Qbase := Qbase) (hQbase := hQbase)
    (anchor := anchor) (f := f) (Pl := Pl) (F := Phi)
    (M := M) (hcanonical := hcanonical) (χ := χ) (hχ := hχ) (z := z)
  have htSub : Tendsto (fun n => (t (f n) : ℝ)) atTop atTop :=
    htendsto.comp hf.tendsto_atTop
  have hdCenter : 0 ≤ dAnchor + rho / Real.sqrt (χ * H0) :=
    add_nonneg hdAnchor (div_nonneg hrho.le (Real.sqrt_nonneg _))
  filter_upwards [hdist, hband, htSub.eventually_ge_atTop T₀] with n hdn hbn htn
  change (Qbase (f n) / χ) * (L - 1) < metricScalarAt (gs (f n)) (Phi.map n z) ∧
    metricScalarAt (gs (f n)) (Phi.map n z) < (Qbase (f n) / χ) * (L + 1) at hbn
  have haux : Qbase (f n) / χ = H0 * (r (f n) ^ 2)⁻¹ := by
    rw [hscale (f n)]
    field_simp [hχ.ne', (hr (f n)).ne']
  rw [haux] at hbn
  have hQ : 0 < H0 * (r (f n) ^ 2)⁻¹ :=
    mul_pos hHpos (inv_pos.mpr (sq_pos_of_pos (hr (f n))))
  have hRn : 0 < metricScalarAt (gs (f n)) (Phi.map n z) :=
    (mul_pos hQ (by linarith only [hL3] : 0 < L - 1)).trans hbn.1
  refine ⟨hRn, ?_⟩
  exact hmainN (idx (f n)) (t (f n)) (p (f n)) (r (f n)) htn
    (htime (f n)) (hsmall (f n)) (hvol (f n)) (hguard (f n))
    (Phi.map n z) (dAnchor + rho / Real.sqrt (χ * H0)) hdCenter hfit hdn hbn.1 hbn.2

end DifferentialGeometry.RicciFlow.LongTime

end
end

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_prepared_time_triangular_mapped_jets
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
      ∀ Afac : ℝ, 1 < Afac → ∃ H0 L0 : ℝ, 4 ≤ H0 ∧ 3 ≤ L0 ∧
        ∀ d0 Δ γ : ℝ, 0 ≤ d0 → 0 < Δ → 0 < γ → d0 + Δ + γ ≤ Afac →
        ∃ θ K0 : ℝ, ∃ J : ℕ → ℝ, 0 < θ ∧ 0 < K0 ∧ (∀ m, 1 ≤ J m) ∧
        ∀ χ : ℝ, 0 < χ → ∀ rho dAnchor : ℝ, 0 < rho → 0 ≤ dAnchor →
          dAnchor + rho / Real.sqrt (χ * H0) + 1 / Real.sqrt H0 ≤ d0 →
        ∀ idx : ℕ → ℕ,
        let H := fun i => (F.tower.history (idx i)).toHistory
        ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon)
          (p : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
          (∀ i, 0 < r i) → Tendsto (fun i => (t i : ℝ)) atTop atTop →
          (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
          (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
          (∀ i, ENNReal.ofReal (Afac⁻¹ * r i ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
          (∀ i, q.neckRadius (t i) ≤ r i) →
        ∀ anchor : ∀ i, ((H i).stageAt (t i)).Carrier,
          (∀ i, riemannianEDistOf ((H i).stageMetric ((H i).activeStage (t i)) (t i))
            (p i) (anchor i) ≤ ENNReal.ofReal (dAnchor * r i)) →
        ∀ (Qbase : ℕ → ℝ) (hQbase : ∀ i, 0 < Qbase i),
          (∀ i, Qbase i = (χ * H0) * (r i ^ 2)⁻¹) →
        let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
          { obj := fun i =>
              { M := ((H i).stageAt (t i)).Carrier
                basepoint := anchor i
                metric := scaleMetric (Qbase i) (hQbase i)
                  ((H i).stageMetric ((H i).activeStage (t i)) (t i)) } }
        ∀ (f : ℕ → ℕ), StrictMono f →
        ∀ (Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
          (Phi : Convergence.PointedRiemannianConvergenceMaps X Pl f) (M : Convergence.MetricConvergenceData Phi),
          (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n) →
        ∀ z : ℕ → Pl.M,
          (∀ m, riemannianEDistOf Pl.metric Pl.basepoint (z m) < ENNReal.ofReal rho) →
          (∀ m, L0 ≤ χ * metricScalarAt Pl.metric (z m)) →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          (∀ n m : ℕ, m ≤ n →
            let Hn := H (f (ψ n))
            let tn := t (f (ψ n))
            let y := Phi.map (ψ n) (z m)
            let Rn := metricScalarAt (Hn.stageMetric (Hn.activeStage tn) tn) y
            0 < Rn ∧ Hn.isTracedRegion tn y (Real.sqrt Rn)⁻¹ (θ / Rn) (K0 * Rn) ∧
              ∀ (hRn : 0 < Rn) (j : ℕ),
              ∀ w ∈ riemannianBallOf (Hn.stageMetric (Hn.activeStage tn) tn) y
                (1 / (2 * Real.sqrt Rn)),
                CurvatureOperator.Derivatives.curvDerivNorm j
                  (scaleMetric Rn hRn (Hn.stageMetric (Hn.activeStage tn) tn)) w ≤ J j) ∧
          ∀ k : ℕ → ℕ, StrictMono k → ∀ m : ℕ,
            let Hm := H (f (ψ (k m)))
            let tm := t (f (ψ (k m)))
            let y := Phi.map (ψ (k m)) (z m)
            let Rm := metricScalarAt (Hm.stageMetric (Hm.activeStage tm) tm) y
            0 < Rm ∧ Hm.isTracedRegion tm y (Real.sqrt Rm)⁻¹ (θ / Rm) (K0 * Rm) ∧
              ∀ (hRm : 0 < Rm) (j : ℕ),
              ∀ w ∈ riemannianBallOf (Hm.stageMetric (Hm.activeStage tm) tm) y
                (1 / (2 * Real.sqrt Rm)),
                CurvatureOperator.Derivatives.curvDerivNorm j
                  (scaleMetric Rm hRm (Hm.stageMetric (Hm.activeStage tm) tm)) w ≤ J j := by
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_prepared_time_mapped_jets P g
  refine ⟨ε₀, hε₀, ?_⟩
  intro pBase Γf ε C1 C2 Ctime S F q hTower hdiag hacc hrad hord hb Afac hA
  obtain ⟨H0, L0, hH0, hL0, hmainA⟩ :=
    hmain S F q hTower hdiag hacc hrad hord hb Afac hA
  refine ⟨H0, L0, hH0, hL0, ?_⟩
  intro d0 Δ γ hd0 hΔ hγ hbuffer
  obtain ⟨θ, K0, J, hθ, hK0, hJ, hpoint⟩ := hmainA d0 Δ γ hd0 hΔ hγ hbuffer
  refine ⟨θ, K0, J, hθ, hK0, hJ, ?_⟩
  intro χ hχ rho dAnchor hrho hdAnchor hfit idx H t p r hr htlim htime hsmall
    hvol hguard anchor hanchor Qbase hQbase hscale X f hf Pl Phi M hcanonical z hz hlevel
  have hpaid := fun m => hpoint χ hχ rho dAnchor hrho hdAnchor hfit idx t p r hr htlim
    htime hsmall hvol hguard anchor hanchor Qbase hQbase hscale
    f hf Pl Phi M hcanonical (z m) (hz m) (hlevel m)
  obtain ⟨ψ, hψ, htriangle⟩ := Analysis.Calculus.Compactness.exists_strictMono_forall_le_of_eventually hpaid
  refine ⟨ψ, hψ, htriangle, ?_⟩
  intro k hk m
  exact htriangle (k m) m (hk.id_le m)

end DifferentialGeometry.RicciFlow.LongTime
