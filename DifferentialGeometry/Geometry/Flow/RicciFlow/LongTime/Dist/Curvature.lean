module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.SmoothDistortion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaSeedPatch
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyCurvatureBound
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey.Pinching
public import DifferentialGeometry.Analysis.Calculus.RealInequalities

public section

section PinchingTimeScaleSource

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff
section StaticPinching
variable {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
theorem _root_.DifferentialGeometry.RicciFlow.LongTime.sqrt_normSq_rm_le_of_pinching_at_time_scale (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X) (x : X)
    {a₀ t u s b CR : ℝ} (ha₀ : 0 ≤ a₀) (ht : 0 < t) (hu : t / 2 ≤ u) (hs : 0 < s)
    (hsb : s ≤ b * Real.sqrt t) (hCR : 0 ≤ CR)
    (hfixed : InFixedHamiltonIveyRegion g (a₀ + u) x)
    (hscalar : metricScalarAt g x ≤ CR / s ^ 2) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤
      2 * Real.sqrt 3 * (CR / 2 + max CR (2 * Real.exp 4 * b ^ 2)) / s ^ 2 :=
  sqrt_normSq_rm_le_of_pinching_and_scalar_bound g x (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) ha₀ ht hu hs hsb hCR
    ((inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion g (a₀ + u) x).mp hfixed) hscalar
end StaticPinching
end
end PinchingTimeScaleSource

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem activeStage_eq_of_time_le (H : ObservedHistory.{u}) (τ s : Icc (0 : ℝ) H.horizon)
    (h1 : H.time (H.activeStage s) ≤ τ) (h2 : (τ : ℝ) ≤ s) :
    H.activeStage τ = H.activeStage s :=
  H.activeStage_eq_of_maximal τ _ h1 fun k hk => H.le_activeStage s k (hk.trans h2)

theorem inFixedHamiltonIveyRegion_stage (H : ObservedHistory.{u}) {a₀ : ℝ}
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (τ : Icc (0 : ℝ) H.horizon) (k : Fin (H.eventCount + 1)) (hk : H.activeStage τ = k)
    (x : (H.stage k).Carrier) :
    Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric k τ) (a₀ + τ) x := by
  subst hk
  exact hpin τ x

theorem sqrt_rmNormSq_le_of_hamiltonIvey_scalar {X : Type*} [TopologicalSpace X]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X) (x : X) {a₀ τ Q C : ℝ} (ha₀ : 0 ≤ a₀)
    (hτ : 0 < τ) (hQ : 0 < Q) (hQτ : 1 ≤ Q * τ) (hC : 0 ≤ C)
    (hfixed : Surgery.Topology.InFixedHamiltonIveyRegion g (a₀ + τ) x) (hscalar : metricScalarAt g x ≤ C * Q) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤
      2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)) * Q := by
  have hsq : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have hs : 0 < (Real.sqrt Q)⁻¹ := inv_pos.2 hsq
  have hs2 : (Real.sqrt Q)⁻¹ ^ 2 = Q⁻¹ := by rw [inv_pow, Real.sq_sqrt hQ.le]
  have hQinv : Q⁻¹ ≤ τ := by
    rw [inv_eq_one_div, div_le_iff₀ hQ]
    linarith
  have hsb : (Real.sqrt Q)⁻¹ ≤ 1 * Real.sqrt τ := by
    rw [one_mul, ← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt hQinv
  have hscal' : metricScalarAt g x ≤ C / (Real.sqrt Q)⁻¹ ^ 2 := by
    rw [hs2, div_inv_eq_mul]
    exact hscalar
  have h := LongTime.sqrt_normSq_rm_le_of_pinching_at_time_scale g x ha₀ hτ (by linarith : τ / 2 ≤ τ)
    hs hsb hC hfixed hscal'
  rw [hs2, one_pow, mul_one, div_inv_eq_mul] at h
  exact h

theorem seed_rmNorm_le_of_smallParabolic (H : ObservedHistory.{u})
    {T aSeed : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ T) {p : (H.stageAt T).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H T p r)
    (hclock : (aSeed : ℝ) = (T : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) p)
    (τ : Icc (0 : ℝ) H.horizon) (h1 : aSeed ≤ τ) (h2 : τ ≤ T) (k : Fin (H.eventCount + 1))
    (hk : H.activeStage τ = k) (hk1 : H.activeStage aSeed ≤ k) (hk2 : k ≤ H.activeStage T)
    (z : (H.stage k).Carrier)
    (hz : riemannianEDistOf (H.stageMetric k τ) (seedTrace.point k hk1 hk2) z <
      ENNReal.ofReal (r / 50)) :
    Real.sqrt (normSq0S (H.stageMetric k τ) z 4 (metricRm04At (H.stageMetric k τ) z)) ≤
      1 / r ^ 2 := by
  have hr : 0 < r := hsmall.1
  subst hk
  have hball := DifferentialGeometry.RicciFlow.LongTime.isParabolicallyRmControlledBall_of_seed hsmall
  have hτT : (τ : ℝ) ≤ T := h2
  have haτ : (aSeed : ℝ) ≤ τ := h1
  have hTτ : (T : ℝ) - τ ≤ r ^ 2 := by linarith
  have hv0 : 0 ≤ Real.sqrt ((T : ℝ) - τ) := Real.sqrt_nonneg _
  have hv2 : Real.sqrt ((T : ℝ) - τ) ^ 2 = (T : ℝ) - τ := Real.sq_sqrt (sub_nonneg.2 hτT)
  have hvr : Real.sqrt ((T : ℝ) - τ) ≤ r :=
    (Real.sqrt_le_sqrt hTτ).trans_eq (Real.sqrt_sq hr.le)
  have hclockτ : (τ : ℝ) = (T : ℝ) - Real.sqrt ((T : ℝ) - τ) ^ 2 := by
    rw [hv2]
    ring
  have hdist : Real.exp (2 * (3 / r ^ 2) * Real.sqrt ((T : ℝ) - τ) ^ 2) ≤ Real.exp 3 ^ 2 := by
    have hr2 : 0 < r ^ 2 := by positivity
    have hle : 2 * (3 / r ^ 2) * Real.sqrt ((T : ℝ) - τ) ^ 2 ≤ 3 + 3 := by
      rw [hv2]
      have hq : ((T : ℝ) - τ) / r ^ 2 ≤ 1 := (div_le_one hr2).2 hTτ
      calc 2 * (3 / r ^ 2) * ((T : ℝ) - τ) = 6 * (((T : ℝ) - τ) / r ^ 2) := by ring
        _ ≤ 6 * 1 := by gcongr
        _ = 3 + 3 := by norm_num
    calc Real.exp (2 * (3 / r ^ 2) * Real.sqrt ((T : ℝ) - τ) ^ 2) ≤ Real.exp (3 + 3) :=
          Real.exp_le_exp.2 hle
      _ = Real.exp 3 ^ 2 := by rw [Real.exp_add, sq]
  have he3 : Real.exp 3 < 25 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by
          gcongr
          exact Real.exp_one_lt_d9
      _ < 25 := by norm_num
  have hmargin : r / 50 < (r / 2) / Real.exp 3 := by
    rw [lt_div_iff₀ (Real.exp_pos 3)]
    nlinarith
  have hcov := H.exists_terminal_preimage_of_past_seed_ball T τ h2 p r
    (Real.sqrt ((T : ℝ) - τ)) hball hv0 hvr hclockτ
    (seedTrace.restrictFirst (H.activeStage_mono h1) (H.activeStage_mono h2)) (r / 50)
    (r / 2) (Real.exp 3) (by positivity) (by linarith) (Real.exp_pos 3) hdist hmargin
  obtain ⟨b', hb'τ, -, hcov⟩ := hcov
  have hz' : riemannianEDistOf
      (H.stageMetric (H.activeStage τ) ((T : ℝ) - Real.sqrt ((T : ℝ) - τ) ^ 2))
      ((seedTrace.restrictFirst (H.activeStage_mono h1) (H.activeStage_mono h2)).point
        (H.activeStage τ) le_rfl (H.activeStage_mono h2)) z < ENNReal.ofReal (r / 50) := by
    rw [← hclockτ]
    exact hz
  obtain ⟨x', -, A, hA, hApt⟩ := hcov z hz'
  have hb := hA.1 τ hb'τ h2
  rw [hApt] at hb
  exact DifferentialGeometry.Analysis.Calculus.sqrt_le_inv_sq_of_pow_four_mul_le hr (normSq0S_nonneg _ _ _ _) hb

theorem hRm_of_seed_pinching (H : ObservedHistory.{u})
    {T aSeed s : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ T) (hsT : s ≤ T) (has : aSeed ≤ s)
    {p : (H.stageAt T).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H T p r)
    (hclock : (aSeed : ℝ) = (T : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) p)
    (y : (H.stageAt s).Carrier) {Q θ Rad ℓ K C a₀ : ℝ}
    (hwin : (aSeed : ℝ) ≤ (s : ℝ) - θ / Q) (hℓr : ℓ ≤ r / 50) (hKr : 1 / r ^ 2 ≤ K)
    (hQ : 0 < Q) (hlate : 1 ≤ Q * ((s : ℝ) - θ / Q)) (ha₀ : 0 ≤ a₀) (hC : 0 ≤ C)
    (hKC : 2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)) * Q ≤ K)
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (hscal : ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      ∀ t : ℝ, (s : ℝ) - θ / Q < t → H.time (H.activeStage s) < t → t < s →
      ∀ z : (H.stageAt s).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage s) t) x z < ENNReal.ofReal ℓ →
        metricScalarAt (H.stageMetric (H.activeStage s) t) z ≤ C * Q) :
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      ∀ t : ℝ, (s : ℝ) - θ / Q < t → H.time (H.activeStage s) < t → t < s →
      ∀ z : (H.stageAt s).Carrier,
        (riemannianEDistOf (H.stageMetric (H.activeStage s) t)
            (seedTrace.point (H.activeStage s) (H.activeStage_mono has)
              (H.activeStage_mono hsT)) z < ENNReal.ofReal ℓ ∨
          riemannianEDistOf (H.stageMetric (H.activeStage s) t) x z < ENNReal.ofReal ℓ) →
        Real.sqrt (normSq0S (H.stageMetric (H.activeStage s) t) z 4
          (metricRm04At (H.stageMetric (H.activeStage s) t) z)) ≤ K := by
  intro x hx t h1 h2 h3 z hz
  have hsT' : (s : ℝ) ≤ T := hsT
  have ht0 : 0 ≤ t := (H.time_nonneg _).trans h2.le
  have hsw : 0 < (s : ℝ) - θ / Q := by
    by_contra hneg
    have hle := not_lt.mp hneg
    nlinarith
  let τ : Icc (0 : ℝ) H.horizon := ⟨t, ht0, h3.le.trans s.2.2⟩
  have hk : H.activeStage τ = H.activeStage s := H.activeStage_eq_of_time_le τ s h2.le h3.le
  rcases hz with hz | hz
  · have hzr : riemannianEDistOf (H.stageMetric (H.activeStage s) τ)
        (seedTrace.point (H.activeStage s) (H.activeStage_mono has) (H.activeStage_mono hsT)) z <
          ENNReal.ofReal (r / 50) :=
      hz.trans_le (ENNReal.ofReal_le_ofReal hℓr)
    have h : Real.sqrt (normSq0S (H.stageMetric (H.activeStage s) t) z 4
        (metricRm04At (H.stageMetric (H.activeStage s) t) z)) ≤ 1 / r ^ 2 :=
      H.seed_rmNorm_le_of_smallParabolic haT hsmall hclock seedTrace τ
        (by change (aSeed : ℝ) ≤ t; linarith) (by change t ≤ (T : ℝ); linarith)
        (H.activeStage s) hk _ _ z hzr
    exact h.trans hKr
  · have hfix : Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage s) t) (a₀ + t) z :=
      H.inFixedHamiltonIveyRegion_stage hpin τ (H.activeStage s) hk z
    have hQt : 1 ≤ Q * t := by nlinarith
    exact (sqrt_rmNormSq_le_of_hamiltonIvey_scalar _ z ha₀ (by linarith) hQ hQt hC hfix
      (hscal x hx t h1 h2 h3 z hz)).trans hKC

theorem hRic_of_seed_pinching (H : ObservedHistory.{u})
    {T aSeed s : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ T)
    {p : (H.stageAt T).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H T p r)
    (hclock : (aSeed : ℝ) = (T : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) p)
    (y : (H.stageAt s).Carrier) {Q θ Rad ℓ K C a₀ : ℝ}
    (hℓ : 0 < ℓ) (hKℓ : K * ℓ ^ 2 ≤ 1) (hℓr : ℓ ≤ r / 50) (hKr : 1 / r ^ 2 ≤ K)
    (hQ : 0 < Q) (hlate : 1 ≤ Q * ((s : ℝ) - θ / Q)) (ha₀ : 0 ≤ a₀) (hC : 0 ≤ C)
    (hKC : 2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)) * Q ≤ K)
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (hscal : ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : aSeed ≤ v) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage s) (H.activeStage_mono hvs) x,
      ∀ (e : Fin H.eventCount) (h3 : H.activeStage v ≤ e.castSucc)
        (h4 : e.succ ≤ H.activeStage s) (t' : ℝ),
        (v : ℝ) < t' → H.time e.castSucc < t' → t' < H.time e.succ →
      ∀ z : (H.stage e.castSucc).Carrier,
        riemannianEDistOf (H.stageMetric e.castSucc t')
            (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z < ENNReal.ofReal ℓ →
        metricScalarAt (H.stageMetric e.castSucc t') z ≤ C * Q) :
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : aSeed ≤ v) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage s) (H.activeStage_mono hvs) x,
      ∀ (e : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ e.castSucc)
        (h2 : e.succ ≤ H.activeStage T) (h3 : H.activeStage v ≤ e.castSucc)
        (h4 : e.succ ≤ H.activeStage s) (t' : ℝ),
        (v : ℝ) < t' → H.time e.castSucc < t' → t' < H.time e.succ →
      ∀ z : (H.stage e.castSucc).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        (riemannianEDistOf (H.stageMetric e.castSucc t')
            (seedTrace.point e.castSucc h1 (e.castSucc_lt_succ.le.trans h2)) z <
            ENNReal.ofReal ℓ ∨
          riemannianEDistOf (H.stageMetric e.castSucc t')
            (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z < ENNReal.ofReal ℓ) →
        ricciTensor (H.stageMetric e.castSucc t') z ξ ξ ≤
          (3 / ℓ ^ 2) * (H.stageMetric e.castSucc t').inner z ξ ξ := by
  intro x hx v hav hvs hθv tr e h1 h2 h3 h4 t' ht1 ht2 ht3 z ξ hz
  have hav' : (aSeed : ℝ) ≤ v := hav
  have hsw : 0 < (s : ℝ) - θ / Q := by
    by_contra hneg
    have hle := not_lt.mp hneg
    nlinarith
  have ht0 : 0 ≤ t' := (H.time_nonneg _).trans ht2.le
  have hτT : t' ≤ (T : ℝ) :=
    ht3.le.trans ((H.time_strictMono.monotone h2).trans (H.activeStage_time_le T))
  let τ : Icc (0 : ℝ) H.horizon := ⟨t', ht0, hτT.trans T.2.2⟩
  have hk : H.activeStage τ = e.castSucc := H.activeStage_eq_castSucc e τ ht2.le ht3
  have hK : Real.sqrt (normSq0S (H.stageMetric e.castSucc t') z 4
      (metricRm04At (H.stageMetric e.castSucc t') z)) ≤ K := by
    rcases hz with hz | hz
    · have hzr : riemannianEDistOf (H.stageMetric e.castSucc τ)
          (seedTrace.point e.castSucc h1 (e.castSucc_lt_succ.le.trans h2)) z <
            ENNReal.ofReal (r / 50) :=
        hz.trans_le (ENNReal.ofReal_le_ofReal hℓr)
      have h : Real.sqrt (normSq0S (H.stageMetric e.castSucc t') z 4
          (metricRm04At (H.stageMetric e.castSucc t') z)) ≤ 1 / r ^ 2 :=
        H.seed_rmNorm_le_of_smallParabolic haT hsmall hclock seedTrace τ
          (by change (aSeed : ℝ) ≤ t'; linarith) (by change t' ≤ (T : ℝ); exact hτT)
          e.castSucc hk _ _ z hzr
      exact h.trans hKr
    · have hfix : Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric e.castSucc t') (a₀ + t') z :=
        H.inFixedHamiltonIveyRegion_stage hpin τ e.castSucc hk z
      have hvt : (s : ℝ) - θ / Q < t' := lt_of_le_of_lt hθv ht1
      have hQt : 1 ≤ Q * t' := by nlinarith
      exact (sqrt_rmNormSq_le_of_hamiltonIvey_scalar _ z ha₀ (by linarith) hQ hQt hC hfix
        (hscal x hx v hav hvs hθv tr e h3 h4 t' ht1 ht2 ht3 z hz)).trans hKC
  have hg : 0 ≤ (H.stageMetric e.castSucc t').inner z ξ ξ := metric_inner_self_nonneg _ z ξ
  have hK' : K ≤ 1 / ℓ ^ 2 := by
    rw [le_div_iff₀ (pow_pos hℓ 2)]
    exact hKℓ
  calc ricciTensor (H.stageMetric e.castSucc t') z ξ ξ ≤
        3 * K * (H.stageMetric e.castSucc t').inner z ξ ξ :=
        ricciTensor_le_of_sqrt_rmNormSq_le _ z hK ξ
    _ ≤ (3 / ℓ ^ 2) * (H.stageMetric e.castSucc t').inner z ξ ξ := by
      apply mul_le_mul_of_nonneg_right _ hg
      calc 3 * K ≤ 3 * (1 / ℓ ^ 2) := by linarith
        _ = 3 / ℓ ^ 2 := by ring

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.LongTime.Dist
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem seq_scale_bounds {K R r : ℝ} (hK1 : 1 ≤ K) (hR : 0 < R) (hr : 0 < r)
    (hX : 2500 * K ≤ R * r ^ 2) :
    1 / Real.sqrt K / Real.sqrt R ≤ r / 50 ∧ 1 / r ^ 2 ≤ K * R ∧
      K * R * (1 / Real.sqrt K / Real.sqrt R) ^ 2 ≤ 1 ∧ 1 / Real.sqrt K / Real.sqrt R ≤
        1 / Real.sqrt R := by
  have hKpos : 0 < K := by linarith
  have hsK : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr hK1
  have hsq : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hℓ1 : 1 / Real.sqrt K ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hsK
  have hX1 : 2500 ≤ R * r ^ 2 := by nlinarith
  have h4 : 1 / Real.sqrt K / Real.sqrt R ≤ 1 / Real.sqrt R :=
    div_le_div_of_nonneg_right hℓ1 hsq.le
  refine ⟨?_, ?_, ?_, h4⟩
  · have hy2 : (r * Real.sqrt R) ^ 2 = R * r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hR.le]
      ring
    have hy0 : 0 ≤ r * Real.sqrt R := mul_nonneg hr.le hsq.le
    have h50 : 50 ≤ r * Real.sqrt R := by nlinarith
    refine h4.trans ?_
    rw [div_le_div_iff₀ hsq (by norm_num)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have h1 : R * r ^ 2 ≤ K * (R * r ^ 2) := le_mul_of_one_le_left (by positivity) hK1
    nlinarith
  · have heq : K * R * (1 / Real.sqrt K / Real.sqrt R) ^ 2 = 1 := by
      rw [div_pow, div_pow, one_pow, Real.sq_sqrt hKpos.le, Real.sq_sqrt hR.le]
      field_simp
    exact heq.le

theorem exists_uniformRmNormSqBound_and_ricciTensorBound_of_pinching (Hs : ℕ → EventData.ObservedHistory.{u})
    (t : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (p : ∀ n, ((Hs n).stageAt (t n)).Carrier)
    (aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (haT : ∀ n, aSeed n ≤ t n)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage (aSeed n))
      ((Hs n).activeStage (t n)) ((Hs n).activeStage_mono (haT n)) (p n))
    (s : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (hst : ∀ n, s n ≤ t n) (has : ∀ n, aSeed n ≤ s n)
    (y : ∀ n, ((Hs n).stageAt (s n)).Carrier) (R r : ℕ → ℝ) (hR : ∀ᶠ n in atTop, 0 < R n)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hs n) (t n) (p n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2)
    (hX : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ (s n : ℝ) - T / R n)
    (hlate : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, 1 ≤ R n * ((s n : ℝ) - T / R n))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ n (τ : Icc (0 : ℝ) (Hs n).horizon) (x : ((Hs n).stageAt τ).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Hs n).stageMetric ((Hs n).activeStage τ) τ) (a₀ + τ) x)
    (hscal : ∀ D T : ℝ, 0 < D → 0 < T → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ τ : ℝ, (s n : ℝ) - T / R n < τ → (Hs n).time ((Hs n).activeStage (s n)) < τ →
          τ < s n →
        ∀ z : ((Hs n).stageAt (s n)).Carrier,
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) x z <
            ENNReal.ofReal (1 / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) z ≤ C * R n) ∧
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
          (s n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
          ((Hs n).activeStage_mono hvs) x,
        ∀ (e : Fin (Hs n).eventCount) (h3 : (Hs n).activeStage v ≤ e.castSucc)
          (h4 : e.succ ≤ (Hs n).activeStage (s n)) (t' : ℝ),
          (v : ℝ) < t' → (Hs n).time e.castSucc < t' → t' < (Hs n).time e.succ →
        ∀ z : ((Hs n).stage e.castSucc).Carrier,
          riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
              (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z <
            ENNReal.ofReal (1 / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric e.castSucc t') z ≤ C * R n)) :
    ∀ D T : ℝ, 0 < D → 0 < T → ∃ ℓ K : ℝ, 0 < ℓ ∧ K * ℓ ^ 2 ≤ 1 ∧ ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ τ : ℝ, (s n : ℝ) - T / R n < τ → (Hs n).time ((Hs n).activeStage (s n)) < τ →
          τ < s n →
        ∀ z : ((Hs n).stageAt (s n)).Carrier,
          (riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ)
              ((seedTrace n).point ((Hs n).activeStage (s n))
                ((Hs n).activeStage_mono (has n)) ((Hs n).activeStage_mono (hst n))) z <
              ENNReal.ofReal (ℓ / Real.sqrt (R n)) ∨
            riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) x z <
              ENNReal.ofReal (ℓ / Real.sqrt (R n))) →
          Real.sqrt (normSq0S ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) z 4
            (metricRm04At ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) z)) ≤ K * R n) ∧
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
          (s n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
          ((Hs n).activeStage_mono hvs) x,
        ∀ (e : Fin (Hs n).eventCount) (h1 : (Hs n).activeStage (aSeed n) ≤ e.castSucc)
          (h2 : e.succ ≤ (Hs n).activeStage (t n)) (h3 : (Hs n).activeStage v ≤ e.castSucc)
          (h4 : e.succ ≤ (Hs n).activeStage (s n)) (t' : ℝ),
          (v : ℝ) < t' → (Hs n).time e.castSucc < t' → t' < (Hs n).time e.succ →
        ∀ z : ((Hs n).stage e.castSucc).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
          (riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
              ((seedTrace n).point e.castSucc h1 (e.castSucc_lt_succ.le.trans h2)) z <
              ENNReal.ofReal (ℓ / Real.sqrt (R n)) ∨
            riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
              (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z <
              ENNReal.ofReal (ℓ / Real.sqrt (R n))) →
          ricciTensor ((Hs n).stageMetric e.castSucc t') z ξ ξ ≤
            (3 / (ℓ / Real.sqrt (R n)) ^ 2) *
              ((Hs n).stageMetric e.castSucc t').inner z ξ ξ) := by
  intro D T hD hT
  obtain ⟨C, hC, hev⟩ := hscal D T hD hT
  obtain ⟨K, hK1, hKp⟩ : ∃ K : ℝ, 1 ≤ K ∧
      2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)) ≤ K :=
    ⟨max 1 _, le_max_left _ _, le_max_right _ _⟩
  have hKpos : 0 < K := by linarith
  refine ⟨1 / Real.sqrt K, K, by positivity, ?_, ?_⟩
  · rw [div_pow, one_pow, Real.sq_sqrt hKpos.le]
    rw [mul_one_div_cancel hKpos.ne']
  filter_upwards [hev, hR, hwin T hT, hlate T hT, hX.eventually_ge_atTop (2500 * K)] with n hn
    hRn hwn hln hXn
  obtain ⟨hsc1, hsc2⟩ := hn
  obtain ⟨hℓr, hKr, hKℓ, hℓ1⟩ := seq_scale_bounds hK1 hRn (hsmall n).1 hXn
  have hKC : 2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)) * R n ≤ K * R n :=
    mul_le_mul_of_nonneg_right hKp hRn.le
  have hball : ENNReal.ofReal (1 / Real.sqrt K / Real.sqrt (R n)) ≤
      ENNReal.ofReal (1 / Real.sqrt (R n)) := ENNReal.ofReal_le_ofReal hℓ1
  refine ⟨?_, ?_⟩
  · exact (Hs n).hRm_of_seed_pinching (haT n) (hst n) (has n) (hsmall n) (hclock n)
      (seedTrace n) (y n) hwn hℓr hKr hRn hln ha₀ hC hKC (hpin n)
      (fun x hx τ h1 h2 h3 z hz => hsc1 x hx τ h1 h2 h3 z (hz.trans_le hball))
  · have hℓn : 0 < 1 / Real.sqrt K / Real.sqrt (R n) := by
      have := Real.sqrt_pos.2 hRn
      positivity
    exact (Hs n).hRic_of_seed_pinching (haT n) (hsmall n) (hclock n) (seedTrace n) (y n)
      hℓn hKℓ hℓr hKr hRn hln ha₀ hC hKC (hpin n)
      (fun x hx v hav hvs hθv tr e h3 h4 t' ht1 ht2 ht3 z hz =>
        hsc2 x hx v hav hvs hθv tr e h3 h4 t' ht1 ht2 ht3 z (hz.trans_le hball))

end DifferentialGeometry.RicciFlow.LongTime.Dist
