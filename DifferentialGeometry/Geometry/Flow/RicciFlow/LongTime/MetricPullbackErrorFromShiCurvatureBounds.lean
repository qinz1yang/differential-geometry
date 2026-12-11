module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.R3Sqrt
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RefJetsU
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PullbackMetricCurvatureComparison
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Component
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricPullbackErrorCore
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem wbN (H : FiniteVolumeHyperbolicModel.{u}) {R ε : ℝ} (k : ℕ) (hR : 0 < R) (hε : 0 < ε)
    {KShi : ℝ} (hKShi : 0 ≤ KShi) :
    ∃ δ' η₀ : ℝ, 0 < δ' ∧ δ' ≤ 1 ∧ 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧
      ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
        (g : ℝ → SmoothRiemannianMetric (𝓡 3) N) (f : H.Carrier → N) (t : ℝ), 0 < t →
        ∀ (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (ballU H R))
          (hinj : ∀ y ∈ ballU H R, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y)),
        (∃ (D : Analysis.TimeInterval.RealTimeInterval) (S' : SolutionBasic.SolutionFamily (I := 𝓡 3) (M := ballU H R)),
          IsSolutionOn S' D ∧ Icc t (2 * t) ⊆ D.regular ∧
          (∀ (x₀ : ballU H R) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
            ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
              (fun p : ℝ × ballU H R => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
                (S'.metric p.1) x₀ p.2 i j)
              (Icc t (2 * t) ×ˢ
                (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
          (∀ r ∈ Icc t (2 * t),
            S'.metric r = pullbackRestrict H (g r) f (ballU H R) hF hinj)) →
        (∀ s ≤ k + 1, ∀ r ∈ Icc t (2 * t), ∀ x : ballU H R,
          (x : H.Carrier) ∈ riemannianBallOf H.metric H.basepoint
            (2 * R - R / (((k + 1 : ℕ) : ℝ) + 1) / 2) →
          normSq0S (pullbackRestrict H (g r) f (ballU H R) hF hinj) x (2 + s)
            (Bounds.ricCovTower (pullbackRestrict H (g r) f (ballU H R) hF hinj)
              (pullbackRestrict H (g r) f (ballU H R) hF hinj) s x) * r ^ (2 + s) ≤
            KShi ^ 2) →
        (∀ j ≤ k + 3, ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          Geometry.Hyperbolic.ckErr H (g t) t⁻¹ f j p < δ') →
        (∀ r ∈ Icc t (2 * t), ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          Geometry.Hyperbolic.ckErr H (g r) r⁻¹ f 0 p < η₀) →
        (∀ r ∈ Icc t (2 * t), ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          ∀ V : TangentSpace (𝓡 3) (f p),
            |2 * r * ricciTensor (g r) (f p) V V + (g r).inner (f p) V V| ≤
              η₀ * (g r).inner (f p) V V) →
        ∀ j ≤ k, ∀ s ∈ Icc t (2 * t), ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
          Geometry.Hyperbolic.ckErr H (g s) s⁻¹ f j p < ε := by
  classical
  let U : Opens H.Carrier := ballU H R
  have hU : ∀ y : H.Carrier, y ∈ riemannianBallOf H.metric H.basepoint (2 * R) → y ∈ U := fun y hy => hy
  let ℓ : ℝ := R / (((k + 1 : ℕ) : ℝ) + 1)
  have hℓ : 0 < ℓ := div_pos hR (Nat.cast_add_one_pos (k + 1))
  let Kc : Set U := {x | riemannianEDistOf H.metric H.basepoint (x : H.Carrier) ≤
    ENNReal.ofReal (2 * R - ℓ)}
  have hℓR : ℓ ≤ R := by
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
      linarith only [Nat.cast_nonneg (α := ℝ) (k + 1)]
    exact div_le_self hR.le this
  have hKc : IsCompact Kc := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have himg : (Subtype.val '' Kc : Set H.Carrier) =
        {y : H.Carrier | riemannianEDistOf H.metric H.basepoint y ≤ ENNReal.ofReal (2 * R - ℓ)} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        refine ⟨⟨y, ?_⟩, hy, rfl⟩
        exact lt_of_le_of_lt hy (ENNReal.ofReal_lt_ofReal_iff
          (by linarith only [hℓR, hR]) |>.2 (by linarith only [hℓ]))
    rw [himg]
    exact FiniteVolumeHyperbolicModel.isCompact_closedBall H (2 * R - ℓ)
  let V : Set U := {x | (x : H.Carrier) ∈ riemannianBallOf H.metric H.basepoint (2 * R - ℓ / 2)}
  have hV : IsOpen V := (DifferentialGeometry.Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint (2 * R - ℓ / 2)).preimage continuous_subtype_val
  have hKV : Kc ⊆ V := by
    intro x hx
    exact lt_of_le_of_lt hx (ENNReal.ofReal_lt_ofReal_iff
      (by linarith only [hℓR, hR]) |>.2 (by linarith only [hℓ]))
  obtain ⟨B0, hB00, hB⟩ := hReferenceJets H U k (fun _ => Kc) hKc V hV hKV
    (Λ := 2) (KShi := KShi) (by norm_num) hKShi (fun _ => 1)
    (fun _ => zero_le_one)
  let B : ℝ := max B0 1
  have hB1 : 1 ≤ B := le_max_right _ _
  let ε' : ℝ := wbEta k ℓ B ε
  have hε' : 0 < ε' := wbEta_pos k hℓ hε
  let η₀ : ℝ := min (1 / 2 : ℝ) (ε' / 6)
  have hη_le_half : η₀ ≤ 1 / 2 := min_le_left _ _
  have hη_le_sixth : η₀ ≤ ε' / 6 := min_le_right _ _
  have hη_positive : 0 < η₀ := by
    change (0 : ℝ) < min (1 / 2 : ℝ) (ε' / 6)
    exact lt_min (by norm_num) (div_pos hε' (by norm_num))
  refine ⟨min 1 (ε / 2), η₀, lt_min one_pos (half_pos hε), min_le_left _ _,
    hη_positive, hη_le_half, ?_⟩
  intro N _ _ _ _ _ g f t ht hF hinj hLF hShi h0 hC0 hdef
  obtain ⟨D, S', hS, hreg, hgram, hmet⟩ := hLF
  have hbd : ∀ r ∈ Icc t (2 * t), ∀ x : U, ∀ v : TangentSpace (𝓡 3) x,
      (1 / 2) * (r * H.metric.inner x v v) ≤ (pullbackRestrict H (g r) f U hF hinj).inner x v v ∧
      (pullbackRestrict H (g r) f U hF hinj).inner x v v ≤
        (1 + η₀) * (r * H.metric.inner x v v) := by
    intro r hr x v
    have hr0 : 0 < r := ht.trans_le hr.1
    have h1 := abs_pullback_sub_le H (g r) r⁻¹ f x (hC0 r hr x x.2) v
    rw [(ricci_pullbackRestrict H (g r) f U hF hinj x v).2]
    have hv0 : 0 ≤ H.metric.inner x v v := metric_inner_self_nonneg _ _ _
    obtain ⟨hlo, hhi⟩ := abs_le.1 h1
    set P := (g r).inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v)
    have e : P = r * (r⁻¹ * P) := by rw [← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
    constructor
    · rw [e]
      have hηv : η₀ * H.metric.inner x v v ≤ (1 / 2) * H.metric.inner x v v :=
        mul_le_mul_of_nonneg_right hη_le_half hv0
      have : (1 / 2) * H.metric.inner x v v ≤ r⁻¹ * P := by
        linarith only [hlo, hηv]
      calc
        (1 / 2) * (r * H.metric.inner x v v) = r * ((1 / 2) * H.metric.inner x v v) := by ring
        _ ≤ r * (r⁻¹ * P) := mul_le_mul_of_nonneg_left this hr0.le
    · rw [e]
      have : r⁻¹ * P ≤ (1 + η₀) * H.metric.inner x v v := by linarith only [hhi]
      calc
        r * (r⁻¹ * P) ≤ r * ((1 + η₀) * H.metric.inner x v v) :=
          mul_le_mul_of_nonneg_left this hr0.le
        _ = (1 + η₀) * (r * H.metric.inner x v v) := by ring
  have hmet' : ∀ r ∈ Icc t (2 * t), S'.metric r = pullbackRestrict H (g r) f U hF hinj := hmet
  have hr0' : ∀ r ∈ Icc t (2 * t), 0 < r := fun r hr => ht.trans_le hr.1
  have hequiv : ∀ r ∈ Icc t (2 * t), ∀ x ∈ V, ∀ v : TangentSpace (𝓡 3) x,
      (2 : ℝ)⁻¹ * (r * (H.metric.restrictOpen U).inner x v v) ≤
          (pullbackRestrict H (g r) f U hF hinj).inner x v v ∧
        (pullbackRestrict H (g r) f U hF hinj).inner x v v ≤
          2 * (r * (H.metric.restrictOpen U).inner x v v) := by
    intro r hr x _ v
    obtain ⟨a, b⟩ := hbd r hr x v
    have hv0 : 0 ≤ H.metric.inner x v v := metric_inner_self_nonneg _ _ _
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    have hrv : 0 ≤ r * H.metric.inner x v v := mul_nonneg (hr0' r hr).le hv0
    constructor
    · simpa only [one_div] using a
    · exact b.trans (mul_le_mul_of_nonneg_right (by linarith only [hη_le_half]) hrv)
  have hinit : ∀ q, 1 ≤ q → q ≤ k + 1 → ∀ x ∈ V,
      Real.sqrt (normSq0S (H.metric.restrictOpen U) x (q + 2)
        (metricCovDeriv (pullbackRestrict H (g t) f U hF hinj) (H.metric.restrictOpen U) q x)) ≤
        (fun _ => (1 : ℝ)) q * t := by
    intro q hq1 hqk x _
    have hlt : Geometry.Hyperbolic.ckErr H (g t) t⁻¹ f q x < 1 :=
      lt_of_lt_of_le (h0 q (Nat.le_trans hqk (Nat.add_le_add_left (by decide : 1 ≤ 3) k)) x x.2)
        (min_le_left _ _)
    rw [metricPullbackError_eq_metricDerivNorm H (g t) t⁻¹ (inv_pos.2 ht) f U hF hinj q x,
      pullbackRestrict_scale H (g t) t⁻¹ (inv_pos.2 ht) f U hF hinj] at hlt
    obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, (Nat.sub_add_cancel hq1).symm⟩
    have e := metricDerivNorm_succ_self_reference (I := 𝓡 3)
      (scaleMetric t⁻¹ (inv_pos.2 ht) (pullbackRestrict H (g t) f U hF hinj))
      (H.metric.restrictOpen U) a x
    rw [e, metricCovDerivNorm_scaleMetric_left] at hlt
    have h2 : Real.sqrt (normSq0S (H.metric.restrictOpen U) x (a + 1 + 2)
        (metricCovDeriv (pullbackRestrict H (g t) f U hF hinj) (H.metric.restrictOpen U)
          (a + 1) x)) < t := by
      set s0 := Real.sqrt (normSq0S (H.metric.restrictOpen U) x (a + 1 + 2)
        (metricCovDeriv (pullbackRestrict H (g t) f U hF hinj) (H.metric.restrictOpen U)
          (a + 1) x)) with hs0
      calc s0 = t * (t⁻¹ * s0) := by rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
        _ < t * 1 := mul_lt_mul_of_pos_left hlt ht
        _ = t := mul_one t
    simpa only [one_mul] using h2.le
  have hdef0 : ∀ r ∈ Ioo t (2 * t), ∀ x ∈ ballLevel H U R (k + 1) (0 + 1),
      Real.sqrt (normSq0S (H.metric.restrictOpen U) x (0 + 2)
        (defectJet S' (H.metric.restrictOpen U) 0 r x)) ≤ wbEta k ℓ B ε * r := by
    intro r hr x _
    have hrI : r ∈ Icc t (2 * t) := Ioo_subset_Icc_self hr
    have hr0 := hr0' r hrI
    have hq : ∀ w : TangentSpace (𝓡 3) x,
        |(S'.metric r).inner x w w + 2 * r * ricciTensor (S'.metric r) x w w| ≤
          (η₀ * (1 + η₀) * r) * (H.metric.restrictOpen U).inner x w w := by
      intro w
      rw [hmet' r hrI]
      obtain ⟨hR1, hI1⟩ := ricci_pullbackRestrict H (g r) f U hF hinj x w
      rw [hR1, hI1, add_comm]
      have hd := hdef r hrI x x.2 (mfderiv (𝓡 3) (𝓡 3) f x w)
      have hb := (hbd r hrI x w).2
      rw [hI1] at hb
      rw [SmoothRiemannianMetric.restrictOpen_inner]
      refine hd.trans ?_
      calc
        η₀ * (g r).inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x w) (mfderiv (𝓡 3) (𝓡 3) f x w) ≤
            η₀ * ((1 + η₀) * (r * H.metric.inner x w w)) :=
          mul_le_mul_of_nonneg_left hb hη_positive.le
        _ = (η₀ * (1 + η₀) * r) * H.metric.inner x w w := by ring
    have := sqrt_normSq0S_defect0_le S' (H.metric.restrictOpen U) r x
      (mul_nonneg (mul_nonneg hη_positive.le (by linarith only [hη_positive])) hr0.le) hq
    refine this.trans ?_
    have hη_double : 1 + η₀ ≤ 2 := by linarith only [hη_le_half]
    have hcoef : 3 * (η₀ * (1 + η₀)) ≤ ε' := by
      calc
        3 * (η₀ * (1 + η₀)) ≤ 3 * (η₀ * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_double hη_positive.le) (by norm_num)
        _ = 6 * η₀ := by ring
        _ ≤ ε' := by linarith only [hη_le_sixth]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hr0.le
  have hRef : ∀ j ≤ k + 1, ∀ r ∈ Ioo t (2 * t), ∀ x ∈ ballLevel H U R (k + 1) (0 + 1),
      Real.sqrt (normSq0S (H.metric.restrictOpen U) x (j + 2)
        (defectJet S' (H.metric.restrictOpen U) j r x)) ≤ B * r := by
    intro j hj r hr x hx
    have hxK : x ∈ (fun _ : ℕ => Kc) 0 := by
      change riemannianEDistOf H.metric H.basepoint (x : H.Carrier) ≤ ENNReal.ofReal (2 * R - ℓ)
      have hx' : riemannianEDistOf H.metric H.basepoint (x : H.Carrier) <
          ENNReal.ofReal (2 * R - ((0 + 1 : ℕ) : ℝ) * (R / (((k + 1 : ℕ) : ℝ) + 1))) := hx
      have e : (2 * R - ((0 + 1 : ℕ) : ℝ) * (R / (((k + 1 : ℕ) : ℝ) + 1))) = 2 * R - ℓ := by
        simp [ℓ]
      rw [e] at hx'
      exact hx'.le
    have := hB g f hF hinj t (2 * t) ht le_rfl hequiv hShi hinit
      D S' hS hreg hmet' j hj r hr x hxK
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hr0' r (Ioo_subset_Icc_self hr)).le)
  have hgeo := fun (j : ℕ) (hj : j < k) => LongTime.hgeo H U hR hU (k + 1) (j + 1) (Nat.succ_lt_succ hj)
  intro j hj s hs p hp
  have hpU : p ∈ (U : Set H.Carrier) :=
    DifferentialGeometry.riemannianBallOf_mono H.metric H.basepoint (by linarith only [hR]) hp
  exact wbCore H g f U hF hinj k (fun j => ballLevel H U R (k + 1) (j + 1))
    (fun j => ballLevel_succ_subset H U hR (k + 1) (j + 1)) hℓ hB1 hε ht S' hS hreg hgram hmet'
    hRef hgeo hdef0
    (fun i hi y hy => lt_of_lt_of_le (h0 i (Nat.le_trans hi (Nat.le_add_right k 3)) y
      (ballLevel_zero_subset H U R (k + 1)
        (ballLevel_subset_zero H U hR (k + 1) hy))) (min_le_right _ _))
    j hj s hs ⟨p, hpU⟩ (ball_subset_ballLevel H U hR (k + 1) (x := ⟨p, hpU⟩) hp)

theorem wbN_of_hShi
    (hShi : ∀ (H : FiniteVolumeHyperbolicModel.{u}) (R ε : ℝ) (k : ℕ), 0 < R → 0 < ε →
      ∃ KShi : ℝ, 0 ≤ KShi ∧ ∀ δ' η₀ : ℝ, 0 < δ' → δ' ≤ 1 → 0 < η₀ → η₀ ≤ 1 / 2 →
      ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
        (g : ℝ → SmoothRiemannianMetric (𝓡 3) N) (f : H.Carrier → N) (t : ℝ), 0 < t →
        ∀ (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (ballU H R))
          (hinj : ∀ y ∈ ballU H R, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y)),
        (∃ (D : Analysis.TimeInterval.RealTimeInterval) (S' : SolutionBasic.SolutionFamily (I := 𝓡 3) (M := ballU H R)),
          IsSolutionOn S' D ∧ Icc t (2 * t) ⊆ D.regular ∧
          (∀ (x₀ : ballU H R) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
            ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
              (fun p : ℝ × ballU H R => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
                (S'.metric p.1) x₀ p.2 i j)
              (Icc t (2 * t) ×ˢ
                (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
          (∀ r ∈ Icc t (2 * t),
            S'.metric r = pullbackRestrict H (g r) f (ballU H R) hF hinj)) →
        (∀ j ≤ k + 3, ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          Geometry.Hyperbolic.ckErr H (g t) t⁻¹ f j p < δ') →
        (∀ r ∈ Icc t (2 * t), ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          Geometry.Hyperbolic.ckErr H (g r) r⁻¹ f 0 p < η₀) →
        (∀ r ∈ Icc t (2 * t), ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          ∀ V : TangentSpace (𝓡 3) (f p),
            |2 * r * ricciTensor (g r) (f p) V V + (g r).inner (f p) V V| ≤
              η₀ * (g r).inner (f p) V V) →
        ∀ s ≤ k + 1, ∀ r ∈ Icc t (2 * t), ∀ x : ballU H R,
          (x : H.Carrier) ∈ riemannianBallOf H.metric H.basepoint
            (2 * R - R / (((k + 1 : ℕ) : ℝ) + 1) / 2) →
          normSq0S (pullbackRestrict H (g r) f (ballU H R) hF hinj) x (2 + s)
            (Bounds.ricCovTower (pullbackRestrict H (g r) f (ballU H R) hF hinj)
              (pullbackRestrict H (g r) f (ballU H R) hF hinj) s x) * r ^ (2 + s) ≤
            KShi ^ 2)
    (H : FiniteVolumeHyperbolicModel.{u}) {R ε : ℝ} (k : ℕ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ' η₀ : ℝ, 0 < δ' ∧ δ' ≤ 1 ∧ 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧
      ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
        (g : ℝ → SmoothRiemannianMetric (𝓡 3) N) (f : H.Carrier → N) (t : ℝ), 0 < t →
        ∀ (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (ballU H R))
          (hinj : ∀ y ∈ ballU H R, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y)),
        (∃ (D : Analysis.TimeInterval.RealTimeInterval) (S' : SolutionBasic.SolutionFamily (I := 𝓡 3) (M := ballU H R)),
          IsSolutionOn S' D ∧ Icc t (2 * t) ⊆ D.regular ∧
          (∀ (x₀ : ballU H R) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
            ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
              (fun p : ℝ × ballU H R => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
                (S'.metric p.1) x₀ p.2 i j)
              (Icc t (2 * t) ×ˢ
                (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
          (∀ r ∈ Icc t (2 * t),
            S'.metric r = pullbackRestrict H (g r) f (ballU H R) hF hinj)) →
        (∀ j ≤ k + 3, ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          Geometry.Hyperbolic.ckErr H (g t) t⁻¹ f j p < δ') →
        (∀ r ∈ Icc t (2 * t), ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          Geometry.Hyperbolic.ckErr H (g r) r⁻¹ f 0 p < η₀) →
        (∀ r ∈ Icc t (2 * t), ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          ∀ V : TangentSpace (𝓡 3) (f p),
            |2 * r * ricciTensor (g r) (f p) V V + (g r).inner (f p) V V| ≤
              η₀ * (g r).inner (f p) V V) →
        ∀ j ≤ k, ∀ s ∈ Icc t (2 * t), ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
          Geometry.Hyperbolic.ckErr H (g s) s⁻¹ f j p < ε := by
  obtain ⟨KShi, hK0, hS⟩ := hShi H R ε k hR hε
  obtain ⟨δ', η₀, hδ, hδ1, hη, hη1, hmain⟩ := wbN H k hR hε hK0
  refine ⟨δ', η₀, hδ, hδ1, hη, hη1, ?_⟩
  intro N _ _ _ _ _ g f t ht hF hinj hLF h0 hC0 hdef
  exact hmain g f t ht hF hinj hLF (hS δ' η₀ hδ hδ1 hη hη1 g f t ht hF hinj hLF h0 hC0 hdef)
    h0 hC0 hdef

end DifferentialGeometry.RicciFlow.LongTime
