module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.InitialLocalCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ShiInitial
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ShiScale
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem hShi_gen (H : FiniteVolumeHyperbolicModel.{u}) {R ρ : ℝ} (M : ℕ) (hR : 0 < R) (hρ : 0 < ρ) :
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
        (∀ j ≤ M + 2, ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          Geometry.Hyperbolic.ckErr H (g t) t⁻¹ f j p < δ') →
        (∀ r ∈ Icc t (2 * t), ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          Geometry.Hyperbolic.ckErr H (g r) r⁻¹ f 0 p < η₀) →
        (∀ r ∈ Icc t (2 * t), ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          ∀ V : TangentSpace (𝓡 3) (f p),
            |2 * r * ricciTensor (g r) (f p) V V + (g r).inner (f p) V V| ≤
              η₀ * (g r).inner (f p) V V) →
        ∀ s ≤ M, ∀ r ∈ Icc t (2 * t), ∀ x : ballU H R,
          (x : H.Carrier) ∈ riemannianBallOf H.metric H.basepoint (2 * R - ρ) →
          normSq0S (pullbackRestrict H (g r) f (ballU H R) hF hinj) x (2 + s)
            (Bounds.ricCovTower (pullbackRestrict H (g r) f (ballU H R) hF hinj)
              (pullbackRestrict H (g r) f (ballU H R) hF hinj) s x) * r ^ (2 + s) ≤
            KShi ^ 2 := by
  classical
  have := sigmaCompact_ballU H R
  choose Aref hAref0 hAref using fun j : ℕ =>
    FiniteVolumeHyperbolicModel.exists_curvDerivNorm_bound_on_ball H (2 * R) j
  choose Cs hCs hCspec using fun j : ℕ =>
    exists_initCurv (X := ballU H R) j (Aref j) (hAref0 j)
  obtain ⟨B, hB1, hBspec⟩ := exists_uniform_initial_curvature_derivative_bound_on_compact_ball.{u, 0, 0}
    (I := 𝓡 3) M 1 (ρ / 4) (189 ^ 2) one_pos (by positivity) (fun k => Cs k ^ 2)
    (fun k _ _ => sq_nonneg (Cs k))
  refine ⟨Real.sqrt (3 ^ (M + 4) * 2 ^ (2 + M) * B), Real.sqrt_nonneg _, ?_⟩
  intro δ' η₀ hδ hδ1 hη hη1 N _ _ _ _ _ g f t ht hF hinj hLF h0 hC0 hdef s hs r hr x hx
  obtain ⟨D, S', hS, hreg, hgram, hmet⟩ := hLF
  have ht2 : t ∈ Icc t (2 * t) := ⟨le_rfl, by linarith only [ht]⟩
  have hz : t ∈ D.carrier := D.regular_subset (hreg ht2)
  let U : Opens H.Carrier := ballU H R
  let G : SmoothRiemannianMetric (𝓡 3) U := H.metric.restrictOpen U
  let metricInner (g₀ : SmoothRiemannianMetric (𝓡 3) U) (y : U)
      (v w : TangentSpace (𝓡 3) y) : ℝ := g₀.inner (B := U) y v w
  let tangentChart (y : U) :=
    trivializationAt (B := U) (EuclideanSpace ℝ (Fin 3)) (fun y : U => TangentSpace (𝓡 3) y) y
  let S := parabolicSolution (I := 𝓡 3) (M := U) S' t t⁻¹ (inv_pos.2 ht)
  have hpt : ∀ τ : ℝ, parabolicTime t t⁻¹ τ = t + τ * t := fun τ => by
    unfold parabolicTime; rw [div_inv_eq_mul]
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, t + τ * t ∈ Icc t (2 * t) := fun τ hτ =>
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.1 ht.le),
      by linarith only [mul_le_mul_of_nonneg_right hτ.2 ht.le]⟩
  have hg0 : S.metric 0 =
      pullbackRestrict H (scaleMetric t⁻¹ (inv_pos.2 ht) (g t)) f U hF hinj := by
    as_aux_lemma =>
      rw [pullbackRestrict_scale, ← hmet t ht2]
      change scaleMetric t⁻¹ (inv_pos.2 ht) (S'.metric (parabolicTime t t⁻¹ 0)) = _
      rw [parabolicTime_zero]
  have hck : ∀ (j : ℕ) (y : U), Geometry.Hyperbolic.ckErr H (g t) t⁻¹ f j y = metricDerivNorm j (S.metric 0) G G y :=
    fun j y => by
      as_aux_lemma =>
        exact (metricPullbackError_eq_metricDerivNorm H (g t) t⁻¹ (inv_pos.2 ht) f U hF hinj j y).trans
          (congrArg (fun g₀ => metricDerivNorm j g₀ G G y) hg0.symm)
  have hhalf : ∀ y : U, metricDerivNorm 0 (S.metric 0) G G y ≤ 1 / 2 := fun y => by
    as_aux_lemma =>
      exact (hck 0 y).symm.trans_le ((hC0 t ht2 y y.2).le.trans hη1)
  have hequiv0 : ∀ (y : U) (v : TangentSpace (𝓡 3) y), metricInner G y v v ≤ 2 * metricInner (S.metric 0) y v v :=
    fun y v => by
      as_aux_lemma =>
        have h := (inner_equiv_of_half G _ y (hhalf y) v).1
        linarith only [h]
  have hcompact := isCompact_closedBall_scaled H hR hρ (S.metric 0) hequiv0 x hx
  have hdefS : ∀ r ∈ Icc t (2 * t), ∀ (y : U) (V : TangentSpace (𝓡 3) y),
      |2 * r * ricciTensor (M := U) (S'.metric r) y V V + metricInner (S'.metric r) y V V| ≤
        η₀ * metricInner (S'.metric r) y V V := by
    as_aux_lemma =>
      intro r hr y V
      dsimp only [metricInner]
      rw [hmet r hr]
      obtain ⟨h1, h2⟩ := ricci_pullbackRestrict H (g r) f U hF hinj y V
      rw [h1, h2]
      exact hdef r hr y y.2 _
  have hinit : ∀ k, 1 ≤ k → k ≤ M → ∀ y : U, nablaKRm04NormSqIntrinsic (M := U) S k 0 y ≤ Cs k ^ 2 := by
    as_aux_lemma =>
      intro k _ hkM y
      rw [← DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.curvNormSq_eq S k 0 y, CurvatureOperator.Derivatives.curvDerivNormSq, ← Real.sq_sqrt (normSq0S_nonneg _ _ _ _)]
      refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2
      have := hCspec k G (S.metric 0) y (hhalf y) (fun s' hs' => by
          rw [← hck]
          exact (h0 s' (by omega) y y.2).le.trans hδ1) (fun s' hs' => by
          rw [sqrt_iterCov_eq_curvDerivNorm, CurvatureOperator.Derivatives.curvDerivNorm_restrictOpen]
          exact hAref k (y : H.Carrier) (le_of_lt y.2) s' hs')
      rw [CurvatureOperator.Derivatives.curvCovDeriv_normSq_eq]
      exact this
  have hSsol := parabolicSolution_isSolutionOn (M := U) S' hS t t⁻¹ (inv_pos.2 ht) hz
  have hcar : Icc (0 : ℝ) 1 ⊆ (parabolicInterval D t t⁻¹ hz).carrier := fun τ hτ => by
    as_aux_lemma =>
      change parabolicTime t t⁻¹ τ ∈ D.carrier
      rw [hpt]; exact D.regular_subset (hreg (hmem τ hτ))
  have hregI : Ioc (0 : ℝ) 1 ⊆ (parabolicInterval D t t⁻¹ hz).regular := fun τ hτ => by
    as_aux_lemma =>
      change parabolicTime t t⁻¹ τ ∈ D.regular
      rw [hpt]; exact hreg (hmem τ ⟨hτ.1.le, hτ.2⟩)
  have hgramS : ∀ (x₀ : U) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × U => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (S.metric q.1) x₀ q.2 i j)
        (Icc (0 : ℝ) 1 ×ˢ
          (tangentChart x₀).baseSet) := by
    as_aux_lemma =>
      intro x₀ i j
      have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
          (fun q : ℝ × U => (t + q.1 * t, q.2)) :=
        (contMDiff_const.add (contMDiff_fst.mul contMDiff_const)).prodMk contMDiff_snd
      have hmap : MapsTo (fun q : ℝ × U => (t + q.1 * t, q.2))
          (Icc (0 : ℝ) 1 ×ˢ
            (tangentChart x₀).baseSet)
          (Icc t (2 * t) ×ˢ
            (tangentChart x₀).baseSet) :=
        fun q hq => ⟨hmem q.1 hq.1, hq.2⟩
      have hh := (contMDiffOn_const (c := t⁻¹)).mul ((hgram x₀ i j).comp hm.contMDiffOn hmap)
      apply hh.congr
      intro q _
      dsimp only [Function.comp_def, S, parabolicSolution]
      simp only [hpt,
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, scaleMetric_inner, Pi.mul_apply]
  have hmain := hBspec U (parabolicInterval D t t⁻¹ hz) S hSsol hcar hregI hgramS x hcompact
    (fun τ hτ y _ => rm_scaled_le S' ht (by linarith only [hη1] : η₀ ≤ 1) hdefS hτ y)
    (fun k hk1 hkM y _ => hinit k hk1 hkM y)
  have hxx : riemannianEDistOf (S.metric 0) x x ≤ ENNReal.ofReal (ρ / 4 / 2) := by
    rw [riemannianEDistOf_self]; exact bot_le
  have hB' : ∀ τ ∈ Icc (0 : ℝ) 1, nablaKRm04NormSqIntrinsic (M := U) S s τ x ≤ B :=
    fun τ hτ => hmain s hs τ hτ x hxx
  rw [← hmet r hr]
  refine (ricTower_le_of_scaled S' ht s B x hB' hr).trans ?_
  rw [Real.sq_sqrt (by positivity)]
  have h3 : (3 : ℝ) ^ (s + 4) ≤ 3 ^ (M + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ (2 + s) ≤ 2 ^ (2 + M) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hB0 : 0 ≤ B := le_trans zero_le_one hB1
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h3 h2 (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)) hB0

theorem hShi :
    ∀ (H : FiniteVolumeHyperbolicModel.{u}) (R ε : ℝ) (k : ℕ), 0 < R → 0 < ε →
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
            KShi ^ 2 := by
  intro H R ε k hR hε
  obtain ⟨K, hK, h⟩ := hShi_gen H (R := R) (ρ := R / (((k + 1 : ℕ) : ℝ) + 1) / 2) (k + 1) hR
    (by positivity)
  exact ⟨K, hK, h⟩

end DifferentialGeometry.RicciFlow.LongTime
