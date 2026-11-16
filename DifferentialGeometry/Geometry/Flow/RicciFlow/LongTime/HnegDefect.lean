module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.H0Defect
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarNegDefect
public import DifferentialGeometry.Analysis.Calculus.TimeSmoothingTheta
public import DifferentialGeometry.Geometry.Metric.Convergence.CkErr

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Topology.Manifold TopologicalSpace
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
  DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem ckErr0_eval (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (p : H.Carrier)
    (V : TangentSpace (𝓡 3) p) :
    |c * g'.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p V) (mfderiv (𝓡 3) (𝓡 3) f p V) -
        H.metric.inner p V V| ≤ Geometry.Hyperbolic.ckErr H g' c f 0 p * H.metric.inner p V V := by
  let T : Tensor0SBundle.Tensor0SSpace 2 (𝓡 3) p :=
    ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
      (c • localPullInner g' f p - H.metric.inner p)).uncurryLeft
  have hck : Geometry.Hyperbolic.ckErr H g' c f 0 p = tensor0SFiberNorm H.metric p 2 T := by
    unfold Geometry.Hyperbolic.ckErr tensor0SFiberNorm
    rfl
  rw [hck]
  exact DifferentialGeometry.Geometry.Metric.abs_pullback_inner_sub_le_tensor0SFiberNorm_mul
    (I := 𝓡 3) (I' := 𝓡 3) H.metric g' c f p V

theorem pos_inj_of_ckErr0 (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (p : H.Carrier)
    (h : Geometry.Hyperbolic.ckErr H g' c f 0 p < 1) :
    0 < c ∧ Function.Injective (mfderiv (𝓡 3) (𝓡 3) f p) := by
  have hpos : ∀ V : TangentSpace (𝓡 3) p, V ≠ 0 → 0 < H.metric.inner p V V :=
    fun V hV => H.metric.pos p V hV
  constructor
  · by_contra hc
    replace hc := not_lt.mp hc
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) p) = 3 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
      simp
    obtain ⟨V, hV⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hdim]; norm_num)
    have hVV := hpos V hV
    have h1 := ckErr0_eval H g' c f p V
    have hg : 0 ≤ g'.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p V) (mfderiv (𝓡 3) (𝓡 3) f p V) :=
      metric_inner_self_nonneg g' _ _
    have h2 : c * g'.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p V) (mfderiv (𝓡 3) (𝓡 3) f p V) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc hg
    have h3 := (abs_le.mp h1).1
    nlinarith
  · rw [injective_iff_map_eq_zero]
    intro V hV0
    by_contra hV
    have hVV := hpos V hV
    have h1 := ckErr0_eval H g' c f p V
    rw [hV0] at h1
    simp only [map_zero, mul_zero, zero_sub, abs_neg] at h1
    rw [abs_of_pos hVV] at h1
    nlinarith

theorem hneg {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (H : FiniteVolumeHyperbolicModel.{u}) (T : ℝ) (ρ : ℕ → ℝ) (η : ℕ → ℝ)
      (ν : ℕ → ℕ)
      (f : (j : ℕ) → (t : ℝ) → t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1)) →
        H.Carrier → (postStage F.observation t).Carrier),
      (∀ j, η j ≤ ε₁) → (∀ j, 2 ≤ ν j) →
      (∀ j t (ht : t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1))),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f j t ht) (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
        Set.InjOn (f j t ht) (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
        ∀ k : ℕ, k ≤ ν j → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (f j t ht) k p < η j) →
      ∀ j (t : ℝ) (ht : t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1))),
        ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
          metricScalarAt (postMetric F.observation t) (f j t ht p) ≤ 0 := by
  refine ⟨1 / 2882, by norm_num, ?_⟩
  intro H T ρ η ν f hη hν hf j t ht p hp
  obtain ⟨hC, _hinjOn, herr⟩ := hf j t ht
  have hck : ∀ q ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j), ∀ k : ℕ, k ≤ 2 →
      Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (f j t ht) k q < 1 / 2882 :=
    fun q hq k hk => lt_of_lt_of_le (herr k (hk.trans (hν j)) q hq) (hη j)
  have hlt1 : ∀ q ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
      Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (f j t ht) 0 q < 1 :=
    fun q hq => lt_trans (hck q hq 0 (by norm_num)) (by norm_num)
  obtain ⟨htinv, _⟩ := pos_inj_of_ckErr0 H (postMetric F.observation t) t⁻¹ (f j t ht) p (hlt1 p hp)
  have htpos : 0 < t := inv_pos.mp htinv
  let U : TopologicalSpace.Opens H.Carrier :=
    ⟨riemannianBallOf H.metric H.basepoint (4 * ρ j), _root_.DifferentialGeometry.Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint _⟩
  have hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (f j t ht) y) :=
    fun y hy => (pos_inj_of_ckErr0 H (postMetric F.observation t) t⁻¹ (f j t ht) y (hlt1 y hy)).2
  have hdef := fun V : TangentSpace (𝓡 3) (f j t ht p) =>
    defect_of_ckErr H (postMetric F.observation t) htpos (f j t ht) U hC hinj
      (δ := 1 / 2882) (η := 1) (by norm_num) (by norm_num) hp (fun k hk => hck p hp k hk) V
  exact scalar_nonpos_of_quad_defect (postMetric F.observation t) (f j t ht p) htpos le_rfl hdef

end DifferentialGeometry.RicciFlow.LongTime
