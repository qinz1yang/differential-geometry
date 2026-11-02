import DifferentialGeometry.Geometry.Curvature.RiemannRicciNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.CurvatureDerivativeBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PullbackMetricCurvatureComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.DerivativeNorm
import DifferentialGeometry.Geometry.Curvature.Bounds.Tower
import DifferentialGeometry.Analysis.LinearAlgebra.BilinearForm

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem sigmaCompact_ballU (H : FiniteVolumeHyperbolicModel.{u}) (R : ℝ) :
    SigmaCompactSpace (ballU H R) := by
  have : SecondCountableTopology H.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) H.Carrier
  have : LocallyCompactSpace H.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) H.Carrier
  have : SecondCountableTopology (ballU H R) := inferInstance
  have : LocallyCompactSpace (ballU H R) := (ballU H R).isOpen.locallyCompactSpace
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

section Rm

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [T2Space X]

theorem abs_ricci_basis_le_of_quad (g : SmoothRiemannianMetric (𝓡 3) X) (x : X)
    {c : ℝ}
    (hq : ∀ V : TangentSpace (𝓡 3) x, |ricciTensor g x V V| ≤ c * g.inner x V V)
    {ι : Type} [DecidableEq ι] (e : Module.Basis ι ℝ (TangentSpace (𝓡 3) x))
    (hON : ∀ i j : ι, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) (i j : ι) :
    |ricciTensor g x (e i) (e j)| ≤ c := by
  let B : LinearMap.BilinForm ℝ (TangentSpace (𝓡 3) x) := (ricciTensor g x).toBilinForm
  let H : LinearMap.BilinForm ℝ (TangentSpace (𝓡 3) x) := (g.inner x).toBilinForm
  have hBs : LinearMap.BilinForm.IsSymm B := by
    refine ⟨fun v w => ?_⟩
    simp only [B, ContinuousLinearMap.toBilinForm_apply]
    exact ricciTensor_symm g x v w
  have hHs : LinearMap.BilinForm.IsSymm H := by
    refine ⟨fun v w => ?_⟩
    simp only [H, ContinuousLinearMap.toBilinForm_apply]
    exact g.symm x v w
  have hquad : ∀ w : TangentSpace (𝓡 3) x, |B w w| ≤ c * H w w := by
    intro w
    simpa only [B, H, ContinuousLinearMap.toBilinForm_apply] using hq w
  by_cases hdiag : i = j
  · subst hdiag
    have hi := hquad (e i)
    have hii : H (e i) (e i) = 1 := by
      have := hON i i
      rw [ite_eq_left rfl] at this
      simpa only [H, ContinuousLinearMap.toBilinForm_apply] using this
    rw [hii, mul_one] at hi
    simpa only [B, ContinuousLinearMap.toBilinForm_apply] using hi
  · have hii : H (e i) (e i) = 1 := by
      have := hON i i
      rw [ite_eq_left rfl] at this
      simpa only [H, ContinuousLinearMap.toBilinForm_apply] using this
    have hjj : H (e j) (e j) = 1 := by
      have := hON j j
      rw [ite_eq_left rfl] at this
      simpa only [H, ContinuousLinearMap.toBilinForm_apply] using this
    have hij : H (e i) (e j) = 0 := by
      have := hON i j
      rw [ite_eq_right hdiag] at this
      simpa only [H, ContinuousLinearMap.toBilinForm_apply] using this
    have h := LinearMap.BilinForm.abs_apply_le_of_quadratic_bound B H hBs hHs hquad hii hjj hij
    simpa only [B, ContinuousLinearMap.toBilinForm_apply] using h

theorem sqrt_normSq0S_ricci_le_of_quad (g : SmoothRiemannianMetric (𝓡 3) X)
    (x : X) {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ V : TangentSpace (𝓡 3) x, |ricciTensor g x V V| ≤ c * g.inner x V V) :
    Real.sqrt (normSq0S g x 2 (metricRicci g x)) ≤ 3 * c := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := 𝓡 3) g x
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := finrank_euclideanSpace_fin
  have hinv : MetricInverseInBasis (I := 𝓡 3) g x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)))) := by
    intro i j
    constructor <;> simp [identityInvMetric, diagonalInvMetric, hON]
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : X → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedAddCommGroup (TangentSpace (𝓡 3) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := fun y : X => TangentSpace (𝓡 3) y) x
  let : InnerProductSpace ℝ (TangentSpace (𝓡 3) x) :=
    Bundle.instInnerProductSpaceReal (E := fun y : X => TangentSpace (𝓡 3) y) x
  have hinner : ∀ u v : TangentSpace (𝓡 3) x, (inner ℝ u v : ℝ) = g.inner x u v :=
    fun _ _ => rfl
  have hon : Orthonormal ℝ (fun i => basis i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner]
    exact hON i j
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range basis) := le_of_eq basis.span_eq.symm
  let ob : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x))) ℝ
      (TangentSpace (𝓡 3) x) := OrthonormalBasis.mk hon hsp
  have hob : (⇑ob : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)) → TangentSpace (𝓡 3) x) = basis :=
    OrthonormalBasis.coe_mk hon hsp
  let B : LinearMap.BilinForm ℝ (TangentSpace (𝓡 3) x) := (ricciTensor g x).toBilinForm
  have hBs : LinearMap.BilinForm.IsSymm B := by
    refine ⟨fun v w => ?_⟩
    simp only [B, ContinuousLinearMap.toBilinForm_apply]
    exact ricciTensor_symm g x v w
  have hqB : ∀ v : TangentSpace (𝓡 3) x, |B v v| ≤ c * inner ℝ v v := by
    intro v
    simpa only [B, hinner, ContinuousLinearMap.toBilinForm_apply] using hq v
  have hsum := LinearMap.BilinForm.sum_sq_le_card_sq_of_quadratic_bound B hBs hc hqB ob
  have hcomp : ∀ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
      component0S basis (metricRicci g x) slots =
        ricciTensor g x (basis (slots 0)) (basis (slots 1)) := by
    intro slots
    rw [component0S_apply]
    have e1 : (fun a : Fin 2 => basis (slots a)) = vec2 (basis (slots 0)) (basis (slots 1)) := by
      funext a; fin_cases a <;> rfl
    rw [e1]
    change metricRicciAt (I := 𝓡 3) g x (vec2 (basis (slots 0)) (basis (slots 1))) = _
    rw [metricRicciAt_apply_eq_ricciTensor]
  have hdouble : (∑ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
        (component0S basis (metricRicci g x) slots) ^ 2) =
      ∑ i, ∑ j, (B (basis i) (basis j)) ^ 2 := by
    simp_rw [hcomp]
    rw [show (∑ i, ∑ j, (B (basis i) (basis j)) ^ 2) =
        ∑ p : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)) ×
            Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
          (B (basis p.1)) (basis p.2) ^ 2 from
      (Fintype.sum_prod_type (fun p : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)) ×
          Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)) =>
        (B (basis p.1)) (basis p.2) ^ 2)).symm]
    refine Fintype.sum_equiv (finTwoArrowEquiv (Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)))) _ _ ?_
    intro slots
    simp only [B, ContinuousLinearMap.toBilinForm_apply]
    rfl
  have hcompSum : (∑ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
        (component0S basis (metricRicci g x) slots) ^ 2) ≤
      ((Module.finrank ℝ (TangentSpace (𝓡 3) x) : ℝ) * c) ^ 2 := by
    rw [hdouble]
    simpa only [hob, B, ContinuousLinearMap.toBilinForm_apply] using hsum
  have hcard : (Module.finrank ℝ (TangentSpace (𝓡 3) x) : ℝ) = 3 := by
    rw [hdim]; norm_num
  have hbound : Real.sqrt (∑ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
        (component0S basis (metricRicci g x) slots) ^ 2) ≤ 3 * c := by
    calc
      Real.sqrt (∑ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
          (component0S basis (metricRicci g x) slots) ^ 2)
          ≤ Real.sqrt (((Module.finrank ℝ (TangentSpace (𝓡 3) x) : ℝ) * c) ^ 2) :=
            Real.sqrt_le_sqrt hcompSum
      _ = (Module.finrank ℝ (TangentSpace (𝓡 3) x) : ℝ) * c :=
            Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hc)
      _ = 3 * c := by rw [hcard]
  rw [normSq0S_identity_eq_sum_sq (I := 𝓡 3) g x 2 basis hinv (metricRicci g x)]
  exact hbound

theorem sqrt_normSq0S_rm_le_of_defect (g : SmoothRiemannianMetric (𝓡 3) X)
    (x : X) {t η : ℝ} (ht : 0 < t) (hη : η ≤ 1)
    (hdef : ∀ V : TangentSpace (𝓡 3) x,
      |2 * t * ricciTensor g x V V + g.inner x V V| ≤ η * g.inner x V V) :
    Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ 189 / t := by
  have hq : ∀ V : TangentSpace (𝓡 3) x, |ricciTensor g x V V| ≤ (1 / t) * g.inner x V V := by
    intro V
    have h1 := hdef V
    have hg : 0 ≤ g.inner x V V := metric_inner_self_nonneg _ _ _
    have h2 : |2 * t * ricciTensor g x V V| ≤ 2 * g.inner x V V := by
      have := abs_sub_abs_le_abs_sub (2 * t * ricciTensor g x V V) (-(g.inner x V V))
      rw [abs_neg, abs_of_nonneg hg] at this
      have h3 : |2 * t * ricciTensor g x V V - -g.inner x V V| =
          |2 * t * ricciTensor g x V V + g.inner x V V| := by
        rw [sub_neg_eq_add]
      nlinarith [h1, h3]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * t)] at h2
    rw [show 1 / t * g.inner x V V = g.inner x V V / t by ring, le_div_iff₀ ht]
    nlinarith [h2]
  have hRic := sqrt_normSq0S_ricci_le_of_quad g x (by positivity) hq
  have hthree := sqrt_normSq_metricRm04_le_ricci_three g x finrank_euclideanSpace_fin
  calc Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ 63 * (3 * (1 / t)) := hthree.trans (by linarith)
    _ = 189 / t := by ring

end Rm

section Scale

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [T2Space X]

theorem nablaK_scaled {D : RealTimeInterval} (S' : SolutionOn (I := 𝓡 3) (M := X) D)
    {t : ℝ} (ht : 0 < t) (hz : t ∈ D.carrier) (k : ℕ) (τ : ℝ) (y : X) :
    nablaKRm04NormSqIntrinsic (parabolicSolution (I := 𝓡 3) S' t t⁻¹ (inv_pos.2 ht) hz) k τ y =
      t ^ (2 + k) * nablaKRm04NormSqIntrinsic S' k (t + τ * t) y := by
  rw [parabolicNablaKRmNormSq, inv_inv]
  congr 2
  unfold parabolicTime
  rw [div_inv_eq_mul]

theorem nablaK_zero_eq {D : RealTimeInterval} (S' : SolutionOn (I := 𝓡 3) (M := X) D)
    (r : ℝ) (y : X) :
    nablaKRm04NormSqIntrinsic S' 0 r y = normSq0S (S'.base.metric r) y 4 (metricRm04 (S'.base.metric r) y) := by
  rw [← curvNormSq_eq]
  unfold curvDerivNormSq
  rw [curvCovDeriv_normSq_eq]
  rfl

theorem rm_scaled_le {D : RealTimeInterval} (S' : SolutionOn (I := 𝓡 3) (M := X) D)
    {t η : ℝ} (ht : 0 < t) (hη : η ≤ 1) (hz : t ∈ D.carrier)
    (hdef : ∀ r ∈ Icc t (2 * t), ∀ (y : X) (V : TangentSpace (𝓡 3) y),
      |2 * r * ricciTensor (S'.base.metric r) y V V + (S'.base.metric r).inner y V V| ≤
        η * (S'.base.metric r).inner y V V)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (y : X) :
    nablaKRm04NormSqIntrinsic (parabolicSolution (I := 𝓡 3) S' t t⁻¹ (inv_pos.2 ht) hz) 0 τ y ≤
      189 ^ 2 := by
  rw [nablaK_scaled S' ht hz 0 τ y, nablaK_zero_eq]
  have hr : t + τ * t ∈ Icc t (2 * t) :=
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hr0 : 0 < t + τ * t := by nlinarith [hτ.1]
  have h := sqrt_normSq0S_rm_le_of_defect (S'.base.metric (t + τ * t)) y hr0 hη
    (hdef _ hr y)
  have hsq := (Real.sqrt_le_iff.mp h).2
  have hle : t ≤ t + τ * t := hr.1
  have h1 : t ^ 2 * (189 / (t + τ * t)) ^ 2 ≤ 189 ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_div_assoc', div_le_iff₀ hr0]
    nlinarith
  calc t ^ (2 + 0) * normSq0S (S'.base.metric (t + τ * t)) y 4 (metricRm04 (S'.base.metric (t + τ * t)) y)
      ≤ t ^ (2 + 0) * (189 / (t + τ * t)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ 189 ^ 2 := by simpa using h1

theorem ricTower_normSq_le (g : SmoothRiemannianMetric (𝓡 3) X) (s : ℕ) (y : X) :
    normSq0S g y (2 + s) (ricCovTower g g s y) ≤ 3 ^ (s + 4) * curvDerivNormSq s g y := by
  have h := sqrt_normSq0S_ricCovTower_le_curvDerivNorm g s y
  have e : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  rw [e, show 2 + s + 2 = s + 4 by omega] at h
  unfold curvDerivNorm at h
  rw [← Real.sqrt_mul (by positivity)] at h
  have hc : 0 ≤ curvDerivNormSq s g y := normSq0S_nonneg _ _ _ _
  exact (Real.sqrt_le_sqrt_iff (by positivity)).1 h

private theorem mul_pow_le_of_time_doubling_S122
    {t r a c B K : ℝ} (n : ℕ) (ht : 0 < t)
    (hr : r ∈ Icc t (2 * t)) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (ha : a ≤ K * c) (hB : t ^ n * c ≤ B) :
    a * r ^ n ≤ K * 2 ^ n * B := by
  have hr0 : 0 ≤ r := ht.le.trans hr.1
  have hrp : r ^ n ≤ 2 ^ n * t ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hr0 hr.2 n
  calc a * r ^ n ≤ K * c * r ^ n :=
      mul_le_mul_of_nonneg_right ha (pow_nonneg hr0 n)
    _ ≤ K * c * (2 ^ n * t ^ n) :=
      mul_le_mul_of_nonneg_left hrp (mul_nonneg hK hc)
    _ = K * 2 ^ n * (t ^ n * c) := by ring
    _ ≤ K * 2 ^ n * B :=
      mul_le_mul_of_nonneg_left hB
        (mul_nonneg hK (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n))

theorem ricTower_le_of_scaled {D : RealTimeInterval} (S' : SolutionOn (I := 𝓡 3) (M := X) D)
    {t : ℝ} (ht : 0 < t) (hz : t ∈ D.carrier) (s : ℕ) (B : ℝ) (y : X)
    (hB : ∀ τ ∈ Icc (0 : ℝ) 1,
      nablaKRm04NormSqIntrinsic (parabolicSolution (I := 𝓡 3) S' t t⁻¹ (inv_pos.2 ht) hz) s τ y ≤ B)
    {r : ℝ} (hr : r ∈ Icc t (2 * t)) :
    normSq0S (S'.base.metric r) y (2 + s)
        (ricCovTower (S'.base.metric r) (S'.base.metric r) s y) * r ^ (2 + s) ≤
      3 ^ (s + 4) * 2 ^ (2 + s) * B := by
  have hτ : (r - t) / t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hr.1) ht.le, (div_le_one ht).2 (by linarith [hr.2])⟩
  have hrt : t + (r - t) / t * t = r := by
    rw [div_mul_cancel₀ _ (ne_of_gt ht)]
    ring
  have h1 := hB _ hτ
  rw [nablaK_scaled S' ht hz s _ y, hrt] at h1
  have hric : normSq0S (S'.base.metric r) y (2 + s)
      (ricCovTower (S'.base.metric r) (S'.base.metric r) s y) ≤
      3 ^ (s + 4) * nablaKRm04NormSqIntrinsic S' s r y := by
    rw [(curvNormSq_eq S' s r y).symm]
    exact ricTower_normSq_le _ s y
  exact mul_pow_le_of_time_doubling_S122 (2 + s) ht hr
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (s + 4))
    (nablaKRm04NormSqIntrinsic_nonneg S' s r y) hric h1

end Scale

end DifferentialGeometry.RicciFlow.LongTime
