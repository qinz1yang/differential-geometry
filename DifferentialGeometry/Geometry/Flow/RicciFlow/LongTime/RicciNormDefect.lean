import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventStepGood
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Analysis.LinearAlgebra.BilinearForm

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

theorem abs_ricciTensor_basis_le_of_quadratic_bound {P : OrientedThreeStage.{u}} (g : P.Metric) (x : P.Carrier)
    {c : ℝ}
    (hq : ∀ V : TangentSpace ThreeModel x, |ricciTensor g x V V| ≤ c * g.inner x V V)
    {ι : Type} [DecidableEq ι] (e : Module.Basis ι ℝ (TangentSpace ThreeModel x))
    (hON : ∀ i j : ι, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) (i j : ι) :
    |ricciTensor g x (e i) (e j)| ≤ c := by
  let B : LinearMap.BilinForm ℝ (TangentSpace ThreeModel x) := (ricciTensor g x).toBilinForm
  let H : LinearMap.BilinForm ℝ (TangentSpace ThreeModel x) := (g.inner x).toBilinForm
  have hBs : LinearMap.BilinForm.IsSymm B := by
    refine ⟨fun v w => ?_⟩
    simp only [B, ContinuousLinearMap.toBilinForm_apply]
    exact ricciTensor_symm g x v w
  have hHs : LinearMap.BilinForm.IsSymm H := by
    refine ⟨fun v w => ?_⟩
    simp only [H, ContinuousLinearMap.toBilinForm_apply]
    exact g.symm x v w
  have hquad : ∀ w : TangentSpace ThreeModel x, |B w w| ≤ c * H w w := by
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

theorem sqrt_normSq_ricci_le_of_quadratic_bound {P : OrientedThreeStage.{u}} (g : P.Metric)
    (x : P.Carrier) {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ V : TangentSpace ThreeModel x, |ricciTensor g x V V| ≤ c * g.inner x V V) :
    Real.sqrt (normSq0S g x 2 (metricRicci g x)) ≤ 3 * c := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := ThreeModel) g x
  have hdim : Module.finrank ℝ (TangentSpace ThreeModel x) = 3 := finrank_euclideanSpace_fin
  have hinv : MetricInverseInBasis (I := ThreeModel) g x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace ThreeModel x)))) := by
    intro i j
    constructor <;> simp [identityInvMetric, diagonalInvMetric, hON]
  let : Bundle.RiemannianBundle (TangentSpace ThreeModel : P.Carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : NormedAddCommGroup (TangentSpace ThreeModel x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := fun y : P.Carrier => TangentSpace ThreeModel y) x
  let : InnerProductSpace ℝ (TangentSpace ThreeModel x) :=
    Bundle.instInnerProductSpaceReal (E := fun y : P.Carrier => TangentSpace ThreeModel y) x
  have hinner : ∀ u v : TangentSpace ThreeModel x, (inner ℝ u v : ℝ) = g.inner x u v :=
    fun _ _ => rfl
  have hon : Orthonormal ℝ (fun i => basis i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner]
    exact hON i j
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range basis) := le_of_eq basis.span_eq.symm
  let ob : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace ThreeModel x))) ℝ
      (TangentSpace ThreeModel x) := OrthonormalBasis.mk hon hsp
  have hob : (⇑ob : Fin (Module.finrank ℝ (TangentSpace ThreeModel x)) → TangentSpace ThreeModel x) = basis :=
    OrthonormalBasis.coe_mk hon hsp
  let B : LinearMap.BilinForm ℝ (TangentSpace ThreeModel x) := (ricciTensor g x).toBilinForm
  have hBs : LinearMap.BilinForm.IsSymm B := by
    refine ⟨fun v w => ?_⟩
    simp only [B, ContinuousLinearMap.toBilinForm_apply]
    exact ricciTensor_symm g x v w
  have hqB : ∀ v : TangentSpace ThreeModel x, |B v v| ≤ c * inner ℝ v v := by
    intro v
    simpa only [B, hinner, ContinuousLinearMap.toBilinForm_apply] using hq v
  have hsum := LinearMap.BilinForm.sum_sq_le_card_sq_of_quadratic_bound B hBs hc hqB ob
  have hcomp : ∀ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace ThreeModel x)),
      component0S basis (metricRicci g x) slots =
        ricciTensor g x (basis (slots 0)) (basis (slots 1)) := by
    intro slots
    rw [component0S_apply]
    have e1 : (fun a : Fin 2 => basis (slots a)) = vec2 (basis (slots 0)) (basis (slots 1)) := by
      funext a; fin_cases a <;> rfl
    rw [e1]
    change metricRicciAt (I := ThreeModel) g x (vec2 (basis (slots 0)) (basis (slots 1))) = _
    rw [metricRicciAt_apply_eq_ricciTensor]
  have hdouble : (∑ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace ThreeModel x)),
        (component0S basis (metricRicci g x) slots) ^ 2) =
      ∑ i, ∑ j, (B (basis i) (basis j)) ^ 2 := by
    simp_rw [hcomp]
    rw [show (∑ i, ∑ j, (B (basis i) (basis j)) ^ 2) =
        ∑ p : Fin (Module.finrank ℝ (TangentSpace ThreeModel x)) ×
            Fin (Module.finrank ℝ (TangentSpace ThreeModel x)),
          (B (basis p.1)) (basis p.2) ^ 2 from
      (Fintype.sum_prod_type (fun p : Fin (Module.finrank ℝ (TangentSpace ThreeModel x)) ×
          Fin (Module.finrank ℝ (TangentSpace ThreeModel x)) =>
        (B (basis p.1)) (basis p.2) ^ 2)).symm]
    refine Fintype.sum_equiv (finTwoArrowEquiv (Fin (Module.finrank ℝ (TangentSpace ThreeModel x)))) _ _ ?_
    intro slots
    simp only [B, ContinuousLinearMap.toBilinForm_apply]
    rfl
  have hcompSum : (∑ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace ThreeModel x)),
        (component0S basis (metricRicci g x) slots) ^ 2) ≤
      ((Module.finrank ℝ (TangentSpace ThreeModel x) : ℝ) * c) ^ 2 := by
    rw [hdouble]
    simpa only [hob, B, ContinuousLinearMap.toBilinForm_apply] using hsum
  have hcard : (Module.finrank ℝ (TangentSpace ThreeModel x) : ℝ) = 3 := by
    rw [hdim]; norm_num
  have hbound : Real.sqrt (∑ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace ThreeModel x)),
        (component0S basis (metricRicci g x) slots) ^ 2) ≤ 3 * c := by
    calc
      Real.sqrt (∑ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace ThreeModel x)),
          (component0S basis (metricRicci g x) slots) ^ 2)
          ≤ Real.sqrt (((Module.finrank ℝ (TangentSpace ThreeModel x) : ℝ) * c) ^ 2) :=
            Real.sqrt_le_sqrt hcompSum
      _ = (Module.finrank ℝ (TangentSpace ThreeModel x) : ℝ) * c :=
            Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hc)
      _ = 3 * c := by rw [hcard]
  rw [normSq0S_identity_eq_sum_sq (I := ThreeModel) g x 2 basis hinv (metricRicci g x)]
  exact hbound

theorem sqrt_normSq_riemann_le_of_ricci_defect {P : OrientedThreeStage.{u}} (g : P.Metric)
    (x : P.Carrier) {t η : ℝ} (ht : 0 < t) (hη : η ≤ 1)
    (hdef : ∀ V : TangentSpace ThreeModel x,
      |2 * t * ricciTensor g x V V + g.inner x V V| ≤ η * g.inner x V V) :
    Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ 189 / t := by
  have hq : ∀ V : TangentSpace ThreeModel x, |ricciTensor g x V V| ≤ (1 / t) * g.inner x V V := by
    intro V
    have h1 := hdef V
    have hg : 0 ≤ g.inner x V V := metric_inner_self_nonneg _ _ _
    have h2 : |2 * t * ricciTensor g x V V| ≤ 2 * g.inner x V V := by
      have := abs_sub_abs_le_abs_sub (2 * t * ricciTensor g x V V) (-(g.inner x V V))
      rw [abs_neg, abs_of_nonneg hg] at this
      have h3 : |2 * t * ricciTensor g x V V - -g.inner x V V| = |2 * t * ricciTensor g x V V + g.inner x V V| := by
        rw [sub_neg_eq_add]
      nlinarith [h1, h3]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * t)] at h2
    rw [show 1 / t * g.inner x V V = g.inner x V V / t by ring, le_div_iff₀ ht]
    nlinarith [h2]
  have hRic := sqrt_normSq_ricci_le_of_quadratic_bound g x (by positivity) hq
  have hthree := sqrt_normSq_metricRm04_le_ricci_three g x finrank_euclideanSpace_fin
  calc Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ 63 * (3 * (1 / t)) := hthree.trans (by linarith)
    _ = 189 / t := by ring

theorem riemannNorm_le_of_defect {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
    {t η : ℝ} (z : P.Carrier) (ht : 0 < t) (hη : η ≤ 1)
    (hdef : ∀ V : TangentSpace ThreeModel z,
      |2 * t * ricciTensor (G.flow.base.metric t) z V V + (G.flow.base.metric t).inner z V V| ≤
        η * (G.flow.base.metric t).inner z V V) :
    G.riemannNorm t z ≤ 189 / t :=
  sqrt_normSq_riemann_le_of_ricci_defect (G.flow.base.metric t) z ht hη hdef

theorem tracked_survives_event_of_defect (K : ObservedHistory.{u}) {i : Fin K.eventCount}
    {pr : CutoffParameters} (R : GeometricCutoffRecord K i pr) {Λ η : ℝ}
    (hΛ : 1 ≤ Λ) {a' : ℝ} (ha' : a' ∈ Ico (K.time i.castSucc) (K.time i.succ)) (ha0 : 0 < a')
    (hKΛ : 2 * (9 * 189) < Λ ^ 2)
    (hδ : ∀ j, R.delta j ≤ 1 / 8646) (hnom : ∀ h, Λ * R.nominalRadius h ≤ Real.sqrt a')
    {j0 : Fin (K.eventCount + 1)} (hle : j0 ≤ i.castSucc) {X : Type v}
    (J : X → (K.stage j0).Carrier) (B : Set X)
    (hY : IsPreconnected {z | ∃ x ∈ B, TrackedAt K hle J x z})
    (hV : IsOpen {z | ∃ x ∈ B, TrackedAt K hle J x z})
    (hη : η ≤ 1)
    (hdef : ∀ z ∈ {z | ∃ x ∈ B, TrackedAt K hle J x z}, ∀ t ∈ Ico a' (K.time i.succ),
      ∀ V : TangentSpace ThreeModel z,
        |2 * t * ricciTensor ((K.event i).incoming.flow.base.metric t) z V V +
            ((K.event i).incoming.flow.base.metric t).inner z V V| ≤
          η * ((K.event i).incoming.flow.base.metric t).inner z V V)
    {x₀ : X} (hx₀ : x₀ ∈ B) {z₀ : (K.stage i.castSucc).Carrier}
    (hz₀ : TrackedAt K hle J x₀ z₀) :
    ∃ E : PartialDiffeomorph ThreeModel ThreeModel
        (K.event i).incoming.terminalRegularOpen (K.stage i.succ).Carrier ∞,
      (∀ x ∈ B, ∀ z, TrackedAt K hle J x z →
        ∃ h : z ∈ (K.event i).incoming.terminalRegularRegion,
          (⟨z, h⟩ : (K.event i).incoming.terminalRegularOpen) ∈ E.source ∧
          TrackedAt K (hle.trans i.castSucc_lt_succ.le) J x (E ⟨z, h⟩)) ∧
      ∀ z ∈ E.source, ∀ v w : TangentSpace ThreeModel z,
        (K.event i).outputMetric.inner (E z)
          (mfderiv ThreeModel ThreeModel E z v) (mfderiv ThreeModel ThreeModel E z w) =
          (K.event i).terminal.metric.inner z v w :=
  tracked_survives_event_of_good K R hΛ ha' ha0 (by norm_num) hKΛ hδ hnom hle J B hY hV
    (fun z hz t ht => riemannNorm_le_of_defect _ z (ha0.trans_le ht.1) hη (hdef z hz t ht))
    hx₀ hz₀ hη (hdef z₀ ⟨x₀, hx₀, hz₀⟩ · ·)

end DifferentialGeometry.RicciFlow.LongTime
