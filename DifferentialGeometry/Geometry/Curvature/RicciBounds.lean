module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Pinching
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RicciControlsRiemann
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Curvature.RiemannRicciNorm
public import DifferentialGeometry.Geometry.Curvature.ScalarControlsRm
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Analysis.LinearAlgebra.BilinearForm
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.TensorField.Coordinates
open Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology ENNReal BigOperators

universe u

namespace DifferentialGeometry.Geometry.Curvature

section RicciBounds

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
  let V := TangentSpace (𝓡 3) x
  let n := Module.finrank ℝ V
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := 𝓡 3) g x
  have hdim : n = 3 := finrank_euclideanSpace_fin
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := 𝓡 3) g x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin n)) := by
    intro i j
    constructor <;> simp [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON]
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : X → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedAddCommGroup V :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := fun y : X => TangentSpace (𝓡 3) y) x
  let : InnerProductSpace ℝ V :=
    Bundle.instInnerProductSpaceReal (E := fun y : X => TangentSpace (𝓡 3) y) x
  have hinner : ∀ u v : V, (inner ℝ u v : ℝ) = g.inner x u v :=
    fun _ _ => rfl
  have hon : Orthonormal ℝ (fun i => basis i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner]
    exact hON i j
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range basis) := le_of_eq basis.span_eq.symm
  let ob : OrthonormalBasis (Fin n) ℝ
      V := OrthonormalBasis.mk hon hsp
  have hob : (⇑ob : Fin n → V) = basis :=
    OrthonormalBasis.coe_mk hon hsp
  let B : LinearMap.BilinForm ℝ V := (ricciTensor g x).toBilinForm
  have hBs : LinearMap.BilinForm.IsSymm B := by
    refine ⟨fun v w => ?_⟩
    simp only [B, ContinuousLinearMap.toBilinForm_apply]
    exact ricciTensor_symm g x v w
  have hqB : ∀ v : V, |B v v| ≤ c * inner ℝ v v := by
    intro v
    simpa only [B, hinner, ContinuousLinearMap.toBilinForm_apply] using hq v
  have hsum := LinearMap.BilinForm.sum_sq_le_card_sq_of_quadratic_bound B hBs hc hqB ob
  have hcomp : ∀ slots : Fin 2 → Fin n,
      component0S basis (metricRicci g x) slots =
        ricciTensor g x (basis (slots 0)) (basis (slots 1)) := by
    intro slots
    rw [component0S_apply]
    have e1 : (fun a : Fin 2 => basis (slots a)) = vec2 (basis (slots 0)) (basis (slots 1)) := by
      funext a; fin_cases a <;> rfl
    rw [e1]
    change metricRicciAt (I := 𝓡 3) g x (vec2 (basis (slots 0)) (basis (slots 1))) = _
    rw [metricRicciAt_apply_eq_ricciTensor]
  have hdouble : (∑ slots : Fin 2 → Fin n,
        (component0S basis (metricRicci g x) slots) ^ 2) =
      ∑ i, ∑ j, (B (basis i) (basis j)) ^ 2 := by
    simp_rw [hcomp]
    rw [show (∑ i, ∑ j, (B (basis i) (basis j)) ^ 2) =
        ∑ p : Fin n ×
            Fin n,
          (B (basis p.1)) (basis p.2) ^ 2 from
      (Fintype.sum_prod_type (fun p : Fin n ×
          Fin n =>
        (B (basis p.1)) (basis p.2) ^ 2)).symm]
    refine Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) _ _ ?_
    intro slots
    simp only [B, ContinuousLinearMap.toBilinForm_apply]
    rfl
  have hcompSum : (∑ slots : Fin 2 → Fin n,
        (component0S basis (metricRicci g x) slots) ^ 2) ≤
      ((n : ℝ) * c) ^ 2 := by
    rw [hdouble]
    simpa only [hob, B, ContinuousLinearMap.toBilinForm_apply] using hsum
  have hcard : (n : ℝ) = 3 := by
    rw [hdim]; norm_num
  have hbound : Real.sqrt (∑ slots : Fin 2 → Fin n,
        (component0S basis (metricRicci g x) slots) ^ 2) ≤ 3 * c := by
    calc
      Real.sqrt (∑ slots : Fin 2 → Fin n,
          (component0S basis (metricRicci g x) slots) ^ 2)
          ≤ Real.sqrt (((n : ℝ) * c) ^ 2) :=
            Real.sqrt_le_sqrt hcompSum
      _ = (n : ℝ) * c :=
            Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hc)
      _ = 3 * c := by rw [hcard]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := 𝓡 3) g x 2 basis hinv (metricRicci g x)]
  exact hbound
theorem sqrt_normSq0S_rm_le_of_defect (g : SmoothRiemannianMetric (𝓡 3) X)
    (x : X) {t η : ℝ} (ht : 0 < t) (hη : η ≤ 1)
    (hdef : ∀ V : TangentSpace (𝓡 3) x,
      |2 * t * ricciTensor g x V V + g.inner x V V| ≤ η * g.inner x V V) :
    Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ 189 / t := by
  let T := TangentSpace (𝓡 3) x
  have hq : ∀ V : T, |ricciTensor g x V V| ≤ (1 / t) * g.inner x V V := by
    intro V
    have h1 := hdef V
    have hg : 0 ≤ g.inner x V V := metric_inner_self_nonneg _ _ _
    have h2 : |2 * t * ricciTensor g x V V| ≤ 2 * g.inner x V V := by
      have htri : |2 * t * ricciTensor g x V V| - g.inner x V V ≤
          |2 * t * ricciTensor g x V V + g.inner x V V| := by
        have h := abs_sub_abs_le_abs_sub
          (2 * t * ricciTensor g x V V) (-(g.inner x V V))
        rw [abs_neg, abs_of_nonneg hg, sub_neg_eq_add] at h
        exact h
      have hcoef : η * g.inner x V V ≤ g.inner x V V := by
        simpa using mul_le_of_le_one_left hg hη
      linarith [h1, htri, hcoef]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * t)] at h2
    rw [show 1 / t * g.inner x V V = g.inner x V V / t by ring, le_div_iff₀ ht]
    nlinarith [h2]
  have hRic := sqrt_normSq0S_ricci_le_of_quad g x (by positivity) hq
  have hthree := sqrt_normSq_metricRm04_le_ricci_three g x finrank_euclideanSpace_fin
  calc Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ 63 * (3 * (1 / t)) := hthree.trans (by linarith)
    _ = 189 / t := by ring

end RicciBounds

theorem scalar_le_neg_of_quad_defect
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (g : P.Metric) (q : P.Carrier) {c η : ℝ} (hc : 0 < c)
    (hdef : ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q,
      |2 * c * ricciTensor g q V V + g.inner q V V| ≤ η * g.inner q V V) :
    metricScalarAt g q ≤ -(3 / (2 * c)) * (1 - η) := by
  have hdim : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q) = 3 := by
    change Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3
    simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt g q hdim
  have hON : ∀ i j, g.inner q (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [horth i j]
    rfl
  rw [metricScalarAt_eq_orthonormal_trace g q basis hON]
  have hi : ∀ i : Fin 3, ricciTensor g q (basis i) (basis i) ≤ -(1 - η) / (2 * c) := by
    intro i
    have h1 := hdef (basis i)
    have h2 : g.inner q (basis i) (basis i) = 1 := by rw [hON i i]; simp
    rw [h2, mul_one] at h1
    have h3 := (abs_le.mp h1).2
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc ∑ i : Fin 3, ricciTensor g q (basis i) (basis i)
      ≤ ∑ _i : Fin 3, -(1 - η) / (2 * c) := Finset.sum_le_sum fun i _ => hi i
    _ = -(3 / (2 * c)) * (1 - η) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

theorem ricciEigenScalar3_le_half_scalar_add_of_sectional_lower_bounds {l1 l2 l3 K : ℝ}
    (h12 : -K ≤ sec12Ric3 l1 l2 l3) (h13 : -K ≤ sec13Ric3 l1 l2 l3)
    (h23 : -K ≤ sec23Ric3 l1 l2 l3) :
    l1 ≤ ricciEigenScalar3 l1 l2 l3 / 2 + K ∧
      l2 ≤ ricciEigenScalar3 l1 l2 l3 / 2 + K ∧
      l3 ≤ ricciEigenScalar3 l1 l2 l3 / 2 + K := by
  have h1 : l1 = sec12Ric3 l1 l2 l3 + sec13Ric3 l1 l2 l3 := by
    unfold sec12Ric3 sec13Ric3
    ring
  have h2 : l2 = sec12Ric3 l1 l2 l3 + sec23Ric3 l1 l2 l3 := by
    unfold sec12Ric3 sec23Ric3
    ring
  have h3 : l3 = sec13Ric3 l1 l2 l3 + sec23Ric3 l1 l2 l3 := by
    unfold sec13Ric3 sec23Ric3
    ring
  have hscal : ricciEigenScalar3 l1 l2 l3 / 2 =
      sec12Ric3 l1 l2 l3 + sec13Ric3 l1 l2 l3 + sec23Ric3 l1 l2 l3 := by
    unfold ricciEigenScalar3 sec12Ric3 sec13Ric3 sec23Ric3
    ring
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end DifferentialGeometry.Geometry.Curvature
