module

public import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
public import DifferentialGeometry.Geometry.Submanifold.SecondFundamentalForm.Pointwise
public import DifferentialGeometry.Analysis.InnerProductSpace.CodimOne

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Hessian
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry.Geometry.Submanifold

section LinearAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EN : Type*} [AddCommGroup EN] [Module ℝ EN] [FiniteDimensional ℝ EN]

theorem inner_self_eq_sq_of_normal (g : SmoothRiemannianMetric I M) (q : M)
    (L : EN →ₗ[ℝ] TangentSpace I q) (hL : ∀ a, a ≠ 0 → 0 < g.inner q (L a) (L a))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ EN + 1) (n D : TangentSpace I q)
    (hn : g.inner q n n = 1) (hnL : ∀ a, g.inner q n (L a) = 0)
    (hDL : ∀ a, g.inner q D (L a) = 0) :
    g.inner q D D = g.inner q D n ^ 2 := by
  let md := DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g q
  let _ : InnerProductSpace.Core ℝ (TangentSpace I q) := md.metric.toCore
  let _ : NormedAddCommGroup (TangentSpace I q) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I q) _ _ _ md.metric.toCore
  let _ : InnerProductSpace ℝ (TangentSpace I q) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I q) _ _ _ md.metric.toCore.toCore
  let _ : FiniteDimensional ℝ (TangentSpace I q) := inferInstanceAs (FiniteDimensional ℝ E)
  have hL' : ∀ a, a ≠ 0 → 0 < ⟪L a, L a⟫_ℝ := by
    intro a ha
    rw [DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner,
      DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner]
    exact hL a ha
  have hn' : ⟪n, n⟫_ℝ = 1 := by
    rw [DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner,
      DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner]
    exact hn
  have hnL' : ∀ a, ⟪n, L a⟫_ℝ = 0 := by
    intro a
    rw [DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner,
      DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner]
    exact hnL a
  have hDL' : ∀ a, ⟪D, L a⟫_ℝ = 0 := by
    intro a
    rw [DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner,
      DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner]
    exact hDL a
  have h := DifferentialGeometry.Analysis.InnerProductSpace.inner_self_eq_sq_of_normal
    L hL' hdim n D hn' hnL' hDL'
  rw [DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner,
    DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner] at h
  exact h

end LinearAlgebra

section Gauss

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem inner_acceleration_comp_mfderiv_eq_zero
    (gN : SmoothRiemannianMetric IN N) (gM : SmoothRiemannianMetric I M) {ι : N → M}
    (hι : ContMDiff IN I ∞ ι)
    (hmetric : ∀ (x : N) (u v : TangentSpace IN x),
      gM.inner (ι x) (mfderiv IN I ι x u) (mfderiv IN I ι x v) = gN.inner x u v)
    {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) IN ∞ γ) (hgeo : IsGeodesic gN γ) (t : ℝ)
    (w : TangentSpace IN (γ t)) :
    gM.inner (ι (γ t))
      (covDerivAlong gM (fun s => ι (γ s))
        (fun s => mfderiv 𝓘(ℝ, ℝ) I (fun s => ι (γ s)) s 1) t)
      (mfderiv IN I ι (γ t) w) = 0 := by
  have h1 := secondFundamentalFormAmbientAt_diagonal_along_curve gN gM hι γ hγ t
  have h0 : covariantAcceleration gN γ t = 0 := by
    rw [covariantAcceleration_def]
    exact ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two gN γ t
      ((hγ t).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))) (hgeo t)
  rw [secondFundamentalFormDiagonalAlongCurve_def, h0, map_zero, sub_zero,
    covariantAcceleration_def] at h1
  have key := secondFundamentalFormAmbientAt_inner_mfderiv_eq_zero_of_inner_map hι hmetric (γ t)
    ((mfderiv 𝓘(ℝ, ℝ) IN γ t : ℝ →L[ℝ] _) 1) ((mfderiv 𝓘(ℝ, ℝ) IN γ t : ℝ →L[ℝ] _) 1) w
  rw [h1] at key
  exact key

end Gauss

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

theorem inner_gradFun_acceleration_eq_neg_hessFun (g : SmoothRiemannianMetric I M)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) {β : ℝ → M} (hβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β)
    (hconst : ∀ s, ρ (β s) = ρ (β 0)) (t : ℝ) :
    g.inner (β t) (gradFun g ρ (β t))
        (covDerivAlong g β (fun s => mfderiv 𝓘(ℝ, ℝ) I β s 1) t) =
      -hessFun g ρ (β t) (mfderiv 𝓘(ℝ, ℝ) I β t 1) (mfderiv 𝓘(ℝ, ℝ) I β t 1) := by
  have hzero : (fun s => g.inner (β s) (gradFun g ρ (β s)) (mfderiv 𝓘(ℝ, ℝ) I β s 1)) =
      fun _ => (0 : ℝ) := by
    funext s
    have hd := deriv_comp_eq_inner_grad_velocity g hρ hβ s
    have hc : ρ ∘ β = fun _ => ρ (β 0) := funext hconst
    rw [hc, deriv_const] at hd
    exact hd.symm
  have htot : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
      (fun s => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (β s)
        (gradFun g ρ (β s))) :=
    (gradFun_contMDiff_total g hρ).comp hβ
  have hGd : DifferentiableAt ℝ (chartRepAt (I := I) β (fun s => gradFun g ρ (β s)) t) t :=
    ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiff_two
      (htot.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))) t
  have hVd : DifferentiableAt ℝ
      (chartRepAt (I := I) β (fun s => mfderiv 𝓘(ℝ, ℝ) I β s 1) t) t :=
    ParallelTransport.Derivative.differentiableAt_chartRepAt_curveVelocity
      ((hβ t).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
  have hder := Comparison.Variation.FirstVariation.inner_deriv_at (by simp : (1 : WithTop ℕ∞) ≤ ∞) g β
    (fun s => gradFun g ρ (β s)) (fun s => mfderiv 𝓘(ℝ, ℝ) I β s 1) t (hβ t) hGd hVd
  rw [hzero] at hder
  have h0 := hder.unique (hasDerivAt_const t (0 : ℝ))
  have hX : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun x => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) x (gradFun g ρ x))
      (β t) :=
    ((gradFun_contMDiff_total g hρ) (β t)).mdifferentiableAt (by simp)
  have hLC := Comparison.Variation.Covariant.covDerivAlong_restrict_eq_leviCivita g β (gradFun g ρ) t hβ hX
  have hH := hessFun_eq_cov_grad g hρ (β t) (mfderiv 𝓘(ℝ, ℝ) I β t 1)
    (mfderiv 𝓘(ℝ, ℝ) I β t 1)
  rw [hLC] at h0
  rw [hH]
  linear_combination h0

end Hessian

end DifferentialGeometry.Geometry.Submanifold
