module

public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.AdaptedField.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Variation.MovingMetric
public import DifferentialGeometry.Geometry.Metric.Family.ParallelTransport

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Set
open scoped _root_.Manifold ContDiff

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

private noncomputable def lRicciEndo
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) :
    Real → (x : M) → TangentSpace I x →L[Real] TangentSpace I x :=
  fun r x => ricciSharp (I := I) (S.metric (T - r ^ 2)) x

private noncomputable def lClock : Real → Real := fun r => -2 * r

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem inner_lRicciEndo_symm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (r : Real)
    (x : M) (v w : TangentSpace I x) :
    (S.metric (T - r ^ 2)).inner x
        (lRicciEndo S T r x v) w =
      (S.metric (T - r ^ 2)).inner x v
        (lRicciEndo S T r x w) := by
  dsimp only [lRicciEndo]
  rw [inner_ricciSharp, inner_ricciSharp_right]
  rw [ricciTensor_symm]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem lRegularizedInner_deriv_neg_two_mul
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (alpha : Real → M)
    (V W : ∀ s, TangentSpace I (alpha s)) (s : Real)
    (ht : T - s ^ 2 ∈ D.regular)
    (halpha : MDifferentiableAt 𝓘(Real, Real) I alpha s)
    (hV : DifferentiableAt Real (chartRepAt (I := I) alpha V s) s)
    (hW : DifferentiableAt Real (chartRepAt (I := I) alpha W s) s) :
    HasDerivAt
      (fun r : Real =>
        (S.metric (T - r ^ 2)).inner (alpha r) (V r) (W r))
      ((S.metric (T - s ^ 2)).inner (alpha s)
          (covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha V s) (W s) +
        (S.metric (T - s ^ 2)).inner (alpha s) (V s)
          (covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha W s) +
        ((-2 : Real) * lClock s) *
          (S.metric (T - s ^ 2)).inner (alpha s)
            (lRicciEndo S T s (alpha s) (V s)) (W s)) s := by
  have h := lRegularizedInner_deriv S hS T alpha V W s ht halpha hV hW
  refine h.congr_deriv ?_
  dsimp only [lRicciEndo, lClock]
  rw [inner_ricciSharp]
  change
    (S.metric (T - s ^ 2)).inner (alpha s)
          (covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha V s) (W s) +
        (S.metric (T - s ^ 2)).inner (alpha s) (V s)
          (covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha W s) +
        4 * s * metricRicciAt (I := I) (S.metric (T - s ^ 2)) (alpha s)
          (vec2 (V s) (W s)) =
      (S.metric (T - s ^ 2)).inner (alpha s)
          (covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha V s) (W s) +
        (S.metric (T - s ^ 2)).inner (alpha s) (V s)
          (covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha W s) +
      (-2 * (-2 * s)) * ricciTensor (I := I) (S.metric (T - s ^ 2)) (alpha s) (V s) (W s)
  rw [metricRicciAt_apply_eq_ricciTensor]
  ring

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem hasDerivAt_inner_of_isLAdaptedAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (alpha : Real → M)
    (V W : ∀ s, TangentSpace I (alpha s)) (s : Real)
    (ht : T - s ^ 2 ∈ D.regular)
    (halpha : MDifferentiableAt 𝓘(Real, Real) I alpha s)
    (hV : DifferentiableAt Real (chartRepAt (I := I) alpha V s) s)
    (hW : DifferentiableAt Real (chartRepAt (I := I) alpha W s) s)
    (hDV : IsLAdaptedAt S T alpha V s)
    (hDW : IsLAdaptedAt S T alpha W s) :
    HasDerivAt
      (fun r : Real ↦
        (S.metric (T - r ^ 2)).inner (alpha r) (V r) (W r)) 0 s := by
  exact DifferentialGeometry.Geometry.Metric.hasDerivAt_inner_of_metric_derivative_eq_neg_two_mul
    (g := fun r : Real => S.metric (T - r ^ 2))
    (A := lRicciEndo S T) (c := lClock) (s := s)
    (lRegularizedInner_deriv_neg_two_mul S hS T alpha V W s ht halpha hV hW)
    (by simpa only [IsLAdaptedAt, lRicciEndo, lClock] using hDV)
    (by simpa only [IsLAdaptedAt, lRicciEndo, lClock] using hDW)
    (inner_lRicciEndo_symm S T s (alpha s) (V s) (W s))

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem metric_inner_eq_of_isLAdapted
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (alpha : Real → M)
    (V W : ∀ s, TangentSpace I (alpha s)) {a b : Real} (hab : a ≤ b)
    (ht : ∀ s ∈ Set.Icc a b, T - s ^ 2 ∈ D.regular)
    (halpha : ∀ s ∈ Set.Icc a b,
      MDifferentiableAt 𝓘(Real, Real) I alpha s)
    (hV : ∀ s ∈ Set.Icc a b,
      DifferentiableAt Real (chartRepAt (I := I) alpha V s) s)
    (hW : ∀ s ∈ Set.Icc a b,
      DifferentiableAt Real (chartRepAt (I := I) alpha W s) s)
    (hDV : IsLAdapted S T alpha V (Set.Icc a b))
    (hDW : IsLAdapted S T alpha W (Set.Icc a b)) :
    (S.metric (T - a ^ 2)).inner (alpha a) (V a) (W a) =
      (S.metric (T - b ^ 2)).inner (alpha b) (V b) (W b) := by
  have hderiv : ∀ s ∈ Icc a b, HasDerivAt
      (fun r : Real => (S.metric (T - r ^ 2)).inner (alpha r) (V r) (W r))
      ((S.metric (T - s ^ 2)).inner (alpha s)
          (covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha V s) (W s) +
        (S.metric (T - s ^ 2)).inner (alpha s) (V s)
          (covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha W s) +
        ((-2 : Real) * lClock s) *
          (S.metric (T - s ^ 2)).inner (alpha s)
            (lRicciEndo S T s (alpha s) (V s)) (W s)) s := by
    intro s hs
    exact lRegularizedInner_deriv_neg_two_mul S hS T alpha V W s
      (ht s hs) (halpha s hs) (hV s hs) (hW s hs)
  exact DifferentialGeometry.Geometry.Metric.inner_eq_of_metric_derivative_eq_neg_two_mul
    (g := fun r : Real => S.metric (T - r ^ 2))
    (A := lRicciEndo S T) (c := lClock) isPreconnected_Icc hderiv
    (fun s hs => by
      simpa only [IsLAdapted, IsLAdaptedAt, lRicciEndo, lClock] using hDV s hs)
    (fun s hs => by
      simpa only [IsLAdapted, IsLAdaptedAt, lRicciEndo, lClock] using hDW s hs)
    (fun s hs => inner_lRicciEndo_symm S T s (alpha s) (V s) (W s))
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem IsLAdapted.eqOn_of_eq_at
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (α : ℝ → M) (P Q : ∀ s, TangentSpace I (α s))
    {K : Set ℝ} (hK : IsPreconnected K) {s₀ : ℝ} (hs₀ : s₀ ∈ K)
    (hreg : ∀ s ∈ K, T - s ^ 2 ∈ D.regular)
    (hα : ∀ s ∈ K, MDifferentiableAt 𝓘(ℝ, ℝ) I α s)
    (hP : ∀ s ∈ K, DifferentiableAt ℝ (chartRepAt (I := I) α P s) s)
    (hQ : ∀ s ∈ K, DifferentiableAt ℝ (chartRepAt (I := I) α Q s) s)
    (hDP : IsLAdapted S T α P K) (hDQ : IsLAdapted S T α Q K)
    (heq : P s₀ = Q s₀) :
    ∀ s ∈ K, P s = Q s := by
  let R : ∀ s, TangentSpace I (α s) := fun s => P s + (-1 : ℝ) • Q s
  have hR (s : ℝ) (hs : s ∈ K) : DifferentiableAt ℝ (chartRepAt (I := I) α R s) s := by
    change DifferentiableAt ℝ (chartRepAt (I := I) α (fun s => P s + (-1 : ℝ) • Q s) s) s
    rw [DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.chartRepAt_add, DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.chartRepAt_smul]
    exact (hP s hs).add ((hQ s hs).const_smul (-1))
  have hDR : IsLAdapted S T α R K := by
    intro s hs
    unfold IsLAdaptedAt
    dsimp only [R]
    rw [DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.covDerivAlong_add _ _ _ _ s (hP s hs) (by
      rw [DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.chartRepAt_smul]
      exact (hQ s hs).const_smul (-1)), DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.covDerivAlong_smul,
      hDP s hs, hDQ s hs, map_add, map_smul, smul_add]
    module
  have hRzero : R s₀ = 0 := by simp only [R, heq, neg_one_smul, add_neg_cancel]
  have hderiv : ∀ s ∈ K, HasDerivAt
      (fun r : ℝ => (S.metric (T - r ^ 2)).inner (α r) (R r) (R r))
      ((S.metric (T - s ^ 2)).inner (α s)
          (covDerivAlong (I := I) (S.metric (T - s ^ 2)) α R s) (R s) +
        (S.metric (T - s ^ 2)).inner (α s) (R s)
          (covDerivAlong (I := I) (S.metric (T - s ^ 2)) α R s) +
        ((-2 : ℝ) * lClock s) *
          (S.metric (T - s ^ 2)).inner (α s)
            (lRicciEndo S T s (α s) (R s)) (R s)) s := by
    intro s hs
    exact lRegularizedInner_deriv_neg_two_mul S hS T α R R s
      (hreg s hs) (hα s hs) (hR s hs) (hR s hs)
  have hinner : ∀ s ∈ K,
      (S.metric (T - s ^ 2)).inner (α s) (R s) (R s) =
        (S.metric (T - s₀ ^ 2)).inner (α s₀) (R s₀) (R s₀) := by
    intro s hs
    exact DifferentialGeometry.Geometry.Metric.inner_eq_of_metric_derivative_eq_neg_two_mul
      (g := fun r : ℝ => S.metric (T - r ^ 2))
      (A := lRicciEndo S T) (c := lClock) hK hderiv
      (fun s hs => by
        simpa only [IsLAdapted, IsLAdaptedAt, lRicciEndo, lClock] using hDR s hs)
      (fun s hs => by
        simpa only [IsLAdapted, IsLAdaptedAt, lRicciEndo, lClock] using hDR s hs)
      (fun s hs => inner_lRicciEndo_symm S T s (α s) (R s) (R s)) hs hs₀
  intro s hs
  have hz : (S.metric (T - s ^ 2)).inner (α s) (R s) (R s) = 0 := by
    have hh := hinner s hs
    rw [hRzero, map_zero] at hh
    exact hh
  have hRs : R s = 0 := by
    by_contra hne
    have hp := (S.metric (T - s ^ 2)).pos (α s) (R s) hne
    rw [hz] at hp
    exact (lt_irrefl _ hp)
  simpa only [R, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] using hRs

end DifferentialGeometry.RicciFlow.Perelman
