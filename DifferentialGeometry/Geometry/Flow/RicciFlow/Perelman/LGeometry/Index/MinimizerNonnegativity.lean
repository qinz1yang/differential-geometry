module

public import Mathlib.MeasureTheory.Function.L2Space
public import DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation.Minimizer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.MovingEndsSecondVariation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.SecondVariation

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

section normedSpaceCompatibility

attribute [-instance] InnerProductSpace.toNormedSpace

open Set
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lRegularizedIndex_nonneg_of_variation_isLocalMin
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f)
    (a b : Real) (x : M) (Z : TangentSpace I x)
    (hgeo : IsLRegularizedCurveOn S D T (f 0) (Set.uIcc a b) x Z)
    (hfixa : ∀ u : Real, f u a = f 0 a)
    (hfixb : ∀ u : Real, f u b = f 0 b)
    (hmin : IsLocalMin (fun u : Real ↦ lRegularizedAction S T (f u) a b) 0) :
    0 ≤ lRegularizedIndex S T (f 0)
      (fun s : Real ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real ↦ f u s) 0)
      (fun s : Real ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real ↦ f u s) 0) a b := by
  have ht : ∀ s ∈ Set.uIcc a b, T - s ^ 2 ∈ D.regular :=
    fun s hs ↦ (hgeo.2.2 s hs).1
  have hfirst := hasDerivAt_lRegularizedAction (I := I) S hS T f hf a b ht
  have hfirst_zero := hmin.hasDerivAt_eq_zero hfirst
  have hfirst' := hfirst.congr_deriv hfirst_zero
  have hsecond := lRegularizedAction_second_variation (I := I) S hS T f hf a b x Z hgeo hfixa hfixb
  have hnonneg := DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation.second_deriv_nonneg_of_isLocalMin hmin hfirst' hsecond
  linarith

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lRegularizedIndex_nonneg
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (gamma : Real → M) (a b : Real) (x : M)
    (Z : TangentSpace I x)
    (hgeo : IsLRegularizedCurveOn S D T gamma (Set.uIcc a b) x Z)
    (Y : Real → E)
    (hY : ContMDiff 𝓘(Real, Real) I.tangent (8 : Nat)
      (fun s => (⟨gamma s, Y s⟩ : TangentBundle I M)))
    (hYa : Y a = 0) (hYb : Y b = 0)
    (hmin : ∀ f : Real → Real → M, IsSmoothVariation (I := I) f →
      (∀ s, f 0 s = gamma s) →
      (∀ u, f u a = gamma a) →
      (∀ u, f u b = gamma b) →
      IsLocalMin (fun u => lRegularizedAction S T (f u) a b) 0) :
    0 ≤ lRegularizedIndex S T gamma Y Y a b := by
  obtain ⟨f, hf, hfzero, hfield, hfixa, hfixb⟩ :=
    DifferentialGeometry.Geometry.Comparison.Variation.Field.exists_var_fix_ends (I := I) (S.metric T) gamma Y a b hY hYa hYb
  have hcenter : f 0 = gamma := funext hfzero
  subst gamma
  have hnonneg := lRegularizedIndex_nonneg_of_variation_isLocalMin (I := I) S hS T f hf a b x Z hgeo
    hfixa hfixb (hmin f hf (fun _ => rfl) hfixa hfixb)
  have hEq : Set.EqOn
      (fun s : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u s) 0)
      Y (Set.uIoo a b) := by
    intro s hs
    with_unfolding_all exact hfield s (Set.uIoo_subset_uIcc_self hs)
  rw [lRegularizedIndex_congr_of_eqOn (I := I) S T (f 0)
    (fun s : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u s) 0)
    (fun s : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u s) 0)
    Y Y a b hEq hEq] at hnonneg
  exact hnonneg

end normedSpaceCompatibility

end DifferentialGeometry.RicciFlow.Perelman

section x_descaf_design_111_26

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

section finiteFamily

open Set
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe uι uM uE uH

variable {ι : Type uι} [Fintype ι]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ι → Type uM} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
  {D : ι → Analysis.TimeInterval.RealTimeInterval}

theorem sum_lRegularizedIndex_nonneg_of_isLocalMin_sum_action
    (S : (i : ι) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M i))
    (hS : ∀ i, IsSolutionOn (S i) (D i)) (T : ℝ) (a b : ι → ℝ)
    (f : (i : ι) → ℝ → ℝ → M i)
    (hf : ∀ i, IsSmoothVariation (I := I) (f i))
    (hgeo : ∀ i, IsLRegularizedGeodesicOn (S i) (D i) T (f i 0) (uIcc (a i) (b i)))
    (hmin : IsLocalMin
      (fun e => ∑ i, lRegularizedAction (S i) T (f i e) (a i) (b i)) 0)
    (hboundary : (∑ i,
      (((S i).metric (T - (b i) ^ 2)).inner (f i 0 (b i))
        (covDerivAlong (I := I) ((S i).metric (T - (b i) ^ 2))
          (fun e => f i e (b i))
          (fun e => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun z => f i z (b i)) e) 0)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f i 0) (b i)) -
      ((S i).metric (T - (a i) ^ 2)).inner (f i 0 (a i))
        (covDerivAlong (I := I) ((S i).metric (T - (a i) ^ 2))
          (fun e => f i e (a i))
          (fun e => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun z => f i z (a i)) e) 0)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f i 0) (a i)))) = 0) :
    0 ≤ ∑ i, lRegularizedIndex (S i) T (f i 0)
      (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun e => f i e r) 0)
      (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun e => f i e r) 0) (a i) (b i) := by
  let L (i : ι) (e : ℝ) := lRegularizedAction (S i) T (f i e) (a i) (b i)
  let Q (i : ι) := lRegularizedIndex (S i) T (f i 0)
    (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun e => f i e r) 0)
    (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun e => f i e r) 0) (a i) (b i)
  let A (i : ι) (r : ℝ) := ((S i).metric (T - r ^ 2)).inner (f i 0 r)
    (covDerivAlong (I := I) ((S i).metric (T - r ^ 2))
      (fun e => f i e r) (fun e => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun z => f i z r) e) 0)
    (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f i 0) r)
  let F (e : ℝ) := ∑ i, L i e
  have hC (i : ι) : ContDiff ℝ 2 (L i) :=
    contDiff_lRegularizedAction (S i) (hS i) T (f i) (hf i) (a i) (b i)
      (fun r hr => (hgeo i r hr).1)
  have hDiff (i : ι) (e : ℝ) : DifferentiableAt ℝ (L i) e :=
    (hC i).differentiable (by norm_num) e
  have hfirst : HasDerivAt F (∑ i, deriv (L i) 0) 0 :=
    HasDerivAt.fun_sum (fun i _ => (hDiff i 0).hasDerivAt)
  have hfirst0 : HasDerivAt F 0 0 :=
    hfirst.congr_deriv (hmin.hasDerivAt_eq_zero hfirst)
  have hderiv : deriv F = fun e => ∑ i, deriv (L i) e := by
    funext e
    exact deriv_fun_sum (fun i _ => hDiff i e)
  have hsecond (i : ι) :
      HasDerivAt (deriv (L i)) (2 * Q i + A i (b i) - A i (a i)) 0 :=
    lRegularizedAction_second_variation_moving_endpoints
      (S i) (hS i) T (f i) (hf i) (a i) (b i) (hgeo i)
  have hsum : HasDerivAt (deriv F)
      (∑ i, (2 * Q i + A i (b i) - A i (a i))) 0 := by
    rw [hderiv]
    exact HasDerivAt.fun_sum (fun i _ => hsecond i)
  have hsum_eq : (∑ i, (2 * Q i + A i (b i) - A i (a i))) = 2 * ∑ i, Q i := by
    calc
      (∑ i, (2 * Q i + A i (b i) - A i (a i))) =
          (∑ i, (2 * Q i + (A i (b i) - A i (a i)))) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 2 * (∑ i, Q i) + ∑ i, (A i (b i) - A i (a i)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * ∑ i, Q i := by rw [hboundary]; ring
  have hnonneg := DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation.second_deriv_nonneg_of_isLocalMin hmin hfirst0
    (hsum.congr_deriv hsum_eq)
  change 0 ≤ ∑ i, Q i
  linarith

end finiteFamily

end DifferentialGeometry.RicciFlow.Perelman
end

end x_descaf_design_111_26
