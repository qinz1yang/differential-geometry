module

public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.Gronwall
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
public import DifferentialGeometry.Analysis.ODE.Flow.ClosedInterval

@[expose] public section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic

omit [NeZero (Module.finrank ℝ E)] in
theorem chart_christoffel_clm_continuous_on_compact [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (uPrime : ℝ → E) {a b : ℝ}
    (hu : ContinuousOn uPrime (Set.Icc a b))
    (hγ : ContinuousOn (chartCurve (I := I) α γ) (Set.Icc a b))
    (hsource : ∀ t ∈ Set.Icc a b, γ t ∈ (chartAt H α).source) :
    ContinuousOn (fun t : ℝ =>
      chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
        (chartCurve (I := I) α γ t)) (Set.Icc a b) := by
  classical
  refine (continuousOn_clm_apply (𝕜 := ℝ) (E := E) (F := E)
    (s := Set.Icc a b)).mpr ?_
  intro w
  have hcurve_int : ∀ t ∈ Set.Icc a b,
      chartCurve (I := I) α γ t ∈ interior (extChartAt I α).target := by
    intro t ht
    have hsrc : γ t ∈ (chartAt H α).source := hsource t ht
    have hxsrc : γ t ∈ (extChartAt I α).source := by
      rw [extChartAt_source]; exact hsrc
    have hxtarget : chartCurve (I := I) α γ t ∈ (extChartAt I α).target := by
      change extChartAt I α (γ t) ∈ (extChartAt I α).target
      exact (extChartAt I α).map_source hxsrc
    exact extChartAt_target_subset_interior_of_boundaryless (I := I) α hxtarget
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      Continuous fun v : E => chartCoord (E := E) i v := by
    intro i
    have heq : (fun v : E => chartCoord (E := E) i v)
        = fun v : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).equivFun v i := by
      funext v
      simp [chartCoord, Module.Basis.equivFun_apply]
    rw [heq]
    have hef : Continuous fun v : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).equivFun v :=
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).equivFun.toLinearMap).continuous_of_finiteDimensional
    exact (continuous_apply i).comp hef
  have hΓ : ∀ i j k : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ =>
        chartChristoffel (I := I) g α i j k (chartCurve (I := I) α γ t))
        (Set.Icc a b) := by
    intro i j k
    have hsm : ContinuousOn (chartChristoffel (I := I) g α i j k)
        (interior (extChartAt I α).target) :=
      (chartChristoffel_contDiffOn_interior (I := I) g α i j k).continuousOn
    exact hsm.comp hγ hcurve_int
  set F : ℝ → E := fun t : ℝ =>
    ∑ k : Fin (Module.finrank ℝ E),
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α i j k
              (chartCurve (I := I) α γ t) *
            chartCoord (E := E) i (uPrime t) *
            chartCoord (E := E) j w) •
        DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k with hF_def
  have hEq : ∀ t ∈ Set.Icc a b,
      chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
          (chartCurve (I := I) α γ t) w = F t := by
    intro t _
    simp [F, chartChristoffelContractionRightCLM_apply,
      chartChristoffelContraction_def]
  suffices hF_cont : ContinuousOn F (Set.Icc a b) from
    hF_cont.congr (fun t ht => (hEq t ht).symm)
  refine continuousOn_finsetSum _ (fun k _ => ?_)
  refine ContinuousOn.smul ?_ continuousOn_const
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
  · exact hΓ i j k
  · exact ((hcoord i).comp_continuousOn hu)
  · exact continuousOn_const

omit [NeZero (Module.finrank ℝ E)] in
theorem parallel_lipschitz_bound_on_compact [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (uPrime : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn uPrime (Set.Icc a b))
    (hγ : ContinuousOn (chartCurve (I := I) α γ) (Set.Icc a b))
    (hsource : ∀ t ∈ Set.Icc a b, γ t ∈ (chartAt H α).source) :
    ∃ K : NNReal,
      ParallelTransportLipschitzBound (I := I) g α γ uPrime K
        (Set.Icc a b) := by
  have hCLM : ContinuousOn
      (fun t : ℝ => chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
        (chartCurve (I := I) α γ t)) (Set.Icc a b) :=
    chart_christoffel_clm_continuous_on_compact g α γ uPrime hu hγ hsource
  have hN : ContinuousOn
      (fun t : ℝ => ‖chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
        (chartCurve (I := I) α γ t)‖₊) (Set.Icc a b) :=
    hCLM.nnnorm
  have hcpt : IsCompact (Set.Icc a b) := isCompact_Icc
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  obtain ⟨tmax, htmax_mem, htmax_max⟩ := hcpt.exists_isMaxOn hne hN
  refine ⟨‖chartChristoffelContractionRightCLM (I := I) g α (uPrime tmax)
    (chartCurve (I := I) α γ tmax)‖₊, ?_⟩
  intro t ht
  exact htmax_max ht

omit [NeZero (Module.finrank ℝ E)] in
theorem parallel_local_existence_on_Icc [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (uPrime : ℝ → E) {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Set.Icc a b)
    (hu : ContinuousOn uPrime (Set.Icc a b))
    (hγ : ContinuousOn (chartCurve (I := I) α γ) (Set.Icc a b))
    (hsource : ∀ t ∈ Set.Icc a b, γ t ∈ (chartAt H α).source)
    (v₀ : E) :
    ∃ Y : ℝ → E,
      (∀ t ∈ Set.Icc a b, HasDerivWithinAt Y
        (- chartChristoffelContraction (I := I) g α (uPrime t) (Y t)
            (chartCurve (I := I) α γ t)) (Set.Icc a b) t) ∧
      Y t₀ = v₀  := by
  classical
  have _ : a ≤ b := hab
  let A : ℝ → E →L[ℝ] E := fun t =>
    - chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
        (chartCurve (I := I) α γ t)
  have hA : ContinuousOn A (Set.Icc a b) :=
    (chart_christoffel_clm_continuous_on_compact (I := I) g α γ uPrime hu hγ hsource).neg
  obtain ⟨Y, hY0, hYderiv⟩ :=
    DifferentialGeometry.Analysis.ODE.Flow.exists_linear_ode_solution_on_Icc
      (G := E) ht₀ hA v₀
  refine ⟨Y, ?_, hY0⟩
  intro t ht
  simpa [A] using hYderiv t ht
omit [NeZero (Module.finrank ℝ E)] in
theorem parallel_local_uniqueness_on_Icc [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (uPrime : ℝ → E) {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Set.Icc a b)
    (hu : ContinuousOn uPrime (Set.Icc a b))
    (hγ : ContinuousOn (chartCurve (I := I) α γ) (Set.Icc a b))
    (hsource : ∀ t ∈ Set.Icc a b, γ t ∈ (chartAt H α).source)
    {Y₁ Y₂ : ℝ → E}
    (hY₁ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt Y₁
        (-chartChristoffelContraction (I := I) g α (uPrime t) (Y₁ t)
            (chartCurve (I := I) α γ t)) (Set.Icc a b) t)
    (hY₂ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt Y₂
        (-chartChristoffelContraction (I := I) g α (uPrime t) (Y₂ t)
            (chartCurve (I := I) α γ t)) (Set.Icc a b) t)
    (h_eq : Y₁ t₀ = Y₂ t₀) :
    Set.EqOn Y₁ Y₂ (Set.Icc a b)  := by
  classical
  have _ : a ≤ b := hab
  let A : ℝ → E →L[ℝ] E := fun t =>
    - chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
        (chartCurve (I := I) α γ t)
  have hA : ContinuousOn A (Set.Icc a b) :=
    (chart_christoffel_clm_continuous_on_compact (I := I) g α γ uPrime hu hγ hsource).neg
  refine DifferentialGeometry.Analysis.ODE.Flow.linear_ode_unique_on_Icc
    (G := E) ht₀ hA ?_ ?_ h_eq
  · intro t ht
    simpa [A] using hY₁ t ht
  · intro t ht
    simpa [A] using hY₂ t ht

end Variation
end Riemannian
end Geometry
end DifferentialGeometry
