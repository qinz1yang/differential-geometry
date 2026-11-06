module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Algebra.TensorLifts
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Measure.DensityRegularity
public import Mathlib.Topology.Compactness.SigmaCompact
public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.Regularity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle _root_.Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold _root_.Topology ContDiff BigOperators

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]
variable [CompactSpace M] [I.Boundaryless]

omit [T2Space M] [CompactSpace M] in
private theorem prod_open_nhds {S U : Set M} (hS : IsOpen S) {x₀ : M} (hx₀ : x₀ ∈ S)
    (hSU : S ⊆ U) (J : Set Real) (t : Real) :
    J ×ˢ S ∈ 𝓝[J ×ˢ U] ((t, x₀) : Real × M) := by
  rw [mem_nhdsWithin_prod_iff]
  have hSsubU : S ⊆ U := hSU
  exact ⟨J, self_mem_nhdsWithin, S, mem_nhdsWithin_of_mem_nhds (hS.mem_nhds hx₀),
    fun p hp => hp⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem nablaChartJoint
    {s : ℕ}
    (g : Real → SmoothRiemannianMetric I M)
    (A : Real → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    {J : Set Real}
    (x₀ : M)
    (hgram : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hA : ∀ (L : Fin s → Fin (Module.finrank Real E)) {t : Real}, t ∈ J →
      ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          A p.1 p.2
            (fun a : Fin s => chartBasisVecFiber (I := I) x₀ (L a) p.2))
        (J ×ˢ (Set.univ : Set M)) (t, x₀))
    (K : Fin (s + 1) → Fin (Module.finrank Real E))
    {t : Real} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        metricNabla0S (I := I) (g p.1) (A p.1) p.2
          (fun a : Fin (s + 1) =>
            chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) :=
  DifferentialGeometry.Geometry.Coordinates.contMDiffWithinAt_metricNabla_chartComponents
    (I := I) g A x₀ hgram hA K ht

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem crossRm1ChartJoint
    (gL gC gD : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (x₀ : M)
    (hgramL : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gL p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramC : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gC p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramD : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gD p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (K : Fin 5 → Fin (Module.finrank Real E))
    {t : Real} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        metricNabla0S (I := I) (gD p.1)
          (CovariantDerivative.rm04Section (I := I) (gL p.1)
            (metricCov (I := I) (gC p.1))
            (metricCov_smooth (I := I) (gC p.1))) p.2
          (fun a : Fin 5 =>
            chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
  apply DifferentialGeometry.Geometry.Coordinates.contMDiffWithinAt_metricNabla_chartComponents
    (I := I) gD
    (fun r => CovariantDerivative.rm04Section (I := I) (gL r)
      (metricCov (I := I) (gC r)) (metricCov_smooth (I := I) (gC r)))
    x₀ hgramD
  · intro L r hr
    simpa only [CovariantDerivative.rm04Section_apply] using
      (DifferentialGeometry.Geometry.Curvature.riemann04_chart_jointContMDiffOn (I := I) gL gC x₀ hgramL hgramC L hr)
  · exact ht

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem crossRm2ChartJoint
    (gL gC gD : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (x₀ : M)
    (hgramL : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gL p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramC : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gC p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramD : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gD p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (K : Fin 6 → Fin (Module.finrank Real E))
    {t : Real} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        metricNabla0S (I := I) (gD p.1)
          (metricNabla0S (I := I) (gD p.1)
            (CovariantDerivative.rm04Section (I := I) (gL p.1)
              (metricCov (I := I) (gC p.1))
              (metricCov_smooth (I := I) (gC p.1)))) p.2
          (fun a : Fin 6 =>
            chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
  apply DifferentialGeometry.Geometry.Coordinates.contMDiffWithinAt_metricNabla_chartComponents
    (I := I) gD
    (fun r => metricNabla0S (I := I) (gD r)
      (CovariantDerivative.rm04Section (I := I) (gL r)
        (metricCov (I := I) (gC r)) (metricCov_smooth (I := I) (gC r))))
    x₀ hgramD
  · intro L r hr
    exact crossRm1ChartJoint (I := I) gL gC gD x₀
      hgramL hgramC hgramD L hr
  · exact ht

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem nablaKRmChartJoint
    (g : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (x₀ : M)
    (hgram : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (k : ℕ) (K : Fin (4 + k) → Fin (Module.finrank Real E))
    {t : Real} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        nablaKRm04Field (I := I)
          (solutionOfMetric (I := I)
            (D := RealTimeInterval.univ 0) g) p.1 k p.2
          (fun a : Fin (4 + k) =>
            chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
  classical
  let S := solutionOfMetric (I := I) (D := RealTimeInterval.univ 0) g
  have hbase : ∀ (K : Fin 4 → Fin (Module.finrank Real E)) {t : Real}, t ∈ J →
      ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          CovariantDerivative.riemannCurvature04At (I := I) (g p.1)
            (metricCov (I := I) (g p.1)) (metricCov_smooth (I := I) (g p.1)) p.2
            (fun a : Fin 4 => chartBasisVecFiber (I := I) x₀ (K a) p.2))
        (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
    intro K t ht
    exact DifferentialGeometry.Geometry.Curvature.riemann04_chart_jointContMDiffOn (I := I) g g x₀ hgram hgram K ht
  have hmain : ∀ (k : ℕ) (K : Fin (4 + k) → Fin (Module.finrank Real E)) {t : Real},
      t ∈ J → ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          nablaKRm04Field (I := I) S p.1 k p.2
            (fun a : Fin (4 + k) => chartBasisVecFiber (I := I) x₀ (K a) p.2))
        (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
    intro k
    induction k with
    | zero =>
        intro K t ht
        refine (hbase K ht).congr ?_ ?_
        · intro p hp
          simp only [nablaKRm04Field_zero, S, solutionOfMetric, SolutionFamily.rm04,
            metricRm04]
          rfl
        · simp only [nablaKRm04Field_zero, S, solutionOfMetric, SolutionFamily.rm04,
            metricRm04]
          rfl
    | succ k ih =>
        intro K t ht
        have hstep :=
          DifferentialGeometry.Geometry.Coordinates.contMDiffWithinAt_metricNabla_chartComponents
            (I := I) g (fun r => nablaKRm04Field (I := I) S r k) x₀ hgram
            (fun L t ht => ih L ht) K ht
        refine hstep.congr ?_ ?_
        · intro p hp
          simp only [nablaKRm04Field_succ, metricNabla0S, S, solutionOfMetric,
            SolutionOn.family, SolutionFamily.connection, metricCov]
          rfl
        · simp only [nablaKRm04Field_succ, metricNabla0S, S, solutionOfMetric,
            SolutionOn.family, SolutionFamily.connection, metricCov]
          rfl
  exact hmain k K ht

end DifferentialGeometry.RicciFlow
