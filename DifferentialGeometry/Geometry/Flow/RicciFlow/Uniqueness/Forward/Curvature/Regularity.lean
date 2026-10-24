import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Regularity.Within
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Algebra.TensorLifts
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Measure.DensityRegularity
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import Mathlib.Topology.Compactness.SigmaCompact
import DifferentialGeometry.Geometry.Coordinates.NablaComponents.Regularity

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold _root_.Topology ContDiff BigOperators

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

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private lemma local_frame_eq_chart
    (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (i : Fin (Module.finrank Real E)) :
    (trivializationAt E (TangentSpace I) α).localFrame (chartModelBasis E) i x =
      chartBasisVecFiber (I := I) α i x := by
  rw [(trivializationAt E (TangentSpace I) α).localFrame_apply_of_mem_baseSet
    (chartModelBasis E) hx]
  rw [Bundle.Trivialization.basisAt, Module.Basis.map_apply]
  change ((trivializationAt E (TangentSpace I) α).linearEquivAt Real x hx).symm
      (chartModelBasis E i) =
    (trivializationAt E (TangentSpace I) α).symmL Real x (chartModelBasis E i)
  rw [(trivializationAt E (TangentSpace I) α).symmL_apply hx]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private lemma local_chr_eq_chart
    (g : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (i j k : Fin (Module.finrank Real E)) :
    let e := trivializationAt E (TangentSpace I) α
    let frame := e.localFrame (chartModelBasis E)
    let hframe := e.isLocalFrameOn_localFrame_baseSet I (1 : WithTop ℕ∞)
      (chartModelBasis E)
    christoffelSymbolInFrame (metricCov (I := I) g) frame hframe x i j k =
      chartChristoffel (I := I) g α i j k (extChartAt I α x) := by
  dsimp
  let e := trivializationAt E (TangentSpace I) α
  let frame := e.localFrame (chartModelBasis E)
  let hframe := e.isLocalFrameOn_localFrame_baseSet I (1 : WithTop ℕ∞)
    (chartModelBasis E)
  have hxbase : x ∈ e.baseSet := by
    simpa only [e] using chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  have hcov :
      (metricCov (I := I) g) (frame j) x (frame i x) =
        ∑ l : Fin (Module.finrank Real E),
          chartChristoffel (I := I) g α i j l (extChartAt I α x) •
            frame l x := by
    have hframe_diff :=
      (hframe.contMDiffAt e.open_baseSet hxbase j).mdifferentiableAt (by simp)
    have hchart_diff :=
      chartBasisVec_alpha_mdifferentiableAt (I := I) α j hx
    have hev :
        (fun y : M => frame j y) =ᶠ[𝓝 x]
          (fun y : M => chartBasisVecFiber (I := I) α j y) := by
      filter_upwards [e.open_baseSet.mem_nhds hxbase] with y hy
      exact local_frame_eq_chart (I := I) α hy j
    have hcov_congr :
        (metricCov (I := I) g).toFun (frame j) x =
          (LeviCivita (I := I) g).toFun
            (fun y : M => chartBasisVecFiber (I := I) α j y) x := by
      change
        (LeviCivita (I := I) g).toFun (frame j) x =
          (LeviCivita (I := I) g).toFun
            (fun y : M => chartBasisVecFiber (I := I) α j y) x
      exact
        (LeviCivita (I := I) g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          hframe_diff hchart_diff Filter.univ_mem hev
    calc
      (metricCov (I := I) g) (frame j) x (frame i x) =
          (LeviCivita (I := I) g).toFun
            (fun y : M => chartBasisVecFiber (I := I) α j y) x
            (frame i x) :=
        congrArg (fun L => L (frame i x)) hcov_congr
      _ = (LeviCivita (I := I) g).toFun
            (fun y : M => chartBasisVecFiber (I := I) α j y) x
            (chartBasisVecFiber (I := I) α i x) := by
        have hi : frame i x = chartBasisVecFiber (I := I) α i x := by
          simpa only [frame, e] using local_frame_eq_chart (I := I) α hxbase i
        rw [hi]
      _ = ∑ l : Fin (Module.finrank Real E),
            chartChristoffel (I := I) g α i j l (extChartAt I α x) •
              chartBasisVecFiber (I := I) α l x :=
        LeviCivita_chartBasisVec_alpha_basis_apply (I := I) g α i j hx
      _ = ∑ l : Fin (Module.finrank Real E),
            chartChristoffel (I := I) g α i j l (extChartAt I α x) •
              frame l x := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have hl : frame l x = chartBasisVecFiber (I := I) α l x := by
          simpa only [frame, e] using local_frame_eq_chart (I := I) α hxbase l
        rw [hl]
  have hcoeff (l : Fin (Module.finrank Real E)) :
      hframe.coeff k x (frame l x) = if l = k then 1 else 0 := by
    rw [hframe.coeff_apply_of_mem hxbase]
    change
      ((hframe.toBasisAt hxbase).repr
        (e.localFrame (chartModelBasis E) l x)) k =
          if l = k then 1 else 0
    rw [← hframe.toBasisAt_coe hxbase l]
    rw [(hframe.toBasisAt hxbase).repr_self]
    simp [Finsupp.single_apply]
  change christoffelSymbolInFrame (metricCov (I := I) g) frame hframe x i j k =
    chartChristoffel (I := I) g α i j k (extChartAt I α x)
  rw [christoffelSymbolInFrame_eval, hcov, map_sum]
  simp only [map_smul, hcoeff]
  simp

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
      (rm04ChartJoint (I := I) gL gC x₀ hgramL hgramC L hr)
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
    exact rm04ChartJoint (I := I) g g x₀ hgram hgram K ht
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
