module

public import DifferentialGeometry.Geometry.Metric.Convergence.ChartCurvature
public import DifferentialGeometry.Geometry.Coordinates.Tensor.Field
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators
open DifferentialGeometry.Analysis DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric
  (chartTensorComponent chartConstantFrame mapCInfConvergence_iterCovRmComponent_of_gram)
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
private theorem chartNablaRm_eq_iterCovComp {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target) (a : ℕ) :
    ∀ y ∈ W, ∀ slots : Fin (4 + a) → CoordinateIdx (𝕜 := ℝ) E,
      chartTensorComponent (nablaKRm04Field (I := I) S t a) p y slots =
        iterCovComp (I := 𝓘(ℝ, E)) (chartConstantFrame (E := E))
          (fun z i j k => chartChristoffel (I := I) (S.base.metric t) p i j k z)
          (chartTensorComponent (metricRm04 (I := I) (S.base.metric t)) p) a y slots := by
  classical
  induction a with
  | zero => intro y hy slots; rfl
  | succ a ih =>
      intro y hy slots
      let x := (extChartAt I p).symm y
      have hx : x ∈ chartLeviCivitaGoodSet (I := I) p :=
        (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source (I := I) p x).2
          ((extChartAt I p).map_target (hWt hy))
      have hright : extChartAt I p x = y := (extChartAt I p).right_inv (hWt hy)
      have hreal : TotalNabla0SRealizes (I := I) (4 + a)
          (metricCov (I := I) (S.base.metric t)) (nablaKRm04Field (I := I) S t a)
          (nablaKRm04Field (I := I) S t (a + 1)) :=
        nablaKRm04Field_realizes S t a
      have hstep := totalNabla0S_chartComponent (S.base.metric t)
        (nablaKRm04Field (I := I) S t a) (nablaKRm04Field (I := I) S t (a + 1))
        hreal p hx (slots 0) (Fin.tail slots)
      have hslots : Fin.cons (chartBasisVecFiber (I := I) p (slots 0) x)
          (fun r => chartBasisVecFiber (I := I) p (Fin.tail slots r) x) =
            (fun r => chartBasisVecFiber (I := I) p (slots r) x) := by
        funext r
        exact Fin.cases rfl (fun _ => rfl) r
      rw [hright] at hstep
      have hev : (fun z => chartTensorComponent (nablaKRm04Field (I := I) S t a) p z
          (Fin.tail slots)) =ᶠ[𝓝 y]
            (fun z => iterCovComp (I := 𝓘(ℝ, E)) (chartConstantFrame (E := E))
              (fun w i j k => chartChristoffel (I := I) (S.base.metric t) p i j k w)
              (chartTensorComponent (metricRm04 (I := I) (S.base.metric t)) p) a z
              (Fin.tail slots)) :=
        Filter.eventually_of_mem (hW.mem_nhds hy) fun z hz => ih z hz (Fin.tail slots)
      calc
        _ = fderiv ℝ (fun z => chartTensorComponent (nablaKRm04Field (I := I) S t a)
              p z (Fin.tail slots)) y (chartModelBasis E (slots 0)) -
            ∑ r : Fin (4 + a), ∑ k : CoordinateIdx (𝕜 := ℝ) E,
              chartChristoffel (I := I) (S.base.metric t) p (slots 0) (Fin.tail slots r) k y *
                chartTensorComponent (nablaKRm04Field (I := I) S t a) p y
                  (Function.update (Fin.tail slots) r k) :=
          (congrArg (fun w => nablaKRm04Field (I := I) S t (a + 1) x w) hslots).symm.trans hstep
        _ = _ := by
          rw [iterCovComp_succ]
          unfold covDerivStepComp frameDirectionalDerivatives
          rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv, mfderiv_eq_fderiv]
          rw [hev.fderiv_eq]
          congr 1
          apply Finset.sum_congr rfl
          intro r _
          apply Finset.sum_congr rfl
          intro j _
          rw [ih y hy]

export DifferentialGeometry.Tensor.Coordinates (tensor_field_chart_components_contDiffOn)

omit [SigmaCompactSpace M] in
theorem spatial_curvature_jets_mapCInf_of_gram {D D₀ : RealTimeInterval}
    (S : ℕ → SolutionOn (I := I) (M := M) D) (S₀ : SolutionOn (I := I) (M := M) D₀)
    (τ : ℕ → ℝ) (t₀ : ℝ) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (I := I) ((S n).base.metric (τ n)) p i j)
      (chartGramOnE (I := I) (S₀.base.metric t₀) p i j)) (a : ℕ) :
    MapCInfConvergenceOnCompacts W
      (fun n y (slots : Fin (4 + a) → CoordinateIdx (𝕜 := ℝ) E) =>
        nablaKRm04Field (S n) (τ n) a ((extChartAt I p).symm y)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y)))
      (fun y (slots : Fin (4 + a) → CoordinateIdx (𝕜 := ℝ) E) =>
        nablaKRm04Field S₀ t₀ a ((extChartAt I p).symm y)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y))) := by
  have h := mapCInfConvergence_iterCovRmComponent_of_gram
    (fun n => (S n).base.metric (τ n)) (S₀.base.metric t₀) p hW hWt hgram a
  exact h.congr hW
    (fun n y hy => funext fun slots => chartNablaRm_eq_iterCovComp (S n) (τ n) p hW hWt a y hy slots)
    (fun y hy => funext fun slots => chartNablaRm_eq_iterCovComp S₀ t₀ p hW hWt a y hy slots)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
