module

public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.MapConvergence
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.TerminalRicciHessian
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Analysis.Calculus.CInfConvergence

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Filter Set
open scoped Topology Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

def chartTensorComponent {r : ℕ}
    (A : Tensor0SField (I := I) (M := M) (n := ∞) r) (p : M) :
    E → (Fin r → CoordinateIdx (𝕜 := ℝ) E) → ℝ :=
  fun y slots => A ((extChartAt I p).symm y)
    (fun j => Coordinates.Frame.chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y))

def chartConstantFrame : CoordinateIdx (𝕜 := ℝ) E →
    (x : E) → TangentSpace 𝓘(ℝ, E) x :=
  fun i _ => Multilinear.Coordinates.chartModelBasis E i

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem chartRiemann_smooth (g : SmoothRiemannianMetric I M) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (i j k l : CoordinateIdx (𝕜 := ℝ) E) :
    ContDiffOn ℝ ∞ (chartRiemannTensor (I := I) g p i j k l) W := by
  have hG (u v w : CoordinateIdx (𝕜 := ℝ) E) :=
    (chartChristoffel_contDiffOn_interior (I := I) g p u v w).mono
      (interior_maximal hWt hW)
  have hd (a u v w : CoordinateIdx (𝕜 := ℝ) E) :
      ContDiffOn ℝ ∞ (Multilinear.Coordinates.partialDeriv (E := E) a (ChartBridge.Christoffel.chartChristoffel (I := I) g p u v w)) W :=
    ((hG u v w).fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply contDiffOn_const
  exact ((hd j i k l).sub (hd k i j l)).add
    (ContDiffOn.sum fun m _ => ((hG j m l).mul (hG i k m)).sub
      ((hG k m l).mul (hG i j m)))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem mapCInfConvergence_chartRiemann_of_gram
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => Coordinates.chartGramOnE (I := I) (g n) p i j) (Coordinates.chartGramOnE (I := I) g₀ p i j))
    (i j k l : CoordinateIdx (𝕜 := ℝ) E) :
    MapCInfConvergenceOnCompacts W
      (fun n => chartRiemannTensor (I := I) (g n) p i j k l)
      (chartRiemannTensor (I := I) g₀ p i j k l) := by
  have h := Convergence.Coordinates.mapCInfConvergence_chartJetOperator g g₀ p hW hWt hgram
    (fun J => Coordinates.MetricJet.jetRiemann (Multilinear.Coordinates.chartModelBasis E) J i j k l)
    (fun _ hJ => Coordinates.MetricJet.contDiffAt_jetRiemann (Multilinear.Coordinates.chartModelBasis E) hJ i j k l)
  have heq (m : SmoothRiemannianMetric I M) (y : E) (hy : y ∈ W) :
      chartRiemannTensor (I := I) m p i j k l y =
        Coordinates.MetricJet.jetRiemann (Multilinear.Coordinates.chartModelBasis E) (jet2 (chartGramPi (I := I) m p) y) i j k l := by
    have hc : ContDiffOn ℝ ∞ (chartGramPi (I := I) m p) W :=
      contDiffOn_pi.mpr fun u => contDiffOn_pi.mpr fun v =>
        (Coordinates.chartGramOnE_contDiffOn (I := I) m p u v).mono hWt
    have hd := hc.fderiv_of_isOpen hW (m := ∞) (by simp)
    exact chartRiemann_eq_jet m p ((interior_maximal hWt hW) hy)
      ((hc.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp))
      (Filter.eventually_of_mem (hW.mem_nhds hy) fun z hz =>
        (hc.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
      ((hd.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)) i j k l
  exact h.congr hW (fun n y hy => heq (g n) y hy) (fun y hy => heq g₀ y hy)

omit [SigmaCompactSpace M] in
private theorem chartRm04_chartBasis_eq_sum (g : SmoothRiemannianMetric I M) (x₀ : M)
    (idx : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) x₀) :
    metricRm04At (I := I) g x
        (fun k : Fin 4 => Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx k) x) =
      ∑ l : CoordinateIdx (𝕜 := ℝ) E,
        chartRiemannTensor (I := I) g x₀ (idx 2) (idx 0) (idx 1) l (extChartAt I x₀ x) *
          Coordinates.chartGramMatrix (I := I) g x₀ x (idx 3) l := by
  let := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  have hcov := leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g
  have hchart := riemannOp_chartBasisVec_alpha_eq (I := I) g x₀ (idx 2) (idx 0) (idx 1) hx
  have hvec : (fun k : Fin 4 => Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx k) x)
      = vec4 (Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx 0) x)
          (Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx 1) x)
          (Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx 2) x)
          (Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx 3) x) := by
    funext k
    fin_cases k <;> rfl
  rw [hvec, metricRm04At_eq_riemannCurvature04At,
    CovariantDerivative.riemannCurvature04At_apply_const,
    connectionRiemannCurvatureField_tangentConst_eq_riemannOp
      (cov := leviCivitaConnection (I := I) g) (hcov := hcov),
    hchart, map_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [map_smul, smul_eq_mul, ← Coordinates.chartGramMatrix_apply]

omit [SigmaCompactSpace M] in
private theorem chartRmComponent_eq (g : SmoothRiemannianMetric I M) (p : M)
    (slots : Fin 4 → CoordinateIdx (𝕜 := ℝ) E)
    {y : E} (hy : y ∈ (extChartAt I p).target) :
    chartTensorComponent (r := 4) (metricRm04 (I := I) g) p y slots =
      ∑ l : CoordinateIdx (𝕜 := ℝ) E,
        chartRiemannTensor (I := I) g p (slots 2) (slots 0) (slots 1) l y *
          Coordinates.chartGramOnE (I := I) g p (slots 3) l y := by
  have hx : (extChartAt I p).symm y ∈ chartLeviCivitaGoodSet (I := I) p :=
    (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source (I := I) p _).2
      ((extChartAt I p).map_target hy)
  dsimp only [chartTensorComponent]
  rw [metricRm04_apply, chartRm04_chartBasis_eq_sum g p slots hx, (extChartAt I p).right_inv hy]
  rfl

omit [SigmaCompactSpace M] in
private theorem chartRmComponent_smooth (g : SmoothRiemannianMetric I M) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (slots : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) :
    ContDiffOn ℝ ∞ (chartTensorComponent (r := 4) (metricRm04 (I := I) g) p · slots) W := by
  have hc : ContDiffOn ℝ ∞ (fun y => ∑ l : CoordinateIdx (𝕜 := ℝ) E,
      chartRiemannTensor (I := I) g p (slots 2) (slots 0) (slots 1) l y *
        Coordinates.chartGramOnE (I := I) g p (slots 3) l y) W :=
    ContDiffOn.sum fun l _ => (chartRiemann_smooth g p hW hWt _ _ _ l).mul
      ((Coordinates.chartGramOnE_contDiffOn (I := I) g p (slots 3) l).mono hWt)
  exact hc.congr fun y hy => chartRmComponent_eq g p slots (hWt hy)

omit [SigmaCompactSpace M] in
theorem mapCInfConvergence_chartRmComponent_of_gram
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => Coordinates.chartGramOnE (I := I) (g n) p i j) (Coordinates.chartGramOnE (I := I) g₀ p i j))
    (slots : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) :
    MapCInfConvergenceOnCompacts W
      (fun n y => chartTensorComponent (r := 4) (metricRm04 (I := I) (g n)) p y slots)
      (fun y => chartTensorComponent (r := 4) (metricRm04 (I := I) g₀) p y slots) := by
  have hR (l : CoordinateIdx (𝕜 := ℝ) E) :=
    mapCInfConvergence_chartRiemann_of_gram g g₀ p hW hWt hgram (slots 2) (slots 0) (slots 1) l
  have hRc (m : SmoothRiemannianMetric I M) (l : CoordinateIdx (𝕜 := ℝ) E) :=
    chartRiemann_smooth m p hW hWt (slots 2) (slots 0) (slots 1) l
  have hGc (m : SmoothRiemannianMetric I M) (l : CoordinateIdx (𝕜 := ℝ) E) :=
    (Coordinates.chartGramOnE_contDiffOn (I := I) m p (slots 3) l).mono hWt
  have hp (l : CoordinateIdx (𝕜 := ℝ) E) :=
    DifferentialGeometry.Analysis.Calculus.mapCInfConvergence_scalar_binopOn
      hW (fun z : ℝ × ℝ => z.1 * z.2)
      (contDiff_fst.mul contDiff_snd) (hR l) (hgram (slots 3) l)
      (fun n => hRc (g n) l) (hRc g₀ l) (fun n => hGc (g n) l) (hGc g₀ l)
  have hsum := DifferentialGeometry.Geometry.Curvature.mapCInfConvergence_sumOn
    hW Finset.univ hp
    (fun l n => (hRc (g n) l).mul (hGc (g n) l)) (fun l => (hRc g₀ l).mul (hGc g₀ l))
  exact hsum.congr hW (fun n y hy => chartRmComponent_eq (g n) p slots (hWt hy))
    (fun y hy => chartRmComponent_eq g₀ p slots (hWt hy))

omit [SigmaCompactSpace M] in
theorem mapCInfConvergence_iterCovRmComponent_of_gram
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => Coordinates.chartGramOnE (I := I) (g n) p i j) (Coordinates.chartGramOnE (I := I) g₀ p i j))
    (a : ℕ) :
    MapCInfConvergenceOnCompacts W
      (fun n => iterCovComp (I := 𝓘(ℝ, E)) (Idx := CoordinateIdx (𝕜 := ℝ) E) (r := 4)
        (chartConstantFrame (E := E)) (fun z i j k => ChartBridge.Christoffel.chartChristoffel (I := I) (g n) p i j k z)
        (chartTensorComponent (r := 4) (metricRm04 (I := I) (g n)) p) a)
      (iterCovComp (I := 𝓘(ℝ, E)) (Idx := CoordinateIdx (𝕜 := ℝ) E) (r := 4)
        (chartConstantFrame (E := E)) (fun z i j k => ChartBridge.Christoffel.chartChristoffel (I := I) g₀ p i j k z)
        (chartTensorComponent (r := 4) (metricRm04 (I := I) g₀) p) a) := by
  let chr (m : SmoothRiemannianMetric I M) (y : E) (i j k : CoordinateIdx (𝕜 := ℝ) E) :=
    ChartBridge.Christoffel.chartChristoffel (I := I) m p i j k y
  let base (m : SmoothRiemannianMetric I M) :
      E → (Fin 4 → CoordinateIdx (𝕜 := ℝ) E) → ℝ :=
    chartTensorComponent (r := 4) (metricRm04 (I := I) m) p
  have hcc (m : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞ (chr m) W :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => contDiffOn_pi.mpr fun k =>
      (chartChristoffel_contDiffOn_interior (I := I) m p i j k).mono
        (interior_maximal hWt hW)
  have hbc (m : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞ (base m) W :=
    contDiffOn_pi.mpr fun slots => chartRmComponent_smooth m p hW hWt slots
  have hc : MapCInfConvergenceOnCompacts W (fun n => chr (g n)) (chr g₀) := by
    apply mapCInfConvergence_pi hW
    · intro i
      apply mapCInfConvergence_pi hW
      · intro j
        exact mapCInfConvergence_pi hW
          (fun k => Convergence.Coordinates.mapCInfConvergence_chartChristoffel_of_gram g g₀ p hW hWt hgram i j k)
          (fun k n => contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp (hcc (g n)) i) j) k)
          (fun k => contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp (hcc g₀) i) j) k)
      · intro j n
        exact contDiffOn_pi.mp (contDiffOn_pi.mp (hcc (g n)) i) j
      · intro j
        exact contDiffOn_pi.mp (contDiffOn_pi.mp (hcc g₀) i) j
    · intro i n
      exact contDiffOn_pi.mp (hcc (g n)) i
    · intro i
      exact contDiffOn_pi.mp (hcc g₀) i
  have hb : MapCInfConvergenceOnCompacts W (fun n => base (g n)) (base g₀) :=
    mapCInfConvergence_pi hW
      (fun slots => mapCInfConvergence_chartRmComponent_of_gram g g₀ p hW hWt hgram slots)
      (fun slots n => contDiffOn_pi.mp (hbc (g n)) slots)
      (fun slots => contDiffOn_pi.mp (hbc g₀) slots)
  exact Convergence.iter_comp_convergence (Idx := CoordinateIdx (𝕜 := ℝ) E) (r := 4) hW
    (fun i => Multilinear.Coordinates.chartModelBasis E i)
    (fun n => chr (g n)) (chr g₀) (fun n => base (g n)) (base g₀) hc hb
    (fun n => hcc (g n)) (hcc g₀) (fun n => hbc (g n)) (hbc g₀) a

end DifferentialGeometry.Geometry.Metric
