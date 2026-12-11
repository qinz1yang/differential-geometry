module

public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CovariantDerivative
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.TerminalRicciHessian
public import DifferentialGeometry.Analysis.Calculus.CInfConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.DifferentiatedBasisIdentityOffCenter

public section



set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Geometry.Curvature
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] in
theorem mapCInfConvergence_fderivApplyOn {W : Set E} (hW : IsOpen W)
    {f : ℕ → E → ℝ} {f₀ : E → ℝ} (hf : MapCInfConvergenceOnCompacts W f f₀)
    (hfc : ∀ n, ContDiffOn ℝ ∞ (f n) W) (hf₀c : ContDiffOn ℝ ∞ f₀ W) (v : E) :
    MapCInfConvergenceOnCompacts W (fun n y => fderiv ℝ (f n) y v) (fun y => fderiv ℝ f₀ y v) := by
  exact mapCInfConvergence_clm hW (ContinuousLinearMap.apply ℝ ℝ v)
    (hf.fderivOn hW hfc hf₀c)
    (fun n => (hfc n).fderiv_of_isOpen hW (m := ∞) (by simp))
    (hf₀c.fderiv_of_isOpen hW (m := ∞) (by simp))

omit [SigmaCompactSpace M] in
theorem chartNablaRicComponent_smooth [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M) (a i j : CoordinateIdx (𝕜 := ℝ) E)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (chartNablaRicComponent g p a i j) W := by
  have hRi (u v : CoordinateIdx (𝕜 := ℝ) E) :=
    (chartRicciTensor_contDiffOn_interior (I := I) g p u v).mono (interior_maximal hWt hW)
  have hGa (u v w : CoordinateIdx (𝕜 := ℝ) E) :=
    (chartChristoffel_contDiffOn_interior (I := I) g p u v w).mono (interior_maximal hWt hW)
  have hpart : ContDiffOn ℝ ∞ (fun y => Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
      (chartRicciTensor (I := I) g p i j) y) W :=
    ((hRi i j).fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply contDiffOn_const
  exact ((hpart.sub (ContDiffOn.sum fun k _ => (hGa a i k).mul (hRi k j))).sub
    (ContDiffOn.sum fun k _ => (hGa a j k).mul (hRi i k))).congr
      (fun y hy => chartNablaRicComponent_eq g p a i j (hWt hy))

omit [SigmaCompactSpace M] in
theorem mapCInfConvergence_chartNablaRic_of_gram [I.Boundaryless]
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g n) p i j) (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ p i j))
    (a i j : CoordinateIdx (𝕜 := ℝ) E) :
    MapCInfConvergenceOnCompacts W (fun n => chartNablaRicComponent (g n) p a i j)
      (chartNablaRicComponent g₀ p a i j) := by
  have hRi (u v) := DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.mapCInfConvergence_chartRicci_of_gram g g₀ p hW hWt hgram u v
  have hGa (u v w) := DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.mapCInfConvergence_chartChristoffel_of_gram g g₀ p hW hWt hgram u v w
  have hRc (h : SmoothRiemannianMetric I M) (u v) :=
    (chartRicciTensor_contDiffOn_interior (I := I) h p u v).mono (interior_maximal hWt hW)
  have hGc (h : SmoothRiemannianMetric I M) (u v w) :=
    (chartChristoffel_contDiffOn_interior (I := I) h p u v w).mono (interior_maximal hWt hW)
  have hprod (u v w l m) := DifferentialGeometry.Analysis.Calculus.mapCInfConvergence_scalar_binopOn hW (fun z => z.1 * z.2)
    (contDiff_fst.mul contDiff_snd) (hGa u v w) (hRi l m)
    (fun n => hGc (g n) u v w) (hGc g₀ u v w)
    (fun n => hRc (g n) l m) (hRc g₀ l m)
  have hs₁ := mapCInfConvergence_sumOn hW Finset.univ (fun k => hprod a i k k j)
    (fun k n => (hGc (g n) a i k).mul (hRc (g n) k j))
    (fun k => (hGc g₀ a i k).mul (hRc g₀ k j))
  have hs₂ := mapCInfConvergence_sumOn hW Finset.univ (fun k => hprod a j k i k)
    (fun k n => (hGc (g n) a j k).mul (hRc (g n) i k))
    (fun k => (hGc g₀ a j k).mul (hRc g₀ i k))
  have hpart := mapCInfConvergence_fderivApplyOn hW (hRi i j)
    (fun n => hRc (g n) i j) (hRc g₀ i j) (Analysis.Multilinear.Coordinates.chartModelBasis E a)
  have hpc (h : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞
      (fun y => Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (chartRicciTensor (I := I) h p i j) y) W :=
    ((hRc h i j).fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hs₁c (h : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞
      (fun y => ∑ k, ChartBridge.Christoffel.chartChristoffel (I := I) h p a i k y * chartRicciTensor (I := I) h p k j y) W :=
    ContDiffOn.sum fun k _ => (hGc h a i k).mul (hRc h k j)
  have hs₂c (h : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞
      (fun y => ∑ k, ChartBridge.Christoffel.chartChristoffel (I := I) h p a j k y * chartRicciTensor (I := I) h p i k y) W :=
    ContDiffOn.sum fun k _ => (hGc h a j k).mul (hRc h i k)
  have hfirst := DifferentialGeometry.Analysis.Calculus.mapCInfConvergence_scalar_binopOn hW (fun z => z.1 - z.2)
    (contDiff_fst.sub contDiff_snd) hpart hs₁
    (fun n => hpc (g n)) (hpc g₀) (fun n => hs₁c (g n)) (hs₁c g₀)
  have hresult := DifferentialGeometry.Analysis.Calculus.mapCInfConvergence_scalar_binopOn hW (fun z => z.1 - z.2)
    (contDiff_fst.sub contDiff_snd) hfirst hs₂
    (fun n => (hpc (g n)).sub (hs₁c (g n))) ((hpc g₀).sub (hs₁c g₀))
    (fun n => hs₂c (g n)) (hs₂c g₀)
  exact hresult.congr hW
    (fun n y hy => chartNablaRicComponent_eq (g n) p a i j (hWt hy))
    (fun y hy => chartNablaRicComponent_eq g₀ p a i j (hWt hy))

omit [SigmaCompactSpace M] in
theorem mapCInfConvergence_chartNabla2Ric_of_gram [I.Boundaryless]
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g n) p i j) (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ p i j))
    (d a i j : CoordinateIdx (𝕜 := ℝ) E) :
    MapCInfConvergenceOnCompacts W (fun n => chartNabla2RicComponent (g n) p d a i j)
      (chartNabla2RicComponent g₀ p d a i j) := by
  have hN (u v w) := mapCInfConvergence_chartNablaRic_of_gram g g₀ p hW hWt hgram u v w
  have hGa (u v w) := DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.mapCInfConvergence_chartChristoffel_of_gram g g₀ p hW hWt hgram u v w
  have hNc (h : SmoothRiemannianMetric I M) (u v w) :=
    chartNablaRicComponent_smooth h p u v w hW hWt
  have hGc (h : SmoothRiemannianMetric I M) (u v w) :=
    (chartChristoffel_contDiffOn_interior (I := I) h p u v w).mono (interior_maximal hWt hW)
  have hprod (u v w l m r) := DifferentialGeometry.Analysis.Calculus.mapCInfConvergence_scalar_binopOn hW (fun z => z.1 * z.2)
    (contDiff_fst.mul contDiff_snd) (hGa u v w) (hN l m r)
    (fun n => hGc (g n) u v w) (hGc g₀ u v w)
    (fun n => hNc (g n) l m r) (hNc g₀ l m r)
  have hs₁ := mapCInfConvergence_sumOn hW Finset.univ (fun k => hprod d a k k i j)
    (fun k n => (hGc (g n) d a k).mul (hNc (g n) k i j))
    (fun k => (hGc g₀ d a k).mul (hNc g₀ k i j))
  have hs₂ := mapCInfConvergence_sumOn hW Finset.univ (fun k => hprod d i k a k j)
    (fun k n => (hGc (g n) d i k).mul (hNc (g n) a k j))
    (fun k => (hGc g₀ d i k).mul (hNc g₀ a k j))
  have hs₃ := mapCInfConvergence_sumOn hW Finset.univ (fun k => hprod d j k a i k)
    (fun k n => (hGc (g n) d j k).mul (hNc (g n) a i k))
    (fun k => (hGc g₀ d j k).mul (hNc g₀ a i k))
  have hpart := mapCInfConvergence_fderivApplyOn hW (hN a i j)
    (fun n => hNc (g n) a i j) (hNc g₀ a i j) (Analysis.Multilinear.Coordinates.chartModelBasis E d)
  have hpc (h : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞
      (fun y => Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartNablaRicComponent h p a i j) y) W :=
    ((hNc h a i j).fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hs₁c (h : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞
      (fun y => ∑ k, ChartBridge.Christoffel.chartChristoffel (I := I) h p d a k y * chartNablaRicComponent h p k i j y) W :=
    ContDiffOn.sum fun k _ => (hGc h d a k).mul (hNc h k i j)
  have hs₂c (h : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞
      (fun y => ∑ k, ChartBridge.Christoffel.chartChristoffel (I := I) h p d i k y * chartNablaRicComponent h p a k j y) W :=
    ContDiffOn.sum fun k _ => (hGc h d i k).mul (hNc h a k j)
  have hs₃c (h : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞
      (fun y => ∑ k, ChartBridge.Christoffel.chartChristoffel (I := I) h p d j k y * chartNablaRicComponent h p a i k y) W :=
    ContDiffOn.sum fun k _ => (hGc h d j k).mul (hNc h a i k)
  have hfirst := DifferentialGeometry.Analysis.Calculus.mapCInfConvergence_scalar_binopOn hW (fun z => z.1 - z.2)
    (contDiff_fst.sub contDiff_snd) hpart hs₁
    (fun n => hpc (g n)) (hpc g₀) (fun n => hs₁c (g n)) (hs₁c g₀)
  have hsecond := DifferentialGeometry.Analysis.Calculus.mapCInfConvergence_scalar_binopOn hW (fun z => z.1 - z.2)
    (contDiff_fst.sub contDiff_snd) hfirst hs₂
    (fun n => (hpc (g n)).sub (hs₁c (g n))) ((hpc g₀).sub (hs₁c g₀))
    (fun n => hs₂c (g n)) (hs₂c g₀)
  have hresult := DifferentialGeometry.Analysis.Calculus.mapCInfConvergence_scalar_binopOn hW (fun z => z.1 - z.2)
    (contDiff_fst.sub contDiff_snd) hsecond hs₃
    (fun n => ((hpc (g n)).sub (hs₁c (g n))).sub (hs₂c (g n)))
    (((hpc g₀).sub (hs₁c g₀)).sub (hs₂c g₀))
    (fun n => hs₃c (g n)) (hs₃c g₀)
  exact hresult.congr hW
    (fun n y hy => chartNabla2RicComponent_eq (g n) p d a i j (hWt hy))
    (fun y hy => chartNabla2RicComponent_eq g₀ p d a i j (hWt hy))

end DifferentialGeometry.Geometry.Curvature

end
