module

public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Parametric
public import DifferentialGeometry.Analysis.Calculus.TimeJet.Evolution
public import DifferentialGeometry.Analysis.Calculus.Inverse.MatrixSmoothness
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.Pi
public import DifferentialGeometry.Analysis.Calculus.TimeJet.JetPDE
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelDerivative
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.Curvature
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.EntryDerivatives

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix
open DifferentialGeometry.Analysis

open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def chartGramPi (g : SmoothRiemannianMetric I M) (α : M) :
    E → (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) :=
  fun w l m => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l m w

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem chartGramPi_apply (g : SmoothRiemannianMetric I M) (α : M) (w : E)
    (l m : Fin (Module.finrank ℝ E)) :
    chartGramPi (I := I) g α w l m = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l m w := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem jet2_chartGram_d1 (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hG : DifferentiableAt ℝ (chartGramPi (I := I) g α) y)
    (i l m : Fin (Module.finrank ℝ E)) :
    (jet2 (chartGramPi (I := I) g α) y).2.1 (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i) l m
      = DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l m) y := by
  simp only [jet2]
  rw [Coordinates.MetricJet.fderiv_matEntry hG (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i) l m]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem jet2_chartGram_d2 (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hG1 : ∀ᶠ w in nhds y, DifferentiableAt ℝ (chartGramPi (I := I) g α) w)
    (hG2 : DifferentiableAt ℝ (fun w => fderiv ℝ (chartGramPi (I := I) g α) w) y)
    (m i l j : Fin (Module.finrank ℝ E)) :
    (jet2 (chartGramPi (I := I) g α) y).2.2 (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E m) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i) l j
      = DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j)) y := by
  simp only [jet2]
  rw [Coordinates.MetricJet.fderiv2_matEntry hG2 (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E m) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i) l j]
  have hinner : (fun w => (fderiv ℝ (chartGramPi (I := I) g α) w) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i) l j)
      =ᶠ[nhds y] DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) := by
    filter_upwards [hG1] with w hw
    rw [Coordinates.MetricJet.fderiv_matEntry hw (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i) l j]
    rfl
  rw [hinner.fderiv_eq]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem jet2_chartGram_invGram (g : SmoothRiemannianMetric I M) (α : M) (y : E)
    (k l : Fin (Module.finrank ℝ E)) :
    (Matrix.of (jet2 (chartGramPi (I := I) g α) y).1)⁻¹ k l = chartInvGramOnE (I := I) g α k l
      y := by
  have hmat : Matrix.of (jet2 (chartGramPi (I := I) g α) y).1
      = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α ((extChartAt I α).symm y) := by
    ext a b
    simp only [jet2, chartGramPi, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, Matrix.of_apply]
  rw [hmat, chartInvGramOnE_def]
  simp only [chartInvGramMatrix]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffel_eq_jet (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hG : DifferentiableAt ℝ (chartGramPi (I := I) g α) y) (i j k : Fin (Module.finrank ℝ E)) :
    ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k y
      = Coordinates.MetricJet.jetChristoffel (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (jet2 (chartGramPi (I := I) g α) y) i j k := by
  rw [ChartBridge.chartChristoffel_def]
  simp only [Coordinates.MetricJet.jetChristoffel]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [jet2_chartGram_invGram g α y k l, chartInvGramOnE_def,
    jet2_chartGram_d1 g α hG i l j, jet2_chartGram_d1 g α hG j l i, jet2_chartGram_d1 g α hG l i j]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffelDeriv_eq_jet (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hG : DifferentiableAt ℝ (chartGramPi (I := I) g α) y)
    (hG1 : ∀ᶠ w in nhds y, DifferentiableAt ℝ (chartGramPi (I := I) g α) w)
    (hG2 : DifferentiableAt ℝ (fun w => fderiv ℝ (chartGramPi (I := I) g α) w) y)
    (m i j k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) y
      = Coordinates.MetricJet.jetChristoffelDeriv (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (jet2 (chartGramPi (I := I) g α) y) m i j k := by
  rw [partialDeriv_chartChristoffel_eq g α m i j k hy]
  simp only [Coordinates.MetricJet.jetChristoffelDeriv]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [partialDeriv_chartInvGramOnE_eq g α y m k l hy]
  simp only [chartChristoffelBracket, chartChristoffelBracketDeriv, jet2_chartGram_invGram g α y,
    jet2_chartGram_d1 g α hG, jet2_chartGram_d2 g α hG1 hG2]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRiemann_eq_jet (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hG : DifferentiableAt ℝ (chartGramPi (I := I) g α) y)
    (hG1 : ∀ᶠ w in nhds y, DifferentiableAt ℝ (chartGramPi (I := I) g α) w)
    (hG2 : DifferentiableAt ℝ (fun w => fderiv ℝ (chartGramPi (I := I) g α) w) y)
    (i j k l : Fin (Module.finrank ℝ E)) :
    chartRiemannTensor (I := I) g α i j k l y
      = Coordinates.MetricJet.jetRiemann (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (jet2 (chartGramPi (I := I) g α) y) i j k l := by
  rw [chartRiemannTensor_def]
  simp only [Coordinates.MetricJet.jetRiemann]
  rw [chartChristoffelDeriv_eq_jet g α hy hG hG1 hG2 j i k l,
    chartChristoffelDeriv_eq_jet g α hy hG hG1 hG2 k i j l]
  congr 1
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [chartChristoffel_eq_jet g α hG j m l, chartChristoffel_eq_jet g α hG i k m,
    chartChristoffel_eq_jet g α hG k m l, chartChristoffel_eq_jet g α hG i j m]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicci_eq_jet (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hG : DifferentiableAt ℝ (chartGramPi (I := I) g α) y)
    (hG1 : ∀ᶠ w in nhds y, DifferentiableAt ℝ (chartGramPi (I := I) g α) w)
    (hG2 : DifferentiableAt ℝ (fun w => fderiv ℝ (chartGramPi (I := I) g α) w) y)
    (i k : Fin (Module.finrank ℝ E)) :
    chartRicciTensor (I := I) g α i k y
      = Coordinates.MetricJet.jetRicci (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (jet2 (chartGramPi (I := I) g α) y) i k := by
  rw [chartRicciTensor_def]
  simp only [Coordinates.MetricJet.jetRicci]
  exact Finset.sum_congr rfl (fun j _ => chartRiemann_eq_jet g α hy hG hG1 hG2 i j k j)

omit [NeZero (Module.finrank ℝ E)] in
theorem jetRicciFlow_chartGram (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hG : DifferentiableAt ℝ (chartGramPi (I := I) g α) y)
    (hG1 : ∀ᶠ w in nhds y, DifferentiableAt ℝ (chartGramPi (I := I) g α) w)
    (hG2 : DifferentiableAt ℝ (fun w => fderiv ℝ (chartGramPi (I := I) g α) w) y)
    (i k : Fin (Module.finrank ℝ E)) :
    Coordinates.MetricJet.jetRicciFlow (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (jet2 (chartGramPi (I := I) g α) y) i k
      = -2 * chartRicciTensor (I := I) g α i k y := by
  rw [Coordinates.MetricJet.jetRicciFlow, chartRicci_eq_jet g α hy hG hG1 hG2 i k]

omit [NeZero (Module.finrank ℝ E)] in
theorem ricciFlowChartGram_jetMatch (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) (α : M)
    {V : Set E} {sL sR : Set ℝ}
    (hsL : UniqueDiffOn ℝ sL) (haccL : sL ⊆ closure (interior sL)) (h0L : (0 : ℝ) ∈ sL)
    (hsR : UniqueDiffOn ℝ sR) (haccR : sR ⊆ closure (interior sR)) (h0R : (0 : ℝ) ∈ sR)
    (hV : IsOpen V)
    (hGL : ContDiffOn ℝ ∞ (Function.uncurry (fun t => chartGramPi (I := I) (g₁ t) α)) (sL ×ˢ V))
    (hGR : ContDiffOn ℝ ∞ (Function.uncurry (fun t => chartGramPi (I := I) (g₂ t) α)) (sR ×ˢ V))
    (hcurveL : ∀ w ∈ V,
      ContDiffWithinAt ℝ ∞ (fun t => jet2 (chartGramPi (I := I) (g₁ t) α) w) sL 0)
    (hcurveR : ∀ w ∈ V,
      ContDiffWithinAt ℝ ∞ (fun t => jet2 (chartGramPi (I := I) (g₂ t) α) w) sR 0)
    (hdet : ∀ w ∈ V, (Matrix.of (jet2 (chartGramPi (I := I) (g₁ 0) α) w).1).det ≠ 0)
    (hevolL : ∀ t ∈ sL, ∀ w ∈ V, derivWithin (fun s => chartGramPi (I := I) (g₁ s) α w) sL t
      = Coordinates.MetricJet.jetRicciFlow (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (jet2 (chartGramPi (I := I) (g₁ t) α) w))
    (hevolR : ∀ t ∈ sR, ∀ w ∈ V, derivWithin (fun s => chartGramPi (I := I) (g₂ s) α w) sR t
      = Coordinates.MetricJet.jetRicciFlow (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (jet2 (chartGramPi (I := I) (g₂ t) α) w))
    (hbdry : Set.EqOn (chartGramPi (I := I) (g₁ 0) α) (chartGramPi (I := I) (g₂ 0) α) V) :
    ∀ (n : ℕ), ∀ w ∈ V,
      iteratedDerivWithin n (fun s => chartGramPi (I := I) (g₁ s) α w) sL 0
        = iteratedDerivWithin n (fun s => chartGramPi (I := I) (g₂ s) α w) sR 0 :=
  jetMatch_of_evolution hsL haccL h0L hsR haccR h0R hV hGL hGR
    (fun w hw => Coordinates.MetricJet.contDiffAt_jetRicciFlow (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (hdet w hw))
    hcurveL hcurveR hevolL hevolR hbdry

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramEvolution_of_pde (g : ℝ → SmoothRiemannianMetric I M) (α : M) {y : E} {sL : Set ℝ}
    {t : ℝ} (hsL : UniqueDiffWithinAt ℝ sL t)
    (hy : y ∈ interior (extChartAt I α).target)
    (hG : DifferentiableAt ℝ (chartGramPi (I := I) (g t) α) y)
    (hG1 : ∀ᶠ w in nhds y, DifferentiableAt ℝ (chartGramPi (I := I) (g t) α) w)
    (hG2 : DifferentiableAt ℝ (fun w => fderiv ℝ (chartGramPi (I := I) (g t) α) w) y)
    (hpde : ∀ i k : Fin (Module.finrank ℝ E),
      HasDerivWithinAt (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g s) α i k y)
        (-2 * chartRicciTensor (I := I) (g t) α i k y) sL t) :
    derivWithin (fun s => chartGramPi (I := I) (g s) α y) sL t
      = Coordinates.MetricJet.jetRicciFlow (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (jet2 (chartGramPi (I := I) (g t) α) y) := by
  have hderiv : HasDerivWithinAt (fun s => chartGramPi (I := I) (g s) α y)
      (fun i k => -2 * chartRicciTensor (I := I) (g t) α i k y) sL t := by
    rw [hasDerivWithinAt_pi]
    intro i
    rw [hasDerivWithinAt_pi]
    intro k
    exact hpde i k
  rw [hderiv.derivWithin hsL]
  funext i k
  exact (jetRicciFlow_chartGram (g t) α hy hG hG1 hG2 i k).symm

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramEntryPDE_of_metricPDE [I.Boundaryless] [T2Space M]
    (g : ℝ → SmoothRiemannianMetric I M) (α : M) {y : E} {sL : Set ℝ} {t : ℝ}
    (hgs : (extChartAt I α).symm y ∈ chartLeviCivitaGoodSet (I := I) α)
    (hyt : extChartAt I α ((extChartAt I α).symm y) = y) (i k : Fin (Module.finrank ℝ E))
    (hmpde : HasDerivWithinAt
      (fun s => (g s).inner ((extChartAt I α).symm y)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k ((extChartAt I α).symm y)))
      (-2 * ricciTensor (I := I) (g t) ((extChartAt I α).symm y)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k ((extChartAt I α).symm y))) sL t) :
    HasDerivWithinAt (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g s) α i k y)
      (-2 * chartRicciTensor (I := I) (g t) α i k y) sL t := by
  have hbridge : ricciTensor (I := I) (g t) ((extChartAt I α).symm y)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k ((extChartAt I α).symm y))
      = chartRicciTensor (I := I) (g t) α i k y := by
    rw [ricciTensor_chartBasisVec_alpha_eq (g t) α i k hgs, hyt]
  rw [← hbridge]
  exact hmpde

omit [NeZero (Module.finrank ℝ E)] in
private theorem chartGramPi_jets_continuousOn [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (p : M) {J : Set ℝ} {V : Set E}
    (hVt : V ⊆ (extChartAt I p).target) (r : ℕ)
    (hjets : ∀ i j : Fin (Module.finrank ℝ E), ContinuousOn
      (fun q : ℝ × E => iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g q.1) p i j) q.2)
      (J ×ˢ V)) :
    ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ r
      (chartGramPi (I := I) (g q.1) p) q.2) (J ×ˢ V) := by
  let L₁ : (∀ _ : Fin (Module.finrank ℝ E), E [×r]→L[ℝ] ℝ) ≃ₗᵢ[ℝ]
      E [×r]→L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousMultilinearMap.piₗᵢ _ _
  let L₂ : (∀ _ : Fin (Module.finrank ℝ E),
      E [×r]→L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)) ≃ₗᵢ[ℝ]
      E [×r]→L[ℝ] (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousMultilinearMap.piₗᵢ _ _
  have hrows : ContinuousOn (fun q i => L₁ (fun j => iteratedFDeriv ℝ r
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g q.1) p i j) q.2)) (J ×ˢ V) := by
    exact continuousOn_pi.mpr fun i => L₁.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun j => hjets i j)
  have hmatrix := L₂.continuous.comp_continuousOn hrows
  refine hmatrix.congr fun q hq => ?_
  have hentryCD (i j : Fin (Module.finrank ℝ E)) : ContDiffAt ℝ (r : WithTop ℕ∞)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g q.1) p i j) q.2 :=
    ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (g q.1) p i j).contDiffAt
      ((isOpen_extChartAt_target (I := I) p).mem_nhds (hVt hq.2))).of_le
        (by exact_mod_cast le_top)
  have hrowCD (i : Fin (Module.finrank ℝ E)) : ContDiffAt ℝ (r : WithTop ℕ∞)
      (fun z j => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g q.1) p i j z) q.2 :=
    contDiffAt_pi' fun j => hentryCD i j
  rw [show chartGramPi (I := I) (g q.1) p =
      (fun z i j => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g q.1) p i j z) from rfl,
    iteratedFDeriv_pi hrowCD le_rfl]
  simp only [L₁, L₂, ContinuousMultilinearMap.piₗᵢ_apply]
  apply congrArg ContinuousMultilinearMap.pi
  funext i
  exact iteratedFDeriv_pi (fun j => hentryCD i j) le_rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramPi_contDiffOn_of_spatialJets [I.Boundaryless] [T2Space M]
    (g : ℝ → SmoothRiemannianMetric I M) (p : M) {a b : ℝ} {V : Set E}
    (hab : a < b) (hV : IsOpen V) (hVt : V ⊆ (extChartAt I p).target)
    (hjets : ∀ r : ℕ, ∀ i j : Fin (Module.finrank ℝ E), ContinuousOn
      (fun q : ℝ × E => iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g q.1) p i j) q.2)
      (Icc a b ×ˢ V))
    (hpde : ∀ t ∈ Ioo a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (I := I) (g t) x v w) t) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => chartGramPi (I := I) (g q.1) p q.2)
      (Icc a b ×ˢ V) := by
  let G : ℝ → E → (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) :=
    fun t => chartGramPi (I := I) (g t) p
  let Ω : Set (Coordinates.MetricJet.MatJet E (Module.finrank ℝ E)) := {z | (Matrix.of z.1).det ≠ 0}
  have hstatic (t : ℝ) : ContDiffOn ℝ ∞ (G t) V :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (g t) p i j).mono hVt
  have hdet : Continuous (fun z : Coordinates.MetricJet.MatJet E (Module.finrank ℝ E) => (Matrix.of z.1).det) :=
    (contDiff_det_of_entries (fun z : Coordinates.MetricJet.MatJet E (Module.finrank ℝ E) => Matrix.of z.1)
      (fun i j => Coordinates.MetricJet.contDiff_jetVal i j)).continuous
  have hΩ : IsOpen Ω := by
    simpa only [Ω, Set.mem_ofPred_eq] using
      (isOpen_ne_fun hdet (continuous_const : Continuous
        (fun _ : Coordinates.MetricJet.MatJet E (Module.finrank ℝ E) => (0 : ℝ))))
  have hΦ : ContDiffOn ℝ ∞ (Coordinates.MetricJet.jetRicciFlow (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)) Ω :=
    fun z hz => (Coordinates.MetricJet.contDiffAt_jetRicciFlow (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) hz).contDiffWithinAt
  have hmap : MapsTo (fun q : ℝ × E => jet2 (G q.1) q.2) (Icc a b ×ˢ V) Ω := by
    rintro ⟨t, y⟩ ⟨_, hy⟩
    have hbase : (extChartAt I p).symm y ∈
        (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      have hs := (extChartAt I p).map_target (hVt hy)
      rwa [extChartAt_source_eq_chartAt_source (I := I)] at hs
    have heq : Matrix.of (jet2 (G t) y).1 =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g t) p ((extChartAt I p).symm y) := by
      ext i j
      rfl
    change (Matrix.of (jet2 (G t) y).1).det ≠ 0
    rw [heq]
    exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) (g t) p hbase).ne'
  have htime : ∀ t ∈ Ioo a b, ∀ y ∈ V,
      HasDerivAt (fun s => G s y) (Coordinates.MetricJet.jetRicciFlow (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (jet2 (G t) y)) t := by
    intro t ht y hy
    have hyt := hVt hy
    have hyint : y ∈ interior (extChartAt I p).target :=
      (isOpen_extChartAt_target (I := I) p).interior_eq.symm ▸ hyt
    have hsrc := (extChartAt I p).map_target hyt
    have hxy := (extChartAt I p).right_inv hyt
    have hbase : (extChartAt I p).symm y ∈
        (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source, ← extChartAt_source_eq_chartAt_source (I := I)]
      exact hsrc
    have hgood : (extChartAt I p).symm y ∈ chartLeviCivitaGoodSet (I := I) p :=
      mem_chartLeviCivitaGoodSet_iff.mpr ⟨hsrc, hbase, by simpa only [hxy] using hyint⟩
    have hAt := (hstatic t).contDiffAt (hV.mem_nhds hy)
    have hG1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (G t) z := by
      filter_upwards [hV.mem_nhds hy] with z hz
      exact ((hstatic t).contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
    have hG2 : DifferentiableAt ℝ (fun z => fderiv ℝ (G t) z) y :=
      (hAt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    have hmetric := hpde t ht ((extChartAt I p).symm y)
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) p i ((extChartAt I p).symm y))
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) p j ((extChartAt I p).symm y))
    have hentry := chartGramEntryPDE_of_metricPDE (I := I) g p hgood hxy i j
      (sL := Ioo a b) hmetric.hasDerivWithinAt
    have hflow := jetRicciFlow_chartGram (I := I) (g t) p hyint
      (hAt.differentiableAt (by simp)) hG1 hG2 i j
    exact (hentry.hasDerivAt (isOpen_Ioo.mem_nhds ht)).congr_deriv hflow.symm
  exact DifferentialGeometry.Analysis.contDiffOn_of_closed_jet_pde hab hV hΩ
    (fun t _ => hstatic t) hΦ hmap
    (fun r => chartGramPi_jets_continuousOn g p hVt r (hjets r)) htime

private theorem bilin_deriv_basis
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Idx : Type*} [Finite Idx]
    (F : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (F' : V →L[ℝ] V →L[ℝ] ℝ)
    (b : Module.Basis Idx ℝ V) {t : ℝ}
    (hbasis : ∀ i j : Idx,
      HasDerivAt (fun r : ℝ => F r (b i) (b j)) (F' (b i) (b j)) t)
    (v w : V) :
    HasDerivAt (fun r : ℝ => F r v w) (F' v w) t := by
  classical
  let := Fintype.ofFinite Idx
  have hexp : ∀ r : ℝ, F r v w =
      ∑ j, ∑ i, (b.repr w j * b.repr v i) • F r (b i) (b j) := by
    intro r
    conv_lhs =>
      rw [← b.sum_repr v, ← b.sum_repr w]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply, Finset.smul_sum, smul_smul]
  have htgt : F' v w =
      ∑ j, ∑ i, (b.repr w j * b.repr v i) • F' (b i) (b j) := by
    conv_lhs =>
      rw [← b.sum_repr v, ← b.sum_repr w]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply, Finset.smul_sum, smul_smul]
  rw [htgt]
  have hstep : HasDerivAt
      (fun r : ℝ =>
        ∑ j, ∑ i, (b.repr w j * b.repr v i) • F r (b i) (b j))
      (∑ j, ∑ i, (b.repr w j * b.repr v i) • F' (b i) (b j)) t :=
    HasDerivAt.fun_sum fun j _ =>
      HasDerivAt.fun_sum fun i _ => by
        exact (hbasis i j).const_smul (b.repr w j * b.repr v i)
  simpa only [← hexp] using hstep

omit [NeZero (Module.finrank ℝ E)] in
theorem metricPDE_of_gram [I.Boundaryless] [T2Space M]
    (g : ℝ → SmoothRiemannianMetric I M) (x : M) {t : ℝ}
    (hpde : ∀ i j : Fin (Module.finrank ℝ E),
      HasDerivAt
        (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g s) x i j (extChartAt I x x))
        (-2 * chartRicciTensor (I := I) (g t) x i j (extChartAt I x x)) t)
    (v w : TangentSpace I x) :
    HasDerivAt (fun s => (g s).inner x v w)
      ((-2 : ℝ) * ricciTensor (I := I) (g t) x v w) t := by
  classical
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hxgood
  have hinv : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hxgood)
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) x hxbase
  let F : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun s => (g s).inner x
  let F' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    (-2 : ℝ) • ricciTensor (I := I) (g t) x
  have hbasis (i j : Fin (Module.finrank ℝ E)) :
      HasDerivAt (fun s => F s (b i) (b j)) (F' (b i) (b j)) t := by
    have hric :
        ricciTensor (I := I) (g t) x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x) =
          chartRicciTensor (I := I) (g t) x i j (extChartAt I x x) := by
      exact ricciTensor_chartBasisVec_alpha_eq (I := I) (g t) x i j hxgood
    rw [show b i = DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x by
      exact DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply (I := I) x hxbase i,
      show b j = DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x by
        exact DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply (I := I) x hxbase j]
    simpa only [F, F', smul_apply, smul_eq_mul,
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, hinv, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, hric] using hpde i j
  exact bilin_deriv_basis F F' b hbasis v w

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramGlue_contDiffOn (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) (α : M) {V : Set E}
    (hV : IsOpen V)
    (hL : ContDiffOn ℝ ∞ (Function.uncurry (fun t => chartGramPi (I := I) (g₁ t) α))
      (Set.Iic 0 ×ˢ V))
    (hR : ContDiffOn ℝ ∞ (Function.uncurry (fun t => chartGramPi (I := I) (g₂ t) α))
      (Set.Ici 0 ×ˢ V))
    (hcurveL : ∀ w ∈ V,
      ContDiffWithinAt ℝ ∞ (fun t => jet2 (chartGramPi (I := I) (g₁ t) α) w) (Set.Iic 0) 0)
    (hcurveR : ∀ w ∈ V,
      ContDiffWithinAt ℝ ∞ (fun t => jet2 (chartGramPi (I := I) (g₂ t) α) w) (Set.Ici 0) 0)
    (hdet : ∀ w ∈ V, (Matrix.of (jet2 (chartGramPi (I := I) (g₁ 0) α) w).1).det ≠ 0)
    (hevolL : ∀ t ∈ Set.Iic (0 : ℝ), ∀ w ∈ V,
      derivWithin (fun s => chartGramPi (I := I) (g₁ s) α w) (Set.Iic 0) t
        = Coordinates.MetricJet.jetRicciFlow (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (jet2 (chartGramPi (I := I) (g₁ t) α) w))
    (hevolR : ∀ t ∈ Set.Ici (0 : ℝ), ∀ w ∈ V,
      derivWithin (fun s => chartGramPi (I := I) (g₂ s) α w) (Set.Ici 0) t
        = Coordinates.MetricJet.jetRicciFlow (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (jet2 (chartGramPi (I := I) (g₂ t) α) w))
    (hbdry : Set.EqOn (chartGramPi (I := I) (g₁ 0) α) (chartGramPi (I := I) (g₂ 0) α) V) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E => if q.1 ≤ 0 then Function.uncurry (fun t => chartGramPi (I := I) (g₁ t) α) q
        else Function.uncurry (fun t => chartGramPi (I := I) (g₂ t) α) q)
      (Set.univ ×ˢ V) := by
  have heqL : closure (interior (Set.Iic (0 : ℝ))) = Set.Iic 0 := by rw [interior_Iic, closure_Iio]
  have heqR : closure (interior (Set.Ici (0 : ℝ))) = Set.Ici 0 := by rw [interior_Ici, closure_Ioi]
  refine Calculus.SmoothExtension.JetGluing.contDiffOn_glue_of_jet_param hV _ _ hL hR (fun i w hw => ?_)
  exact ricciFlowChartGram_jetMatch g₁ g₂ α (uniqueDiffOn_Iic 0) heqL.ge (Set.mem_Iic.mpr le_rfl)
    (uniqueDiffOn_Ici 0) heqR.ge (Set.mem_Ici.mpr le_rfl) hV hL hR hcurveL hcurveR hdet
    hevolL hevolR hbdry i w hw

end Curvature
end Geometry
end DifferentialGeometry

end
