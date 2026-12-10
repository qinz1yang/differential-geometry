module

public import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.TensorFormula
public import DifferentialGeometry.Geometry.Metric.Family.ChartHeatRegularity
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
public import DifferentialGeometry.Geometry.Operator.TracelessHessian
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar

public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem laplacian_family_contMDiffOn {D : Analysis.TimeInterval.RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D g) {J : Set ℝ}
    (hJ : IsOpen J) (hJreg : J ⊆ D.regular) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => laplacian (leviCivitaConnection (g p.1)) (g p.1) (u p.1) p.2) (J ×ˢ univ) := by
  classical
  intro z hz
  set α := z.2 with hα
  have hus : ∀ s ∈ J, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u s) := fun s hs q =>
    (hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hs, mem_univ q⟩)).curry_right
  have hlap (s : ℝ) (hs : s ∈ J) (y : M) :
      laplacian (leviCivitaConnection (g s)) (g s) (u s) y = ΔG (g s) ⟨u s, hus s hs⟩ y := by
    exact
      laplacian_levi_eq (g s) (hus s hs) y
  have hy₀ : extChartAt I α α ∈ interior (extChartAt I α).target := by
    rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
    exact mem_extChartAt_target α
  have hopen : IsOpen (J ×ˢ interior (extChartAt I α).target) := hJ.prod isOpen_interior
  have hint := fun i => DifferentialGeometry.Geometry.Metric.Family.chartVossWeylIntegrand_contDiffOn_of_metricFamilySmoothOn hg hJreg
    hJ.uniqueDiffOn hu α i
  have hdensOn := hg.chartDensityOnE_contDiffOn hJreg α
  have hpd : ∀ (i : Fin (Module.finrank ℝ E)),
      ContDiffAt ℝ ∞ (fun p : ℝ × E => partialDeriv (E := E) i
        (fun w : E => chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i w) p.2)
        (z.1, extChartAt I α α) := by
    intro i
    have hproj : ContDiffAt ℝ ∞ (fun q : (ℝ × E) × E => (q.1.1, q.2))
        ((z.1, extChartAt I α α), extChartAt I α α) :=
      contDiffAt_fst.fst.prodMk contDiffAt_snd
    have hi0 : ContDiffAt ℝ ∞
        (fun p : ℝ × E => chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i p.2)
        (z.1, extChartAt I α α) := (hint i).contDiffAt (hopen.mem_nhds ⟨hz.1, hy₀⟩)
    have hf'' : ContDiffAt ℝ ∞ (fun q : (ℝ × E) × E =>
        chartVossWeylIntegrand (I := I) (g q.1.1) α (u q.1.1) i q.2)
        ((z.1, extChartAt I α α), extChartAt I α α) :=
      ContDiffAt.comp (g := fun p : ℝ × E =>
        chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i p.2)
        (f := fun q : (ℝ × E) × E => (q.1.1, q.2)) _ hi0 hproj
    have hf' : ContDiffAt ℝ ∞ (Function.uncurry
        (fun (p : ℝ × E) => fun (w : E) => chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i w))
        ((z.1, extChartAt I α α), extChartAt I α α) := hf''
    have hfd := ContDiffAt.fderiv (m := ∞)
      (f := fun (p : ℝ × E) => fun (w : E) =>
        chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i w)
      (g := fun p : ℝ × E => p.2) hf' contDiffAt_snd (by simp)
    have hcomp :=
      (ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E i)).contDiff.contDiffAt.comp _ hfd
    unfold partialDeriv
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hbase : (extChartAt I α).symm (extChartAt I α α) ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source,
      ← extChartAt_source_eq_chartAt_source (I := I)]
    exact (extChartAt I α).map_target (interior_subset hy₀)
  have hF : ContDiffAt ℝ ∞ (fun p : ℝ × E =>
      (∑ i : Fin (Module.finrank ℝ E),
        partialDeriv (E := E) i (chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i) p.2) /
        chartDensityOnE (I := I) (g p.1) α p.2) (z.1, extChartAt I α α) :=
    (ContDiffAt.sum fun i _ => hpd i).div (hdensOn.contDiffAt (hopen.mem_nhds ⟨hz.1, hy₀⟩))
      (ne_of_gt (chartDensity_pos (I := I) (g z.1) α hbase))
  have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun r : ℝ × M => (r.1, extChartAt I α r.2)) z :=
    contMDiffAt_fst.prodMk_space (contMDiffAt_extChartAt.comp z contMDiffAt_snd)
  apply (hF.contMDiffAt.comp z hc).contMDiffWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin,
      (continuousAt_snd.eventually (extChartAt_source_mem_nhds (I := I) α)).filter_mono
        inf_le_left] with r hr hsrc
    have hsrc' : r.2 ∈ (chartAt H α).source := hsrc.1
    simp only [Function.comp_apply]
    rw [hlap r.1 hr.1 r.2,
      voss_weyl_laplacian_formula_of_closed (g r.1) α (hus r.1 hr.1) hsrc',
      chartVossWeylLaplacian_def, chartDensityOnE, (extChartAt I α).left_inv hsrc]
  · simp only [Function.comp_apply]
    rw [hlap z.1 hz.1 z.2,
      voss_weyl_laplacian_formula_of_closed (g z.1) α (hus z.1 hz.1) (mem_chart_source H α),
      chartVossWeylLaplacian_def, chartDensityOnE,
      (extChartAt I α).left_inv (mem_extChartAt_source α)]

theorem normSq0S_tracelessHessAt_eq (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    normSq0S g x 2 (tracelessHessAt g f x) =
      laplacian (leviCivitaConnection g) g
          (fun y => g.inner y (gradientFun g f y) (gradientFun g f y)) x / 2 -
        metricScalarAt g x / 2 * g.inner x (gradientFun g f x) (gradientFun g f x) -
        g.inner x (gradientFun g f x) (gradientFun g (ΔG g f) x) - (ΔG g f x) ^ 2 / 2 := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨b, hb⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis g x
  have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal g b hb
  set Hh := hessTensorAt g f x with hHh
  set Gm := metricTensor0S g x with hGm
  have hHs : Hh = hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x := by
    refine TensorField.tensor0SSpace_ext 2 x fun v => ?_
    have hv : v = vec2 (v 0) (v 1) := by funext i; fin_cases i <;> rfl
    rw [hv, hHh, hessTensorAt_apply, hessianSec_metricCov_eq_hessFun]
  have htr : inner0S g x 2 Gm Hh = ΔG g f x := by
    change metricTracePair0SAt g (hessTensorAt g f x) = _
    rw [← lap_eq_hess_on g isOpen_univ f.contMDiff.contMDiffOn (mem_univ x)]
    exact laplacian_levi_eq g f.contMDiff x
  have hGG : inner0S g x 2 Gm Gm = 2 := by
    change metricTracePair0SAt g (metricTensor0S g x) = 2
    rw [metricTracePair0SAt_eq_sum_basis g b _ hinv]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_eq_single i (fun j _ hji => by
      simp [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, Ne.symm hji]) (by simp)]
    simp only [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, ite_true, one_mul, metricTensor0S_apply]
    have e : ∀ i, g.inner x (vec2 (b i) (b i) 0) (vec2 (b i) (b i) 1) = 1 := by
      intro i; change g.inner x (b i) (b i) = 1; rw [hb]; simp
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : Module.finrank ℝ (TangentSpace I x) = 2 := hdim
    rw [this]
    norm_num
  have hM : tracelessHessAt g f x = Hh - (ΔG g f x / 2) • Gm := rfl
  have hBoch := laplacian_gradient_norm_sq_eq g f.contMDiff x
  have hlapfun : (fun y => laplacian (metricCov g) g f y) = ΔG g f := by
    funext y; exact laplacian_levi_eq g f.contMDiff y
  rw [hlapfun, metricRicciAt_eq_half_metricScalarAt_smul_metric_of_finrank_eq_two g hdim,
    TensorField.Tensor0SSpace.smul_apply, metricTensor0S_apply, ← hHs] at hBoch
  change laplacian (metricCov g) g _ x = _ at hBoch
  change _ = laplacian (metricCov g) g _ x / 2 - _ - _ - _
  rw [hBoch, hM]
  unfold normSq0S
  rw [inner0S_sub_left, inner0S_sub_right, inner0S_sub_right, inner0S_smul_left,
    inner0S_smul_right, inner0S_smul_left, inner0S_smul_right, inner0S_symm g x Hh Gm, htr, hGG]
  simp only [smul_eq_mul, vec2, ite_self]
  ring

omit [I.Boundaryless] [T2Space M] in
theorem gradientFun_add_of_mdifferentiableAt (g : SmoothRiemannianMetric I M) {u w : M → ℝ}
    {x : M} (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) (hw : MDifferentiableAt I 𝓘(ℝ, ℝ) w x) :
    gradientFun g (fun y => u y + w y) x = gradientFun g u x + gradientFun g w x := by
  apply LeviCivita.Koszul.eq_of_inner_eq g
  intro v
  change g.inner x (gradFun g _ x) v = g.inner x (gradFun g u x + gradFun g w x) v
  rw [map_add, add_apply, inner_gradFun, inner_gradFun, inner_gradFun]
  change mvfderiv (I := I) (fun y => u y + w y) x v = mvfderiv (I := I) u x v +
    mvfderiv (I := I) w x v
  rw [mvfderiv_fun_add hu hw, add_apply]

omit [I.Boundaryless] [T2Space M] in
theorem gradientFun_sub_const (g : SmoothRiemannianMetric I M) {u : M → ℝ} (c : ℝ) {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) :
    gradientFun g (fun y => u y - c) x = gradientFun g u x := by
  apply LeviCivita.Koszul.eq_of_inner_eq g
  intro v
  change g.inner x (gradFun g _ x) v = g.inner x (gradFun g u x) v
  rw [inner_gradFun, inner_gradFun]
  change mvfderiv (I := I) (fun y => u y - c) x v = mvfderiv (I := I) u x v
  rw [mvfderiv_fun_sub hu mdifferentiableAt_const, mvfderiv_const, sub_zero]

end DifferentialGeometry.Geometry
