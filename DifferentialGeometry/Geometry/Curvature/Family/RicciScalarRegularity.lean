module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Metric.Family.Cartesian
public import DifferentialGeometry.Geometry.Metric.Family.ChartGramSmoothness
public import DifferentialGeometry.Geometry.Metric.Family.Continuity

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature.Family
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def cartesianTimeDerivative (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (K : Set ℝ) (p : ℝ × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderivWithin ℝ (Geometry.Metric.Family.cartesianMetricFamily g) (K ×ˢ (univ : Set E)) p (1, 0)

def cartesianRicciFamily (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) :
    ℝ × E → E →L[ℝ] E →L[ℝ] ℝ := fun p => by exact ricciTensor (g p.1) p.2

omit [FiniteDimensional ℝ E] in
theorem cartesianTimeDerivative_contDiffOn
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hK : UniqueDiffOn ℝ K)
    (hg : ContDiffOn ℝ ∞ (Geometry.Metric.Family.cartesianMetricFamily g) (K ×ˢ (univ : Set E))) :
    ContDiffOn ℝ ∞ (cartesianTimeDerivative g K) (K ×ˢ (univ : Set E)) := by
  exact (hg.fderivWithin (hK.prod uniqueDiffOn_univ) (by simp)).clm_apply contDiffOn_const

omit [FiniteDimensional ℝ E] in
private theorem timeDerivative_slot
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hg : ContDiffOn ℝ ∞ (Geometry.Metric.Family.cartesianMetricFamily g) (K ×ˢ (univ : Set E)))
    (t : ℝ) (ht : t ∈ K) (x : E) (v w : E) :
    HasDerivWithinAt (fun s => (g s).inner x v w)
      (cartesianTimeDerivative g K (t, x) v w) K t := by
  have hG := (hg.differentiableOn (by simp)) (t, x) ⟨ht, mem_univ x⟩
  have hcurve : HasDerivWithinAt (fun s : ℝ => (s, x)) (1, 0) K t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt
  have hFD : HasFDerivWithinAt (Geometry.Metric.Family.cartesianMetricFamily g)
      (fderivWithin ℝ (Geometry.Metric.Family.cartesianMetricFamily g) (K ×ˢ (univ : Set E)) (t, x))
      (K ×ˢ (univ : Set E)) (t, x) := hG.hasFDerivWithinAt
  have hD : HasDerivWithinAt (fun s => Geometry.Metric.Family.cartesianMetricFamily g (s, x))
      (cartesianTimeDerivative g K (t, x)) K t := by
    have h := HasFDerivWithinAt.comp_hasDerivWithinAt
      (l := Geometry.Metric.Family.cartesianMetricFamily g)
      (l' := fderivWithin ℝ (Geometry.Metric.Family.cartesianMetricFamily g) (K ×ˢ (univ : Set E)) (t, x))
      (f := fun s : ℝ => (s, x)) (f' := (1, 0)) t hFD hcurve
      (show MapsTo (fun s : ℝ => (s, x)) K (K ×ˢ (univ : Set E)) from
        fun _ hs => ⟨hs, mem_univ x⟩)
    exact h
  have hfirst : HasDerivWithinAt (fun s => Geometry.Metric.Family.cartesianMetricFamily g (s, x) v)
      (cartesianTimeDerivative g K (t, x) v) K t := by
    simpa only [map_zero, add_zero] using hD.clm_apply (hasDerivWithinAt_const t K v)
  have hslot : HasDerivWithinAt (fun s => Geometry.Metric.Family.cartesianMetricFamily g (s, x) v w)
      (cartesianTimeDerivative g K (t, x) v w) K t := by
    simpa only [map_zero, add_zero] using hfirst.clm_apply (hasDerivWithinAt_const t K w)
  exact hslot

theorem cartesianRicciFamily_contDiffOn
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hK : UniqueDiffOn ℝ K)
    (hg : ContDiffOn ℝ ∞ (Geometry.Metric.Family.cartesianMetricFamily g) (K ×ˢ (univ : Set E)))
    (hRF : ∀ t ∈ K, ∀ (x : E) (v w : TangentSpace 𝓘(ℝ, E) x),
      HasDerivWithinAt (fun s => (g s).inner x v w)
        (-2 * ricciTensor (g t) x v w) K t) :
    ContDiffOn ℝ ∞ (cartesianRicciFamily g) (K ×ˢ (univ : Set E)) := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  have hD : ContDiffOn ℝ ∞ (fun p : ℝ × E => cartesianTimeDerivative g K p v w)
      (K ×ˢ (univ : Set E)) :=
    ((cartesianTimeDerivative_contDiffOn g K hK hg).clm_apply contDiffOn_const).clm_apply
      contDiffOn_const
  have hscaled : ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      (-1 / 2 : ℝ) * cartesianTimeDerivative g K p v w) (K ×ˢ (univ : Set E)) :=
    contDiffOn_const.mul hD
  apply hscaled.congr
  intro p hp
  have he := (hK p.1 hp.1).eq_deriv K
    (timeDerivative_slot g K hg p.1 hp.1 p.2 v w) (hRF p.1 hp.1 p.2 v w)
  change ricciTensor (g p.1) p.2 v w = (-1 / 2 : ℝ) * cartesianTimeDerivative g K p v w
  linarith

theorem ricciFamilyContinuous_of_cartesian
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hg : ContinuousOn (cartesianRicciFamily g) (K ×ˢ (univ : Set E))) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := 𝓘(ℝ, E)) (M := E) 2 K
      (fun t x => metricRicci (g t) x) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  apply DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet_of_chartComp
    (N := fun _ => (univ : Set E)) (hN := fun _ => Filter.univ_mem)
  intro x₀ idx
  have hfull : Continuous (fun q : {t : ℝ // t ∈ K} × E =>
      cartesianRicciFamily g (q.1.val, q.2)) :=
    hg.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.property, mem_univ q.2⟩)
  have hpair := (hfull.clm_apply (continuous_const (y := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (idx 0)))).clm_apply
    (continuous_const (y := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (idx 1)))
  apply hpair.continuousOn.congr
  intro q _
  simp only [metricRicci_apply, TangentBundle.symmL_model_space]
  change metricRicciAt (g q.1.val) q.2 (fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (idx k)) =
    cartesianRicciFamily g (q.1.val, q.2) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (idx 0)) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (idx 1))
  have he : (fun k : Fin 2 => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (idx k)) =
      vec2 (I := 𝓘(ℝ, E)) (x := q.2) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (idx 0)) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (idx 1)) := by
    funext k
    fin_cases k <;> rfl
  rw [he]
  exact metricRicciAt_apply_eq_ricciTensor (g q.1.val) q.2
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (idx 0)) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (idx 1))

theorem scalarFamily_contDiffOn
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hg : ContDiffOn ℝ ∞ (Geometry.Metric.Family.cartesianMetricFamily g) (K ×ˢ (univ : Set E)))
    (hRic : ContDiffOn ℝ ∞ (cartesianRicciFamily g) (K ×ˢ (univ : Set E))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => metricScalarAt (g p.1) p.2)
      (K ×ˢ (univ : Set E)) := by
  have hsum : ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (g p.1) p.2 p.2 i j *
          cartesianRicciFamily g p (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E j))
      (K ×ˢ (univ : Set E)) := by
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact (DifferentialGeometry.Geometry.Metric.cartesianInverseMetric_contDiffOn g K hg i j).mul
      ((hRic.clm_apply (contDiffOn_const (c := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i))).clm_apply
        (contDiffOn_const (c := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E j)))
  apply hsum.congr
  intro p _
  rw [metric_scalar_at_eq_chart_ricci_sum]
  simp only [DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis_apply,
    DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_symm_apply]
  rfl
end DifferentialGeometry.Geometry.Curvature.Family
