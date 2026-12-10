module

public import DifferentialGeometry.Geometry.Operator.Family.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.Family.LocalVariation
public import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
public import DifferentialGeometry.Analysis.Parabolic.ConjugateHeat.Conservation

public section

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open Bundle Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Family
open scoped Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M]

theorem weighted_heat_equation_mass_eq
    {mass : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hcont : ContinuousOn mass (Icc 0 τ))
    (hderiv : ∀ t ∈ Ioo 0 τ, HasDerivAt mass 0 t) :
    ∀ s ∈ Icc 0 τ, mass s = mass 0 := by
  have hdiff : DifferentiableOn ℝ mass (Ioo 0 τ) := by
    intro t ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv mass) 0 (Ioo 0 τ) := by
    intro t ht
    exact (hderiv t ht).deriv
  let mid : ℝ := τ / 2
  have hmid : mid ∈ Ioo 0 τ := ⟨half_pos hτ, half_lt_self hτ⟩
  have hinner : Set.EqOn mass (fun _ : ℝ => mass mid) (Ioo 0 τ) := by
    intro t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      hdiff hzero ht hmid
  have hclosed : Set.EqOn mass (fun _ : ℝ => mass mid) (Icc 0 τ) := by
    apply hinner.of_subset_closure hcont continuousOn_const Set.Ioo_subset_Icc_self
    rw [closure_Ioo hτ.ne]
  intro s hs
  exact (hclosed hs).trans (hclosed ⟨le_rfl, hτ.le⟩).symm

theorem weighted_heat_equation_mass_deriv
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ}
    {u : ℝ → M → ℝ}
    {U : Set ℝ} (hU : IsOpen U)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
            (G.metric p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hu_joint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ Set.univ))
    {t : ℝ} (htU : t ∈ U)
    (hderiv : ∀ x : M, HasDerivAt (fun s : ℝ => u s x)
      (Family.laplacianAt (I := I) G t (u t) x -
        (1 / 2 : ℝ) * traceTimeDerivMetricAt (I := I) G t x * u t x) t)
    (hgreen : (∫ x, Family.laplacianAt (I := I) G t (u t) x
      ∂(volumeMeasureFamily (I := I) (M := M) G t)) = 0) :
    HasDerivAt
      (fun s : ℝ => ∫ x, u s x ∂(volumeMeasureFamily (I := I) (M := M) G s)) 0 t := by
  have hvar := DifferentialGeometry.Analysis.Integration.Measure.Family.first_var_joint
    (I := I) (M := M) (g_fam := fun s => G.metric s) (f := u)
    (U := U) (t := t) hU htU
    (by simpa only [metricFamilyForMeasure] using hgram)
    (by simpa only [metricFamilyForMeasure] using hu_joint)
  have hvalue :
      (∫ x, (deriv (fun s : ℝ => u s x) t +
              (1 / 2 : ℝ) * traceTimeDerivMetricAt (I := I) G t x * u t x)
          ∂(volumeMeasureFamily (I := I) (M := M) G t)) = 0 := by
    calc
      _ = ∫ x, Family.laplacianAt (I := I) G t (u t) x
            ∂(volumeMeasureFamily (I := I) (M := M) G t) := by
          apply integral_congr_ae
          filter_upwards with x
          rw [(hderiv x).deriv]
          ring
      _ = 0 := hgreen
  simpa only [volumeMeasureFamily, metricFamilyForMeasure, traceTimeDerivMetricAt] using
    hvar.congr_deriv hvalue

end DifferentialGeometry.Analysis.Parabolic

end

set_option autoImplicit false

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Family
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem conj_heat_mass_one
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily
      (I := I) (M := M) Real)
    (scalar u : Real → M → Real) {a b : Real}
    (hg : MetricFamilyRegularAt (I := I)
      (metricFamilyForMeasure (I := I) (M := M) G))
    (huRegularity : FunctionRegularAt u)
    (huSmooth : ∀ t ∈ Set.Icc a b,
      ContMDiff I 𝓘(Real, Real) ∞ (u t))
    (htrace : ∀ t ∈ Set.Icc a b, ∀ x : M,
      traceTimeDerivMetricAt (I := I) G t x = (-2 : Real) * scalar t x)
    (hconj : ∀ (t : Real) (ht : t ∈ Set.Icc a b) (x : M),
      deriv (fun s : Real => u s x) t =
        -ΔG (I := I) (G.metric t) ⟨u t, huSmooth t ht⟩ x +
          scalar t x * u t x)
    (hmass : (∫ x, u b x ∂(volumeMeasureFamily (I := I) (M := M) G b)) = 1) :
    ∀ t ∈ Set.Icc a b,
      (∫ x, u t x ∂(volumeMeasureFamily (I := I) (M := M) G t)) = 1 := by
  intro t ht
  have huRegularityAt : FunctionRegularAt u :=
    { hasDerivAt_time := huRegularity.hasDerivAt_time
      continuous_joint := huRegularity.continuous_joint
      continuous_deriv_joint := huRegularity.continuous_deriv_joint }
  have hmass_eq :=
    integral_eq_of_conjugate_heat (I := I) (M := M) G scalar u ht.2
      hg huRegularityAt
      (fun s hs => huSmooth s ⟨ht.1.trans hs.1, hs.2⟩)
      (fun s hs x => htrace s ⟨ht.1.trans hs.1, hs.2⟩ x)
      (fun s hs x => by
        simpa using hconj s ⟨ht.1.trans hs.1, hs.2⟩ x)
  calc
    (∫ x, u t x ∂(volumeMeasureFamily (I := I) (M := M) G t)) =
        ∫ x, u b x ∂(volumeMeasureFamily (I := I) (M := M) G b) := hmass_eq.symm
    _ = 1 := hmass

end DifferentialGeometry.Analysis.Parabolic
