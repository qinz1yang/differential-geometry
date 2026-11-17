module

public import DifferentialGeometry.Analysis.Parabolic.ConjugateHeat.Conservation

@[expose] public section

set_option autoImplicit false

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem conj_heat_mass_deriv
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    (scalar u : Real → M → Real) {t : Real}
    (hg : MetricFamilyRegularAt (I := I)
      (metricFamilyForMeasure (I := I) (M := M) G) t)
    (huRegularity : FunctionRegularAt u t)
    (huSmooth : ContMDiff I 𝓘(Real, Real) ∞ (u t))
    (htrace : ∀ x : M, traceTimeDerivMetricAt (I := I) G t x =
      (-2 : Real) * scalar t x)
    (hconj : ∀ x : M,
      deriv (fun s : Real => u s x) t =
        -ΔG (I := I) (G.metric t) ⟨_, huSmooth⟩ x + scalar t x * u t x) :
    HasDerivAt
      (fun s : Real =>
        ∫ x, u s x ∂(volumeMeasureFamily (I := I) (M := M) G s))
      0 t := by
  exact DifferentialGeometry.Analysis.Parabolic.hasDerivAt_integral_eq_zero_of_conjugate_heat
    G scalar u hg huRegularity huSmooth htrace hconj

theorem conj_heat_mass_eq
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    (scalar u : Real → M → Real) {a b : Real} (hab : a ≤ b)
    (hg : MetricFamilyRegularAt (I := I)
      (metricFamilyForMeasure (I := I) (M := M) G) a)
    (huRegularity : FunctionRegularAt u a)
    (huSmooth : ∀ t ∈ Set.Icc a b,
      ContMDiff I 𝓘(Real, Real) ∞ (u t))
    (htrace : ∀ t ∈ Set.Icc a b, ∀ x : M,
      traceTimeDerivMetricAt (I := I) G t x = (-2 : Real) * scalar t x)
    (hconj : ∀ (t : Real) (ht : t ∈ Set.Icc a b) (x : M),
      deriv (fun s : Real => u s x) t =
        -ΔG (I := I) (G.metric t) ⟨u t, huSmooth t ht⟩ x +
          scalar t x * u t x) :
    (∫ x, u b x ∂(volumeMeasureFamily (I := I) (M := M) G b)) =
      ∫ x, u a x ∂(volumeMeasureFamily (I := I) (M := M) G a) := by
  exact DifferentialGeometry.Analysis.Parabolic.integral_eq_of_conjugate_heat
    G scalar u hab hg huRegularity huSmooth htrace hconj

theorem conj_heat_mass_one
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    (scalar u : Real → M → Real) {a b : Real}
    (hg : MetricFamilyRegularAt (I := I)
      (metricFamilyForMeasure (I := I) (M := M) G) a)
    (huRegularity : FunctionRegularAt u a)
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
  have huRegularityAt : FunctionRegularAt u t :=
    { hasDerivAt_time := huRegularity.hasDerivAt_time
      continuous_joint := huRegularity.continuous_joint
      continuous_deriv_joint := huRegularity.continuous_deriv_joint }
  have hmass_eq :=
    conj_heat_mass_eq (I := I) (M := M) G scalar u ht.2
      (hg.at_any t) huRegularityAt
      (fun s hs => huSmooth s ⟨ht.1.trans hs.1, hs.2⟩)
      (fun s hs x => htrace s ⟨ht.1.trans hs.1, hs.2⟩ x)
      (fun s hs x => by
        simpa using hconj s ⟨ht.1.trans hs.1, hs.2⟩ x)
  calc
    (∫ x, u t x ∂(volumeMeasureFamily (I := I) (M := M) G t)) =
        ∫ x, u b x ∂(volumeMeasureFamily (I := I) (M := M) G b) := hmass_eq.symm
    _ = 1 := hmass

end DifferentialGeometry.Analysis.Parabolic
