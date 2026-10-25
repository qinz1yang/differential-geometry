import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PositiveDefinite.GaussianTail
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobian.SourceGaussian
import DifferentialGeometry.Geometry.Metric.MetricGaussianTail

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff ENNReal _root_.Manifold _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.Euclidean

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGaussian_tail_tendsto_zero
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) :
    Tendsto
      (fun R : Real ↦
        ∫⁻ Z : E in
          {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
          ENNReal.ofReal (lSourceGaussian S T x Z)
            ∂(modelHaar (E := E)))
      atTop (nhds 0) := by
  let q : E → Real := fun Z ↦
    Real.sqrt ((S.base.metric T).inner x Z Z)
  let s : Real → Set E := fun R ↦ {Z | R < q Z}
  let ν : Measure E :=
    (modelHaar (E := E)).withDensity
      (fun Z ↦ ENNReal.ofReal (lSourceGaussian S T x Z))
  have hq : Continuous q := by
    dsimp only [q]
    fun_prop
  have hs : ∀ R, MeasurableSet (s R) := by
    intro R
    exact measurableSet_lt measurable_const hq.measurable
  have hanti : Antitone s := by
    intro R R' hRR' Z hZ
    exact lt_of_le_of_lt hRR' hZ
  have hinter : ⋂ R, s R = ∅ := by
    apply le_antisymm
    · intro Z hZ
      exact False.elim ((lt_irrefl (q Z)) (mem_iInter.mp hZ (q Z)))
    · exact empty_subset _
  have hνuniv : ν Set.univ = 1 := by
    simp only [ν, withDensity_apply _ MeasurableSet.univ]
    simpa only [Measure.restrict_univ] using lSourceGaussian_mass S T x
  have hfin : ∃ R, ν (s R) ≠ (⊤ : ENNReal) := by
    refine ⟨0, ne_of_lt ((measure_mono (subset_univ (s 0))).trans_lt ?_)⟩
    rw [hνuniv]
    exact ENNReal.one_lt_top
  have ht := tendsto_measure_iInter_atTop
    (μ := ν) (s := s) (fun R ↦ (hs R).nullMeasurableSet) hanti hfin
  have ht' : Tendsto (fun R ↦ ν (s R)) atTop (nhds 0) := by
    change Tendsto (ν ∘ s) atTop (nhds 0)
    simpa only [hinter, measure_empty] using ht
  have heq :
      (fun R ↦ ν (s R)) =
        (fun R : Real ↦
          ∫⁻ Z : E in
            {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
            ENNReal.ofReal (lSourceGaussian S T x Z)
              ∂(modelHaar (E := E))) := by
    funext R
    simp only [ν, withDensity_apply _ (hs R)]
    rfl
  rw [heq] at ht'
  exact ht'

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGaussian_uniform_tail (eps : ENNReal) (heps : 0 < eps) :
    ∃ R : Real, 0 ≤ R ∧
      ∀ {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
        (T : Real) (x : M),
        (∫⁻ Z : E in
            {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
            ENNReal.ofReal (lSourceGaussian S T x Z)
              ∂(modelHaar (E := E))) ≤ eps := by
  obtain ⟨R, hR, htail⟩ :=
    exists_uniform_tail_gaussian_metric_of_finrank_eq
      (E := E) (n := Module.finrank Real E) rfl eps heps
  refine ⟨R, hR, ?_⟩
  intro D S T x
  have hdens : ∀ Z : E, lSourceGaussian S T x Z =
      ((Real.pi : Real) ^ ((Module.finrank Real E : Real) / 2))⁻¹ *
        Real.sqrt (Matrix.of fun i k : Fin (Module.finrank Real E) =>
          (S.base.metric T).inner x
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)).det *
        Real.exp (-(S.base.metric T).inner x Z Z) := by
    intro Z
    rw [lSourceGaussian_eq_metric_norm]
    simp only [lSourceDensity, lSourceGram]
  calc
    (∫⁻ Z : E in {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
        ENNReal.ofReal (lSourceGaussian S T x Z)
          ∂(modelHaar (E := E))) =
        ∫⁻ Z : E in {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
          ENNReal.ofReal
            (((Real.pi : Real) ^ ((Module.finrank Real E : Real) / 2))⁻¹ *
              Real.sqrt (Matrix.of fun i k : Fin (Module.finrank Real E) =>
                (S.base.metric T).inner x
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)).det *
              Real.exp (-(S.base.metric T).inner x Z Z))
          ∂(modelHaar (E := E)) := by
      refine lintegral_congr fun Z => ?_
      rw [hdens Z]
    _ ≤ eps := by
      simpa only [Fintype.card_fin] using htail (S.base.metric T) x

end DifferentialGeometry.RicciFlow.Perelman
