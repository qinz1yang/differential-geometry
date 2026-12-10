module

public import DifferentialGeometry.Geometry.Metric.Volume.Comparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Geometry.Metric.Volume

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def metricVolRadius (g : SmoothRiemannianMetric I M) : ℝ :=
  Real.sqrt ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal

noncomputable def volCompareC (Λ : ℝ) : ℝ :=
  Real.sqrt (Λ ^ Module.finrank ℝ E)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem volumeReal_cross
    (gBase g : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ) :
    ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal ≤
        volCompareC (E := E) Λ *
          ((riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ).toReal ∧
      ((riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ).toReal ≤
        volCompareC (E := E) Λ *
          ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal := by
  let μBase := riemannianVolumeMeasure (I := I) (M := M) gBase
  let μg := riemannianVolumeMeasure (I := I) (M := M) g
  let L : ℝ := volCompareC (E := E) Λ
  have : IsFiniteMeasure μBase :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) gBase
  have : IsFiniteMeasure μg :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hmeas := volumeMeasure_le_smul_of_uniformly_equivalent (I := I) (M := M) gBase g hEq
  constructor
  · have hle : μg Set.univ ≤ ENNReal.ofReal L * μBase Set.univ := by
      have h := hmeas.1 Set.univ
      simpa only [μg, μBase, L, volCompareC, smul_apply, smul_eq_mul] using h
    have htop : ENNReal.ofReal L * μBase Set.univ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μBase Set.univ)
    have hreal := ENNReal.toReal_mono htop hle
    simpa only [μg, μBase, L, volCompareC, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using hreal
  · have hle : μBase Set.univ ≤ ENNReal.ofReal L * μg Set.univ := by
      have h := hmeas.2 Set.univ
      simpa only [μg, μBase, L, volCompareC, smul_apply, smul_eq_mul] using h
    have htop : ENNReal.ofReal L * μg Set.univ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μg Set.univ)
    have hreal := ENNReal.toReal_mono htop hle
    simpa only [μg, μBase, L, volCompareC, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using hreal

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem volRadius_cross
    (gBase g : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ) :
    metricVolRadius (I := I) (M := M) g ≤
        Real.sqrt (volCompareC (E := E) Λ) * metricVolRadius (I := I) (M := M) gBase ∧
      metricVolRadius (I := I) (M := M) gBase ≤
        Real.sqrt (volCompareC (E := E) Λ) * metricVolRadius (I := I) (M := M) g := by
  have hvol := volumeReal_cross (I := I) (M := M) gBase g hEq
  have hL : 0 ≤ volCompareC (E := E) Λ := by
    exact Real.sqrt_nonneg _
  constructor
  · refine le_trans (Real.sqrt_le_sqrt hvol.1) ?_
    rw [Real.sqrt_mul hL]
    rfl
  · refine le_trans (Real.sqrt_le_sqrt hvol.2) ?_
    rw [Real.sqrt_mul hL]
    rfl

noncomputable def volClassC
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ) : ℝ :=
  let S := Real.sqrt (volCompareC (E := E) Λ)
  let VBase := metricVolRadius (I := I) (M := M) gBase
  max (S * VBase) (if VBase = 0 then 0 else S / VBase)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem volClassC_nonneg
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ) :
    0 ≤ volClassC (E := E) (I := I) (M := M) gBase Λ := by
  let S := Real.sqrt (volCompareC (E := E) Λ)
  let VBase := metricVolRadius (I := I) (M := M) gBase
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hVBase : 0 ≤ VBase := Real.sqrt_nonneg _
  unfold volClassC
  dsimp only
  exact le_trans (mul_nonneg hS hVBase) (le_max_left _ _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem volClassC_spec
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ}
    (g : SmoothRiemannianMetric I M)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ) :
    metricVolRadius (I := I) (M := M) g ≤
        volClassC (E := E) (I := I) (M := M) gBase Λ ∧
      1 / metricVolRadius (I := I) (M := M) g ≤
        volClassC (E := E) (I := I) (M := M) gBase Λ := by
  let S := Real.sqrt (volCompareC (E := E) Λ)
  let VBase := metricVolRadius (I := I) (M := M) gBase
  let Vg := metricVolRadius (I := I) (M := M) g
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hVBase : 0 ≤ VBase := Real.sqrt_nonneg _
  have hVg : 0 ≤ Vg := Real.sqrt_nonneg _
  have hrad := volRadius_cross (I := I) (M := M) gBase g hEq
  have hfwd : Vg ≤ S * VBase := hrad.1
  have hrev : VBase ≤ S * Vg := hrad.2
  change Vg ≤ max (S * VBase) (if VBase = 0 then 0 else S / VBase) ∧
    1 / Vg ≤ max (S * VBase) (if VBase = 0 then 0 else S / VBase)
  constructor
  · exact le_trans hfwd (le_max_left _ _)
  · by_cases hVBase0 : VBase = 0
    · have hVg0 : Vg = 0 := by
        rw [hVBase0, mul_zero] at hfwd
        exact le_antisymm hfwd hVg
      simp [hVg0, hVBase0]
    · have hVBasePos : 0 < VBase :=
        lt_of_le_of_ne hVBase (fun h => hVBase0 h.symm)
      have hVgPos : 0 < Vg := by
        have hVgNe : Vg ≠ 0 := by
          intro hVg0
          rw [hVg0, mul_zero] at hrev
          exact hVBase0 (le_antisymm hrev hVBase)
        exact lt_of_le_of_ne hVg (fun h => hVgNe h.symm)
      have hinv : 1 / Vg ≤ S / VBase := by
        rw [div_le_div_iff₀ hVgPos hVBasePos]
        simpa only [one_mul] using hrev
      rw [ite_eq_right hVBase0]
      exact le_trans hinv (le_max_right _ _)

end DifferentialGeometry.Geometry.Metric.Volume
