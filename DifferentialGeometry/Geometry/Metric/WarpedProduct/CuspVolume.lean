import DifferentialGeometry.Geometry.Metric.WarpedProduct.Cusp
import DifferentialGeometry.Geometry.Metric.WarpedProduct.ExponentialProduct
import DifferentialGeometry.Geometry.Measure.ExponentialWarpedEnd
import DifferentialGeometry.Geometry.Measure.ProductMetric
import DifferentialGeometry.Analysis.Integration.Measure.ExponentialTail
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.EuclideanHalfSpace

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set MeasureTheory Module
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Metric.Cusp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (EuclideanHalfSpace 1) := borel (EuclideanHalfSpace 1)
private local instance : BorelSpace (EuclideanHalfSpace 1) := ⟨rfl⟩

private theorem withDensity_prod_snd_apply_prod {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B)
    [SFinite ν] (f : B → ℝ≥0∞) (hf : Measurable f)
    (s : Set A) (t : Set B) (ht : MeasurableSet t) :
    (μ.prod ν).withDensity (fun p => f p.2) (s ×ˢ t) =
      μ s * ∫⁻ y in t, f y ∂ν := by
  rw [← prod_withDensity_right hf, Measure.prod_prod, withDensity_apply f ht]

private theorem cast_withDensity_apply {A : Type*} {m₁ m₂ : MeasurableSpace A}
    (hm : m₁ = m₂) (μ : @Measure A m₁) (f : A → ℝ≥0∞) (s : Set A) :
    (@Measure.withDensity A m₂
      (cast (congrArg (fun m : MeasurableSpace A => @Measure A m) hm) μ) f) s =
      (@Measure.withDensity A m₁ μ f) s := by
  cases hm
  rfl

private theorem lintegral_exp_neg_mul_halfLine_tail {c : ℝ} (hc : 0 < c) {a : ℝ}
    (ha : 0 ≤ a) :
    (∫⁻ r : ℝ in Ioi a, ENNReal.ofReal (Real.exp (-c * r))
      ∂((volume : Measure ℝ).restrict (Ici 0))) =
      ENNReal.ofReal (Real.exp (-c * a) / c) := by
  rw [Measure.restrict_restrict_of_subset
    (show Ioi a ⊆ Ici (0 : ℝ) from fun _ hr => ha.trans hr.le)]
  exact lintegral_exp_neg_mul_Ioi hc a

private theorem volume_tail [CompactSpace M] (g : SmoothRiemannianMetric I M) (κ : ℝ)
    (hκ : 0 < κ) (hn : 0 < (Module.finrank ℝ E : ℝ)) {a : ℝ} (ha : 0 ≤ a) :
    riemannianVolumeMeasure (I := I.prod (𝓡∂ 1)) (M := M × EuclideanHalfSpace 1)
        (g.exponentialWarpedEnd κ) {q : M × EuclideanHalfSpace 1 | a < q.2.val 0} =
      (riemannianVolumeMeasure (I := I) (M := M) g) (Set.univ : Set M) *
        ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ) * κ) * a) /
          ((Module.finrank ℝ E : ℝ) * κ)) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let ν := riemannianVolumeMeasure (𝓡∂ 1) (EuclideanHalfSpace 1)
    (euclideanHalfSpaceMetric 1)
  let : SigmaFinite ν := riemannianVolumeMeasure_sigmaFinite (euclideanHalfSpaceMetric 1)
  let f : EuclideanHalfSpace 1 → ℝ≥0∞ :=
    fun r => ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ) * κ) * r.val 0))
  have hd : Measurable (fun r : EuclideanHalfSpace 1 => r.val 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
      continuous_subtype_val).borel_measurable
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (hd.const_mul (-((Module.finrank ℝ E : ℝ) * κ))))
  have hm : @Prod.instMeasurableSpace M (EuclideanHalfSpace 1)
      (borel M) (borel (EuclideanHalfSpace 1)) = borel (M × EuclideanHalfSpace 1) :=
    @BorelSpace.measurable_eq (M × EuclideanHalfSpace 1) _
      (@Prod.instMeasurableSpace M (EuclideanHalfSpace 1)
        (borel M) (borel (EuclideanHalfSpace 1))) inferInstance
  have hp : riemannianVolumeMeasure (I := I.prod (𝓡∂ 1)) (M := M × EuclideanHalfSpace 1)
      (g.exponentialWarpedEnd 0) =
      cast (congrArg (fun m : MeasurableSpace (M × EuclideanHalfSpace 1) =>
        @Measure (M × EuclideanHalfSpace 1) m) hm)
        (μ.prod ν) := by
    rw [SmoothRiemannianMetric.exponentialWarpedEnd_zero_eq_prod]
    exact riemannianVolumeMeasure_prod g (euclideanHalfSpaceMetric 1)
  have hv := riemannianVolumeMeasure_exponentialWarpedEnd g κ
  have hmetric : riemannianVolumeMeasure (I := I.prod (𝓡∂ 1))
      (M := M × EuclideanHalfSpace 1) (g.exponentialWarpedEnd κ) =
      (riemannianVolumeMeasure (I := I.prod (𝓡∂ 1))
        (M := M × EuclideanHalfSpace 1) (g.exponentialWarpedEnd 0)).withDensity
          (fun p => f p.2) := by
    convert hv using 2
    funext p
    simp only [f]
    congr 1
    ring_nf
  have htail : ({q : M × EuclideanHalfSpace 1 | a < q.2.val 0}) =
      Set.univ ×ˢ {r : EuclideanHalfSpace 1 | a < r.val 0} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and]
  rw [hmetric, hp, cast_withDensity_apply hm, htail,
    withDensity_prod_snd_apply_prod μ ν f hf Set.univ
      {r : EuclideanHalfSpace 1 | a < r.val 0} (hd measurableSet_Ioi)]
  have hInt : (∫⁻ r : EuclideanHalfSpace 1 in {r | a < r.val 0}, f r ∂ν) =
      ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ) * κ) * a) /
        ((Module.finrank ℝ E : ℝ) * κ)) := by
    have hmap := setLIntegral_map (μ := ν) (s := Ioi a) measurableSet_Ioi
      (f := fun r : ℝ => ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ) * κ) * r)))
      (g := fun r : EuclideanHalfSpace 1 => r.val 0) (by fun_prop) hd
    rw [map_riemannianVolumeMeasure_halfLine_depth] at hmap
    exact hmap.symm.trans (lintegral_exp_neg_mul_halfLine_tail
      (mul_pos hn hκ) ha)
  rw [hInt]

theorem volume_ball_le [CompactSpace M] (g : SmoothRiemannianMetric I M) (κ : ℝ)
    (hκ : 0 < κ) (hdim : 1 ≤ κ * (Module.finrank ℝ E : ℝ))
    (p : M) {a : EuclideanHalfSpace 1} {r : ℝ} (hr : 0 < r) (hra : r < a.val 0) :
    riemannianVolumeMeasure (I := I.prod (𝓡∂ 1)) (M := M × EuclideanHalfSpace 1)
        (g.exponentialWarpedEnd κ)
        (riemannianBallOf (g.exponentialWarpedEnd κ) (p, a) r) ≤
      (riemannianVolumeMeasure (I := I) (M := M) g) (Set.univ : Set M) *
        ENNReal.ofReal (Real.exp (r - a.val 0)) := by
  have hn : 0 < (Module.finrank ℝ E : ℝ) := by
    by_contra h
    have h0 : (Module.finrank ℝ E : ℝ) ≤ 0 := le_of_not_gt h
    nlinarith [hκ, hdim]
  have ha : 0 ≤ a.val 0 - r := sub_nonneg.mpr hra.le
  have hsub := ball_subset_height_gt g κ (p, a) hr
  have hmono : riemannianVolumeMeasure (I := I.prod (𝓡∂ 1))
      (M := M × EuclideanHalfSpace 1) (g.exponentialWarpedEnd κ)
      (riemannianBallOf (g.exponentialWarpedEnd κ) (p, a) r) ≤
      riemannianVolumeMeasure (I := I.prod (𝓡∂ 1)) (M := M × EuclideanHalfSpace 1)
        (g.exponentialWarpedEnd κ) {q : M × EuclideanHalfSpace 1 | a.val 0 - r < q.2.val 0} :=
    measure_mono hsub
  refine hmono.trans ?_
  rw [volume_tail g κ hκ hn ha]
  set A := (riemannianVolumeMeasure (I := I) (M := M) g) (Set.univ : Set M)
  have hprod : 1 ≤ (Module.finrank ℝ E : ℝ) * κ := by
    rw [mul_comm]
    exact hdim
  have hpos : 0 < (Module.finrank ℝ E : ℝ) * κ := zero_lt_one.trans_le hprod
  have hmain : ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ) * κ) * (a.val 0 - r)) /
        ((Module.finrank ℝ E : ℝ) * κ)) ≤ ENNReal.ofReal (Real.exp (r - a.val 0)) := by
    apply ENNReal.ofReal_le_ofReal
    have hexp : Real.exp (-((Module.finrank ℝ E : ℝ) * κ) * (a.val 0 - r)) ≤
        Real.exp (-(a.val 0 - r)) := by
      apply Real.exp_le_exp.mpr
      have : (1 : ℝ) * (a.val 0 - r) ≤ (Module.finrank ℝ E : ℝ) * κ * (a.val 0 - r) :=
        mul_le_mul_of_nonneg_right hprod ha
      nlinarith
    have hdiv : 1 / ((Module.finrank ℝ E : ℝ) * κ) ≤ 1 := by
      rw [div_le_one hpos]
      exact hprod
    have hrew : Real.exp (-((Module.finrank ℝ E : ℝ) * κ) * (a.val 0 - r)) /
          ((Module.finrank ℝ E : ℝ) * κ) =
        Real.exp (-((Module.finrank ℝ E : ℝ) * κ) * (a.val 0 - r)) *
          (1 / ((Module.finrank ℝ E : ℝ) * κ)) := by ring
    rw [hrew]
    calc
      Real.exp (-((Module.finrank ℝ E : ℝ) * κ) * (a.val 0 - r)) *
          (1 / ((Module.finrank ℝ E : ℝ) * κ)) ≤
        Real.exp (-(a.val 0 - r)) * 1 := by
          exact mul_le_mul hexp hdiv (by positivity) (Real.exp_pos _).le
      _ = Real.exp (r - a.val 0) := by
          rw [mul_one]
          congr 1
          ring
  calc
    A * ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ) * κ) * (a.val 0 - r)) /
        ((Module.finrank ℝ E : ℝ) * κ)) =
        ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ) * κ) * (a.val 0 - r)) /
          ((Module.finrank ℝ E : ℝ) * κ)) * A := mul_comm _ _
    _ ≤ ENNReal.ofReal (Real.exp (r - a.val 0)) * A := mul_le_mul_left hmain A
    _ = A * ENNReal.ofReal (Real.exp (r - a.val 0)) := mul_comm _ _

end DifferentialGeometry.Geometry.Metric.Cusp
