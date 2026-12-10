module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.ODE.QuadraticCrossing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.HighCurvatureModels
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderClosedLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.UniformMetricComparison

@[expose] public section

@[expose] public section

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.StandardCylinderScalarConvergence.E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Q := cylinderReferenceCopy.Q
private local instance : TopologicalSpace cylinderPointedReference.M := cylinderPointedReference.topology
private local instance : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.StandardCylinderScalarConvergence.E3 cylinderPointedReference.M := cylinderPointedReference.charted
private local instance : T2Space cylinderPointedReference.M := cylinderPointedReference.t2
private local instance : IsManifold (𝓡 3) ∞ cylinderPointedReference.M := cylinderPointedReference.smooth
private local instance : SigmaCompactSpace cylinderPointedReference.M := cylinderPointedReference.sigmaCompact

theorem exists_standard_scalar_cylinder_subsequence
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hlt : ENNReal.ofReal τ < uniformStandardLifetime)
    (S : ℕ → StandardSolution) (x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.StandardCylinderScalarConvergence.E3)
    (hescape : Tendsto (fun n => (riemannianEDistOf ((S n).val.metric 0) 0 (x n)).toReal)
      atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n => metricScalarAt ((S (ψ n)).val.metric τ) (x (ψ n)))
        atTop (𝓝 ((1 - τ)⁻¹)) := by
  obtain ⟨φ, _, Φ, _, bf, co, hinit, hmono, _, hzero, _, _,
    _, hgram, hpde, _, _, _⟩ :=
      exists_standard_cylinder_closed_limit τ hτ hlt S x hescape
  have hsrc := standardClosedPointedMaps_sourceSigma Φ
  have htgt := standardClosedPointedMaps_targetSigma Φ
  let q : Q := cylinderPointedReference.basepoint
  have hid := standard_cylinder_closed_limit_eq_shrinking Φ hsrc htgt hinit bf co hzero hgram hpde
    τ ⟨hτ.le, le_rfl⟩ hτ1
  obtain ⟨Λ, hΛ, _, _, _, _, hb⟩ := standard_closed_reference_bounds τ hτ hlt
  have hbounds := hb S x cylinderPointedReference φ Φ hsrc hinit
  have hcLow : 0 < Λ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hΛ)
  have hcovTail := covTail_of_bounds Φ cylinderReferenceMetric bf hsrc 0 τ (by
    intro a
    obtain ⟨Ca, hCa, hcov⟩ := hbounds.2.cov a
    exact ⟨Ca, hCa, fun j t ht y _ => hcov j t ht y⟩)
  have hconv := FlowMetricConvergenceData.scalar_convergence_at Φ cylinderReferenceMetric bf hsrc htgt
    0 τ Λ⁻¹ hcLow (fun j t ht y v => (((hbounds.1 j).1 t ht).2 y (mem_univ y) v).1)
    hcovTail co ⟨hτ.le, le_rfl⟩ q
  have hscalar : metricScalarAt (co.gInf τ) q = (1 - τ)⁻¹ := by
    let g : SmoothRiemannianMetric (𝓡 3) Q := co.gInf τ
    have hh := congrArg (fun g' : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ))
      (Metric.sphere (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.StandardCylinderScalarConvergence.E3) 1 × ℝ) =>
        metricScalarAt g' (cylinderReferenceCopy.equiv.symm q)) hid
    have hcross := DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricScalar_cross g cylinderReferenceCopy.equiv (cylinderReferenceCopy.equiv.symm q)
    have he := cylinderReferenceCopy.equiv.apply_symm_apply q
    exact (congrArg (metricScalarAt g) he).symm.trans
      ((hcross.symm.trans hh).trans (shrinkingCylinderMetric_scalar hτ1 _))
  refine ⟨φ ∘ co.φ, hmono, ?_⟩
  rw [← hscalar]
  apply hconv.congr'
  filter_upwards with n
  change metricScalarAt ((S ((φ ∘ co.φ) n)).val.metric τ) (Φ.map (co.φ n) q) = _
  have hpoint := Φ.basepoint_map (co.φ n)
  change Φ.map (co.φ n) q = x (φ (co.φ n)) at hpoint
  exact congrArg
    (fun y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.StandardCylinderScalarConvergence.E3 => metricScalarAt ((S (φ (co.φ n))).val.metric τ) y) hpoint

end DifferentialGeometry.RicciFlow
end
end

@[expose] public section

noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.StandardSpatialBlowup.E3 := EuclideanSpace ℝ (Fin 3)

private theorem scalar_crossing_bound
    (U : PartialStandardSolution) (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.StandardSpatialBlowup.E3) {a b A C τ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hτ : τ ≤ a) (hb1 : b < 1) (hA : 0 < A)
    (hdom : Icc a b ⊆ U.domain)
    (hstart : metricScalarAt (U.metric a) y ≤ A)
    (hfinish : 2 * A ≤ metricScalarAt (U.metric b) y)
    (hderiv : ∀ v ∈ U.domain, τ ≤ v → v < 1 → A < metricScalarAt (U.metric v) y →
      |deriv (fun r => metricScalarAt (U.metric r) y) v| ≤ C * metricScalarAt (U.metric v) y ^ 2) :
    A⁻¹ - (2 * A)⁻¹ ≤ C * (b - a) := by
  have hcont : ContinuousOn (fun v => metricScalarAt (U.metric v) y) (Icc a b) :=
    fun v hv => (U.scalarTime hv hdom y).continuousWithinAt
  apply DifferentialGeometry.Analysis.ODE.inv_sub_inv_le_mul_sub_of_deriv_le_sq
    hab hA (by linarith : A < 2 * A) hcont hstart hfinish
  intro v hv hAv
  have hvdom := hdom ⟨hv.1.le, hv.2.le⟩
  have hregular : v ∈ (lifetimeInterval U.lifetime U.lifetime_pos).regular :=
    (mem_lifetimeInterval_regular U.lifetime U.lifetime_pos v).mpr
      ⟨ha.trans hv.1, ((mem_lifetimeInterval_carrier U.lifetime U.lifetime_pos v).mp hvdom).2⟩
  have hdiff : DifferentiableAt ℝ (fun r => metricScalarAt (U.metric r) y) v :=
    (U.scalarTime hvdom (fun _ hv => hv) y).differentiableAt
      ((lifetimeInterval U.lifetime U.lifetime_pos).regular_mem_nhds hregular)
  exact ⟨hdiff, (le_abs_self _).trans (hderiv v hvdom (hτ.trans hv.1.le) (hv.2.trans hb1) hAv)⟩

theorem not_standard_scalar_blowup_at_spatial_infinity_of_tendsto
    {T : ℝ} (hT : 0 < T) (hT1 : T < 1)
    (hTLife : ENNReal.ofReal T ≤ uniformStandardLifetime)
    (S : ℕ → StandardSolution) (x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.StandardSpatialBlowup.E3) (t : ℕ → ℝ)
    (ht : ∀ n, t n ∈ (S n).val.domain ∧ t n < 1) (htend : Tendsto t atTop (𝓝 T))
    (hx : Tendsto (fun n => (riemannianEDistOf ((S n).val.metric 0) 0 (x n)).toReal)
      atTop atTop) :
    ¬ Tendsto (fun n => metricScalarAt ((S n).val.metric (t n)) (x n)) atTop atTop := by
  intro hblow
  obtain ⟨C, hC, hderivative⟩ := exists_standard_high_scalar_time_derivative_bound
  obtain ⟨Q₀, hQ₀, hderiv⟩ := hderivative (T / 2) (half_pos hT)
  let A := max Q₀ ((1 - T)⁻¹) + 1
  have hA : 0 < A := by dsimp [A]; linarith [le_max_left Q₀ ((1 - T)⁻¹)]
  have hQA : Q₀ < A := by dsimp [A]; linarith [le_max_left Q₀ ((1 - T)⁻¹)]
  have hRA : (1 - T)⁻¹ < A := by dsimp [A]; linarith [le_max_right Q₀ ((1 - T)⁻¹)]
  let d := min (T / 4) (1 / (4 * C * A))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  let τ := T - d
  have hτ : 0 < τ := by dsimp [τ, d]; linarith [min_le_left (T / 4) (1 / (4 * C * A))]
  have hτT : τ < T := by dsimp [τ]; linarith
  have hτhalf : T / 2 ≤ τ := by dsimp [τ, d]; linarith [min_le_left (T / 4) (1 / (4 * C * A))]
  have hbudget : C * (T - τ) ≤ 1 / (4 * A) := by
    have hm := mul_le_mul_of_nonneg_left (min_le_right (T / 4) (1 / (4 * C * A))) hC.le
    dsimp only [d, τ]
    have he : C * (1 / (4 * C * A)) = 1 / (4 * A) := by field_simp
    rw [he] at hm
    linarith
  have hτLife : ENNReal.ofReal τ < uniformStandardLifetime :=
    ((ENNReal.ofReal_lt_ofReal_iff hT).mpr hτT).trans_le hTLife
  obtain ⟨ψ, hψ, hfixed⟩ := exists_standard_scalar_cylinder_subsequence hτ (hτT.trans hT1)
    hτLife S x hx
  have hτbound : (1 - τ)⁻¹ < A := by
    have hinv : (1 - τ)⁻¹ ≤ (1 - T)⁻¹ := inv_anti₀ (sub_pos.mpr hT1) (by linarith)
    exact hinv.trans_lt hRA
  have hsmall : ∀ᶠ n in atTop,
      metricScalarAt ((S (ψ n)).val.metric τ) (x (ψ n)) ≤ A :=
    (hfixed.eventually (Iio_mem_nhds hτbound)).mono fun _ h => h.le
  have hlarge : ∀ᶠ n in atTop,
      2 * A ≤ metricScalarAt ((S (ψ n)).val.metric (t (ψ n))) (x (ψ n)) :=
    (hblow.comp hψ.tendsto_atTop).eventually_ge_atTop (2 * A)
  have htime : ∀ᶠ n in atTop, τ < t (ψ n) :=
    (htend.comp hψ.tendsto_atTop).eventually (Ioi_mem_nhds hτT)
  have hbuffer : T < T + 1 / (8 * C * A) := by
    have hh : 0 < 1 / (8 * C * A) := by positivity
    linarith
  have hupper : ∀ᶠ n in atTop, t (ψ n) < T + 1 / (8 * C * A) :=
    (htend.comp hψ.tendsto_atTop).eventually (Iio_mem_nhds hbuffer)
  obtain ⟨n, hnsmall, hnlarge, hntime, hnupper⟩ := (hsmall.and (hlarge.and (htime.and hupper))).exists
  let U := (S (ψ n)).val
  let y := x (ψ n)
  have hdom : Icc τ (t (ψ n)) ⊆ U.domain := by
    intro v hv
    apply (mem_lifetimeInterval_carrier U.lifetime U.lifetime_pos v).mpr
    refine ⟨hτ.le.trans hv.1, ?_⟩
    exact (ENNReal.ofReal_le_ofReal hv.2).trans_lt
      ((mem_lifetimeInterval_carrier U.lifetime U.lifetime_pos (t (ψ n))).mp (ht (ψ n)).1).2
  have hcross := scalar_crossing_bound U y hτ hntime.le hτhalf (ht (ψ n)).2 hA
    hdom hnsmall hnlarge (fun v hv htv hv1 hAv =>
      hderiv U y v hv htv hv1 (hQA.le.trans hAv.le))
  have htimeBound : C * (t (ψ n) - τ) ≤ 3 / (8 * A) := by
    have he : C * (1 / (8 * C * A)) = 1 / (8 * A) := by field_simp
    have hu := mul_le_mul_of_nonneg_left hnupper.le hC.le
    have hpos : 0 < 8 * A := by positivity
    have hfour : 1 / (4 * A) + 1 / (8 * A) = 3 / (8 * A) := by field_simp; ring
    rw [mul_add, he] at hu
    rw [← hfour]
    linarith
  have hinverse : A⁻¹ - (2 * A)⁻¹ = 1 / (2 * A) := by field_simp; ring
  rw [hinverse] at hcross
  have hgap : 3 / (8 * A) < 1 / (2 * A) := by
    apply (div_lt_div_iff₀ (by positivity : 0 < 8 * A) (by positivity : 0 < 2 * A)).mpr
    linarith
  exact (not_le_of_gt hgap) (hcross.trans htimeBound)

theorem not_standard_scalar_blowup_at_spatial_infinity
    {T : ℝ} (hT : 0 < T) (hT1 : T < 1)
    (hTLife : ENNReal.ofReal T ≤ uniformStandardLifetime)
    (S : ℕ → StandardSolution) (x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.StandardSpatialBlowup.E3) (t : ℕ → ℝ)
    (ht : ∀ n, t n ∈ Ico 0 T) (htend : Tendsto t atTop (𝓝 T))
    (hx : Tendsto (fun n => (riemannianEDistOf ((S n).val.metric 0) 0 (x n)).toReal)
      atTop atTop) :
    ¬ Tendsto (fun n => metricScalarAt ((S n).val.metric (t n)) (x n)) atTop atTop := by
  apply not_standard_scalar_blowup_at_spatial_infinity_of_tendsto hT hT1 hTLife S x t ?_ htend hx
  intro n
  refine ⟨?_, (ht n).2.trans hT1⟩
  exact (mem_lifetimeInterval_carrier (S n).val.lifetime (S n).val.lifetime_pos (t n)).mpr
    ⟨(ht n).1, ((ENNReal.ofReal_lt_ofReal_iff hT).mpr (ht n).2).trans_le
      (hTLife.trans (uniformStandardLifetime_le_lifetime (S n)))⟩

theorem standard_uniform_exterior_scalar_bound
    {T : ℝ} (hT : 0 < T) (hT1 : T < 1)
    (hTLife : ENNReal.ofReal T ≤ uniformStandardLifetime) :
    ∃ R K : ℝ, 0 < R ∧ 0 < K ∧ ∀ (S : StandardSolution) (t : ℝ),
      t ∈ Ico 0 T → ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.StandardSpatialBlowup.E3, R ≤ ‖x‖ → metricScalarAt (S.val.metric t) x ≤ K := by
  classical
  by_contra hnot
  have hbad (n : ℕ) : ∃ (S : StandardSolution) (t : ℝ) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.StandardSpatialBlowup.E3),
      t ∈ Ico 0 T ∧ (n : ℝ) + 1 ≤ ‖x‖ ∧ (n : ℝ) + 1 < metricScalarAt (S.val.metric t) x := by
    by_contra h
    apply hnot
    refine ⟨(n : ℝ) + 1, (n : ℝ) + 1, by positivity, by positivity, ?_⟩
    intro S t ht x hx
    exact le_of_not_gt fun hh => h ⟨S, t, x, ht, hx, hh⟩
  choose S t x ht hx hR using hbad
  obtain ⟨b, hb, φ, hφ, hbconv⟩ := isCompact_Icc.tendsto_subseq
    (fun n => ⟨(ht n).1, (ht n).2.le⟩ : ∀ n, t n ∈ Icc 0 T)
  have hblow : Tendsto (fun n => metricScalarAt ((S n).val.metric (t n)) (x n)) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith).trans (hR n).le)
      tendsto_natCast_atTop_atTop
  have hblow' := hblow.comp hφ.tendsto_atTop
  have hescape : Tendsto (fun n =>
      (riemannianEDistOf ((S n).val.metric 0) 0 (x n)).toReal) atTop atTop := by
    have hn : Tendsto (fun n => ‖x n‖) atTop atTop := tendsto_atTop_mono
      (fun n : ℕ => (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith).trans (hx n)) tendsto_natCast_atTop_atTop
    apply hn.congr'
    filter_upwards with n
    rw [(S n).val.initial, Geometry.Neck.StandardCap.distance_zero]
  have hbpos : 0 < b := by
    by_contra h
    have hbzero : b = 0 := le_antisymm (le_of_not_gt h) hb.1
    subst b
    obtain ⟨α, hα, K, hK, hlife, hcurv⟩ := standard_uniform_initial_window
    have hsmall : ∀ᶠ n in atTop, t (φ n) < α :=
      hbconv.eventually (Iio_mem_nhds hα)
    have hlarge : ∀ᶠ n in atTop, 9 * K < metricScalarAt ((S (φ n)).val.metric (t (φ n))) (x (φ n)) :=
      hblow'.eventually (eventually_gt_atTop (9 * K))
    obtain ⟨n, hn, hnlarge⟩ := (hsmall.and hlarge).exists
    have hs := scalar_abs_le_rm ((S (φ n)).val.metric (t (φ n))) (x (φ n))
    change |metricScalarAt ((S (φ n)).val.metric (t (φ n))) (x (φ n))| ≤
      (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.StandardSpatialBlowup.E3 : ℝ) ^ 2 * Real.sqrt
        (normSq0S ((S (φ n)).val.metric (t (φ n))) (x (φ n)) 4
          (metricRm04 ((S (φ n)).val.metric (t (φ n))) (x (φ n)))) at hs
    norm_num only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] at hs
    have hc := hcurv (S (φ n)) (t (φ n)) ⟨(ht (φ n)).1, hn.le⟩ (x (φ n))
    have hlo := le_abs_self (metricScalarAt ((S (φ n)).val.metric (t (φ n))) (x (φ n)))
    nlinarith
  apply not_standard_scalar_blowup_at_spatial_infinity_of_tendsto hbpos (hb.2.trans_lt hT1)
    ((ENNReal.ofReal_le_ofReal hb.2).trans hTLife) (S ∘ φ) (x ∘ φ) (t ∘ φ) ?_ hbconv
    (hescape.comp hφ.tendsto_atTop) hblow'
  intro n
  refine ⟨?_, (ht (φ n)).2.trans hT1⟩
  apply (mem_lifetimeInterval_carrier (S (φ n)).val.lifetime (S (φ n)).val.lifetime_pos (t (φ n))).mpr
  exact ⟨(ht (φ n)).1, ((ENNReal.ofReal_lt_ofReal_iff hT).mpr (ht (φ n)).2).trans_le
    (hTLife.trans (uniformStandardLifetime_le_lifetime (S (φ n))))⟩

end DifferentialGeometry.RicciFlow
end
end

noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.E3 := EuclideanSpace ℝ (Fin 3)
local instance instMeasurableSpaceStandardExteriorVolume : MeasurableSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.E3 := borel DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.E3
private local instance : BorelSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.E3 := ⟨rfl⟩

theorem standard_uniform_exterior_volume_comparison
    {T : ℝ} (hT : 0 < T) (hT1 : T < 1)
    (hTLife : ENNReal.ofReal T ≤ uniformStandardLifetime) :
    ∃ R Λ : ℝ, 0 < R ∧ 0 < Λ ∧ ∀ (S : StandardSolution) (t : ℝ),
      t ∈ Ico 0 T → ∀ A : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.E3, MeasurableSet A → (∀ x ∈ A, R ≤ ‖x‖) →
        riemannianVolumeMeasure (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.E3 DifferentialGeometry.Geometry.Neck.metric A ≤
          ENNReal.ofReal Λ * riemannianVolumeMeasure (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.E3 (S.val.metric t) A := by
  obtain ⟨R, K, hR, hK, hscalar⟩ := standard_uniform_exterior_scalar_bound hT hT1 hTLife
  let Λ := Real.sqrt ((Real.exp (1800 * K * T)) ^ 3)
  have hΛ : 0 < Λ := by dsimp [Λ]; positivity
  refine ⟨R, Λ, hR, hΛ, ?_⟩
  intro S t ht A hA hAR
  have hdom : Icc 0 t ⊆ S.val.domain := by
    intro s hs
    exact (mem_lifetimeInterval_carrier S.val.lifetime S.val.lifetime_pos s).mpr
      ⟨hs.1, ((ENNReal.ofReal_lt_ofReal_iff hT).mpr (hs.2.trans_lt ht.2)).trans_le
        (hTLife.trans (uniformStandardLifetime_le_lifetime S))⟩
  have hRic : ∀ s ∈ Icc 0 t, ∀ x ∈ A, ∀ v : TangentSpace (𝓡 3) x,
      |ricciTensor (S.val.metric s) x v v| ≤ (900 * K) * (S.val.metric s).inner x v v := by
    intro s hs x hx v
    have hsc := hscalar S s ⟨hs.1, hs.2.trans_lt ht.2⟩ x (hAR x hx)
    have hnonneg := S.val.one_le_scalar s (hdom hs) x
    have hrm : Real.sqrt (normSq0S (S.val.metric s) x 4 (metricRm04 (S.val.metric s) x)) ≤ 100 * K := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [S.val.normSq_rm_le_scalar_sq s (hdom hs) x]⟩
    have hq := S.val.ricci_quadratic_bound (by positivity : 0 ≤ 100 * K) x hrm v
    change |ricciTensor (S.val.metric s) x v v| ≤ _ at hq
    exact hq.trans_eq (by ring)
  have hmetric := metric_equiv_Icc_on_of_abs_ricciTensor_le S.val.metric A
    (fun s hs x v w => (S.val.equation s (hdom hs) x v w).mono Icc_subset_Ici_self) hRic
  have hquad : ∀ x ∈ A, ∀ v : TangentSpace (𝓡 3) x,
      DifferentialGeometry.Geometry.Neck.metric.inner x v v ≤ Real.exp (1800 * K * T) * (S.val.metric t).inner x v v := by
    intro x hx v
    have hlow := (hmetric t ⟨ht.1, le_rfl⟩ x hx v).1
    rw [S.val.initial] at hlow
    have hh := mul_le_mul_of_nonneg_left hlow (Real.exp_pos (1800 * K * t)).le
    have he : Real.exp (1800 * K * t) * Real.exp (-(2 * (900 * K) * (t - 0))) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    rw [← mul_assoc, he, one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le (by positivity))) (metric_inner_self_nonneg _ _ _))
  have hμ := volumeMeasure_restrict_le (S.val.metric t) DifferentialGeometry.Geometry.Neck.metric
    (Real.exp_pos (1800 * K * T)) hA hquad
  have hmeas := hμ univ
  simpa only [Measure.restrict_apply_univ, smul_apply, smul_eq_mul,
    finrank_euclideanSpace, Fintype.card_fin, Λ] using hmeas

theorem exists_standard_uniform_fixed_ball_volume_lower
    {T : ℝ} (hT : 0 < T) (hT1 : T < 1)
    (hTLife : ENNReal.ofReal T ≤ uniformStandardLifetime) :
    ∃ (p : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.E3) (v : ℝ), 0 < v ∧ ∀ (S : StandardSolution) (t : ℝ),
      t ∈ Ico 0 T → ENNReal.ofReal v ≤
        riemannianVolumeMeasure (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.E3 (S.val.metric t) (Metric.ball p 1) := by
  obtain ⟨R, Λ, hR, hΛ, hcomp⟩ := standard_uniform_exterior_volume_comparison hT hT1 hTLife
  let p : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.E3 := EuclideanSpace.single 0 (R + 2)
  have hpn : ‖p‖ = R + 2 := by
    simp only [p, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_of_pos (by linarith)
  have hball : ∀ x ∈ Metric.ball p 1, R ≤ ‖x‖ := by
    intro x hx
    have hd : dist x p < 1 := hx
    have hn := norm_le_norm_add_norm_sub x p
    rw [← dist_eq_norm] at hn
    rw [hpn] at hn
    linarith
  let μ := riemannianVolumeMeasure (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardExteriorVolume.E3 DifferentialGeometry.Geometry.Neck.metric
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have hpos : 0 < μ (Metric.ball p 1) := Metric.isOpen_ball.measure_pos μ ⟨p, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨c, _, hc, hcμ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
  have hcpos : 0 < c := ENNReal.ofReal_pos.mp hc
  refine ⟨p, c / Λ, div_pos hcpos hΛ, ?_⟩
  intro S t ht
  have hmul := hcμ.le.trans (hcomp S t ht (Metric.ball p 1) Metric.isOpen_ball.measurableSet hball)
  rw [ENNReal.ofReal_div_of_pos hΛ]
  exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hΛ).ne' ENNReal.ofReal_ne_top).mpr
    (by simpa only [mul_comm] using hmul)

end DifferentialGeometry.RicciFlow
