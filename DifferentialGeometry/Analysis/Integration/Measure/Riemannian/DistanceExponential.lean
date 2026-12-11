module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.SpecialFunctions.Exp
public import DifferentialGeometry.Analysis.Integration.Gaussian.VolumeTail
public import DifferentialGeometry.Analysis.Integration.GaussianVolumeBound
public import DifferentialGeometry.Geometry.Comparison.Volume.HyperbolicGrowth

@[expose] public section


noncomputable section

namespace DifferentialGeometry.Analysis.Integration

open MeasureTheory Set

private theorem radial_inner_annuli_cover {X : Type*} (d : X → ℝ)
    {r : ℝ} (hr : 0 < r) :
    {x | d x < r} ∪
      (⋃ j : ℕ, {x | r * ((j : ℝ) + 1) ≤ d x ∧ d x < r * ((j : ℝ) + 2)}) = univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    by_cases hx : d x < r
    · exact Or.inl hx
    · have hdr : r ≤ d x := le_of_not_gt hx
      have hratio : 1 ≤ d x / r := (le_div_iff₀ hr).mpr (by simpa using hdr)
      have hfloor : 1 ≤ ⌊d x / r⌋₊ := (Nat.one_le_floor_iff _).mpr hratio
      let j : ℕ := ⌊d x / r⌋₊ - 1
      have hj : (j : ℝ) + 1 = (⌊d x / r⌋₊ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hfloor
      have hlower : r * ((j : ℝ) + 1) ≤ d x := by
        rw [hj, mul_comm]
        exact (le_div_iff₀ hr).mp (Nat.floor_le (by linarith))
      have hupper : d x < r * ((j : ℝ) + 2) := by
        calc
          d x < ((⌊d x / r⌋₊ : ℝ) + 1) * r :=
            (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (d x / r))
          _ = r * ((j : ℝ) + 2) := by rw [← hj]; ring
      exact Or.inr (mem_iUnion.mpr ⟨j, hlower, hupper⟩)

theorem radial_lintegral_le_inner_add_annuli
    {X : Type*} [MeasurableSpace X] (mu : Measure X) (d : X → ℝ)
    {r : ℝ} (hr : 0 < r) (f : X → ENNReal) (inner : ENNReal) (annular : ℕ → ENNReal)
    (hinner : ∀ x, d x < r → f x ≤ inner)
    (hannular : ∀ j : ℕ, ∀ x, r * ((j : ℝ) + 1) ≤ d x →
      d x < r * ((j : ℝ) + 2) → f x ≤ annular j) :
    (∫⁻ x, f x ∂mu) ≤ inner * mu {x | d x < r} +
      ∑' j : ℕ, annular j * mu {x | r * ((j : ℝ) + 1) ≤ d x ∧
        d x < r * ((j : ℝ) + 2)} := by
  let A : ℕ → Set X := fun j =>
    {x | r * ((j : ℝ) + 1) ≤ d x ∧ d x < r * ((j : ℝ) + 2)}
  have hfirst : (∫⁻ x in {x | d x < r}, f x ∂mu) ≤ inner * mu {x | d x < r} := by
    have h := setLIntegral_mono (μ := mu) (s := {x | d x < r}) measurable_const hinner
    simpa only [lintegral_const, Measure.restrict_apply_univ] using h
  have hshell (j : ℕ) : (∫⁻ x in A j, f x ∂mu) ≤ annular j * mu (A j) := by
    have h := setLIntegral_mono (μ := mu) (s := A j) measurable_const
      (fun x hx => hannular j x hx.1 hx.2)
    simpa only [lintegral_const, Measure.restrict_apply_univ] using h
  calc
    (∫⁻ x, f x ∂mu) = ∫⁻ x in {x | d x < r} ∪ ⋃ j, A j, f x ∂mu := by
      rw [radial_inner_annuli_cover d hr, Measure.restrict_univ]
    _ ≤ (∫⁻ x in {x | d x < r}, f x ∂mu) + ∫⁻ x in ⋃ j, A j, f x ∂mu :=
      lintegral_union_le f _ _
    _ ≤ inner * mu {x | d x < r} + ∑' j, annular j * mu (A j) :=
      add_le_add hfirst ((lintegral_iUnion_le A f).trans (tsum_le_tsum hshell))

theorem gaussian_lintegral_le_inner_add_cubic_tail
    {X : Type*} [MeasurableSpace X] (mu : Measure X) (d ell : X → ℝ)
    {r theta A B v W : ℝ} (hr : 0 < r) (htheta : 0 < theta)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hnonneg : ∀ x, 0 ≤ ell x)
    (hcoercive : ∀ x, collapsedVolumeChi * (d x) ^ 2 / (theta * r ^ 2) - B ≤ ell x)
    (hinnerVolume : mu {x | d x < r} ≤ ENNReal.ofReal (v * r ^ 3))
    (houterVolume : ∀ j : ℕ,
      mu {x | d x < r * ((j : ℝ) + 2)} ≤ ENNReal.ofReal (W * ((j : ℝ) + 2) ^ 3 * r ^ 3)) :
    (∫⁻ x, ENNReal.ofReal (A * Real.exp (-ell x)) ∂mu) ≤
      ENNReal.ofReal (A * v * r ^ 3) +
        ENNReal.ofReal (A * Real.exp B * W * r ^ 3 *
          ∑' j : ℕ, ((j : ℝ) + 2) ^ 3 *
            Real.exp (-collapsedVolumeChi * ((j : ℝ) + 1) ^ 2 / theta)) := by
  exact DifferentialGeometry.Analysis.lintegral_exp_le_of_quadratic_coercivity_and_cubic_volume
    (c := collapsedVolumeChi) mu d ell hr htheta collapsedVolumeChi_pos hA hW
    hnonneg hcoercive hinnerVolume houterVolume

end DifferentialGeometry.Analysis.Integration

end

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Integration.Measure.Riemannian

private theorem neg_mul_le_abs_of_mem_unit_interval (a x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : -a * x ≤ |a| := by
  calc
    -a * x ≤ |a| * x := mul_le_mul_of_nonneg_right (neg_le_abs a) hx0
    _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg a)
    _ = |a| := mul_one _

theorem lintegral_exp_neg_mul_dist_lt_top_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r))) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-decay * dist q x)) ∂μ) < ∞ := by
  let w : ℕ → ℝ≥0∞ := fun j =>
    ENNReal.ofReal (Real.exp (|decay| - decay * ((j : ℝ) + 1)))
  have hbound :=
    DifferentialGeometry.Analysis.Integration.radial_lintegral_le_inner_add_annuli
      μ (fun x => dist q x) (r := 1) zero_lt_one
      (fun x => ENNReal.ofReal (Real.exp (-decay * dist q x)))
      (ENNReal.ofReal (Real.exp |decay|)) w
      (fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (neg_mul_le_abs_of_mem_unit_interval decay (dist q x) dist_nonneg hx.le)))
      (fun j x hlo hhi => by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hy0 : 0 ≤ dist q x - ((j : ℝ) + 1) := by simpa using sub_nonneg.mpr hlo
        have hy1 : dist q x - ((j : ℝ) + 1) ≤ 1 := by
          simp only [one_mul] at hhi
          linarith
        have h := neg_mul_le_abs_of_mem_unit_interval decay _ hy0 hy1
        nlinarith)
  have hinner : μ {x | dist q x < 1} < ∞ := by
    have hset : {x | dist q x < 1} = Metric.ball q 1 := by
      ext x
      simp only [mem_ofPred_eq, Metric.mem_ball, dist_comm]
    rw [hset]
    exact (hball 1 le_rfl).trans_lt
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) ENNReal.ofReal_lt_top)
  have hterm (j : ℕ) :
      w j * μ {x | 1 * ((j : ℝ) + 1) ≤ dist q x ∧
        dist q x < 1 * ((j : ℝ) + 2)} ≤
      (C * ENNReal.ofReal (Real.exp (|decay| + 2 * growth - decay))) *
        ENNReal.ofReal (Real.exp ((j : ℝ) * (growth - decay))) := by
    have hsub : {x | 1 * ((j : ℝ) + 1) ≤ dist q x ∧
        dist q x < 1 * ((j : ℝ) + 2)} ⊆ Metric.ball q ((j : ℝ) + 2) := by
      intro x hx
      simpa only [Metric.mem_ball, dist_comm, one_mul] using hx.2
    calc
      _ ≤ w j * μ (Metric.ball q ((j : ℝ) + 2)) :=
        mul_le_mul_right (measure_mono hsub) (w j)
      _ ≤ w j * (C * ENNReal.ofReal (Real.exp (growth * ((j : ℝ) + 2)))) :=
        mul_le_mul_right (hball _ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])) (w j)
      _ = _ := by
        dsimp only [w]
        have he : |decay| - decay * ((j : ℝ) + 1) + growth * ((j : ℝ) + 2) =
            (|decay| + 2 * growth - decay) + (j : ℝ) * (growth - decay) := by ring
        rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, he, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ac_rfl
  have hsum : (∑' j : ℕ, ENNReal.ofReal (Real.exp ((j : ℝ) * (growth - decay)))) < ∞ :=
    (Real.summable_exp_nat_mul_iff.mpr (sub_neg.mpr hdecay)).tsum_ofReal_lt_top
  refine hbound.trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hinner
  · refine (tsum_le_tsum hterm).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) ENNReal.ofReal_lt_top) hsum

theorem integrable_exp_neg_mul_dist_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r))) :
    Integrable (fun x => Real.exp (-decay * dist q x)) μ := by
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (-decay * dist q x)) μ :=
    (by fun_prop : Continuous (fun x => Real.exp (-decay * dist q x))).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))]
  exact lintegral_exp_neg_mul_dist_lt_top_of_exponential_ball_growth μ q hC hdecay hball

theorem integrable_mul_exp_neg_mul_dist_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r)))
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {K : ℝ}
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ K) :
    Integrable (fun x => f x * Real.exp (-decay * dist q x)) μ := by
  have hg := integrable_exp_neg_mul_dist_of_exponential_ball_growth μ q hC hdecay hball
  apply (hg.const_mul K).mono (hf.mul hg.aestronglyMeasurable)
  filter_upwards [hbound] with x hx
  change ‖f x * Real.exp (-decay * dist q x)‖ ≤ ‖K * Real.exp (-decay * dist q x)‖
  rw [norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact hx.trans (by simpa only [Real.norm_eq_abs] using le_abs_self K)

end DifferentialGeometry.Analysis.Integration.Measure.Riemannian

end

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Integration.Measure.Riemannian

theorem integrable_exp_neg_mul_of_dist_sub_le_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : 0 ≤ decay) (hgap : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r)))
    {ρ : X → ℝ} (hρ : AEMeasurable ρ μ) {offset : ℝ}
    (hlower : ∀ᵐ x ∂μ, dist q x - offset ≤ ρ x) :
    Integrable (fun x => Real.exp (-decay * ρ x)) μ := by
  have hdist := lintegral_exp_neg_mul_dist_lt_top_of_exponential_ball_growth μ q hC hgap hball
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (-decay * ρ x)) μ :=
    (aemeasurable_const.mul hρ).exp.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))]
  have hbound : (∫⁻ x, ENNReal.ofReal (Real.exp (-decay * ρ x)) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (decay * offset)) *
        ENNReal.ofReal (Real.exp (-decay * dist q x)) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hlower] with x hx
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hdecay)
    linarith
  refine hbound.trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdist

theorem integrable_mul_exp_neg_mul_of_dist_sub_le_of_exponential_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (q : X) {C : ℝ≥0∞} (hC : C ≠ ∞) {growth decay : ℝ}
    (hdecay : 0 ≤ decay) (hgap : growth < decay)
    (hball : ∀ r : ℝ, 1 ≤ r →
      μ (Metric.ball q r) ≤ C * ENNReal.ofReal (Real.exp (growth * r)))
    {ρ : X → ℝ} (hρ : AEMeasurable ρ μ) {offset : ℝ}
    (hlower : ∀ᵐ x ∂μ, dist q x - offset ≤ ρ x)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {K : ℝ}
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ K) :
    Integrable (fun x => f x * Real.exp (-decay * ρ x)) μ := by
  have hg := integrable_exp_neg_mul_of_dist_sub_le_of_exponential_ball_growth
    μ q hC hdecay hgap hball hρ hlower
  exact hg.bdd_mul hf hbound

end DifferentialGeometry.Analysis.Integration.Measure.Riemannian

end

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem integrable_exp_neg_mul_of_riemannianEDistOf_sub_le [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (p : M) {q decay offset : ℝ} (hq : 0 ≤ q)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    (hgap : q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E < decay)
    {ρ : M → ℝ} (hρ : AEMeasurable ρ (riemannianVolumeMeasure (I := I) (M := M) g))
    (hlower : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      (riemannianEDistOf (I := I) g p x).toReal - offset ≤ ρ x) :
    Integrable (fun x => Real.exp (-decay * ρ x)) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M :=
    (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  let : MetricSpace M :=
    DifferentialGeometry.Geometry.Comparison.HopfRinow.riemMetricSpace (I := I) (M := M)
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hdist (x : M) : dist p x = (riemannianEDistOf (I := I) g p x).toReal := by
    rw [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    exact DifferentialGeometry.Geometry.Comparison.HopfRinow.riemMetric_dist_eq
      (I := I) (M := M) p x
  let C : ℝ≥0∞ :=
    (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ
  have hball : ∀ R : ℝ, 1 ≤ R →
      riemannianVolumeMeasure (I := I) (M := M) g (Metric.ball p R) ≤
        C * ENNReal.ofReal (Real.exp
          ((q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E) * R)) := by
    intro R hR
    have hset : Metric.ball p R =
        {x : M | riemannianEDistOf (I := I) g p x < ENNReal.ofReal R} := by
      ext x
      simp only [Metric.mem_ball, mem_ofPred_eq]
      rw [dist_comm, hdist]
      exact (ENNReal.lt_ofReal_iff_toReal_lt
        (riemannianEDistOf_ne_top (I := I) g p x)).symm
    rw [hset]
    exact riemannianVolumeMeasure_ball_le_exponential g hcomplete p hq
      (zero_lt_one.trans_le hR) hRic
  have hdecay : 0 ≤ decay := le_trans (by positivity) hgap.le
  apply integrable_exp_neg_mul_of_dist_sub_le_of_exponential_ball_growth
    (riemannianVolumeMeasure (I := I) (M := M) g) p (measure_ne_top _ _) hdecay hgap hball hρ
  simpa only [hdist] using hlower

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem integrable_exp_neg_mul_riemannianEDistOf [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (p : M) {q decay : ℝ} (hq : 0 ≤ q)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    (hgap : q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E < decay) :
    Integrable (fun x => Real.exp (-decay * (riemannianEDistOf (I := I) g p x).toReal))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hcont : Continuous (fun x => riemannianEDistOf (I := I) g p x) := by
    simpa only [riemannianEDistOf] using
      DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist g p
  have hcontReal : Continuous (fun x => (riemannianEDistOf (I := I) g p x).toReal) :=
    ENNReal.continuousOn_toReal.comp_continuous hcont
      (fun x => riemannianEDistOf_ne_top (I := I) g p x)
  exact integrable_exp_neg_mul_of_riemannianEDistOf_sub_le g hcomplete p hq hRic hgap
    hcontReal.measurable.aemeasurable (offset := 0)
    (Filter.Eventually.of_forall fun x => by simp)

end DifferentialGeometry.Analysis.Integration.Measure.Riemannian

end

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

local instance DistanceExponential.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem integrable_sq_of_exp_riemannianDistance_bound
    [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g) (p : M)
    {q a offset : ℝ} (hq : 0 ≤ q)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    (hgap : q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E < 2 * a)
    {η : M → ℝ}
    (hη : AEStronglyMeasurable η (riemannianVolumeMeasure (I := I) (M := M) g))
    (hbound : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      |η x| ≤ Real.exp (-a * ((riemannianEDistOf (I := I) g p x).toReal - offset))) :
    Integrable (fun x => (η x) ^ 2) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hexp := integrable_exp_neg_mul_riemannianEDistOf g hcomplete p hq hRic hgap
  have hmajor := hexp.const_mul (Real.exp (2 * a * offset))
  apply hmajor.mono (hη.pow 2)
  filter_upwards [hbound] with x hx
  have heta : (η x) ^ 2 ≤ Real.exp (-a *
      ((riemannianEDistOf (I := I) g p x).toReal - offset)) ^ 2 := by
    exact (sq_le_sq₀ (abs_nonneg _) (Real.exp_pos _).le).2 hx |>.trans' (by rw [sq_abs])
  have hrewrite : Real.exp (-a *
      ((riemannianEDistOf (I := I) g p x).toReal - offset)) ^ 2 =
      Real.exp (2 * a * offset) * Real.exp (-(2 * a) *
        (riemannianEDistOf (I := I) g p x).toReal) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
  exact heta.trans_eq hrewrite

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem integrable_mul_sq_of_exp_riemannianDistance_bound
    [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g) (p : M)
    {q a offset : ℝ} (hq : 0 ≤ q)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    (hgap : q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E < 2 * a)
    {η : M → ℝ}
    (hη : AEStronglyMeasurable η (riemannianVolumeMeasure (I := I) (M := M) g))
    (hbound : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      |η x| ≤ Real.exp (-a * ((riemannianEDistOf (I := I) g p x).toReal - offset)))
    {f : M → ℝ} (hf : AEStronglyMeasurable f (riemannianVolumeMeasure (I := I) (M := M) g))
    {K : ℝ} (hK : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g, ‖f x‖ ≤ K) :
    Integrable (fun x => f x * (η x) ^ 2)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (integrable_sq_of_exp_riemannianDistance_bound g hcomplete p hq hRic hgap hη hbound).bdd_mul hf hK

end DifferentialGeometry.Analysis.Integration.Measure.Riemannian
