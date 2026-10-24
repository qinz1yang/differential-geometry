import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.ProbeLowerSemicontinuity
import DifferentialGeometry.Analysis.Sobolev.MetricTarget.WeakCompactness

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis

variable {ι : Type*} [Fintype ι]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_memW1pWitness_probe_power_bound_of_lipschitz_sequence
    {P : F → ℝ} (hP : Continuous P) {D : ℝ} (hD : ∀ p, ‖P p‖ ≤ D)
    {K : ℝ≥0} (hPLip : ∀ p q, edist (P p) (P q) ≤ (K : ℝ≥0∞) * edist p q)
    {U : ℕ → V → F} {v : V → F}
    (hU : ∀ n, ∃ L : ℝ≥0, LipschitzWith L (P ∘ U n))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => U n x) atTop (𝓝 (v x)))
    {B : ℝ} (hB : ∀ n, (∫ x in Metric.ball (0 : V) 1,
      ‖fderiv ℝ (P ∘ U n) x‖ ^ 2) ≤ B)
    {A p δ : ℝ} (hp : 0 < p) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hlim : ∀ c ∈ Metric.ball (0 : V) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
      liminf (fun n => ∫ x in Metric.ball (0 : V) 1 ∩ Metric.ball c s,
        ‖fderiv ℝ (P ∘ U n) x‖ ^ 2) atTop ≤ 2 * (K : ℝ) ^ 2 * (A * s ^ p)) :
    ∃ hw : DeGiorgi.MemW1pWitness 2 (fun x => P (v x)) (Metric.ball 0 1),
      ∀ c ∈ Metric.ball (0 : V) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
        (∫ x in Metric.ball (0 : V) 1 ∩ Metric.ball c s,
          ‖hw.weakGrad x‖ ^ 2) ≤ 2 * (K : ℝ) ^ 2 * (A * s ^ p) := by
  classical
  have _ := hPLip
  have _ := hp
  have _ := hA
  have _ := hδ
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : V) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨_, _, hw, _, _, _, _, _⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_memW1pWitness_comp_of_ae_tendsto_of_lipschitz
      (Ω := Metric.ball (0 : V) 1) hP hD U v hU hae hB
  refine ⟨hw, ?_⟩
  intro c hc s hs hsδ
  let S : Set V := Metric.ball (0 : V) 1 ∩ Metric.ball c s
  have hS : S ⊆ Metric.ball (0 : V) 1 := inter_subset_left
  have hSfin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_ne_top (measure_mono hS)
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hSfin
  have haeS : ∀ᵐ x ∂volume.restrict S,
      Tendsto (fun n => U n x) atTop (𝓝 (v x)) :=
    ae_mono (Measure.restrict_mono_set volume hS) hae
  have hBS : ∀ n, (∫ x in S, ‖fderiv ℝ (P ∘ U n) x‖ ^ 2) ≤ B := by
    intro n
    obtain ⟨L, hL⟩ := hU n
    have hdf : MemLp (fderiv ℝ (P ∘ U n)) 2
        (volume.restrict (Metric.ball (0 : V) 1)) :=
      MemLp.of_bound (measurable_fderiv ℝ (P ∘ U n)).aestronglyMeasurable
        (L : ℝ) (Eventually.of_forall fun x => norm_fderiv_le_of_lipschitz ℝ hL)
    have hint : IntegrableOn (fun x => ‖fderiv ℝ (P ∘ U n) x‖ ^ 2)
        (Metric.ball (0 : V) 1) := hdf.norm.integrable_sq
    exact (setIntegral_mono_set hint
      (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall hS)).trans (hB n)
  have hloc := DifferentialGeometry.Analysis.Sobolev.Euclidean.integral_weakGrad_sq_le_liminf_comp_fderiv_on_subset
    (Ω := S) (Ω₀ := Metric.ball (0 : V) 1) (Metric.isOpen_ball.inter Metric.isOpen_ball) hS
    hP hD U v hU haeS hBS hw
  exact hloc.trans (hlim c hc s hs hsδ)

theorem exists_memW1pWitness_probe_power_bound
    {X : Type*} [TopologicalSpace X]
    {P : X → ℝ} (hP : Continuous P) {D : ℝ} (hD : ∀ p, ‖P p‖ ≤ D)
    {K : ℝ≥0}
    {u : ℕ → V → X} {v : V → X}
    (hu : ∀ n, ∃ L : ℝ≥0, ∀ z w,
      edist ((P ∘ u n) z) ((P ∘ u n) w) ≤ (L : ℝ≥0∞) * edist z w)
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    {B : ℝ} (hB : ∀ n, (∫ x in Metric.ball (0 : V) 1,
      ‖fderiv ℝ (P ∘ u n) x‖ ^ 2) ≤ B)
    {A p δ : ℝ} (hp : 0 < p) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hlim : ∀ c ∈ Metric.closedBall (0 : V) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
      liminf (fun n => ∫ x in Metric.ball (0 : V) 1 ∩ Metric.ball c s,
        ‖fderiv ℝ (P ∘ u n) x‖ ^ 2) atTop ≤ 2 * (K : ℝ) ^ 2 * (A * s ^ p)) :
    ∃ hw : DeGiorgi.MemW1pWitness 2 (fun x => P (v x)) (Metric.ball 0 1),
      ∀ c ∈ Metric.closedBall (0 : V) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
        (∫ x in Metric.ball (0 : V) 1 ∩ Metric.ball c s,
          ‖hw.weakGrad x‖ ^ 2) ≤ 2 * (K : ℝ) ^ 2 * (A * s ^ p) := by
  classical
  have _ := hp
  have _ := hA
  have _ := hδ
  have hU : ∀ n, ∃ L : ℝ≥0, LipschitzWith L (P ∘ u n) := by
    intro n
    obtain ⟨L, hL⟩ := hu n
    exact ⟨L, hL⟩
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : V) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨_, _, hw, _, _, _, _, _⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_memW1pWitness_comp_of_ae_tendsto_of_lipschitz
      (Ω := Metric.ball (0 : V) 1) hP hD u v hU hae hB
  refine ⟨hw, ?_⟩
  intro c hc s hs hsδ
  let S : Set V := Metric.ball (0 : V) 1 ∩ Metric.ball c s
  have hS : S ⊆ Metric.ball (0 : V) 1 := inter_subset_left
  have hSfin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_ne_top (measure_mono hS)
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hSfin
  have haeS : ∀ᵐ x ∂volume.restrict S,
      Tendsto (fun n => u n x) atTop (𝓝 (v x)) :=
    ae_mono (Measure.restrict_mono_set volume hS) hae
  have hBS : ∀ n, (∫ x in S, ‖fderiv ℝ (P ∘ u n) x‖ ^ 2) ≤ B := by
    intro n
    obtain ⟨L, hL⟩ := hU n
    have hdf : MemLp (fderiv ℝ (P ∘ u n)) 2
        (volume.restrict (Metric.ball (0 : V) 1)) :=
      MemLp.of_bound (measurable_fderiv ℝ (P ∘ u n)).aestronglyMeasurable
        (L : ℝ) (Eventually.of_forall fun x => norm_fderiv_le_of_lipschitz ℝ hL)
    have hint : IntegrableOn (fun x => ‖fderiv ℝ (P ∘ u n) x‖ ^ 2)
        (Metric.ball (0 : V) 1) := hdf.norm.integrable_sq
    exact (setIntegral_mono_set hint
      (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall hS)).trans (hB n)
  have hloc := DifferentialGeometry.Analysis.Sobolev.Euclidean.integral_weakGrad_sq_le_liminf_comp_fderiv_on_subset
    (Ω := S) (Ω₀ := Metric.ball (0 : V) 1) (Metric.isOpen_ball.inter Metric.isOpen_ball) hS
    hP hD u v hU haeS hBS hw
  exact hloc.trans (hlim c hc s hs hsδ)

end DifferentialGeometry.Analysis

end
