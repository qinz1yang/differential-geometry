module

public import DifferentialGeometry.Analysis.Integration.Measure.ContinuousRepresentative
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.UniformCampanato
public import DifferentialGeometry.Topology.MetricSpace.DistanceContinuity

public section

section

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding

variable {A X ι : Type*} [PseudoMetricSpace A] [MeasurableSpace A]
  {μ : Measure A} [Measure.IsOpenPosMeasure μ]
  [MetricSpace X] [CompleteSpace X] [Countable ι]

theorem exists_uniformContinuous_ae_eq_of_truncated_distance_modulus
    {a : ι → X} (ha : DenseRange a) (f : A → X) (w : ι → A → ℝ)
    (hw : ∀ i, w i =ᵐ[μ] (fun x => min (dist (f x) (a i)) 1))
    {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝 (0 : ℝ)) (𝓝 0))
    (hmod : ∀ i x y, |w i x - w i y| ≤ ω (dist x y)) :
    ∃ F : A → X, UniformContinuous F ∧ F =ᵐ[μ] f := by
  let S : Set A := {x | ∀ i, w i x = min (dist (f x) (a i)) 1}
  have hSae : ∀ᵐ x ∂μ, x ∈ S := ae_all_iff.mpr hw
  have hSdense : Dense S := Measure.dense_of_ae hSae
  let fS : S → X := fun x => f x
  have hfS : UniformContinuous fS :=
    DifferentialGeometry.Topology.uniformContinuous_of_dense_truncated_distance_modulus ha hω (fun i x y => by
      change |min (dist (f x) (a i)) 1 - min (dist (f y) (a i)) 1| ≤ ω (dist x y)
      rw [← x.property i, ← y.property i]
      exact hmod i x y)
  refine ⟨hSdense.extend fS, hSdense.uniformContinuous_extend hfS, ?_⟩
  filter_upwards [hSae] with x hx
  exact hSdense.extend_of_ind hfS ⟨x, hx⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding

variable {A X ι : Type*} [PseudoMetricSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [Measure.IsOpenPosMeasure μ]
  [MetricSpace X] [CompleteSpace X] [Countable ι]

theorem exists_continuousOn_ae_eq_of_truncated_distance_modulus_on_open
    {Ω : Set A} (hΩ : IsOpen Ω) {a : ι → X} (ha : DenseRange a)
    (f : A → X) (w : ι → A → ℝ)
    (hw : ∀ i, w i =ᵐ[μ.restrict Ω] (fun x => min (dist (f x) (a i)) 1))
    {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝 (0 : ℝ)) (𝓝 0))
    (hmod : ∀ i, ∀ x ∈ Ω, ∀ y ∈ Ω, |w i x - w i y| ≤ ω (dist x y)) :
    ∃ F : A → X, ContinuousOn F Ω ∧ F =ᵐ[μ.restrict Ω] f := by
  classical
  let ν : Measure Ω := μ.comap Subtype.val
  let : Measure.IsOpenPosMeasure ν := Measure.IsOpenPosMeasure.comap μ hΩ.isOpenEmbedding_subtypeVal
  have hwae (i : ι) : (fun x : Ω => w i x) =ᵐ[ν]
      (fun x : Ω => min (dist (f x) (a i)) 1) :=
    (ae_restrict_iff_subtype hΩ.measurableSet).mp (hw i)
  obtain ⟨F, hF, hFeq⟩ := exists_uniformContinuous_ae_eq_of_truncated_distance_modulus
    (μ := ν) ha (fun x : Ω => f x) (fun i x => w i x) hwae hω
    (fun i x y => hmod i x x.property y y.property)
  let G : A → X := fun x => if h : x ∈ Ω then F ⟨x, h⟩ else f x
  have hG : ContinuousOn G Ω := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : (fun x : Ω => G x) = F := by
      funext x
      simp only [G, dite_eq_left x.property]
    exact hF.continuous.congr (fun x => (congrFun heq x).symm)
  refine ⟨G, hG, ?_⟩
  apply (ae_restrict_iff_subtype hΩ.measurableSet).mpr
  filter_upwards [hFeq] with x hx
  simpa only [G, dite_eq_left x.property] using hx

end DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding

end

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_continuousOn_ae_eq_of_uniform_dyadic_probe_energy
    {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {v : V → X} {N : ℕ} {B θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hprobe : ∀ a : X, ∃ hw : DeGiorgi.MemW1pWitness 2
      (fun x => min (dist (v x) a) 1) (ball 0 1),
      ∀ (b : V) (R : ℝ), 0 < R → ‖b‖ + R < 1 → ∀ k : ℕ,
        (∫ x in ball b (R / 2 ^ (N + k)), ‖hw.weakGrad x‖ ^ 2) ≤ θ ^ k * B) :
    ∃ V' : V → X, ContinuousOn V' (ball 0 1) ∧
      V' =ᵐ[volume.restrict (ball 0 1)] v := by
  classical
  let : Nonempty X := ⟨v 0⟩
  have hB : 0 ≤ B := by
    obtain ⟨hw, hbound⟩ := hprobe (v 0)
    have hnonneg :
        0 ≤ ∫ x in ball (0 : V) (1 / (4 * 2 ^ N)), ‖hw.weakGrad x‖ ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    have hle := hbound 0 (1 / 4) (by norm_num) (by norm_num) 0
    have hradius : (1 / 4 : ℝ) / 2 ^ (N + 0) = 1 / (4 * 2 ^ N) := by
      rw [Nat.add_zero]
      ring
    rw [hradius, pow_zero, one_mul] at hle
    exact hnonneg.trans hle
  obtain ⟨α, hα, hα1, hHolder⟩ :=
    exists_uniform_local_holder_representative_of_dyadic_energy_bound hθ0 hθ1
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq X
  have hexists (i : ℕ) : ∃ hw : DeGiorgi.MemW1pWitness 2
      (fun x => min (dist (v x) (a i)) 1) (ball 0 1),
      ∀ (b : V) (R : ℝ), 0 < R → ‖b‖ + R < 1 → ∀ k : ℕ,
        (∫ x in ball b (R / 2 ^ (N + k)), ‖hw.weakGrad x‖ ^ 2) ≤ θ ^ k * B :=
    hprobe (a i)
  choose hw hdec using hexists
  apply MeasureTheory.exists_continuousOn_ae_eq_of_locally_continuousOn_ae_eq volume
  intro x₀ hx₀
  have hxnorm : ‖x₀‖ < 1 := mem_ball_zero_iff.mp hx₀
  obtain ⟨r, H, hr, hH, hball, hHrep⟩ := hHolder N B hB x₀ hxnorm
  have hscalar (i : ℕ) : ∃ w : V → ℝ,
      w =ᵐ[volume.restrict (ball x₀ r)] (fun x => min (dist (v x) (a i)) 1) ∧
      ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ ball x₀ (r / 2),
        |w x - w y| ≤ H * ‖x - y‖ ^ α := by
    obtain ⟨w, hwae, _, hwh⟩ := hHrep _ (hw i) (hdec i)
    exact ⟨w, hwae, fun x hx y hy => by simpa only [Real.norm_eq_abs] using hwh x hx y hy⟩
  choose w hwae hwh using hscalar
  let Ω := ball x₀ (r / 2)
  have hsmall : Ω ⊆ ball x₀ r := _root_.Metric.ball_subset_ball (by linarith)
  have hwae' (i : ℕ) :
      w i =ᵐ[volume.restrict Ω] (fun x => min (dist (v x) (a i)) 1) :=
    ae_restrict_of_ae_restrict_of_subset hsmall (hwae i)
  have hω : Tendsto (fun s : ℝ => H * s ^ α) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ => s ^ α) 0 :=
      (continuousAt_id.rpow_const (Or.inr hα.le))
    simpa only [Real.zero_rpow hα.ne', mul_zero] using hc.tendsto.const_mul H
  obtain ⟨F, hF, hFae⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.exists_continuousOn_ae_eq_of_truncated_distance_modulus_on_open
      (μ := volume) isOpen_ball ha v w hwae' hω
      (fun i x hx y hy => by simpa only [dist_eq_norm] using hwh i x hx y hy)
  exact ⟨Ω, F, isOpen_ball, mem_ball_self (half_pos hr), hsmall.trans hball, hF, hFae⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end
