module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.OpenPos
public import DifferentialGeometry.Analysis.Integration.Integral.MeanSquareDeviation
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Campanato
public import DifferentialGeometry.Topology.MetricSpace.HolderContinuity
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Classical

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d]

theorem exists_contDiffOn_one_representative_of_campanato_gradient
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {a : EuclideanSpace ℝ (Fin d)} {R E K : ℝ} (hR : 0 < R)
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball a R)) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (henergy : ∀ b : DeGiorgi.CampanatoBall a R,
      ∫ x in Metric.ball b.center b.radius, ‖hu.weakGrad x‖ ^ 2 ≤
        E * b.radius ^ ((d : ℝ) - 1))
    (hexcess : ∀ b : DeGiorgi.CampanatoBall a R,
      ∫ x in Metric.ball b.center b.radius,
        ‖hu.weakGrad x - ⨍ y in Metric.ball b.center b.radius, hu.weakGrad y‖ ^ 2
        ≤ K * b.radius ^ ((d : ℝ) + 1)) :
    ∃ v G C, 0 ≤ C ∧
      v =ᵐ[volume.restrict (Metric.ball a R)] u ∧
      G =ᵐ[volume.restrict (Metric.ball a R)] hu.weakGrad ∧
      ContDiffOn ℝ 1 v (Metric.ball a (R / 2)) ∧
      ContinuousOn G (Metric.ball a (R / 2)) ∧
      (∀ x ∈ Metric.ball a (R / 2), HasFDerivAt v (innerSL ℝ (G x)) x) ∧
      ∀ x ∈ Metric.ball a (R / 2), ∀ y ∈ Metric.ball a (R / 2),
        ‖G x - G y‖ ≤ C * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨Cu, _, hcampu⟩ :=
    campanato_bound_of_scaled_gradient_energy (α := (1 / 2 : ℝ)) hu Subset.rfl hE (by
      intro b
      have h := henergy b
      have heq : (d : ℝ) - 2 + 2 * (1 / 2 : ℝ) = (d : ℝ) - 1 := by ring
      simpa only [heq] using h)
  obtain ⟨v, hvae, hholder⟩ := DeGiorgi.campanato_implies_holder
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hR hcampu
  let Cv : ℝ := max (DeGiorgi.CCampanatoHolder d (1 / 2) * Cu) 0
  have hvcont : ContinuousOn v (Metric.ball a (R / 2)) := by
    apply DifferentialGeometry.Topology.MetricSpace.continuousOn_of_norm_sub_le_rpow (C := Cv) (le_max_right _ _)
      (by norm_num : (0 : ℝ) < 1 / 2)
    intro x hx y hy
    rw [Real.norm_eq_abs]
    exact (hholder x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  let Ccamp : ℝ :=
    Real.sqrt (K / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
  have hCcamp : 0 ≤ Ccamp := Real.sqrt_nonneg _
  have hcompG (j : Fin d) :
      DeGiorgi.HasCampanatoBound (fun x => hu.weakGrad x j) a R (1 / 2) Ccamp := by
    have hproj : MemLp (fun x => hu.weakGrad x j) 2 (volume.restrict (Metric.ball a R)) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) j).comp_memLp' hu.weakGrad_memLp
    apply campanato_bound_of_scaled_mean_square_decay hproj Subset.rfl hK
    intro b
    let : IsFiniteMeasure (volume.restrict (Metric.ball b.center b.radius)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hLp := hu.weakGrad_memLp.mono_measure
      (Measure.restrict_mono_set volume b.subset_ball)
    have hvariance := integral_component_sub_average_sq_le_vector_variance hLp j
    have heq : (d : ℝ) + 2 * (1 / 2 : ℝ) = (d : ℝ) + 1 := by ring
    calc
      (∫ x in Metric.ball b.center b.radius,
          (hu.weakGrad x j - ⨍ y in Metric.ball b.center b.radius, hu.weakGrad y j) ^ 2)
          ≤ ∫ x in Metric.ball b.center b.radius,
              ‖hu.weakGrad x - ⨍ y in Metric.ball b.center b.radius, hu.weakGrad y‖ ^ 2 :=
        hvariance
      _ ≤ K * b.radius ^ ((d : ℝ) + 1) := hexcess b
      _ = K * b.radius ^ ((d : ℝ) + 2 * (1 / 2 : ℝ)) := by rw [heq]
  let Cg : ℝ :=
    Real.sqrt (∑ j : Fin d, (DeGiorgi.CCampanatoHolder d (1 / 2) * Ccamp) ^ 2)
  have hCg : 0 ≤ Cg := Real.sqrt_nonneg _
  obtain ⟨G, hGae, hGholder⟩ :=
    exists_holder_representative_of_campanato_bound_constants hR
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (fun _ : Fin d => Ccamp) (fun _ => hCcamp) hcompG
  have hGholder' : ∀ x ∈ Metric.ball a (R / 2), ∀ y ∈ Metric.ball a (R / 2),
      ‖G x - G y‖ ≤ Cg * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    simpa only [Cg] using hGholder
  have hGcont : ContinuousOn G (Metric.ball a (R / 2)) :=
    DifferentialGeometry.Topology.MetricSpace.continuousOn_of_norm_sub_le_rpow hCg (by norm_num : (0 : ℝ) < 1 / 2) hGholder'
  let hv : DeGiorgi.MemW1pWitness 2 v (Metric.ball a R) :=
    { memLp := hu.memLp.ae_eq (Filter.EventuallyEq.symm hvae)
      weakGrad := hu.weakGrad
      weakGrad_component_memLp := hu.weakGrad_component_memLp
      isWeakGrad := fun i =>
        (hu.isWeakGrad i).congr_ae (Filter.EventuallyEq.symm hvae) EventuallyEq.rfl }
  have hhalf : Metric.ball a (R / 2) ⊆ Metric.ball a R :=
    Metric.ball_subset_ball (by linarith)
  let hvh := hv.restrict Metric.isOpen_ball hhalf
  have hGh : G =ᵐ[volume.restrict (Metric.ball a (R / 2))] hvh.weakGrad :=
    ae_restrict_of_ae_restrict_of_subset hhalf hGae
  have hdiff : ContDiffOn ℝ 1 v (Metric.ball a (R / 2)) :=
    hvh.contDiffOn_one_of_continuousOn_weakGrad Metric.isOpen_ball hvcont hGcont hGh
  refine ⟨v, G, Cg, hCg, hvae, hGae, hdiff, hGcont, ?_, hGholder'⟩
  intro x hx
  exact hvh.hasFDerivAt_of_continuousOn_weakGrad Metric.isOpen_ball hvcont hGcont hGh hx

theorem exists_uniform_holder_bound_of_mean_square_excess
    {d m : ℕ} {a : EuclideanSpace ℝ (Fin d)} {R K : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C, 0 ≤ C ∧
      ∀ (ι : Type*) (F G : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)),
        (∀ i, MemLp (F i) 2 (volume.restrict (Metric.ball a R))) →
        (∀ i, G i =ᵐ[volume.restrict (Metric.ball a R)] F i) →
        (∀ i, ContinuousOn (G i) (Metric.ball a (R / 2))) →
        (∀ i (b : DeGiorgi.CampanatoBall a R),
          ∫ x in Metric.ball b.center b.radius,
            ‖F i x - ⨍ y in Metric.ball b.center b.radius, F i y‖ ^ 2 ≤
              K * b.radius ^ ((d : ℝ) + 2 * α)) →
        ∀ i, ∀ x ∈ Metric.ball a (R / 2), ∀ y ∈ Metric.ball a (R / 2),
          ‖G i x - G i y‖ ≤ C * ‖x - y‖ ^ α := by
  classical
  let Ccamp : ℝ :=
    Real.sqrt (K / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
  have hCcamp : 0 ≤ Ccamp := Real.sqrt_nonneg _
  let H : ℝ := DeGiorgi.CCampanatoHolder d α * Ccamp
  have hden : 0 < 1 - (2 : ℝ) ^ (-α) := by
    rw [sub_pos]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
  have hCCpos : 0 < DeGiorgi.CCampanatoHolder d α := by
    unfold DeGiorgi.CCampanatoHolder
    exact div_pos (by positivity : (0 : ℝ) < 2 ^ (d + 3)) hden
  have : 0 ≤ H := mul_nonneg hCCpos.le hCcamp
  let Cvec : ℝ := Real.sqrt (∑ _ : Fin m, H ^ 2)
  have hCvec : 0 ≤ Cvec := Real.sqrt_nonneg _
  refine ⟨Cvec, hCvec, ?_⟩
  intro ι F G hF hGF hGc hexcess
  have hcomp (i : ι) (j : Fin m) :
      DeGiorgi.HasCampanatoBound (fun x => F i x j) a R α Ccamp := by
    have hproj : MemLp (fun x => F i x j) 2 (volume.restrict (Metric.ball a R)) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) j).comp_memLp' (hF i)
    apply campanato_bound_of_scaled_mean_square_decay hproj Subset.rfl hK
    intro b
    let : IsFiniteMeasure (volume.restrict (Metric.ball b.center b.radius)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hLp := (hF i).mono_measure (Measure.restrict_mono_set volume b.subset_ball)
    exact (integral_component_sub_average_sq_le_vector_variance hLp j).trans
      (hexcess i b)
  have hrep (i : ι) : ∃ V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m),
      V =ᵐ[volume.restrict (Metric.ball a R)] F i ∧
      ∀ x ∈ Metric.ball a (R / 2), ∀ y ∈ Metric.ball a (R / 2),
        ‖V x - V y‖ ≤ Cvec * ‖x - y‖ ^ α := by
    have h := exists_holder_representative_of_campanato_bound_constants hR hα hα1
      (fun _ : Fin m => Ccamp) (fun _ => hCcamp) (fun j => hcomp i j)
    simpa only [Cvec, H] using h
  choose V hV using hrep
  have hVae (i : ι) : V i =ᵐ[volume.restrict (Metric.ball a R)] F i := (hV i).1
  have hVh (i : ι) : ∀ x ∈ Metric.ball a (R / 2), ∀ y ∈ Metric.ball a (R / 2),
      ‖V i x - V i y‖ ≤ Cvec * ‖x - y‖ ^ α := (hV i).2
  intro i x hx y hy
  have hhalf : Metric.ball a (R / 2) ⊆ Metric.ball a R :=
    Metric.ball_subset_ball (by linarith)
  have hG_eq : EqOn (V i) (G i) (Metric.ball a (R / 2)) := by
    have hVG : V i =ᵐ[volume.restrict (Metric.ball a R)] G i :=
      (hVae i).trans (hGF i).symm
    have hVc : ContinuousOn (V i) (Metric.ball a (R / 2)) :=
      DifferentialGeometry.Topology.MetricSpace.continuousOn_of_norm_sub_le_rpow hCvec hα (hVh i)
    exact volume.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hhalf hVG)
      Metric.isOpen_ball hVc (hGc i)
  rw [← hG_eq hx, ← hG_eq hy]
  exact hVh i x hx y hy

theorem exists_holder_bound_of_continuous_weak_gradient_scaled_power_bound
    {ι : Type*} [Fintype ι]
    {z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R α K : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hα1 : α ≤ 1)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (Metric.ball x₀ R))
    (hzc : ContinuousOn z (Metric.ball x₀ R)) (hK : 0 ≤ K)
    (hpower : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∑ i : ι, ∫ x in Metric.ball b.center b.radius, ‖(hz i).weakGrad x‖ ^ 2) ≤
        K * b.radius ^ ((d : ℝ) - 2 + 2 * α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball x₀ (R / 2), ∀ y ∈ Metric.ball x₀ (R / 2),
      ‖z x - z y‖ ≤ C * ‖x - y‖ ^ α := by
  have hcamp (i : ι) : ∃ C : ℝ, DeGiorgi.HasCampanatoBound (fun x => z x i) x₀ R α C := by
    have hsingle (b : DeGiorgi.CampanatoBall x₀ R) :
        (∫ x in Metric.ball b.center b.radius, ‖(hz i).weakGrad x‖ ^ 2) ≤
          K * b.radius ^ ((d : ℝ) - 2 + 2 * α) :=
      (Finset.single_le_sum
        (f := fun k : ι =>
          ∫ x in Metric.ball b.center b.radius, ‖(hz k).weakGrad x‖ ^ 2)
        (fun k _ => integral_nonneg fun x => sq_nonneg _)
        (Finset.mem_univ i)).trans (hpower b)
    obtain ⟨C, _, hC⟩ :=
      campanato_bound_of_scaled_gradient_energy (α := α) (hz i) Subset.rfl hK hsingle
    exact ⟨C, hC⟩
  obtain ⟨v, C, hC, hvae, hholder⟩ :=
    exists_holder_representative_of_campanato_bounds hR hα hα1 hcamp
  have hsub : Metric.ball x₀ (R / 2) ⊆ Metric.ball x₀ R :=
    Metric.ball_subset_ball (by linarith)
  have hvc : ContinuousOn v (Metric.ball x₀ (R / 2)) :=
    DifferentialGeometry.Topology.MetricSpace.continuousOn_of_norm_sub_le_rpow hC hα hholder
  have heq : EqOn v z (Metric.ball x₀ (R / 2)) :=
    volume.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hvae)
      Metric.isOpen_ball hvc (hzc.mono hsub)
  refine ⟨C, hC, ?_⟩
  intro x hx y hy
  rw [← heq hx, ← heq hy]
  exact hholder x hx y hy

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace DifferentialGeometry.Analysis

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem exists_campanato_bound_of_mean_square_decay
    {Ω : Set E} {u : E → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    {x₀ : E} {R α C : ℝ} (hball : Metric.ball x₀ R ⊆ Ω) (hC : 0 ≤ C)
    (henergy : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∫ x in Metric.ball b.center b.radius,
        (u x - ⨍ y in Metric.ball b.center b.radius, u y) ^ 2) ≤
        C * b.radius ^ (2 + 2 * α)) :
    ∃ Ccamp : ℝ, 0 ≤ Ccamp ∧ DeGiorgi.HasCampanatoBound u x₀ R α Ccamp := by
  refine ⟨Real.sqrt (C / volume.real (Metric.ball (0 : E) 1)), Real.sqrt_nonneg _, ?_⟩
  apply Sobolev.Euclidean.campanato_bound_of_scaled_mean_square_decay hu hball hC
  intro b
  have h := henergy b
  have heq : ((2 : ℕ) : ℝ) + 2 * α = 2 + 2 * α := by norm_num
  simpa only [heq] using h

end DifferentialGeometry.Analysis

end

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_holder_representative_of_gradient_excess_bound
    {ι : Type*} [Fintype ι] {G : ι → V → V} {x₀ : V} {R α K : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hα1 : α ≤ 1) (hK : 0 ≤ K)
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict (Metric.ball x₀ R)))
    (hexcess : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∑ i, ∫ x in Metric.ball b.center b.radius,
        ‖G i x - ⨍ y in Metric.ball b.center b.radius, G i y‖ ^ 2) ≤
          K * b.radius ^ (2 + 2 * α)) :
    ∃ (g : ι → V → V) (C : ι → ℝ),
      (∀ i, 0 ≤ C i) ∧
      (∀ i, g i =ᵐ[volume.restrict (Metric.ball x₀ R)] G i) ∧
      (∀ i, ContinuousOn (g i) (Metric.ball x₀ (R / 2))) ∧
      ∀ i, ∀ x ∈ Metric.ball x₀ (R / 2), ∀ y ∈ Metric.ball x₀ (R / 2),
        ‖g i x - g i y‖ ≤ C i * ‖x - y‖ ^ α := by
  have hcamp (i : ι) (j : Fin 2) :
      ∃ C : ℝ, DeGiorgi.HasCampanatoBound (fun x => G i x j) x₀ R α C := by
    have hGij : MemLp (fun x => G i x j) 2 (volume.restrict (Metric.ball x₀ R)) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) j).comp_memLp' (hG i)
    have hsq (b : DeGiorgi.CampanatoBall x₀ R) :
        (∫ x in Metric.ball b.center b.radius,
          (G i x j - ⨍ y in Metric.ball b.center b.radius, G i y j) ^ 2) ≤
            K * b.radius ^ (2 + 2 * α) := by
      let : IsFiniteMeasure (volume.restrict (Metric.ball b.center b.radius)) :=
        isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      have hLp := (hG i).mono_measure (Measure.restrict_mono_set volume b.subset_ball)
      apply (integral_component_sub_average_sq_le_vector_variance hLp j).trans
      apply le_trans _ (hexcess b)
      exact Finset.single_le_sum
        (f := fun k => ∫ x in Metric.ball b.center b.radius,
          ‖G k x - ⨍ y in Metric.ball b.center b.radius, G k y‖ ^ 2)
        (fun k _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ i)
    obtain ⟨C, _, hC⟩ := exists_campanato_bound_of_mean_square_decay hGij Subset.rfl hK hsq
    exact ⟨C, hC⟩
  choose g C hC hae hHolder using fun i =>
    exists_holder_representative_of_component_campanato_bounds hR hα hα1 (hcamp i)
  exact ⟨g, C, hC, hae, fun i => DifferentialGeometry.Topology.MetricSpace.continuousOn_of_norm_sub_le_rpow (hC i) hα (hHolder i),
    hHolder⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_holder_bound_of_continuous_weak_gradient_power_bound
    {z : V → F} {x₀ : V} {R α K : ℝ} (hR : 0 < R) (hα : 0 < α) (hα1 : α ≤ 1)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (Metric.ball x₀ R))
    (hzc : ContinuousOn z (Metric.ball x₀ R)) (hK : 0 ≤ K)
    (hpower : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∑ i : ι, ∫ x in Metric.ball b.center b.radius, ‖(hz i).weakGrad x‖ ^ 2) ≤
        K * b.radius ^ (2 * α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball x₀ (R / 2), ∀ y ∈ Metric.ball x₀ (R / 2),
      ‖z x - z y‖ ≤ C * ‖x - y‖ ^ α := by
  apply exists_holder_bound_of_continuous_weak_gradient_scaled_power_bound (d := 2)
    hR hα hα1 hz hzc hK
  intro b
  have h := hpower b
  have heq : ((2 : ℕ) : ℝ) - 2 + 2 * α = 2 * α := by ring
  simpa only [heq] using h

end DifferentialGeometry.Analysis.Sobolev.Euclidean
