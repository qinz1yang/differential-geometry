module

public import Mathlib.Analysis.Normed.Group.Bounded
public import DifferentialGeometry.Analysis.Integration.Lp.Bilinear
public import DifferentialGeometry.Analysis.Integration.Measure.PartitionDensity
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.CoordinateTransition
public import DifferentialGeometry.Geometry.Coordinates.Chart.CompactTransition
public import DifferentialGeometry.Topology.Homeomorph.SigmaCompact

@[expose] public section

section

section

set_option autoImplicit false

open Set MeasureTheory Metric

namespace MeasureTheory

theorem ae_restrict_of_ae_restrict_closedBall_subset
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    {μ : Measure X} {Ω : Set X} (hΩ : IsOpen Ω) {p : X → Prop}
    (hp : ∀ c : X, ∀ r : ℝ, closedBall c r ⊆ Ω → ∀ᵐ x ∂μ.restrict (ball c r), p x) :
    ∀ᵐ x ∂μ.restrict Ω, p x := by
  classical
  have hr : ∀ c : Ω, ∃ r > 0, closedBall (c : X) r ⊆ Ω := fun c =>
    Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds c.property)
  choose r hrpos hrsub using hr
  let U : Ω → Set X := fun c => ball c (r c)
  have hcover : Ω ⊆ ⋃ c, U c := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrpos _)⟩
  obtain ⟨s, hs, hsc⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover
    U (fun _ => isOpen_ball) hcover
  have hu : ∀ᵐ x ∂μ.restrict (⋃ c ∈ s, U c), p x :=
    (ae_restrict_biUnion_iff U hs p).mpr fun c _ => hp c (r c) (hrsub c)
  exact ae_restrict_of_ae_restrict_of_subset hsc hu

end MeasureTheory

end

end

section

section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Manifold.ChartEnergy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

theorem gradient_energy_ae_eq_on_compact_chart_overlap
    {d m : ℕ} (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : SmoothRiemannianMetric I M)
    (ΦA ΦB : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {K : Set M} (hK : IsCompact K) (hKA : K ⊆ ΦA.target) (hKB : K ⊆ ΦB.target)
    {χA χB : M → ℝ} (hχA : ∀ p ∈ K, χA p = 1) (hχB : ∀ p ∈ K, χB p = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (hA : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χA (v x) • ΦA.symm (v x)) i) Ω)
    (hB : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χB (v x) • ΦB.symm (v x)) i) Ω)
    {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hball : closedBall c r ⊆ Ω) :
    ∀ᵐ x ∂(volume.restrict (ball c r)).restrict (v ⁻¹' K), ∀ j : Fin d,
      DifferentialGeometry.Geometry.pullbackMetricCoefficients g ΦB (ΦB.symm (v x))
        (L.symm (WithLp.toLp 2 (fun i => (hB i).weakGrad x j)))
        (L.symm (WithLp.toLp 2 (fun i => (hB i).weakGrad x j))) =
      DifferentialGeometry.Geometry.pullbackMetricCoefficients g ΦA (ΦA.symm (v x))
        (L.symm (WithLp.toLp 2 (fun i => (hA i).weakGrad x j)))
        (L.symm (WithLp.toLp 2 (fun i => (hA i).weakGrad x j))) := by
  let : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  obtain ⟨R, hR, _, ⟨C, _, hC⟩, htrans⟩ :=
    DifferentialGeometry.Geometry.exists_compactly_supported_chart_transition_pullback_metric L g ΦA ΦB hK hKA hKB
  let PA : M → EuclideanSpace ℝ (Fin m) := fun p => L (χA p • ΦA.symm p)
  let PB : M → EuclideanSpace ℝ (Fin m) := fun p => L (χB p • ΦB.symm p)
  let BA : M → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun p =>
    (DifferentialGeometry.Geometry.pullbackMetricCoefficients g ΦA (ΦA.symm p)).bilinearComp
      L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
  let BB : M → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun p =>
    (DifferentialGeometry.Geometry.pullbackMetricCoefficients g ΦB (ΦB.symm p)).bilinearComp
      L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
  have hvalue : ∀ p ∈ K, R (PA p) = PB p := by
    intro p hp
    simpa only [PA, PB, hχA p hp, hχB p hp, one_smul] using (htrans p hp).1
  have hmetric : ∀ p ∈ K, ∀ z : EuclideanSpace ℝ (Fin m),
      BB p (fderiv ℝ R (PA p) z) (fderiv ℝ R (PA p) z) = BA p z z := by
    intro p hp z
    simpa only [PA, BA, BB, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearEquiv.coe_coe, hχA p hp, one_smul] using (htrans p hp).2 z z
  have h := Analysis.Sobolev.Euclidean.gradient_quadratic_ae_coordinate_transition_on_preimage
    (P := PA) (Q := PB) hΩ hv hK.measurableSet hA hB R
      (hR.of_le (by simp)) hC hvalue BA BB hmetric hball
  simpa only [BA, BB, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe] using h

end DifferentialGeometry.Analysis.Sobolev.Manifold.ChartEnergy

end

end

section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Manifold.ChartEnergy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

theorem gradient_energy_ae_eq_restrict_compact_chart_overlap
    {d m : ℕ} (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : SmoothRiemannianMetric I M)
    (ΦA ΦB : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {K : Set M} (hK : IsCompact K) (hKA : K ⊆ ΦA.target) (hKB : K ⊆ ΦB.target)
    {χA χB : M → ℝ} (hχA : ∀ p ∈ K, χA p = 1) (hχB : ∀ p ∈ K, χB p = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (hA : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χA (v x) • ΦA.symm (v x)) i) Ω)
    (hB : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χB (v x) • ΦB.symm (v x)) i) Ω)
    : ∀ᵐ x ∂(volume.restrict Ω).restrict (v ⁻¹' K), ∀ j : Fin d,
      DifferentialGeometry.Geometry.pullbackMetricCoefficients g ΦB (ΦB.symm (v x))
        (L.symm (WithLp.toLp 2 (fun i => (hB i).weakGrad x j)))
        (L.symm (WithLp.toLp 2 (fun i => (hB i).weakGrad x j))) =
      DifferentialGeometry.Geometry.pullbackMetricCoefficients g ΦA (ΦA.symm (v x))
        (L.symm (WithLp.toLp 2 (fun i => (hA i).weakGrad x j)))
        (L.symm (WithLp.toLp 2 (fun i => (hA i).weakGrad x j))) := by
  rw [← Measure.restrict_comm hΩ.measurableSet]
  apply ae_restrict_of_ae_restrict_closedBall_subset hΩ
  intro c r hball
  rw [Measure.restrict_comm measurableSet_ball]
  exact gradient_energy_ae_eq_on_compact_chart_overlap L g ΦA ΦB hK hKA hKB
    hχA hχB hΩ hv hA hB hball

end DifferentialGeometry.Analysis.Sobolev.Manifold.ChartEnergy

end

end

section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Manifold.ChartEnergy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

theorem gradient_energy_ae_eq_restrict_open_chart_overlap
    {d m : ℕ} (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : SmoothRiemannianMetric I M)
    (ΦA ΦB : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {O : Set M} (hO : IsOpen O) (hOA : O ⊆ ΦA.target) (hOB : O ⊆ ΦB.target)
    {χA χB : M → ℝ} (hχA : ∀ p ∈ O, χA p = 1) (hχB : ∀ p ∈ O, χB p = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (hA : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χA (v x) • ΦA.symm (v x)) i) Ω)
    (hB : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χB (v x) • ΦB.symm (v x)) i) Ω)
    : ∀ᵐ x ∂(volume.restrict Ω).restrict (v ⁻¹' O), ∀ j : Fin d,
      DifferentialGeometry.Geometry.pullbackMetricCoefficients g ΦB (ΦB.symm (v x))
        (L.symm (WithLp.toLp 2 (fun i => (hB i).weakGrad x j)))
        (L.symm (WithLp.toLp 2 (fun i => (hB i).weakGrad x j))) =
      DifferentialGeometry.Geometry.pullbackMetricCoefficients g ΦA (ΦA.symm (v x))
        (L.symm (WithLp.toLp 2 (fun i => (hA i).weakGrad x j)))
        (L.symm (WithLp.toLp 2 (fun i => (hA i).weakGrad x j))) := by
  let : FiniteDimensional ℝ E := L.symm.toLinearEquiv.finiteDimensional
  have hSigma : IsSigmaCompact O :=
    ΦA.toOpenPartialHomeomorph.isSigmaCompact_of_isOpen_subset_target hO hOA
  obtain ⟨K, hK, hcover⟩ := hSigma
  have hsub (n : ℕ) : K n ⊆ O := hcover ▸ subset_iUnion K n
  rw [← hcover, preimage_iUnion]
  apply (ae_restrict_iUnion_iff (fun n => v ⁻¹' K n) _).mpr
  intro n
  exact gradient_energy_ae_eq_restrict_compact_chart_overlap L g ΦA ΦB
    (hK n) ((hsub n).trans hOA) ((hsub n).trans hOB)
    (fun p hp => hχA p (hsub n hp)) (fun p hp => hχB p (hsub n hp))
    hΩ hv hA hB

end DifferentialGeometry.Analysis.Sobolev.Manifold.ChartEnergy

end

end

end

section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Manifold.ChartEnergy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def weakChartEnergyDensity {d m : ℕ} (g : SmoothRiemannianMetric I M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : M → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (v : EuclideanSpace ℝ (Fin d) → M)
    (h : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ (v x) • Φ.symm (v x)) k) Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin d, DifferentialGeometry.Geometry.pullbackMetricCoefficients g Φ (Φ.symm (v x))
    (L.symm (WithLp.toLp 2 (fun k => (h k).weakGrad x j)))
    (L.symm (WithLp.toLp 2 (fun k => (h k).weakGrad x j)))

theorem weakChartEnergyDensity_nonneg {d m : ℕ} (g : SmoothRiemannianMetric I M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : M → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (v : EuclideanSpace ℝ (Fin d) → M)
    (h : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ (v x) • Φ.symm (v x)) k) Ω)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ weakChartEnergyDensity g L Φ χ v h x := by
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
  apply Finset.sum_nonneg
  intro j _
  exact (DifferentialGeometry.Geometry.pullbackMetricCoefficients_isPosSemidef g Φ (Φ.symm (v x))).isNonneg.nonneg _

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

theorem weakChartEnergyDensity_ae_eq_on_open_overlap
    {d m : ℕ} (g : SmoothRiemannianMetric I M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (ΦA ΦB : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {O : Set M} (hO : IsOpen O) (hOA : O ⊆ ΦA.target) (hOB : O ⊆ ΦB.target)
    {χA χB : M → ℝ} (hχA : ∀ p ∈ O, χA p = 1) (hχB : ∀ p ∈ O, χB p = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (hA : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χA (v x) • ΦA.symm (v x)) k) Ω)
    (hB : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χB (v x) • ΦB.symm (v x)) k) Ω) :
    weakChartEnergyDensity g L ΦA χA v hA =ᵐ[(volume.restrict Ω).restrict (v ⁻¹' O)]
      weakChartEnergyDensity g L ΦB χB v hB := by
  have h := gradient_energy_ae_eq_restrict_open_chart_overlap L g ΦA ΦB
    hO hOA hOB hχA hχB hΩ hv hA hB
  filter_upwards [h] with x hx
  unfold weakChartEnergyDensity
  congr 1
  exact Finset.sum_congr rfl (fun j _ => (hx j).symm)

end DifferentialGeometry.Analysis.Sobolev.Manifold.ChartEnergy

end

end

section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Manifold.ChartEnergy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

theorem weighted_chart_energy_density_nonneg_integrable
    {d m : ℕ} (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (χ ρ : M → ℝ) (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hρsupport : tsupport ρ ⊆ Φ.target) (hρnonneg : ∀ p, 0 ≤ ρ p)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → M}
    (hv : AEMeasurable v (volume.restrict Ω))
    (hw : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ (v x) • Φ.symm (v x)) k) Ω) :
    let G (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :=
      WithLp.toLp 2 (fun k => (hw k).weakGrad x j)
    let B (p : M) : EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      (ρ p • DifferentialGeometry.Geometry.pullbackMetricCoefficients g Φ (Φ.symm p)).bilinearComp
        L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
    let e (x : EuclideanSpace ℝ (Fin d)) := (1 / 2 : ℝ) * ∑ j : Fin d,
      B (v x) (G j x) (G j x)
    (∀ x, 0 ≤ e x) ∧
      (∀ j : Fin d, Integrable (fun x => B (v x) (G j x) (G j x)) (volume.restrict Ω)) ∧
      Integrable e (volume.restrict Ω) ∧
      (∫ x in Ω, e x) = (1 / 2 : ℝ) * ∑ j : Fin d, ∫ x in Ω,
        B (v x) (G j x) (G j x) := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let G (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun k => (hw k).weakGrad x j)
  let Q (p : M) : E →L[ℝ] E →L[ℝ] ℝ :=
    ρ p • DifferentialGeometry.Geometry.pullbackMetricCoefficients g Φ (Φ.symm p)
  let B (p : M) : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    (Q p).bilinearComp L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
  let e (x : EuclideanSpace ℝ (Fin d)) := (1 / 2 : ℝ) * ∑ j : Fin d,
    B (v x) (G j x) (G j x)
  have hQOn : ContinuousOn (fun p => DifferentialGeometry.Geometry.pullbackMetricCoefficients g Φ (Φ.symm p)) Φ.target :=
    ((DifferentialGeometry.Geometry.contDiffOn_pullback_metric_coefficients g Φ.open_source
      Φ.contMDiffOn_toFun).contMDiffOn.comp Φ.contMDiffOn_invFun
        (fun p hp => Φ.toOpenPartialHomeomorph.map_target hp)).continuousOn
  have hQ : Continuous Q := by
    refine continuous_of_tsupport fun p hp => ?_
    have hpTarget : p ∈ Φ.target := hρsupport (tsupport_smul_subset_left ρ
      (fun p => DifferentialGeometry.Geometry.pullbackMetricCoefficients g Φ (Φ.symm p)) hp)
    exact hρ.continuousAt.smul (hQOn.continuousAt (Φ.open_target.mem_nhds hpTarget))
  have hQc : HasCompactSupport Q := hρc.mono (Function.support_smul_subset_left ρ
    (fun p => DifferentialGeometry.Geometry.pullbackMetricCoefficients g Φ (Φ.symm p)))
  obtain ⟨C, hC⟩ := hQ.bounded_above_of_compact_support hQc
  have hG (j : Fin d) : MemLp (G j) 2 (volume.restrict Ω) :=
    MemLp.of_eval_piLp fun k => (hw k).weakGrad_component_memLp j
  have hGL (j : Fin d) : MemLp (fun x => L.symm (G j x)) 2 (volume.restrict Ω) :=
    L.symm.toContinuousLinearMap.comp_memLp' (hG j)
  have hQapply (a b : E) : AEStronglyMeasurable (fun x => Q (v x) a b)
      (volume.restrict Ω) :=
    ((hQ.clm_apply continuous_const |>.clm_apply continuous_const).measurable.comp_aemeasurable
      hv).aestronglyMeasurable
  have hcolumn (j : Fin d) : Integrable (fun x => B (v x) (G j x) (G j x))
      (volume.restrict Ω) := by
    exact integrable_bilinear_of_apply_aestronglyMeasurable (fun x => Q (v x)) hQapply
      (Eventually.of_forall fun x => hC (v x)) (hGL j) (hGL j)
  have hnonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ e x := by
    apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    apply Finset.sum_nonneg
    intro j _
    change 0 ≤ ρ (v x) * DifferentialGeometry.Geometry.pullbackMetricCoefficients g Φ (Φ.symm (v x))
      (L.symm (G j x)) (L.symm (G j x))
    exact mul_nonneg (hρnonneg (v x))
      ((DifferentialGeometry.Geometry.pullbackMetricCoefficients_isPosSemidef g Φ (Φ.symm (v x))).isNonneg.nonneg _)
  have he : Integrable e (volume.restrict Ω) :=
    (integrable_finsetSum Finset.univ (fun j _ => hcolumn j)).const_mul (1 / 2 : ℝ)
  refine ⟨hnonneg, hcolumn, he, ?_⟩
  change (∫ x in Ω, (1 / 2 : ℝ) * ∑ j : Fin d, B (v x) (G j x) (G j x)) = _
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hcolumn j)]

end DifferentialGeometry.Analysis.Sobolev.Manifold.ChartEnergy

end

end

section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Sobolev.Manifold.ChartEnergy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]

theorem weakChartEnergyDensity_ae_eq_on_weight_overlap
    {d m : ℕ} (g : SmoothRiemannianMetric I M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (ΦA ΦB : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (χA χB : M → ℝ) (ρ σ : C(M, ℝ))
    (hρ : tsupport ρ ⊆ interior {p | χA p = 1} ∩ ΦA.target)
    (hσ : tsupport σ ⊆ interior {p | χB p = 1} ∩ ΦB.target)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (hA : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χA (v x) • ΦA.symm (v x)) k) Ω)
    (hB : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χB (v x) • ΦB.symm (v x)) k) Ω) :
    ∀ᵐ x ∂volume.restrict Ω, ρ (v x) ≠ 0 → σ (v x) ≠ 0 →
      weakChartEnergyDensity g L ΦA χA v hA x = weakChartEnergyDensity g L ΦB χB v hB x := by
  let O : Set M := Function.support ρ ∩ Function.support σ
  have hO : IsOpen O := (isOpen_ne_fun ρ.continuous continuous_const).inter
    (isOpen_ne_fun σ.continuous continuous_const)
  have ha : ∀ p ∈ O, χA p = 1 := by
    intro p hp
    exact (interior_subset : interior {p : M | χA p = 1} ⊆ _) (hρ (subset_closure hp.1)).1
  have hb : ∀ p ∈ O, χB p = 1 := by
    intro p hp
    exact (interior_subset : interior {p : M | χB p = 1} ⊆ _) (hσ (subset_closure hp.2)).1
  have h := weakChartEnergyDensity_ae_eq_on_open_overlap g L ΦA ΦB hO
    (fun _ hp => (hρ (subset_closure hp.1)).2)
    (fun _ hp => (hσ (subset_closure hp.2)).2) ha hb hΩ hv hA hB
  filter_upwards [ae_imp_of_ae_restrict h] with x hx hρx hσx
  exact hx ⟨hρx, hσx⟩

variable {d m : ℕ} {ι : Type*}

def chartPartitionEnergyDensity
    (g : SmoothRiemannianMetric I M) (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : ι → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : ι → M → ℝ)
    (ρ : PartitionOfUnity ι M univ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : EuclideanSpace ℝ (Fin d) → M)
    (h : ∀ i, ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ i (v x) • (Φ i).symm (v x)) k) Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' i, ρ i (v x) * weakChartEnergyDensity g L (Φ i) (χ i) v (h i) x

theorem chartPartitionEnergyDensity_ae_eq_on_weight_support [Countable ι]
    (g : SmoothRiemannianMetric I M) (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : ι → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : ι → M → ℝ)
    (ρ : PartitionOfUnity ι M univ)
    (hρ : ∀ i, tsupport (ρ i : M → ℝ) ⊆ interior {p | χ i p = 1} ∩ (Φ i).target)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (h : ∀ i, ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ i (v x) • (Φ i).symm (v x)) k) Ω) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ i, ρ i (v x) ≠ 0 →
      chartPartitionEnergyDensity g L Φ χ ρ v h x =
        weakChartEnergyDensity g L (Φ i) (χ i) v (h i) x := by
  exact ρ.tsum_mul_ae_eq_of_compatible v
    (fun i => weakChartEnergyDensity g L (Φ i) (χ i) v (h i))
    (fun i j => weakChartEnergyDensity_ae_eq_on_weight_overlap g L
      (Φ i) (Φ j) (χ i) (χ j) (ρ i) (ρ j) (hρ i) (hρ j) hΩ hv (h i) (h j))

theorem chartPartitionEnergyDensity_ae_eq [Countable ι]
    {κ : Type*} [Countable κ]
    (g : SmoothRiemannianMetric I M) (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : ι → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : ι → M → ℝ)
    (ρ : PartitionOfUnity ι M univ)
    (Ψ : κ → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (η : κ → M → ℝ)
    (σ : PartitionOfUnity κ M univ)
    (hρ : ∀ i, tsupport (ρ i : M → ℝ) ⊆ interior {p | χ i p = 1} ∩ (Φ i).target)
    (hσ : ∀ j, tsupport (σ j : M → ℝ) ⊆ interior {p | η j p = 1} ∩ (Ψ j).target)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (h : ∀ i, ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ i (v x) • (Φ i).symm (v x)) k) Ω)
    (h' : ∀ j, ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (η j (v x) • (Ψ j).symm (v x)) k) Ω) :
    chartPartitionEnergyDensity g L Φ χ ρ v h =ᵐ[volume.restrict Ω]
      chartPartitionEnergyDensity g L Ψ η σ v h' := by
  exact ρ.tsum_mul_ae_eq_of_cross_compatible σ v
    (fun i => weakChartEnergyDensity g L (Φ i) (χ i) v (h i))
    (fun j => weakChartEnergyDensity g L (Ψ j) (η j) v (h' j))
    (fun i j => weakChartEnergyDensity_ae_eq_on_weight_overlap g L
      (Φ i) (Ψ j) (χ i) (η j) (ρ i) (σ j) (hρ i) (hσ j) hΩ hv (h i) (h' j))

omit [T2Space M] in
theorem integrable_weighted_weakChartEnergyDensity
    (g : SmoothRiemannianMetric I M) (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : M → ℝ) (ρ : C(M, ℝ))
    (hρc : HasCompactSupport (ρ : M → ℝ)) (hρ : tsupport ρ ⊆ Φ.target)
    (hρ0 : ∀ p, 0 ≤ ρ p)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (h : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ (v x) • Φ.symm (v x)) k) Ω) :
    Integrable (fun x => ρ (v x) * weakChartEnergyDensity g L Φ χ v h x)
      (volume.restrict Ω) := by
  have hi := (weighted_chart_energy_density_nonneg_integrable
    g Φ L χ ρ ρ.continuous hρc hρ hρ0 hv h).2.2.1
  convert hi using 1
  funext x
  simp only [weakChartEnergyDensity, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe, smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

omit [T2Space M] in
theorem integrable_chartPartitionEnergyDensity [Countable ι]
    (g : SmoothRiemannianMetric I M) (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : ι → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : ι → M → ℝ)
    (ρ : PartitionOfUnity ι M univ)
    (hρc : ∀ i, HasCompactSupport (ρ i : M → ℝ))
    (hρ : ∀ i, tsupport (ρ i : M → ℝ) ⊆ (Φ i).target)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → M} (hv : AEMeasurable v (volume.restrict Ω))
    (h : ∀ i, ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ i (v x) • (Φ i).symm (v x)) k) Ω)
    (hs : Summable (fun i => ∫ x in Ω,
      ρ i (v x) * weakChartEnergyDensity g L (Φ i) (χ i) v (h i) x)) :
    Integrable (chartPartitionEnergyDensity g L Φ χ ρ v h) (volume.restrict Ω) ∧
      (∫ x in Ω, chartPartitionEnergyDensity g L Φ χ ρ v h x) =
        ∑' i, ∫ x in Ω, ρ i (v x) * weakChartEnergyDensity g L (Φ i) (χ i) v (h i) x := by
  let f : ι → EuclideanSpace ℝ (Fin d) → ℝ := fun i x =>
    ρ i (v x) * weakChartEnergyDensity g L (Φ i) (χ i) v (h i) x
  have hfi (i : ι) : Integrable (f i) (volume.restrict Ω) :=
    integrable_weighted_weakChartEnergyDensity g L (Φ i) (χ i) (ρ i)
      (hρc i) (hρ i) (ρ.nonneg i) hv (h i)
  have hf0 (i : ι) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ f i x :=
    mul_nonneg (ρ.nonneg i _) (weakChartEnergyDensity_nonneg g L (Φ i) (χ i) v (h i) x)
  have hsum : Summable (fun i => ∫ x in Ω, ‖f i x‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 _ _)] using hs
  exact ⟨integrable_tsum_of_summable_integral_norm f hfi hsum,
    (integral_tsum_of_summable_integral_norm hfi hsum).symm⟩

end DifferentialGeometry.Analysis.Sobolev.Manifold.ChartEnergy

end

end
