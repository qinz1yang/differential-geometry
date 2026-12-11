module

public import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Wkp.SectionLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

theorem ae_eq_zero_of_tendsto_eLpNorm_of_ae_eq_zero_off
    {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} {Ω C : Set X} (hC : MeasurableSet C)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : ℕ → X → Y} {g : X → Y}
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) p (μ.restrict Ω))
      atTop (𝓝 0))
    (hf : ∀ n, ∀ᵐ x ∂(μ.restrict Ω), x ∉ C → f n x = 0) :
    ∀ᵐ x ∂(μ.restrict Ω), x ∉ C → g x = 0 := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hmeas : TendstoInMeasure (μ.restrict Ω) f atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top hp0 hp_top h
  obtain ⟨ns, -, hns⟩ := hmeas.exists_seq_tendsto_ae
  have hns' : ∀ᵐ x ∂(μ.restrict Ω).restrict Cᶜ,
      Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x)) :=
    hns.filter_mono ae_restrict_le
  have hfall : ∀ᵐ x ∂(μ.restrict Ω).restrict Cᶜ, ∀ i, f (ns i) x = 0 := by
    rw [ae_all_iff]
    intro i
    filter_upwards [(hf (ns i)).filter_mono ae_restrict_le,
      ae_restrict_mem hC.compl] with x hx hxC
    exact hx hxC
  have hzero : ∀ᵐ x ∂(μ.restrict Ω).restrict Cᶜ, g x = 0 := by
    filter_upwards [hns', hfall] with x hx hxall
    have hseq : (fun i => f (ns i) x) = fun _ : ℕ => (0 : Y) := funext hxall
    rw [hseq] at hx
    exact tendsto_nhds_unique hx tendsto_const_nhds
  exact (ae_restrict_iff' hC.compl).1 hzero

end

end


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Tensor

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
theorem secComp_zero_kernel
    (r s : ℕ) (S : RSTensorSection I M r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α)
    (hy_off : y ∉ Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α) :
    secChartComp (I := I) (M := M) r s S α Idx Jdx y = 0 := by
  rw [secComp_apply_mem (I := I) (M := M) r s S α Idx Jdx hy_target]
  have hzero := Approximation.Density.chartPushed_eq_zero_off_chartImagePOUTsupport
    (I := I) (M := M) α
    (secCompRaw (I := I) (M := M) r s S α Idx Jdx)
    hy_target hy_off
  exact hzero

omit [NeZero (Module.finrank ℝ E)] in
theorem secCompLimit_ae_zero
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    secCompLimit (I := I) (M := M) r s k hp u
        h_cauchy α Idx Jdx =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)] 0 := by
  have h_v := secCompLimit_tendsto (I := I) (M := M)
    r s k hp u h_cauchy α Idx Jdx
  have h_eLp : Tendsto
      (fun n => eLpNorm
        (fun y =>
          secChartComp (I := I) (M := M) r s (u n).1 α Idx Jdx y -
            secCompLimit (I := I) (M := M) r s k hp u
              h_cauchy α Idx Jdx y)
        p (volume.restrict (chartTargetEuclid (I := I) (M := M) α)))
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε_pos
    rw [ENNReal.tendsto_atTop_zero] at h_v
    obtain ⟨N, hN⟩ := h_v ε hε_pos
    refine ⟨N, ?_⟩
    intro n hn
    have h_eLp_le_wkp := eLpNorm_iterWeakPartial_le_wkpNorm
      (d := Module.finrank ℝ E) (k := k) p
      (fun y =>
        secChartComp (I := I) (M := M) r s (u n).1 α Idx Jdx y -
          secCompLimit (I := I) (M := M) r s k hp u
            h_cauchy α Idx Jdx y)
      (chartTargetEuclid (I := I) (M := M) α) 0 (Nat.zero_le _) ![]
    rw [iterWeakPartial_zero] at h_eLp_le_wkp
    exact h_eLp_le_wkp.trans (hN n hn)
  have hΩ : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have hC : MeasurableSet (Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α) :=
    (Approximation.Density.chartImagePOUTsupport_isCompact (I := I) (M := M) α).measurableSet
  have hzero : ∀ n, ∀ᵐ y ∂(volume : Measure
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
        (chartTargetEuclid (I := I) (M := M) α),
      y ∉ Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α →
        secChartComp (I := I) (M := M) r s (u n).1 α Idx Jdx y = 0 := by
    intro n
    filter_upwards [ae_restrict_mem hΩ] with y hy hyC
    exact secComp_zero_kernel (I := I) (M := M)
      r s (u n).1 α Idx Jdx hy hyC
  have h := ae_eq_zero_of_tendsto_eLpNorm_of_ae_eq_zero_off hC hp hp_top h_eLp hzero
  have h' : ∀ᵐ x ∂((volume : Measure
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
        (chartTargetEuclid (I := I) (M := M) α)).restrict
          (Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)ᶜ,
      secCompLimit (I := I) (M := M) r s k hp u h_cauchy α Idx Jdx x = 0 :=
    (ae_restrict_iff' hC.compl).2 h
  change ∀ᵐ x ∂(volume : Measure
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α),
      secCompLimit (I := I) (M := M) r s k hp u h_cauchy α Idx Jdx x = 0
  simpa only [Measure.restrict_restrict hC.compl, Set.sdiff_eq, Set.inter_comm] using h'

omit [NeZero (Module.finrank ℝ E)] in
theorem secCompRep_ae
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    secCompRep (I := I) (M := M) r s k hp u
        h_cauchy α Idx Jdx =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      secCompLimit (I := I) (M := M) r s k hp u
        h_cauchy α Idx Jdx := by
  unfold secCompRep
  exact compactRep_ae
    (Approximation.Density.chartImagePOUTsupport_isCompact (I := I) (M := M) α).measurableSet
    (secCompLimit_ae_zero (I := I) (M := M)
      r s k hp hp_top u h_cauchy α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] in
theorem secCompRep_mem
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    MemWkp (d := Module.finrank ℝ E) k p
      (secCompRep (I := I) (M := M) r s k hp u
        h_cauchy α Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) := by
  exact (MemWkp_congr_ae (d := Module.finrank ℝ E) hp
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (secCompRep_ae (I := I) (M := M)
      r s k hp hp_top u h_cauchy α Idx Jdx)).mpr
    (secCompLimit_mem (I := I) (M := M)
      r s k hp u h_cauchy α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] in
theorem secCompRep_tendsto
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Tendsto
      (fun n => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
        (fun y =>
          secChartComp (I := I) (M := M) r s (u n).1 α Idx Jdx y -
            secCompRep (I := I) (M := M) r s k hp u
              h_cauchy α Idx Jdx y)
        (chartTargetEuclid (I := I) (M := M) α))
      atTop (𝓝 0) := by
  have heq :
      (fun n => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
        (fun y =>
          secChartComp (I := I) (M := M) r s (u n).1 α Idx Jdx y -
            secCompRep (I := I) (M := M) r s k hp u
              h_cauchy α Idx Jdx y)
        (chartTargetEuclid (I := I) (M := M) α)) =
      (fun n => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) k p
        (fun y =>
          secChartComp (I := I) (M := M) r s (u n).1 α Idx Jdx y -
            secCompLimit (I := I) (M := M) r s k hp u
              h_cauchy α Idx Jdx y)
        (chartTargetEuclid (I := I) (M := M) α)) := by
    funext n
    exact wkpNorm_congr_ae (d := Module.finrank ℝ E) hp
      (chartTargetEuclid_isOpen (I := I) (M := M) α) (by
        filter_upwards [secCompRep_ae (I := I) (M := M)
          r s k hp hp_top u h_cauchy α Idx Jdx] with y hy
        rw [hy])
  rw [heq]
  exact secCompLimit_tendsto (I := I) (M := M)
    r s k hp u h_cauchy α Idx Jdx

omit [NeZero (Module.finrank ℝ E)] in
theorem secCompRep_support
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tsupport (secCompRep (I := I) (M := M) r s k hp u
      h_cauchy α Idx Jdx) ⊆
      Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α := by
  unfold secCompRep
  exact compactRep_support
    (Approximation.Density.chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed _

end Tensor
end Sobolev
end Analysis
end DifferentialGeometry
