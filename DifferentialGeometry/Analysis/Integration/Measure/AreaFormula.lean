module

public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

public section

set_option autoImplicit false

noncomputable section

open Set Function MeasureTheory
open scoped Topology ENNReal
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Analysis.Integration.Measure

private theorem measurableSet_image_of_partialHomeomorph
    {E M : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    (e : OpenPartialHomeomorph E M) {B : Set E}
    (hB : MeasurableSet B) (hBsrc : B ⊆ e.source) :
    MeasurableSet (e '' B) := by
  classical
  rw [e.image_eq_target_inter_inv_preimage hBsrc]
  by_cases hne : e.target.Nonempty
  · obtain ⟨y0, _hy0⟩ := hne
    let g : M → E := e.target.piecewise e.symm (fun _ => e.symm y0)
    have hg : Measurable g :=
      ContinuousOn.measurable_piecewise e.continuousOn_symm
        continuousOn_const e.open_target.measurableSet
    have hpre : MeasurableSet (g ⁻¹' B) := hg hB
    have heq : e.target ∩ e.symm ⁻¹' B = e.target ∩ g ⁻¹' B := by
      ext y
      by_cases hy : y ∈ e.target <;> simp [g, hy]
    rw [heq]
    exact e.open_target.measurableSet.inter hpre
  · have htarget : e.target = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [htarget, Set.empty_inter]
    exact MeasurableSet.empty

private theorem measurableSet_image_of_localHomeomorphOn
    {E M : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M]
    {Phi : E → M} {U : Set E} (hloc : IsLocalHomeomorphOn Phi U)
    {A : Set E} (hA : MeasurableSet A) (hAU : A ⊆ U) :
    MeasurableSet (Phi '' A) := by
  classical
  choose e he hEq using hloc
  let V : E → Set E := fun x =>
    if hx : x ∈ U then (e x hx).source else ∅
  have hVopen : ∀ x, IsOpen (V x) := by
    intro x
    by_cases hx : x ∈ U
    · simpa only [V, dite_eq_left hx] using (e x hx).open_source
    · simp only [V, dite_eq_right hx, isOpen_empty]
  have hxV : ∀ x (hx : x ∈ U), x ∈ V x := by
    intro x hx
    simpa only [V, dite_eq_left hx] using he x hx
  have hVnhds : ∀ x ∈ U, V x ∈ 𝓝[U] x := by
    intro x hx
    exact mem_nhdsWithin_of_mem_nhds ((hVopen x).mem_nhds (hxV x hx))
  obtain ⟨t, htU, htc, hcover⟩ :=
    TopologicalSpace.countable_cover_nhdsWithin hVnhds
  have hcover' : U ⊆ ⋃ x : t, V x := by
    simpa only [Set.biUnion_eq_iUnion] using hcover
  have hcoverA : A ⊆ ⋃ x : t, V x := hAU.trans hcover'
  have hunion : (⋃ x : t, A ∩ V x) = A := by
    rw [← Set.inter_iUnion, Set.inter_eq_left]
    exact hcoverA
  have himage : Phi '' A = ⋃ x : t, Phi '' (A ∩ V x) := by
    calc
      Phi '' A = Phi '' (⋃ x : t, A ∩ V x) :=
        congrArg (fun S => Phi '' S) hunion.symm
      _ = ⋃ x : t, Phi '' (A ∩ V x) := Set.image_iUnion
  rw [himage]
  have h : MeasurableSet (⋃ x ∈ t, Phi '' (A ∩ V x)) := by
    refine MeasurableSet.biUnion htc ?_
    intro x hxt
    have hxU : x ∈ U := htU hxt
    have hVeq : V x = (e x hxU).source := by
      simp only [V, dite_eq_left hxU]
    rw [hEq x hxU]
    exact measurableSet_image_of_partialHomeomorph (e x hxU)
      (hA.inter (hVopen x).measurableSet)
      (by rw [hVeq]; exact inter_subset_right)
  simpa only [Set.iUnion_coe_set] using h

theorem mul_measure_le_lintegral_of_localInj
    {E M : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M]
    (lambda : Measure E) (Phi : E → M) (rho : E → ℝ≥0∞) (mu : Measure M)
    (U : Set E) (S : Set M) (m : ℕ∞)
    (hU : MeasurableSet U) (hS : MeasurableSet S)
    (hloc : IsLocalHomeomorphOn Phi U)
    (harea : ∀ A, A ⊆ U → MeasurableSet A → Set.InjOn Phi A →
      mu (Phi '' A) ≤ ∫⁻ x in A, rho x ∂lambda)
    (hcount : ∀ y ∈ S,
      m ≤ {x : E | x ∈ U ∧ Phi x = y}.encard) :
    m.toENNReal * mu S ≤ ∫⁻ x in U, rho x ∂lambda := by
  classical
  obtain ⟨P, hPmeas, hPdisj, hPcover, hPinj⟩ :=
    exists_measurable_disjoint_injOn_cover hU hloc
  have hPU : ∀ n, P n ⊆ U := by
    intro n
    rw [← hPcover]
    exact Set.subset_iUnion P n
  have hQmeas : ∀ n, MeasurableSet (Phi '' P n) := fun n =>
    measurableSet_image_of_localHomeomorphOn hloc (hPmeas n) (hPU n)
  have hpoint : ∀ y ∈ S,
      m.toENNReal ≤ ∑' n : ℕ, (Phi '' P n).indicator 1 y := by
    intro y hy
    let Fib : Set E := {v : E | v ∈ U ∧ Phi v = y}
    let J : Set ℕ := {n : ℕ | y ∈ Phi '' P n}
    have hvpart : ∀ v : Fib, ∃ n, v.1 ∈ P n := by
      intro v
      have hv : v.1 ∈ ⋃ n, P n := hPcover.symm ▸ v.2.1
      exact Set.mem_iUnion.mp hv
    let idx : Fib → ℕ := fun v => Classical.choose (hvpart v)
    have hidx : ∀ v : Fib, v.1 ∈ P (idx v) := fun v =>
      Classical.choose_spec (hvpart v)
    let emb : Fib ↪ J :=
      { toFun := fun v =>
          ⟨idx v, ⟨v.1, hidx v, v.2.2⟩⟩
        inj' := by
          intro v w hvw
          have hn : idx v = idx w := congrArg Subtype.val hvw
          apply Subtype.ext
          apply hPinj (idx v) (hidx v)
          · simpa only [hn] using hidx w
          · exact v.2.2.trans w.2.2.symm }
    have hcard : m.toENNReal ≤ J.encard.toENNReal :=
      (ENat.toENNReal_mono (hcount y hy)).trans
        (ENat.toENNReal_mono emb.encard_le)
    calc
      m.toENNReal ≤ J.encard.toENNReal := hcard
      _ = ∑' _ : J, (1 : ℝ≥0∞) := (ENNReal.tsum_set_one J).symm
      _ = ∑' n : ℕ, J.indicator 1 n :=
        tsum_subtype J (fun _ : ℕ => (1 : ℝ≥0∞))
      _ = ∑' n : ℕ, (Phi '' P n).indicator 1 y := by
        apply tsum_congr
        intro n
        simp only [J, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  calc
    m.toENNReal * mu S =
        ∫⁻ _y in S, m.toENNReal ∂mu :=
      (setLIntegral_const S m.toENNReal).symm
    _ ≤ ∫⁻ y in S, ∑' n : ℕ,
          (Phi '' P n).indicator (fun _ => (1 : ℝ≥0∞)) y ∂mu :=
      setLIntegral_mono' hS hpoint
    _ ≤ ∫⁻ y, ∑' n : ℕ,
          (Phi '' P n).indicator (fun _ => (1 : ℝ≥0∞)) y ∂mu :=
      setLIntegral_le_lintegral S _
    _ = ∑' n : ℕ,
        ∫⁻ y, (Phi '' P n).indicator (fun _ => (1 : ℝ≥0∞)) y ∂mu := by
      exact lintegral_tsum
        (μ := mu)
        (f := fun n y =>
          (Phi '' P n).indicator (fun _ => (1 : ℝ≥0∞)) y)
        (fun n => (measurable_const.indicator (hQmeas n)).aemeasurable)
    _ = ∑' n : ℕ, mu (Phi '' P n) := by
      apply tsum_congr
      intro n
      exact lintegral_indicator_one (hQmeas n)
    _ ≤ ∑' n : ℕ, ∫⁻ x in P n, rho x ∂lambda :=
      tsum_le_tsum fun n =>
        harea (P n) (hPU n) (hPmeas n) (hPinj n)
    _ = ∫⁻ x in ⋃ n, P n, rho x ∂lambda :=
      (lintegral_iUnion hPmeas hPdisj _).symm
    _ = ∫⁻ x in U, rho x ∂lambda := by
      rw [hPcover]

end DifferentialGeometry.Analysis.Integration.Measure

end
