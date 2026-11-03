module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.ContinuousOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace MeasureTheory

theorem exists_continuousOn_ae_eq_of_isLindelof
    {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (μ : Measure X) [μ.IsOpenPosMeasure] {Ω : Set X} {w : X → Y}
    (hΩ : IsLindelof Ω)
    (hloc : ∀ x ∈ Ω, ∃ (U : Set X) (f : X → Y),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ ContinuousOn f U ∧ f =ᵐ[μ.restrict U] w) :
    ∃ v : X → Y, ContinuousOn v Ω ∧ v =ᵐ[μ.restrict Ω] w := by
  classical
  choose U f hU hxU hsub hcont hae using (fun x : Ω => hloc x x.property)
  let v : X → Y := fun x => if hx : x ∈ Ω then f ⟨x, hx⟩ x else w x
  have hoverlap (i j : Ω) : EqOn (f i) (f j) (U i ∩ U j) := by
    apply μ.eqOn_open_of_ae_eq _ ((hU i).inter (hU j))
      ((hcont i).mono inter_subset_left) ((hcont j).mono inter_subset_right)
    have hi : f i =ᵐ[μ.restrict (U i ∩ U j)] w :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae i)
    have hj : f j =ᵐ[μ.restrict (U i ∩ U j)] w :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae j)
    exact hi.trans hj.symm
  have hvlocal (i : Ω) : EqOn v (f i) (U i) := by
    intro x hx
    have hxΩ := hsub i hx
    dsimp only [v]
    rw [dite_eq_left hxΩ]
    exact hoverlap ⟨x, hxΩ⟩ i ⟨hxU ⟨x, hxΩ⟩, hx⟩
  have hvc : ContinuousOn v Ω := by
    apply continuousOn_of_locally_continuousOn
    intro x hx
    let i : Ω := ⟨x, hx⟩
    refine ⟨U i, hU i, hxU i, ?_⟩
    exact ((hcont i).congr (hvlocal i)).mono inter_subset_right
  have hcover : (⋃ i : Ω, U i) = Ω := by
    apply Subset.antisymm
    · exact iUnion_subset hsub
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨T, hT, hTcover⟩ := hΩ.elim_countable_subcover U hU (by rw [hcover])
  have hTU : (⋃ i ∈ T, U i) = Ω := hTcover.antisymm'
    (iUnion₂_subset fun i _ => hsub i)
  have hvae : v =ᵐ[μ.restrict (⋃ i ∈ T, U i)] w := by
    apply (ae_restrict_biUnion_iff U hT _).mpr
    intro i hi
    filter_upwards [hae i, ae_restrict_mem (hU i).measurableSet] with x hx hxU'
    exact (hvlocal i hxU').trans hx
  rw [hTU] at hvae
  exact ⟨v, hvc, hvae⟩

theorem exists_continuousOn_ae_eq_of_locally_continuousOn_ae_eq
    {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (μ : Measure X) [μ.IsOpenPosMeasure] {Ω : Set X} {w : X → Y}
    (hloc : ∀ x ∈ Ω, ∃ (U : Set X) (f : X → Y),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ ContinuousOn f U ∧ f =ᵐ[μ.restrict U] w) :
    ∃ v : X → Y, ContinuousOn v Ω ∧ v =ᵐ[μ.restrict Ω] w :=
  exists_continuousOn_ae_eq_of_isLindelof μ (HereditarilyLindelofSpace.isLindelof Ω) hloc

theorem ContinuousOn.norm_le_of_ae_le_Icc
    {X : Type*} [SeminormedAddCommGroup X] {w : ℝ → X} {a b C : ℝ}
    (hab : a ≠ b) (hw : ContinuousOn w (Icc a b))
    (h : ∀ᵐ t ∂(volume.restrict (Icc a b)), ‖w t‖ ≤ C) :
    ∀ t ∈ Icc a b, ‖w t‖ ≤ C := by
  intro t ht
  have hnorm : ContinuousOn (fun s => ‖w s‖) (Icc a b) :=
    continuous_norm.comp_continuousOn hw
  have hmin_cont : ContinuousOn (fun s => min ‖w s‖ C) (Icc a b) :=
    hnorm.inf continuousOn_const
  have hmin : (fun s => min ‖w s‖ C) =ᵐ[volume.restrict (Icc a b)] fun s => ‖w s‖ := by
    filter_upwards [h] with s hs using min_eq_left hs
  exact min_eq_left_iff.mp
    (MeasureTheory.Measure.eqOn_Icc_of_ae_eq (μ := (volume : Measure ℝ)) hab hmin
      hmin_cont hnorm ht)

theorem ContinuousOn.mapsTo_of_ae_mem_closed
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] (μ : Measure X) [μ.IsOpenPosMeasure]
    {Ω : Set X} (hΩ : IsOpen Ω) {K : Set Y} (hK : IsClosed K) {f : X → Y}
    (hf : ContinuousOn f Ω) (hmem : ∀ᵐ x ∂μ.restrict Ω, f x ∈ K) : MapsTo f Ω K := by
  have hopen : IsOpen (Ω ∩ f ⁻¹' Kᶜ) := hf.isOpen_inter_preimage hΩ hK.isOpen_compl
  have hzero : μ (Ω ∩ f ⁻¹' Kᶜ) = 0 := by
    have h := (ae_restrict_iff' hΩ.measurableSet).mp hmem
    rw [ae_iff] at h
    have heq : Ω ∩ f ⁻¹' Kᶜ = {x | ¬ (x ∈ Ω → f x ∈ K)} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_ofPred_eq, Classical.not_imp]
    rw [heq]
    exact h
  have hempty := hopen.eq_empty_of_measure_zero hzero
  intro x hx
  by_contra hxK
  have : x ∈ Ω ∩ f ⁻¹' Kᶜ := ⟨hx, hxK⟩
  rw [hempty] at this
  exact this

end MeasureTheory
