module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

open scoped ENNReal Pointwise

namespace MeasureTheory

theorem isFundamentalDomain_preimage_of_equivariant
    {Γ X Y : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    {p : X → Y} (hp : Measurable p)
    (hequiv : ∀ (γ : Γ) (x : X), p (γ • x) = γ • p x)
    {D : Set Y} (hD : MeasurableSet D)
    (hrep : ∀ y : Y, ∃! γ : Γ, γ • y ∈ D) :
    IsFundamentalDomain Γ (p ⁻¹' D) μ := by
  apply IsFundamentalDomain.mk' (hD.preimage hp).nullMeasurableSet
  intro x
  simpa only [Set.mem_preimage, hequiv] using hrep (p x)

theorem hasFundamentalDomain_and_covolume_ne_top_of_map_eq_smul
    {Γ X Y : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y]
    [MeasurableSpace X] [MeasurableSpace Y] [Countable Γ]
    [MeasurableConstSMul Γ X] (μ : Measure X) [SMulInvariantMeasure Γ X μ]
    (ν : Measure Y) {p : X → Y} (hp : Measurable p)
    (hequiv : ∀ (γ : Γ) (x : X), p (γ • x) = γ • p x)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (hmap : Measure.map p μ = c • ν)
    {D : Set Y} (hD : MeasurableSet D)
    (hrep : ∀ y : Y, ∃! γ : Γ, γ • y ∈ D) (hfin : ν D ≠ ⊤) :
    HasFundamentalDomain Γ X μ ∧ covolume Γ X μ ≠ ⊤ := by
  have hF := isFundamentalDomain_preimage_of_equivariant μ hp hequiv hD hrep
  refine ⟨hF.hasFundamentalDomain μ, ?_⟩
  rw [hF.covolume_eq_volume μ, ← Measure.map_apply hp hD, hmap,
    Measure.smul_apply]
  exact ENNReal.mul_ne_top hc hfin

end MeasureTheory

open MeasureTheory

namespace DifferentialGeometry.Analysis.Integration.Measure

theorem infinite_of_finite_covolume {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (mu : Measure G) [mu.IsMulLeftInvariant] (hmu : mu Set.univ = ⊤)
    {Gamma : Subgroup G} [hfd : HasFundamentalDomain Gamma G mu]
    (hcov : covolume Gamma G mu ≠ ⊤) : Infinite Gamma := by
  by_contra hinf
  rw [not_infinite_iff_finite] at hinf
  let : Fintype Gamma := Fintype.ofFinite Gamma
  set F := hfd.ExistsIsFundamentalDomain.choose with hFdef
  have hF : IsFundamentalDomain Gamma F mu := hfd.ExistsIsFundamentalDomain.choose_spec
  have hvol : mu F ≠ ⊤ := by
    have hcv : covolume Gamma G mu = mu F := by
      unfold covolume
      rw [dite_eq_left hfd]
    rw [hcv] at hcov
    exact hcov
  have h1 : (Set.univ : Set G) =ᵐ[mu] ⋃ γ : Gamma, γ • F := hF.iUnion_smul_ae_eq.symm
  have hle : mu Set.univ ≤ Fintype.card Gamma • mu F := by
    rw [measure_congr h1]
    calc mu (⋃ γ : Gamma, γ • F) ≤ ∑' γ : Gamma, mu (γ • F) := measure_iUnion_le _
      _ = ∑' γ : Gamma, mu F := tsum_congr fun γ => MeasureTheory.measure_smul mu γ F
      _ = Fintype.card Gamma • mu F := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ]
  have htop : (⊤ : ℝ≥0∞) ≤ Fintype.card Gamma • mu F := hmu ▸ hle
  have hfin : Fintype.card Gamma • mu F ≠ ⊤ := by
    rw [nsmul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hvol
  exact hfin (top_le_iff.mp htop)

end DifferentialGeometry.Analysis.Integration.Measure
