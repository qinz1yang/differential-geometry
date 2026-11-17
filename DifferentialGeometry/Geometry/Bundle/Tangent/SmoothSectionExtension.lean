module

public import DifferentialGeometry.Geometry.Bundle.Section
public import DifferentialGeometry.Analysis.Calculus.SmoothGluing
public import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartSection

@[expose] public section

noncomputable section

open Bundle Filter Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem exists_contMDiff_tangentField_eq (q : M) (v : TangentSpace I q) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x => TotalSpace.mk' E (E := fun y : M => TangentSpace I y) x (V x)) ∧
      V q = v := by
  classical
  let e := trivializationAt E (TangentSpace I) q
  let c : E := (e ⟨q, v⟩).2
  have he : q ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) q
  have hloc : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun x : M => e.symm x c)) e.baseSet := by
    refine (e.contMDiffOn_section_baseSet_iff).mpr ?_
    refine (contMDiffOn_const (c := c)).congr ?_
    intro x hx
    have h := e.apply_mk_symm hx c
    simpa using congrArg Prod.snd h
  obtain ⟨s', hs'⟩ := _root_.exists_contMDiffSection_eqOn_nhd
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) (ι := Unit)
    (s := fun _ x => e.symm x c) (fun _ => hloc) e.open_baseSet he
  refine ⟨fun x => s' Unit.unit x, (s' Unit.unit).contMDiff, ?_⟩
  calc
    s' Unit.unit q = e.symm q c := hs'.self_of_nhds Unit.unit
    _ = v := e.symm_apply_apply_mk he v

theorem exists_contMDiff_vectorFieldAlong_zero_endpoints
    (gamma : ℝ → M)
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma)
    (a c b : ℝ) (hac : c ≠ a) (hbc : c ≠ b)
    (P : TangentSpace I (gamma c)) (k : ℝ) :
    ∃ W : ℝ → E,
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun s : ℝ =>
          (TotalSpace.mk' E (E := fun y : M => TangentSpace I y)
            (gamma s) (W s) : TangentBundle I M)) ∧
      W a = 0 ∧ W b = 0 ∧ W c = k • P := by
  obtain ⟨X, hX, hXc⟩ := exists_contMDiff_tangentField_eq (I := I) (gamma c) P
  let χ : ℝ → ℝ := fun s => ((s - a) * (b - s)) / ((c - a) * (b - c))
  let W : ℝ → E := fun s => (k * χ s) • X (gamma s)
  have hden : (c - a) * (b - c) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr (Ne.symm hbc))
  have hχ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ χ := by
    exact ((contMDiff_id.sub contMDiff_const).mul
      (contMDiff_const.sub contMDiff_id)).div_const _
  have hXalong : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s : ℝ =>
        (TotalSpace.mk' E (E := fun y : M => TangentSpace I y)
          (gamma s) (X (gamma s)) : TangentBundle I M)) :=
    hX.comp hgamma
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => k * χ s) :=
    contMDiff_const.mul hχ
  have hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s : ℝ =>
        (TotalSpace.mk' E (E := fun y : M => TangentSpace I y)
          (gamma s) (W s) : TangentBundle I M)) :=
    hf.smul_bundle (IB := I) (V := TangentSpace I) (F := E) (b := gamma) hXalong
  have hχa : χ a = 0 := by simp [χ]
  have hχb : χ b = 0 := by simp [χ]
  have hχc : χ c = 1 := by
    simp only [χ]
    field_simp [hden]
  refine ⟨W, hW, ?_, ?_, ?_⟩
  · change (k * χ a) • X (gamma a) = 0
    rw [hχa, mul_zero, zero_smul]
  · change (k * χ b) • X (gamma b) = 0
    rw [hχb, mul_zero, zero_smul]
  · change (k * χ c) • X (gamma c) = k • P
    rw [hχc, mul_one, hXc]


namespace Geometry.Bundle

open DifferentialGeometry.Geometry.Connection

omit [FiniteDimensional ℝ E] in
theorem contMDiff_tangentSection_of_contDiff {X : ℝ → E → E}
    (hX : ContDiff ℝ ∞ (fun q : ℝ × E => X q.1 q.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × E => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle 𝓘(ℝ, E) E)) := by
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × E => X q.1 q.2) := by
    rw [← modelWithCornersSelf_prod (𝕜 := ℝ) (E := ℝ) (F := E),
      chartedSpaceSelf_prod (H := ℝ) (H' := E)]
    exact hX.contMDiff
  intro q
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨?_, ?_⟩
  · exact (contMDiffAt_snd :
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun q : ℝ × E => q.2) q)
  · refine hg.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards with y
    rw [trivializationAt_model_space_apply]

theorem exists_contMDiff_tangentSection_eqOn_of_localCover {ι : Type*} {K : Set (ℝ × E)}
    (hK : IsCompact K) (s : Finset ι) (U : ι → Set (ℝ × E)) (hUo : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i ∈ s, U i) {g : ι → ℝ × E → E}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (U i))
    (hcons : ∀ i ∈ s, ∀ j ∈ s, ∀ q ∈ (K ∩ U i) ∩ U j, g i q = g j q) :
    ∃ G : ℝ × E → E,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × E =>
          (TotalSpace.mk' E q.2 (G q) : TangentBundle 𝓘(ℝ, E) E)) ∧
      ∀ i ∈ s, ∀ q ∈ K ∩ U i, G q = g i q := by
  obtain ⟨G, hG, hGeq⟩ := DifferentialGeometry.Analysis.exists_contDiff_eqOn_of_localCover
    (X := ℝ × E) (Y := E) (K := K) (s := s) (U := U) hK hUo hcover hg hcons
  exact ⟨G, contMDiff_tangentSection_of_contDiff (X := fun t p => G (t, p))
    (by simpa using hG), hGeq⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem contMDiff_assembledLoopFamilySection {ι : Type*} [Fintype ι]
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ).prod I) (ℝ × M) univ)
    {U : ι → Set (ℝ × M)} (hUo : ∀ i, IsOpen (U i)) (hsub : ρ.IsSubordinate U)
    (Y : ι → ℝ → (p : M) → TangentSpace I p)
    (hY : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y i q.1 q.2) : TangentBundle I M)) (U i)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (TotalSpace.mk' E q.2 (∑ i, ρ i q • Y i q.1 q.2) : TangentBundle I M)) := by
  classical
  intro q₀
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd, ?_⟩
  set x₀ : M := q₀.2 with hx₀
  set e := trivializationAt E (TangentSpace I) x₀ with he
  set g : ι → ℝ × M → E := fun i q => e.continuousLinearMapAt ℝ q.2 (Y i q.1 q.2) with hg
  have hsummand : ∀ i, q₀ ∈ tsupport (fun q : ℝ × M => ρ i q) →
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (g i) q₀ := by
    intro i hi
    have hq₀U : q₀ ∈ U i := hsub i hi
    have hbase : x₀ ∈ e.baseSet := by
      rw [he, TangentBundle.trivializationAt_baseSet]
      exact mem_chart_source H x₀
    have hYat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y i q.1 q.2) : TangentBundle I M)) q₀ :=
      (hY i q₀ hq₀U).contMDiffAt ((hUo i).mem_nhds hq₀U)
    have hYat' : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
        (fun q : ℝ × M => (e (TotalSpace.mk' E q.2 (Y i q.1 q.2))).2) q₀ := by
      have hsrc : (TotalSpace.mk' E q₀.2 (Y i q₀.1 q₀.2) : TangentBundle I M) ∈
          e.source := by
        rw [Trivialization.mem_source]; exact hbase
      exact ((e.contMDiffAt_iff (n := ∞) (IM := 𝓘(ℝ, ℝ).prod I) (IB := I)
        (f := fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y i q.1 q.2) : TangentBundle I M))
        hsrc).mp hYat).2
    refine hYat'.congr_of_eventuallyEq ?_
    have hpre : (fun q : ℝ × M => q.2) ⁻¹' e.baseSet ∈ 𝓝 q₀ :=
      continuous_snd.continuousAt (e.open_baseSet.mem_nhds hbase)
    filter_upwards [hpre] with q hq
    show g i q = (e (TotalSpace.mk' E q.2 (Y i q.1 q.2))).2
    rw [← chartE_section_repr_eq_trivialization_snd (I := I) x₀ (Y i q.1) hq]
    rfl
  have hfib_eq : (fun q : ℝ × M =>
      (e (TotalSpace.mk' E q.2 (∑ i, ρ i q • Y i q.1 q.2))).2)
      =ᶠ[𝓝 q₀] (fun q : ℝ × M => ∑ i, ρ i q • g i q) := by
    have hbase : x₀ ∈ e.baseSet := by
      rw [he, TangentBundle.trivializationAt_baseSet]; exact mem_chart_source H x₀
    have hpre : (fun q : ℝ × M => q.2) ⁻¹' e.baseSet ∈ 𝓝 q₀ :=
      continuous_snd.continuousAt (e.open_baseSet.mem_nhds hbase)
    filter_upwards [hpre] with q hq
    have hcl : (e (TotalSpace.mk' E q.2 (∑ i, ρ i q • Y i q.1 q.2))).2
        = e.continuousLinearMapAt ℝ q.2 (∑ i, ρ i q • Y i q.1 q.2) :=
      (chartE_section_repr_eq_trivialization_snd (I := I) x₀
        (fun y => ∑ i, ρ i q • Y i q.1 y) hq).symm
    rw [hcl, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  change ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
    (fun q : ℝ × M => (e (TotalSpace.mk' E q.2 (∑ i, ρ i q • Y i q.1 q.2))).2) q₀
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hfib_eq
  refine ContMDiffAt.sum fun i _ => ?_
  by_cases hi : q₀ ∈ tsupport (fun q : ℝ × M => ρ i q)
  · exact (((ρ i).contMDiff.contMDiffAt).smul (hsummand i hi))
  · exact contMDiffAt_of_notMem (compl_subset_compl.mpr
      (tsupport_smul_subset_left (fun q : ℝ × M => ρ i q) (g i)) hi) ∞

end Geometry.Bundle

end DifferentialGeometry
