module

public import DifferentialGeometry.Geometry.Bundle.Section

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

end DifferentialGeometry
