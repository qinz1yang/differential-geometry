/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz

universe u v

variable {X : Type u} {Y : Type v}

def IsLipschitz [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∃ K : ℝ≥0, LipschitzWith K f

noncomputable def lipschitzConstant
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (_hf : IsLipschitz f) : ℝ≥0 :=
  sInf {K : ℝ≥0 | LipschitzWith K f}

theorem lipschitzWith_lipschitzConstant
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hf : IsLipschitz f) :
    LipschitzWith (lipschitzConstant hf) f := by
  have ⟨K, hK⟩ := hf
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hxy : dist x y = 0
  · have hzero : dist (f x) (f y) = 0 := by
      apply le_antisymm
      · simpa only [hxy, mul_zero] using hK.dist_le_mul x y
      · exact dist_nonneg
    simp only [hzero, hxy, mul_zero]
    exact le_rfl
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    apply (div_le_iff₀ hpos).mp
    let q : ℝ≥0 := ⟨dist (f x) (f y) / dist x y,
      div_nonneg dist_nonneg dist_nonneg⟩
    have hq : q ≤ lipschitzConstant hf := by
      apply le_csInf
      · exact ⟨K, hK⟩
      · intro L hL
        apply NNReal.coe_le_coe.mp
        exact (div_le_iff₀ hpos).mpr (hL.dist_le_mul x y)
    exact NNReal.coe_le_coe.mpr hq

theorem lipschitzConstant_le_of_lipschitzWith
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} {K : ℝ≥0}
    (hf : LipschitzWith K f) : lipschitzConstant ⟨K, hf⟩ ≤ K := by
  apply csInf_le
  · exact ⟨0, fun _ _ ↦ bot_le⟩
  · exact hf

def mcShaneCone [PseudoMetricSpace X] {A : Set X}
    (f : A → ℝ) (K : ℝ≥0) (a : A) (x : X) : ℝ :=
  f a + K * dist x a

noncomputable def mcShaneExtension [PseudoMetricSpace X] {A : Set X}
    (f : A → ℝ) (K : ℝ≥0) (x : X) : ℝ :=
  ⨅ a : A, mcShaneCone f K a x

theorem mcShaneExtension_eq_iInf [PseudoMetricSpace X] {A : Set X}
    (f : A → ℝ) (K : ℝ≥0) (x : X) :
    mcShaneExtension f K x =
      ⨅ a : A, f a + K * dist x a := by
  simp only [mcShaneExtension, mcShaneCone]

theorem mcShaneExtension_spec [PseudoMetricSpace X]
    {A : Set X} (hA : A.Nonempty) (f : A → ℝ) {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    LipschitzWith K (mcShaneExtension f K) ∧
      ∀ a : A, mcShaneExtension f K a = f a := by
  let _ : Nonempty A := hA.to_subtype
  let a₀ : A := ⟨hA.choose, hA.choose_spec⟩
  have hbdd : ∀ x : X,
      BddBelow (range fun a : A ↦ mcShaneCone f K a x) := by
    intro x
    refine ⟨f a₀ - K * dist x a₀, ?_⟩
    rintro _ ⟨a, rfl⟩
    dsimp only [mcShaneCone]
    rw [sub_le_iff_le_add, add_assoc, ← mul_add, add_comm (dist x a)]
    calc
      f a₀ ≤ f a + K * dist a₀ a := hf.le_add_mul a₀ a
      _ ≤ f a + K * (dist x a₀ + dist x a) := by
        gcongr
        calc
          dist (a₀ : X) (a : X) ≤ dist (a₀ : X) x + dist x (a : X) :=
            dist_triangle _ _ _
          _ = dist x (a₀ : X) + dist x (a : X) := by
            rw [dist_comm (a₀ : X) x]
  have heq : ∀ a : A, mcShaneExtension f K a = f a := by
    intro a
    apply le_antisymm
    · simpa only [mcShaneExtension, mcShaneCone, add_zero,
        Subtype.dist_eq, dist_self, mul_zero] using
        ciInf_le (hbdd a) a
    · apply le_ciInf
      intro b
      change f a ≤ f b + K * dist (a : X) b
      exact hf.le_add_mul a b
  refine ⟨LipschitzWith.of_le_add_mul K fun x y ↦ ?_, heq⟩
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro a
  rw [sub_le_iff_le_add]
  calc
    mcShaneExtension f K x ≤ f a + K * dist x a :=
      ciInf_le (hbdd x) a
    _ ≤ (f a + K * dist y a) + K * dist x y := by
      rw [add_assoc, ← mul_add, add_comm (dist y a)]
      gcongr
      exact dist_triangle _ _ _
    _ = mcShaneCone f K a y + K * dist x y := rfl

theorem lipschitz_extension_real_optimal
    [PseudoMetricSpace X] {A : Set X} (hA : A.Nonempty) (f : A → ℝ)
    (hf : IsLipschitz f) :
    ∃ (F : X → ℝ) (hF : IsLipschitz F),
      (∀ x : A, F x = f x) ∧
        lipschitzConstant hF = lipschitzConstant hf := by
  have hopt := lipschitzWith_lipschitzConstant hf
  obtain ⟨hF, hEq⟩ := mcShaneExtension_spec hA f hopt
  have hFLip : IsLipschitz (mcShaneExtension f (lipschitzConstant hf)) :=
    ⟨lipschitzConstant hf, hF⟩
  refine ⟨mcShaneExtension f (lipschitzConstant hf), hFLip, hEq,
    le_antisymm (lipschitzConstant_le_of_lipschitzWith hF) ?_⟩
  have hFopt := lipschitzWith_lipschitzConstant hFLip
  apply lipschitzConstant_le_of_lipschitzWith
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa only [hEq x, hEq y, Subtype.dist_eq] using
    hFopt.dist_le_mul x.1 y.1

end DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz

theorem LipschitzOnWith.euclideanHausdorffMeasure_image_le
    {X : Type*} {Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set X} {f : X → Y} {K : ℝ≥0} (n : ℕ)
    (hf : LipschitzOnWith K f A) :
    μHE[n] (f '' A) ≤ (K : ℝ≥0∞) ^ n * μHE[n] A := by
  simp_rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  calc
    _ ≤ (Measure.addHaarScalarFactor
          (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] : ℝ≥0∞) *
        ((K : ℝ≥0∞) ^ n * μH[n] A) :=
      by
        gcongr
        simpa only [ENNReal.rpow_natCast] using
          hf.hausdorffMeasure_image_le
            (d := (n : ℝ)) (Nat.cast_nonneg n)
    _ = (K : ℝ≥0∞) ^ n *
        ((Measure.addHaarScalarFactor
          (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] : ℝ≥0∞) *
          μH[n] A) := by ac_rfl

theorem LipschitzOnWith.nullMeasurableSet_image
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set E} {f : E → Y} {K : ℝ≥0}
    (hA : MeasurableSet A)
    (hAfin : μHE[Module.finrank ℝ E] A ≠ ∞)
    (hf : LipschitzOnWith K f A) :
    NullMeasurableSet (f '' A) μHE[Module.finrank ℝ E] := by
  let _ : Measure.Regular (μHE[Module.finrank ℝ E] : Measure E) := by
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    infer_instance
  choose C hCA hCcompact hAC using fun j : ℕ ↦
    hA.exists_isCompact_sdiff_lt
      (μ := (μHE[Module.finrank ℝ E] : Measure E))
      hAfin (show ((j : ℝ≥0∞)⁻¹) ≠ 0 by simp)
  let B : Set Y := ⋃ j, f '' C j
  have hBsub : B ⊆ f '' A := by
    intro y hy
    obtain ⟨j, x, hxC, rfl⟩ := mem_iUnion.mp hy
    exact ⟨x, hCA j hxC, rfl⟩
  have hBmeas : MeasurableSet B := by
    apply MeasurableSet.iUnion
    intro j
    exact (hCcompact j).image_of_continuousOn
      ((hf.mono (hCA j)).continuousOn) |>.measurableSet
  let D : Set E := A \ ⋃ j, C j
  have hDzero : μHE[Module.finrank ℝ E] D = 0 := by
    apply le_antisymm
    · apply ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero
      filter_upwards [] with j
      exact (measure_mono (show D ⊆ A \ C j by
        intro x hx
        exact ⟨hx.1, fun hxC ↦ hx.2 (mem_iUnion.mpr ⟨j, hxC⟩)⟩)).trans (hAC j).le
    · exact bot_le
  have hresSub : f '' A \ B ⊆ f '' D := by
    rintro y ⟨⟨x, hxA, rfl⟩, hxfB⟩
    refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
    intro hxUnion
    obtain ⟨j, hxC⟩ := mem_iUnion.mp hxUnion
    exact hxfB (mem_iUnion.mpr ⟨j, ⟨x, hxC, rfl⟩⟩)
  have himageDzero : μHE[Module.finrank ℝ E] (f '' D) = 0 := by
    apply le_antisymm
    · calc
        μHE[Module.finrank ℝ E] (f '' D) ≤
            (K : ℝ≥0∞) ^ Module.finrank ℝ E *
              μHE[Module.finrank ℝ E] D :=
          (hf.mono inter_subset_left).euclideanHausdorffMeasure_image_le
            (Module.finrank ℝ E)
        _ = 0 := by rw [hDzero, mul_zero]
    · exact bot_le
  have hresZero : μHE[Module.finrank ℝ E] (f '' A \ B) = 0 :=
    measure_mono_null hresSub himageDzero
  rw [← union_sdiff_cancel hBsub]
  exact hBmeas.nullMeasurableSet.union (NullMeasurableSet.of_null hresZero)

section

open Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz

noncomputable def eLipConst {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    (f : α → β) : ℝ≥0∞ :=
  ⨅ (K : ℝ≥0) (_ : LipschitzWith K f), (K : ℝ≥0∞)

theorem eLipConst_eq_lipschitzConstant
    {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] {f : α → β}
    (hf : IsLipschitz f) :
    eLipConst f = (lipschitzConstant hf : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · exact iInf₂_le (lipschitzConstant hf) (lipschitzWith_lipschitzConstant hf)
  · unfold eLipConst
    exact le_iInf fun K ↦ le_iInf fun hK ↦ ENNReal.coe_le_coe.mpr
      (lipschitzConstant_le_of_lipschitzWith hK)

theorem exists_lipschitz_extension_eq_eLipConst
    {X : Type*} [PseudoMetricSpace X] {A : Set X} (hA : A.Nonempty) (f : A → ℝ)
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) :
    ∃ F : X → ℝ, (∃ K : ℝ≥0, LipschitzWith K F) ∧ eLipConst F = eLipConst f ∧
      ∀ a : A, F a = f a := by
  obtain ⟨F, hFLip, hEq, hconst⟩ := lipschitz_extension_real_optimal hA f hf
  refine ⟨F, hFLip, ?_, hEq⟩
  rw [eLipConst_eq_lipschitzConstant hFLip, eLipConst_eq_lipschitzConstant hf, hconst]

end DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz

end
