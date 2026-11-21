/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.LocalBounds
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section
open Set Filter MeasureTheory Function
open scoped Topology ENNReal CompactlySupported BoundedContinuousFunction

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

namespace Varifold
noncomputable section
variable {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}

def continuousTestFields (W : Set (EuclideanSpace ℝ (Fin N))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N) →ᵇ EuclideanSpace ℝ (Fin N)) where
  carrier := {f | HasCompactSupport f ∧ tsupport f ⊆ W}
  zero_mem' := ⟨HasCompactSupport.zero, by simp⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, ?_⟩
    exact (tsupport_add _ _).trans (union_subset hf.2 hg.2)
  smul_mem' := by
    intro c f hf
    refine ⟨hf.1.smul_left, ?_⟩
    exact (closure_mono (support_const_smul_subset c (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)))).trans hf.2

instance (W : Set (EuclideanSpace ℝ (Fin N))) : NormedAddCommGroup (continuousTestFields W) :=
  (continuousTestFields W).normedAddCommGroup

instance (W : Set (EuclideanSpace ℝ (Fin N))) : NormedSpace ℝ (continuousTestFields W) :=
  (continuousTestFields W).normedSpace

def smoothTestFields (W : Set (EuclideanSpace ℝ (Fin N))) : Submodule ℝ (continuousTestFields W) where
  carrier := {f | ContDiff ℝ 1 (f.1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))}
  zero_mem' := by
    change ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : EuclideanSpace ℝ (Fin N)))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ 1 (f.1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) at hf
    change ContDiff ℝ 1 (g.1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) at hg
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change ContDiff ℝ 1 (f.1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) at hf
    exact hf.const_smul c

instance (W : Set (EuclideanSpace ℝ (Fin N))) : AddCommGroup (smoothTestFields W) :=
  (smoothTestFields W).addCommGroup

def TestVectorField.toContinuousTestField (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) : continuousTestFields U :=
  ⟨(⟨⟨X.toFun, X.contDiff.continuous⟩, X.compactSupport⟩ :
    C_c(EuclideanSpace ℝ (Fin N), EuclideanSpace ℝ (Fin N))).toBoundedContinuousFunction,
      X.compactSupport, X.support_subset⟩

def TestVectorField.toSmoothTestField (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) : smoothTestFields U :=
  ⟨X.toContinuousTestField, X.contDiff⟩

def smoothTestFieldToTest {W : Set (EuclideanSpace ℝ (Fin N))} (hWU : W ⊆ U)
    (f : smoothTestFields W) : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U where
  toFun := f.1.1
  contDiff := f.2
  compactSupport := f.1.2.1
  support_subset := f.1.2.2.trans hWU

theorem dense_smoothTestFields (W : Set (EuclideanSpace ℝ (Fin N))) :
    DenseRange (smoothTestFields W).subtype := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨X, hXs, hXe⟩ := exists_testVectorField_approx
    (U := W) f.1 f.1.continuous f.2.1 f.2.2 (half_pos hε)
  refine ⟨X.toSmoothTestField, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  change dist f.1 X.toContinuousTestField.1 ≤ ε / 2
  rw [dist_eq_norm]
  apply BoundedContinuousFunction.norm_le (half_pos hε).le |>.mpr
  intro x
  change ‖f.1 x - X x‖ ≤ ε / 2
  rw [norm_sub_rev]
  exact (hXe x).le

def smoothFirstVariation (V : Varifold n U) {W : Set (EuclideanSpace ℝ (Fin N))}
    (hWU : W ⊆ U) : smoothTestFields W →ₗ[ℝ] ℝ where
  toFun f := V.firstVariation f.1.1
  map_add' f g := V.firstVariation_add f.2 g.2 f.1.2.1 g.1.2.1
    (f.1.2.2.trans hWU) (g.1.2.2.trans hWU)
  map_smul' c f := V.firstVariation_const_smul c f.2

def localContinuousFirstVariation (V : Varifold n U) {W : Set (EuclideanSpace ℝ (Fin N))}
    (hWU : W ⊆ U) : continuousTestFields W →L[ℝ] ℝ :=
  LinearMap.extendOfNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := smoothTestFields W) (Eₗ := continuousTestFields W) (F := ℝ)
    (V.smoothFirstVariation hWU) (smoothTestFields W).subtype

theorem smoothFirstVariation_norm_bound (V : Varifold n U)
    {W : Set (EuclideanSpace ℝ (Fin N))} (hWU : W ⊆ U)
    (hfin : V.firstVariationNormOn W ≠ ∞) (f : smoothTestFields W) :
    ‖V.smoothFirstVariation hWU f‖ ≤
      (V.firstVariationNormOn W).toReal * ‖(smoothTestFields W).subtype f‖ := by
  have hbound : ∀ X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U, X.unitSupportedIn W →
      |V.firstVariation X| ≤ (V.firstVariationNormOn W).toReal := by
    intro X hX
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (V.le_firstVariationNormOn W X hX)
  exact V.firstVariation_abs_le_of_unit_bound W _ hbound
    (smoothTestFieldToTest hWU f) f.1.2.2 (norm_nonneg f.1)
    (fun x ↦ BoundedContinuousFunction.norm_coe_le_norm f.1.1 x)

theorem continuousTestFields_mono {W Z : Set (EuclideanSpace ℝ (Fin N))} (hWZ : W ⊆ Z) :
    continuousTestFields W ≤ continuousTestFields Z :=
  fun _ hf ↦ ⟨hf.1, hf.2.trans hWZ⟩

def continuousTestFieldInclusion {W Z : Set (EuclideanSpace ℝ (Fin N))} (hWZ : W ⊆ Z) :
    continuousTestFields W →L[ℝ] continuousTestFields Z where
  toLinearMap := Submodule.inclusion (continuousTestFields_mono hWZ)
  cont := continuous_subtype_val.subtype_mk _

theorem firstVariationNormOn_mono (V : Varifold n U)
    {W Z : Set (EuclideanSpace ℝ (Fin N))} (hWZ : W ⊆ Z) :
    V.firstVariationNormOn W ≤ V.firstVariationNormOn Z := by
  classical
  unfold firstVariationNormOn
  refine iSup_le fun X ↦ ?_
  split_ifs with hX
  · apply le_iSup_of_le X
    rw [ite_eq_left ⟨hX.1.trans hWZ, hX.2⟩]
  · exact zero_le

theorem localContinuousFirstVariation_inclusion (V : Varifold n U)
    {W Z : Set (EuclideanSpace ℝ (Fin N))} (hWZ : W ⊆ Z) (hZU : Z ⊆ U)
    (hfin : V.firstVariationNormOn Z ≠ ∞) (f : continuousTestFields W) :
    V.localContinuousFirstVariation hZU (continuousTestFieldInclusion hWZ f) =
      V.localContinuousFirstVariation (hWZ.trans hZU) f := by
  have hWfin : V.firstVariationNormOn W ≠ ∞ :=
    ne_top_of_le_ne_top hfin (V.firstVariationNormOn_mono hWZ)
  have heq :
      (V.localContinuousFirstVariation hZU).comp (continuousTestFieldInclusion hWZ) =
        V.localContinuousFirstVariation (hWZ.trans hZU) := by
    apply DFunLike.ext'
    apply (dense_smoothTestFields W).equalizer
      ((V.localContinuousFirstVariation hZU).comp (continuousTestFieldInclusion hWZ)).continuous
      (V.localContinuousFirstVariation (hWZ.trans hZU)).continuous
    funext g
    let gZ : smoothTestFields Z := ⟨continuousTestFieldInclusion hWZ g.1, g.2⟩
    change V.localContinuousFirstVariation hZU gZ.1 =
      V.localContinuousFirstVariation (hWZ.trans hZU) g.1
    rw [show V.localContinuousFirstVariation hZU gZ.1 = V.firstVariation gZ.1.1 from
        LinearMap.extendOfNorm_eq (dense_smoothTestFields Z)
          ⟨_, V.smoothFirstVariation_norm_bound hZU hfin⟩ gZ,
      show V.localContinuousFirstVariation (hWZ.trans hZU) g.1 = V.firstVariation g.1.1 from
        LinearMap.extendOfNorm_eq (dense_smoothTestFields W)
          ⟨_, V.smoothFirstVariation_norm_bound (hWZ.trans hZU) hWfin⟩ g]
    rfl
  exact DFunLike.congr_fun heq f

theorem hasLocallyBoundedFirstVariation.finite_on_compact
    {V : Varifold n U} (hV : V.hasLocallyBoundedFirstVariation)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKU : K ⊆ U) :
    V.firstVariationNormOn K ≠ ∞ := by
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK V.isOpen_domain hKU
  exact ne_top_of_le_ne_top (hV W hWo ⟨hWc, hWU⟩)
    (V.firstVariationNormOn_mono hKW)

def continuousFirstVariationValue (V : Varifold n U) (f : continuousTestFields U) : ℝ :=
  V.localContinuousFirstVariation f.2.2 ⟨f.1, f.2.1, subset_rfl⟩

theorem continuousFirstVariationValue_eq_local (V : Varifold n U)
    {W : Set (EuclideanSpace ℝ (Fin N))} (hWU : W ⊆ U)
    (hfin : V.firstVariationNormOn W ≠ ∞) (f : continuousTestFields U)
    (hfW : tsupport f.1 ⊆ W) :
    V.continuousFirstVariationValue f =
      V.localContinuousFirstVariation hWU ⟨f.1, f.2.1, hfW⟩ := by
  exact (V.localContinuousFirstVariation_inclusion hfW hWU hfin
    ⟨f.1, f.2.1, subset_rfl⟩).symm

def continuousFirstVariation (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) : continuousTestFields U →ₗ[ℝ] ℝ where
  toFun := V.continuousFirstVariationValue
  map_add' f g := by
    let K := tsupport f.1 ∪ tsupport g.1
    have hKU : K ⊆ U := union_subset f.2.2 g.2.2
    have hKfin := hV.finite_on_compact (f.2.1.union g.2.1) hKU
    have hfK : tsupport f.1 ⊆ K := subset_union_left
    have hgK : tsupport g.1 ⊆ K := subset_union_right
    have hfgK : tsupport (f + g).1 ⊆ K := tsupport_add f.1 g.1
    rw [V.continuousFirstVariationValue_eq_local hKU hKfin (f + g) hfgK,
      V.continuousFirstVariationValue_eq_local hKU hKfin f hfK,
      V.continuousFirstVariationValue_eq_local hKU hKfin g hgK]
    exact (V.localContinuousFirstVariation hKU).map_add
      ⟨f.1, f.2.1, hfK⟩ ⟨g.1, g.2.1, hgK⟩
  map_smul' c f := by
    have hKfin := hV.finite_on_compact f.2.1 f.2.2
    have hcf : tsupport (c • f).1 ⊆ tsupport f.1 :=
      closure_mono (support_const_smul_subset c (f.1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)))
    rw [V.continuousFirstVariationValue_eq_local f.2.2 hKfin (c • f) hcf,
      V.continuousFirstVariationValue_eq_local f.2.2 hKfin f subset_rfl]
    exact (V.localContinuousFirstVariation f.2.2).map_smul c
      ⟨f.1, f.2.1, subset_rfl⟩

theorem continuousFirstVariation_eq_test (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) :
    V.continuousFirstVariation hV X.toContinuousTestField = V.firstVariation X := by
  let g : smoothTestFields (tsupport X.toFun) :=
    ⟨⟨X.toContinuousTestField.1, X.compactSupport, subset_rfl⟩, X.contDiff⟩
  exact (show V.localContinuousFirstVariation X.support_subset g.1 = V.firstVariation g.1.1 from
    LinearMap.extendOfNorm_eq (dense_smoothTestFields (tsupport X.toFun))
      ⟨_, V.smoothFirstVariation_norm_bound X.support_subset
        (hV.finite_on_compact X.compactSupport X.support_subset)⟩ g)

theorem continuousFirstVariation_norm_bound (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation)
    {W : Set (EuclideanSpace ℝ (Fin N))} (hWU : W ⊆ U)
    (hfin : V.firstVariationNormOn W ≠ ∞) (f : continuousTestFields U)
    (hfW : tsupport f.1 ⊆ W) :
    ‖V.continuousFirstVariation hV f‖ ≤
      (V.firstVariationNormOn W).toReal * ‖f‖ := by
  change ‖V.continuousFirstVariationValue f‖ ≤ _
  rw [V.continuousFirstVariationValue_eq_local hWU hfin f hfW]
  exact LinearMap.norm_extendOfNorm_apply_le (dense_smoothTestFields W)
    (V.firstVariationNormOn W).toReal (V.smoothFirstVariation_norm_bound hWU hfin)
    ⟨f.1, f.2.1, hfW⟩

private theorem ofReal_abs_firstVariation_le_opNorm (V : Varifold n U)
    {W : Set (EuclideanSpace ℝ (Fin N))} (hWU : W ⊆ U)
    (hfin : V.firstVariationNormOn W ≠ ∞)
    (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) (hX : X.unitSupportedIn W) :
    ENNReal.ofReal |V.firstVariation X| ≤
      ENNReal.ofReal ‖V.localContinuousFirstVariation hWU‖ := by
  let f : smoothTestFields W :=
    ⟨⟨X.toContinuousTestField.1, X.compactSupport, hX.1⟩, X.contDiff⟩
  have hf : ‖f.1‖ ≤ 1 := BoundedContinuousFunction.norm_le zero_le_one |>.mpr hX.2
  have hval : V.localContinuousFirstVariation hWU f.1 = V.firstVariation X := by
    rw [show V.localContinuousFirstVariation hWU f.1 = V.firstVariation f.1.1 from
      LinearMap.extendOfNorm_eq (dense_smoothTestFields W)
        ⟨_, V.smoothFirstVariation_norm_bound hWU hfin⟩ f]
    rfl
  apply ENNReal.ofReal_le_ofReal
  rw [← hval]
  calc |(V.localContinuousFirstVariation hWU) f.1| =
      ‖(V.localContinuousFirstVariation hWU) f.1‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖V.localContinuousFirstVariation hWU‖ * ‖f.1‖ :=
      (V.localContinuousFirstVariation hWU).le_opNorm f.1
    _ ≤ ‖V.localContinuousFirstVariation hWU‖ * 1 := by gcongr
    _ = ‖V.localContinuousFirstVariation hWU‖ := mul_one _

theorem localContinuousFirstVariation_norm_eq (V : Varifold n U)
    {W : Set (EuclideanSpace ℝ (Fin N))} (hWU : W ⊆ U)
    (hfin : V.firstVariationNormOn W ≠ ∞) :
    ENNReal.ofReal ‖V.localContinuousFirstVariation hWU‖ = V.firstVariationNormOn W := by
  classical
  apply le_antisymm
  · rw [← ENNReal.ofReal_toReal hfin]
    apply ENNReal.ofReal_le_ofReal
    exact (V.localContinuousFirstVariation hWU).opNorm_le_bound
      ENNReal.toReal_nonneg (fun f =>
        LinearMap.norm_extendOfNorm_apply_le (dense_smoothTestFields W)
          (V.firstVariationNormOn W).toReal (V.smoothFirstVariation_norm_bound hWU hfin) f)
  · change (⨆ X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U,
      if X.unitSupportedIn W then ENNReal.ofReal |V.firstVariation X| else 0) ≤
        ENNReal.ofReal ‖V.localContinuousFirstVariation hWU‖
    refine iSup_le fun X ↦ ?_
    by_cases hX : X.unitSupportedIn W
    · rw [ite_eq_left hX]
      exact V.ofReal_abs_firstVariation_le_opNorm hWU hfin X hX
    · rw [ite_eq_right hX]
      exact zero_le

theorem continuousFirstVariation_continuous_on_support (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKU : K ⊆ U) :
    Continuous (fun f : continuousTestFields K ↦
      V.continuousFirstVariation hV (continuousTestFieldInclusion hKU f)) := by
  have heq : (fun f : continuousTestFields K ↦
      V.continuousFirstVariation hV (continuousTestFieldInclusion hKU f)) =
      V.localContinuousFirstVariation hKU := by
    funext f
    exact V.continuousFirstVariationValue_eq_local hKU
      (hV.finite_on_compact hK hKU) (continuousTestFieldInclusion hKU f) f.2.2
  rw [heq]
  exact (V.localContinuousFirstVariation hKU).continuous

theorem continuousFirstVariation_unique (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) (L : continuousTestFields U →ₗ[ℝ] ℝ)
    (hLtest : ∀ X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U,
      L X.toContinuousTestField = V.firstVariation X)
    (hLcont : ∀ (K : Set (EuclideanSpace ℝ (Fin N))) (_hK : IsCompact K) (hKU : K ⊆ U),
      Continuous (fun f : continuousTestFields K ↦ L (continuousTestFieldInclusion hKU f))) :
    L = V.continuousFirstVariation hV := by
  ext f
  let K := tsupport f.1
  have hK : IsCompact K := f.2.1
  have hKU : K ⊆ U := f.2.2
  have heq :
      (fun g : continuousTestFields K ↦ L (continuousTestFieldInclusion hKU g)) =
      fun g : continuousTestFields K ↦
        V.continuousFirstVariation hV (continuousTestFieldInclusion hKU g) := by
    apply (dense_smoothTestFields K).equalizer (hLcont K hK hKU)
      (V.continuousFirstVariation_continuous_on_support hV hK hKU)
    funext g
    let X := smoothTestFieldToTest hKU g
    change L X.toContinuousTestField = V.continuousFirstVariation hV X.toContinuousTestField
    rw [hLtest, V.continuousFirstVariation_eq_test hV]
  exact congrFun heq ⟨f.1, f.2.1, subset_rfl⟩

theorem existsUnique_continuousFirstVariation (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    ∃! L : continuousTestFields U →ₗ[ℝ] ℝ,
      (∀ X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U,
        L X.toContinuousTestField = V.firstVariation X) ∧
      (∀ (K : Set (EuclideanSpace ℝ (Fin N))) (_hK : IsCompact K) (hKU : K ⊆ U),
        Continuous (fun f : continuousTestFields K ↦ L (continuousTestFieldInclusion hKU f))) := by
  refine ⟨V.continuousFirstVariation hV, ⟨V.continuousFirstVariation_eq_test hV, ?_⟩, ?_⟩
  · intro K hK hKU
    exact V.continuousFirstVariation_continuous_on_support hV hK hKU
  · intro L hL
    exact V.continuousFirstVariation_unique hV L hL.1 hL.2

def zeroExtendContinuousTestField (hU : IsOpen U) (f : C_c(U, EuclideanSpace ℝ (Fin N))) :
    continuousTestFields U :=
  ⟨(⟨⟨Subtype.val.extend f 0,
      HasCompactSupport.continuous_extend_zero hU f.continuous f.hasCompactSupport⟩,
      f.hasCompactSupport.extend_zero continuous_subtype_val⟩ :
      C_c(EuclideanSpace ℝ (Fin N), EuclideanSpace ℝ (Fin N))).toBoundedContinuousFunction,
    f.hasCompactSupport.extend_zero continuous_subtype_val,
    (f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val).trans
      (Subtype.coe_image_subset _ _)⟩

@[simp] theorem zeroExtendContinuousTestField_apply (hU : IsOpen U)
    (f : C_c(U, EuclideanSpace ℝ (Fin N))) (x : U) :
    (zeroExtendContinuousTestField hU f).1 x = f x :=
  Subtype.val_injective.extend_apply f 0 x

theorem zeroExtendContinuousTestField_apply_of_notMem (hU : IsOpen U)
    (f : C_c(U, EuclideanSpace ℝ (Fin N))) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ U) :
    (zeroExtendContinuousTestField hU f).1 x = 0 := by
  apply Function.extend_apply'
  rintro ⟨y, rfl⟩
  exact hx y.property

theorem zeroExtendContinuousTestField_norm (hU : IsOpen U)
    (f : C_c(U, EuclideanSpace ℝ (Fin N))) :
    ‖zeroExtendContinuousTestField hU f‖ = ‖f.toBoundedContinuousFunction‖ := by
  apply le_antisymm
  · apply BoundedContinuousFunction.norm_le (norm_nonneg _) |>.mpr
    intro x
    by_cases hx : x ∈ U
    · change ‖(zeroExtendContinuousTestField hU f).1 (⟨x, hx⟩ : U)‖ ≤ _
      rw [zeroExtendContinuousTestField_apply]
      exact f.toBoundedContinuousFunction.norm_coe_le_norm ⟨x, hx⟩
    · change ‖(zeroExtendContinuousTestField hU f).1 x‖ ≤ _
      rw [zeroExtendContinuousTestField_apply_of_notMem hU f hx, norm_zero]
      exact norm_nonneg _
  · apply BoundedContinuousFunction.norm_le (norm_nonneg _) |>.mpr
    intro x
    change ‖f x‖ ≤ _
    rw [← zeroExtendContinuousTestField_apply hU f x]
    exact (zeroExtendContinuousTestField hU f).1.norm_coe_le_norm x

def restrictContinuousTestField (f : continuousTestFields U) : C_c(U, EuclideanSpace ℝ (Fin N)) where
  toFun x := f.1 x
  continuous_toFun := f.1.continuous.comp continuous_subtype_val
  hasCompactSupport' := by
    have hK : IsCompact ((Subtype.val : U → EuclideanSpace ℝ (Fin N)) ⁻¹' tsupport f.1) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' f.2.1 (by simpa using f.2.2)
    exact hK.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset_preimage f.1 continuous_subtype_val)

def domainContinuousTestFieldEquiv (hU : IsOpen U) :
    C_c(U, EuclideanSpace ℝ (Fin N)) ≃ₗ[ℝ] continuousTestFields U where
  toFun := zeroExtendContinuousTestField hU
  invFun := restrictContinuousTestField
  left_inv f := by
    apply CompactlySupportedContinuousMap.ext
    intro x
    exact zeroExtendContinuousTestField_apply hU f x
  right_inv f := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro x
    by_cases hx : x ∈ U
    · exact zeroExtendContinuousTestField_apply hU (restrictContinuousTestField f) ⟨x, hx⟩
    · rw [zeroExtendContinuousTestField_apply_of_notMem hU _ hx]
      exact (image_eq_zero_of_notMem_tsupport (fun hs ↦ hx (f.2.2 hs))).symm
  map_add' f g := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro x
    by_cases hx : x ∈ U
    · change (zeroExtendContinuousTestField hU (f + g)).1 (⟨x, hx⟩ : U) =
      (zeroExtendContinuousTestField hU f).1 (⟨x, hx⟩ : U) +
          (zeroExtendContinuousTestField hU g).1 (⟨x, hx⟩ : U)
      rw [zeroExtendContinuousTestField_apply hU (f + g) ⟨x, hx⟩,
        zeroExtendContinuousTestField_apply hU f ⟨x, hx⟩,
        zeroExtendContinuousTestField_apply hU g ⟨x, hx⟩]
      rfl
    · change (zeroExtendContinuousTestField hU (f + g)).1 x =
        (zeroExtendContinuousTestField hU f).1 x + (zeroExtendContinuousTestField hU g).1 x
      simp only [zeroExtendContinuousTestField_apply_of_notMem hU _ hx, add_zero]
  map_smul' c f := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro x
    by_cases hx : x ∈ U
    · change (zeroExtendContinuousTestField hU (c • f)).1 (⟨x, hx⟩ : U) =
        c • (zeroExtendContinuousTestField hU f).1 (⟨x, hx⟩ : U)
      rw [zeroExtendContinuousTestField_apply hU (c • f) ⟨x, hx⟩,
        zeroExtendContinuousTestField_apply hU f ⟨x, hx⟩]
      rfl
    · change (zeroExtendContinuousTestField hU (c • f)).1 x =
        c • (zeroExtendContinuousTestField hU f).1 x
      simp only [zeroExtendContinuousTestField_apply_of_notMem hU _ hx, smul_zero]

def domainContinuousFirstVariation (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) : C_c(U, EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] ℝ :=
  (V.continuousFirstVariation hV).comp
    (domainContinuousTestFieldEquiv V.isOpen_domain).toLinearMap

theorem domainContinuousFirstVariation_eq_test (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) :
    V.domainContinuousFirstVariation hV (restrictContinuousTestField X.toContinuousTestField) =
      V.firstVariation X := by
  change V.continuousFirstVariation hV
    (domainContinuousTestFieldEquiv V.isOpen_domain
      ((domainContinuousTestFieldEquiv V.isOpen_domain).symm X.toContinuousTestField)) = _
  rw [LinearEquiv.apply_symm_apply, V.continuousFirstVariation_eq_test hV]

theorem domainContinuousFirstVariation_local_bound (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) (K : Set U) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : C_c(U, EuclideanSpace ℝ (Fin N)), tsupport f ⊆ K →
      |V.domainContinuousFirstVariation hV f| ≤ C * ‖f.toBoundedContinuousFunction‖ := by
  let W : Set (EuclideanSpace ℝ (Fin N)) := Subtype.val '' K
  have hWU : W ⊆ U := Subtype.coe_image_subset _ _
  have hfin := hV.finite_on_compact (hK.image continuous_subtype_val) hWU
  refine ⟨(V.firstVariationNormOn W).toReal, ENNReal.toReal_nonneg, fun f hf ↦ ?_⟩
  have hsupport : tsupport (zeroExtendContinuousTestField V.isOpen_domain f).1 ⊆ W :=
    (f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val).trans (image_mono hf)
  have hb := V.continuousFirstVariation_norm_bound hV hWU hfin
    (zeroExtendContinuousTestField V.isOpen_domain f) hsupport
  rw [zeroExtendContinuousTestField_norm] at hb
  exact hb


end
end Varifold

end DifferentialGeometry.Analysis.GeometricMeasure
