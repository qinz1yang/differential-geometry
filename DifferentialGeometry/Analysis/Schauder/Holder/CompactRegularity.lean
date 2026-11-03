module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import DifferentialGeometry.Analysis.Schauder.Holder.Compactness
public import DifferentialGeometry.Analysis.Schauder.Holder.Composition

@[expose] public section

noncomputable section

open Set Metric
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Schauder

variable {V F : Type*}
  [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

omit [NormedSpace Real V] [NormedSpace Real F] in
theorem exists_norm_bound_of_continuousOn_isCompact
    {s : Set V} (hs : IsCompact s) {f : V → F}
    (hf : ContinuousOn f s) :
    ∃ C : NNReal, ∀ x ∈ s, ‖f x‖ ≤ C := by
  rcases hs.exists_bound_of_continuousOn hf with ⟨C, hC⟩
  refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
  intro x hx
  exact (hC x hx).trans (le_max_left _ _)

theorem exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ M K : ℝ≥0, (∀ x, ‖f x‖ ≤ M) ∧ HolderWith K α f := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hf.continuous
  let M : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hM : ∀ x, ‖f x‖ ≤ M := fun x => (hB x).trans (le_max_left _ _)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf one_ne_zero
  exact ⟨M, max (2 * M) K, hM,
    (Schauder.holderWith_zero_of_norm_le hM).of_le_of_le hK.holderWith (by positivity) hα⟩

theorem exists_holderWith_restrict_of_contDiffOn_isCompact
    {s : Set V} (hs : IsCompact s) (hsconv : Convex Real s)
    {f : V → F} (hf : ContDiffOn Real 1 f s)
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ C : NNReal, HolderWith C alpha (s.domRestrict f) := by
  rcases hf.exists_lipschitzOnWith one_ne_zero hsconv hs with ⟨L, hL⟩
  let D : NNReal := (ediam s).toNNReal
  refine ⟨L * D ^ ((1 : Real) - (alpha : Real)), ?_⟩
  apply HolderOnWith.holderWith
  apply hL.holderOnWith.of_le (D := D) _ halpha
  intro x hx y hy
  rw [ENNReal.coe_toNNReal hs.isBounded.ediam_ne_top]
  exact edist_le_ediam_of_mem hx hy

theorem exists_norm_bound_and_holderWith_restrict_of_contDiffOn_isCompact
    {s : Set V} (hs : IsCompact s) (hsconv : Convex Real s)
    {f : V → F} (hf : ContDiffOn Real 1 f s)
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ C₀ Cα : NNReal,
      (∀ x ∈ s, ‖f x‖ ≤ C₀) ∧ HolderWith Cα alpha (s.domRestrict f) := by
  rcases exists_norm_bound_of_continuousOn_isCompact hs hf.continuousOn with ⟨C₀, hC₀⟩
  rcases exists_holderWith_restrict_of_contDiffOn_isCompact hs hsconv hf halpha with ⟨Cα, hCα⟩
  exact ⟨C₀, Cα, hC₀, hCα⟩

theorem exists_holderOnWith_comp_of_contDiffOn_isCompact
    {X V F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set X} (hs : IsCompact s) {U : Set V} (hU : IsOpen U)
    {u : X → V} {K α : ℝ≥0} (hu : HolderOnWith K α u s) (hα : 0 < α)
    (huU : MapsTo u s U) {f : V → F} (hf : ContDiffOn ℝ 1 f U) :
    ∃ C : ℝ≥0, HolderOnWith C α (fun x => f (u x)) s := by
  have huc : IsCompact (u '' s) := hs.image_of_continuousOn (hu.continuousOn hα)
  have hloc : LocallyLipschitzOn (u '' s) f := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨L, t, ht, hL⟩ := ((hf (u x) (huU hx)).contDiffAt
      (hU.mem_nhds (huU hx))).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact huc hloc
  refine ⟨L * K, ?_⟩
  have hh := hL.holderOnWith.comp hu (mapsTo_image u s)
  simpa only [Function.comp_def, NNReal.coe_one, NNReal.rpow_one, one_mul] using! hh

theorem exists_holderOnWith_firstJet_comp_of_contDiffOn_isCompact
    {V F G : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set V} (hs : IsCompact s) (hsconv : Convex ℝ s)
    {u : V → F} (hu : ContDiffOn ℝ 1 u s) {K α : ℝ≥0}
    (hD : HolderOnWith K α (fderivWithin ℝ u s) s)
    (hα : 0 < α) (hα1 : α ≤ 1)
    {U : Set (V × F × (V →L[ℝ] F))} (hU : IsOpen U)
    (huU : MapsTo (fun x => (x, u x, fderivWithin ℝ u s x)) s U)
    {f : (V × F × (V →L[ℝ] F)) → G} (hf : ContDiffOn ℝ 1 f U) :
    ∃ C : ℝ≥0, HolderOnWith C α (fun x => f (x, u x, fderivWithin ℝ u s x)) s := by
  obtain ⟨A, hA⟩ := exists_holderWith_restrict_of_contDiffOn_isCompact hs hsconv
    (contDiff_id.contDiffOn : ContDiffOn ℝ 1 (fun x : V => x) s) hα1
  obtain ⟨B, hB⟩ := exists_holderWith_restrict_of_contDiffOn_isCompact hs hsconv hu hα1
  exact exists_holderOnWith_comp_of_contDiffOn_isCompact hs hU
    (holderOnWith_prodMk (HolderWith.restrict_iff.mp hA)
      (holderOnWith_prodMk (HolderWith.restrict_iff.mp hB) hD)) hα huU hf

theorem isCompact_parabolicCylinder_Icc
    {X : Type*} [TopologicalSpace X]
    (a b : Real) {K : Set X} (hK : IsCompact K) :
    IsCompact (parabolicCylinder (Set.Icc a b) K) := by
  rw [show parabolicCylinder (Set.Icc a b) K =
      (Metric.Snowflaking.toSnowflaking '' Set.Icc a b) ×ˢ K by
    ext p
    rw [Metric.Snowflaking.image_toSnowflaking_eq_preimage]
    rfl]
  exact (isCompact_Icc.image Metric.Snowflaking.continuous_toSnowflaking).prod hK

theorem exists_holderWith_restrict_parabolicCylinder_Icc_of_contDiffOn
    (a b : Real) {K : Set V} (hK : IsCompact K) (hKconv : Convex Real K)
    {f : Real × V → F} (hf : ContDiffOn Real 1 f (Set.Icc a b ×ˢ K))
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ C : NNReal, HolderWith C alpha
      ((parabolicCylinder (Set.Icc a b) K).domRestrict
        (f ∘ parabolicToProduct)) := by
  rcases hf.exists_lipschitzOnWith one_ne_zero
      (convex_Icc a b |>.prod hKconv) (isCompact_Icc.prod hK) with ⟨L, hL⟩
  let Q := parabolicCylinder (Set.Icc a b) K
  have hmaps : MapsTo parabolicToProduct Q (Set.Icc a b ×ˢ K) := by
    intro p hp
    exact hp
  have hcomp : LipschitzOnWith
      (L * parabolicTimeSlabLipschitzConst a b)
      (f ∘ parabolicToProduct) Q :=
    hL.comp (lipschitzOnWith_parabolicToProduct_Icc a b K) hmaps
  have hQ : IsCompact Q := isCompact_parabolicCylinder_Icc a b hK
  let D : NNReal := (ediam Q).toNNReal
  refine ⟨(L * parabolicTimeSlabLipschitzConst a b) *
      D ^ ((1 : Real) - (alpha : Real)), ?_⟩
  apply HolderOnWith.holderWith
  apply hcomp.holderOnWith.of_le (D := D) _ halpha
  intro p hp q hq
  rw [ENNReal.coe_toNNReal hQ.isBounded.ediam_ne_top]
  exact edist_le_ediam_of_mem hp hq

theorem exists_norm_bound_and_holderWith_restrict_parabolicCylinder_Icc_of_contDiffOn
    (a b : Real) {K : Set V} (hK : IsCompact K) (hKconv : Convex Real K)
    {f : Real × V → F} (hf : ContDiffOn Real 1 f (Set.Icc a b ×ˢ K))
    {alpha : NNReal} (halpha : alpha ≤ 1) :
    ∃ C₀ Cα : NNReal,
      (∀ p ∈ parabolicCylinder (Set.Icc a b) K,
        ‖f (parabolicToProduct p)‖ ≤ C₀) ∧
      HolderWith Cα alpha
        ((parabolicCylinder (Set.Icc a b) K).domRestrict
          (f ∘ parabolicToProduct)) := by
  rcases exists_norm_bound_of_continuousOn_isCompact
      (isCompact_Icc.prod hK) hf.continuousOn with ⟨C₀, hC₀⟩
  rcases exists_holderWith_restrict_parabolicCylinder_Icc_of_contDiffOn
      a b hK hKconv hf halpha with ⟨Cα, hCα⟩
  refine ⟨C₀, Cα, ?_, hCα⟩
  intro p hp
  exact hC₀ (parabolicToProduct p) hp

theorem exists_c2Pullback_schauder_bounds_on_compact_convex_of_contDiffOn
    {W : Type*} [NormedAddCommGroup W] [NormedSpace Real W]
    {s U : Set V} (hs : IsCompact s) (hsconv : Convex Real s)
    (hU : IsOpen U) (hsU : s ⊆ U)
    {phi : V → W} (hphi : ContDiffOn Real 3 phi U)
    {alpha : NNReal} (halpha : alpha ≤ 1) (J : Set Real) :
    ∃ L K1 K2 M1 M2 : NNReal,
      1 ≤ L ∧
      LipschitzOnWith L phi s ∧
      HolderWith K1 alpha
        ((parabolicCylinder J s).domRestrict
          (fun p => fderiv Real phi p.space)) ∧
      HolderWith K2 alpha
        ((parabolicCylinder J s).domRestrict
          (fun p => hessianCurryEquiv V W
            (iteratedFDeriv Real 2 phi p.space))) ∧
      (∀ p ∈ parabolicCylinder J s, ‖fderiv Real phi p.space‖ ≤ M1) ∧
      ∀ p ∈ parabolicCylinder J s,
        ‖hessianCurryEquiv V W
          (iteratedFDeriv Real 2 phi p.space)‖ ≤ M2 := by
  obtain ⟨L0, hL0⟩ :=
    (hphi.mono hsU).exists_lipschitzOnWith (by norm_num) hsconv hs
  let L : NNReal := max 1 L0
  have hL : 1 ≤ L := le_max_left _ _
  have hLip : LipschitzOnWith L phi s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact (hL0.dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by
        exact_mod_cast (le_max_right (1 : NNReal) L0)) dist_nonneg)
  have hD1 : ContDiffOn Real 1 (fderiv Real phi) U :=
    hphi.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨M1, K1, hM1, hK1⟩ :=
    exists_norm_bound_and_holderWith_restrict_of_contDiffOn_isCompact
      hs hsconv (hD1.mono hsU) halpha
  have hD2 : ContDiffOn Real 1 (iteratedFDeriv Real 2 phi) U := by
    intro x hx
    exact ((hphi x hx).contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right
      (m := 1) (i := 2) (by norm_num) |>.contDiffWithinAt
  obtain ⟨M2, K2, hM2, hK2raw⟩ :=
    exists_norm_bound_and_holderWith_restrict_of_contDiffOn_isCompact
      hs hsconv (hD2.mono hsU) halpha
  have hK2 : HolderWith K2 alpha
      (s.domRestrict (fun x => hessianCurryEquiv V W
        (iteratedFDeriv Real 2 phi x))) := by
    have hcomp := (hessianCurryEquiv V W).lipschitzWith.holderWith.comp hK2raw
    intro x y
    simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul,
      Function.comp_apply, Set.domRestrict_apply] using hcomp x y
  refine ⟨L, K1, K2, M1, M2, hL, hLip, ?_, ?_, ?_, ?_⟩
  · exact holderWith_restrict_parabolic_const_time _ hK1 J
  · exact holderWith_restrict_parabolic_const_time _ hK2 J
  · intro p hp
    exact hM1 p.space hp.2
  · intro p hp
    rw [(hessianCurryEquiv V W).norm_map]
    exact hM2 p.space hp.2

theorem exists_c2Pullback_schauder_bounds_on_compact_convex
    {W : Type*} [NormedAddCommGroup W] [NormedSpace Real W]
    {s : Set V} (hs : IsCompact s) (hsconv : Convex Real s)
    {phi : V → W} (hphi : ContDiff Real 3 phi)
    {alpha : NNReal} (halpha : alpha ≤ 1) (J : Set Real) :
    ∃ L K1 K2 M1 M2 : NNReal,
      1 ≤ L ∧
      LipschitzOnWith L phi s ∧
      HolderWith K1 alpha
        ((parabolicCylinder J s).domRestrict
          (fun p => fderiv Real phi p.space)) ∧
      HolderWith K2 alpha
        ((parabolicCylinder J s).domRestrict
          (fun p => hessianCurryEquiv V W
            (iteratedFDeriv Real 2 phi p.space))) ∧
      (∀ p ∈ parabolicCylinder J s, ‖fderiv Real phi p.space‖ ≤ M1) ∧
      ∀ p ∈ parabolicCylinder J s,
        ‖hessianCurryEquiv V W
          (iteratedFDeriv Real 2 phi p.space)‖ ≤ M2 := by
  exact exists_c2Pullback_schauder_bounds_on_compact_convex_of_contDiffOn
    hs hsconv isOpen_univ (subset_univ s) hphi.contDiffOn halpha J

end DifferentialGeometry.Analysis.Schauder

end
