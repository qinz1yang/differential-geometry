/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.Representation
public import DifferentialGeometry.Analysis.Integration.Measure.Radon.CaratheodoryIntegral
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section
section

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal CompactlySupported Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Varifold

theorem exists_countable_dense_compactlySupported_subset
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    (K : Set X) (hK : IsCompact K) :
    ∃ D : Set C_c(X, ℝ), D.Countable ∧ (∀ g ∈ D, tsupport g ⊆ K) ∧
      ∀ f : C_c(X, ℝ), tsupport f ⊆ K → ∀ ε : ℝ, 0 < ε →
        ∃ g ∈ D, ∀ x, |f x - g x| ≤ ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨e, he⟩ := TopologicalSpace.exists_embedding_l_infty K
  let h : ℕ → C(K, ℝ) := fun n => ⟨fun y => e y n, (continuous_eval_const n).comp he.continuous⟩
  have hsep : TopologicalSpace.IsSeparable (univ : Set C(K, ℝ)) := by
    have hA : (Algebra.adjoin ℝ (range h)).SeparatesPoints := by
      intro x y hxy
      obtain ⟨n, hn⟩ := DFunLike.ne_iff.mp (he.injective.ne hxy)
      exact ⟨h n, ⟨h n, Algebra.subset_adjoin ⟨n, rfl⟩, rfl⟩, hn⟩
    have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hA
    have hcount : (Submonoid.closure (range h) : Set C(K, ℝ)).Countable := by
      have : _root_.Countable (range h) := (Set.countable_range h).to_subtype
      refine (Set.countable_range (fun l : List (range h) => (l.map Subtype.val).prod)).mono ?_
      intro x hx
      obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
      lift l to List (range h) using hl
      exact ⟨l, rfl⟩
    have hAsep : TopologicalSpace.IsSeparable (Algebra.adjoin ℝ (range h) : Set C(K, ℝ)) := by
      have hspan : (Algebra.adjoin ℝ (range h) : Set C(K, ℝ)) =
          (Submodule.span ℝ (Submonoid.closure (range h) : Set C(K, ℝ)) : Set C(K, ℝ)) := by
        rw [← Algebra.adjoin_eq_span]; rfl
      rw [hspan]
      exact hcount.isSeparable.span
    have := hAsep.closure
    rwa [← Subalgebra.topologicalClosure_coe, htop, Algebra.coe_top] at this
  let r : C_c(X, ℝ) → C(K, ℝ) := fun f => (f : C(X, ℝ)).restrict K
  obtain ⟨T, hTsub, hTc, hTdense⟩ :=
    (hsep.mono (subset_univ (r '' {f : C_c(X, ℝ) | tsupport f ⊆ K}))).exists_countable_dense_subset
  have hlift : ∀ t : T, ∃ g : C_c(X, ℝ), tsupport g ⊆ K ∧ r g = t := fun t => hTsub t.2
  choose g hgK hgr using hlift
  have : _root_.Countable T := hTc.to_subtype
  refine ⟨range g, Set.countable_range g, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hgK t
  · intro f hf ε hε
    obtain ⟨t, htT, hft⟩ := Metric.mem_closure_iff.mp (hTdense ⟨f, hf, rfl⟩) ε hε
    refine ⟨g ⟨t, htT⟩, ⟨⟨t, htT⟩, rfl⟩, fun x => ?_⟩
    by_cases hx : x ∈ K
    · have h1 : dist (r f ⟨x, hx⟩) (r (g ⟨t, htT⟩) ⟨x, hx⟩) ≤ dist (r f) t := by
        rw [hgr ⟨t, htT⟩]
        exact ContinuousMap.dist_apply_le_dist _
      have h2 : dist (f x) (g ⟨t, htT⟩ x) ≤ ε := h1.trans hft.le
      rwa [Real.dist_eq] at h2
    · have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hf h')
      have h2 : g ⟨t, htT⟩ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hgK _ h')
      rw [h1, h2, sub_zero, abs_zero]
      exact hε.le

end DifferentialGeometry.Analysis.GeometricMeasure.Varifold

namespace MeasureTheory.IsRadonOuterMeasure

theorem integrable_compactlySupported
    {X : Type*} [TopologicalSpace X] {μ : OuterMeasure X} (hμ : IsRadonOuterMeasure μ)
    (f : C_c(X, ℝ)) :
    Integrable (fun x => f x) (@OuterMeasure.toMeasure X μ.caratheodory μ le_rfl) := by
  let _ : MeasurableSpace X := μ.caratheodory
  have : OpensMeasurableSpace X := ⟨hμ.borel_regular.borel_le_caratheodory⟩
  have : IsFiniteMeasureOnCompacts (@OuterMeasure.toMeasure X μ.caratheodory μ le_rfl) :=
    ⟨fun K hK => by
      rw [show (@OuterMeasure.toMeasure X μ.caratheodory μ le_rfl) K = μ K from
        hμ.toCaratheodoryMeasure_apply_all K]
      exact hμ.finite_compacts hK⟩
  exact (map_continuous f).integrable_of_hasCompactSupport f.hasCompactSupport

theorem abs_integral_compactlySupported_le
    {X : Type*} [TopologicalSpace X] {μ : OuterMeasure X} (hμ : IsRadonOuterMeasure μ)
    (f : C_c(X, ℝ)) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂(@OuterMeasure.toMeasure X μ.caratheodory μ le_rfl)| ≤
      (μ (tsupport f)).toReal * C := by
  have hS : (@OuterMeasure.toMeasure X μ.caratheodory μ le_rfl) (tsupport f) = μ (tsupport f) :=
    hμ.toCaratheodoryMeasure_apply_all (tsupport f)
  rw [← setIntegral_tsupport, mul_comm _ C, ← hS, ← measureReal_def, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const
    (hS.trans_lt (hμ.finite_compacts f.hasCompactSupport.isCompact))
    fun x _ => (Real.norm_eq_abs (f x)).trans_le (hC x)

end MeasureTheory.IsRadonOuterMeasure

namespace DifferentialGeometry.Analysis.GeometricMeasure.Varifold

private theorem exists_strictMono_tendsto_pi_of_bdd
    {ι : Type*} [Countable ι] (a : ℕ → ι → ℝ) (ha : ∀ i, ∃ C : ℝ, ∀ k, |a k i| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ l : ℝ, Tendsto (fun k => a (φ k) i) atTop (𝓝 l) := by
  choose C hC using ha
  have hK : IsCompact (Set.pi univ fun i => Icc (-C i) (C i)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  obtain ⟨b, -, φ, hφ, hlim⟩ :=
    hK.tendsto_subseq (x := a) fun k => Set.mem_univ_pi.mpr fun i => abs_le.mp (hC i k)
  exact ⟨φ, hφ, fun i => ⟨b i, tendsto_pi_nhds.mp hlim i⟩⟩

private theorem subseq_integrals_converge
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (μ : ℕ → OuterMeasure X)
    (hμ : ∀ k, IsRadonOuterMeasure (μ k))
    (hbdd : ∀ K : Set X, IsCompact K → ⨆ k, μ k K < ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ f : C_c(X, ℝ), ∃ l : ℝ,
      Tendsto (fun k => ∫ x, f x ∂(@OuterMeasure.toMeasure X (μ (φ k)).caratheodory (μ (φ k)) le_rfl))
        atTop (𝓝 l) := by
  let K := CompactExhaustion.choice X
  let M : ℕ → ℝ := fun j => (⨆ k, μ k (K j)).toReal
  have hM : ∀ j k (A : Set X), A ⊆ K j → (μ k A).toReal ≤ M j := fun j k A hA =>
    ENNReal.toReal_mono (hbdd _ (K.isCompact j)).ne
      ((measure_mono (μ := μ k) hA).trans (le_iSup (fun k => μ k (K j)) k))
  choose D hDc hDK hDdense using fun j =>
    exists_countable_dense_compactlySupported_subset (K j) (K.isCompact j)
  let DD := ⋃ j, D j
  have : Countable DD := (countable_iUnion hDc).to_subtype
  have hbound : ∀ g : DD, ∃ C : ℝ, ∀ k,
      |∫ x, (g : C_c(X, ℝ)) x ∂(@OuterMeasure.toMeasure X (μ k).caratheodory (μ k) le_rfl)| ≤ C := by
    intro g
    obtain ⟨j, hj⟩ := mem_iUnion.1 g.2
    obtain ⟨C, hC⟩ := (map_continuous (g : C_c(X, ℝ))).bounded_above_of_compact_support
      (g : C_c(X, ℝ)).hasCompactSupport
    refine ⟨M j * |C|, fun k => ?_⟩
    calc |∫ x, (g : C_c(X, ℝ)) x ∂(@OuterMeasure.toMeasure X (μ k).caratheodory (μ k) le_rfl)|
        ≤ (μ k (tsupport (g : C_c(X, ℝ)))).toReal * |C| :=
          (hμ k).abs_integral_compactlySupported_le g |C| fun x =>
            ((Real.norm_eq_abs _).symm.trans_le (hC x)).trans (le_abs_self C)
      _ ≤ M j * |C| := mul_le_mul_of_nonneg_right (hM j k _ (hDK j g hj)) (abs_nonneg C)
  obtain ⟨φ, hφ, hconv⟩ := exists_strictMono_tendsto_pi_of_bdd
    (fun k (g : DD) =>
      ∫ x, (g : C_c(X, ℝ)) x ∂(@OuterMeasure.toMeasure X (μ k).caratheodory (μ k) le_rfl))
    hbound
  refine ⟨φ, hφ, fun f => ?_⟩
  obtain ⟨j, hfK⟩ := K.exists_superset_of_isCompact f.hasCompactSupport.isCompact
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨η, hη, hMη⟩ := exists_pos_mul_lt (div_pos hε three_pos) (M j)
  obtain ⟨g, hgD, hfg⟩ := hDdense j f hfK η hη
  have hfgK : tsupport (f - g : C_c(X, ℝ)) ⊆ K j :=
    (tsupport_sub f g).trans (union_subset hfK (hDK j g hgD))
  have hclose : ∀ k,
      |∫ x, f x ∂(@OuterMeasure.toMeasure X (μ k).caratheodory (μ k) le_rfl) -
        ∫ x, g x ∂(@OuterMeasure.toMeasure X (μ k).caratheodory (μ k) le_rfl)| < ε / 3 := fun k => by
    rw [← integral_sub ((hμ k).integrable_compactlySupported f)
      ((hμ k).integrable_compactlySupported g)]
    calc |∫ x, f x - g x ∂(@OuterMeasure.toMeasure X (μ k).caratheodory (μ k) le_rfl)|
        ≤ (μ k (tsupport (f - g : C_c(X, ℝ)))).toReal * η :=
          (hμ k).abs_integral_compactlySupported_le (f - g) η hfg
      _ ≤ M j * η := mul_le_mul_of_nonneg_right (hM j k _ hfgK) hη.le
      _ < ε / 3 := hMη
  obtain ⟨lg, hlg⟩ := hconv ⟨g, mem_iUnion.2 ⟨j, hgD⟩⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlg.cauchySeq (ε / 3) (div_pos hε three_pos)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hg :
      |∫ x, g x ∂(@OuterMeasure.toMeasure X (μ (φ m)).caratheodory (μ (φ m)) le_rfl) -
        ∫ x, g x ∂(@OuterMeasure.toMeasure X (μ (φ n)).caratheodory (μ (φ n)) le_rfl)| < ε / 3 := by
    simpa only [Real.dist_eq] using hN m hm n hn
  have h₁ := abs_lt.1 (hclose (φ m))
  have h₂ := abs_lt.1 (hclose (φ n))
  have h₃ := abs_lt.1 hg
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

theorem radon_compactness
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (μ : ℕ → OuterMeasure X)
    (hμ : ∀ k, IsRadonOuterMeasure (μ k))
    (hbdd : ∀ K : Set X, IsCompact K → ⨆ k, μ k K < ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μlim : OuterMeasure X, IsRadonOuterMeasure μlim ∧
      ∀ f : C_c(X, ℝ),
        Tendsto
          (fun k => ∫ x, f x ∂(@OuterMeasure.toMeasure X (μ (φ k)).caratheodory (μ (φ k)) le_rfl))
          atTop
          (𝓝 (∫ x, f x ∂(@OuterMeasure.toMeasure X μlim.caratheodory μlim le_rfl))) := by
  obtain ⟨φ, hφ, hconv⟩ := subseq_integrals_converge μ hμ hbdd
  choose l hl using hconv
  let F : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀
      { toFun := l
        map_add' := fun f g => by
          refine tendsto_nhds_unique (hl (f + g)) (((hl f).add (hl g)).congr fun k => ?_)
          simp only [CompactlySupportedContinuousMap.add_apply]
          exact (integral_add ((hμ _).integrable_compactlySupported f)
            ((hμ _).integrable_compactlySupported g)).symm
        map_smul' := fun c f => by
          rw [RingHom.id_apply, smul_eq_mul]
          refine tendsto_nhds_unique (hl (c • f)) (((hl f).const_mul c).congr fun k => ?_)
          simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]
          exact (integral_const_mul c _).symm }
      (fun f hf => ge_of_tendsto' (hl f) fun k => integral_nonneg fun x => hf x)
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let ν := RealRMK.rieszMeasure F
  refine ⟨φ, hφ, ν.toOuterMeasure, isRadonOuterMeasure_toOuterMeasure ν, fun f => ?_⟩
  have hrep : F f = ∫ x, f x
      ∂(@OuterMeasure.toMeasure X ν.toOuterMeasure.caratheodory ν.toOuterMeasure le_rfl) := by
    change F f = ∫ x, f x ∂(ν).toOuterMeasure.toCaratheodoryMeasure
    rw [integral_radonCaratheodoryMeasure ν (map_continuous f).stronglyMeasurable,
      RealRMK.integral_rieszMeasure]
  rw [← hrep]
  exact hl f

end DifferentialGeometry.Analysis.GeometricMeasure.Varifold
end

open Set Filter MeasureTheory Function
open scoped Topology ENNReal CompactlySupported

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

namespace Varifold
noncomputable section
variable {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}

def radonConverges (Vi : ℕ → Varifold n U) (V : Varifold n U) : Prop :=
  ∀ f : C_c(U ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ℝ),
    Tendsto (fun i ↦ ∫ z, f z ∂(Vi i).domainMeasure) atTop
      (𝓝 (∫ z, f z ∂V.domainMeasure))

def divergenceDomainTest (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) :
    C_c(U ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ℝ) where
  toFun z := tangentialDivergence X z.1.1 z.1.2
  continuous_toFun := (continuous_tangentialDivergence X.contDiff).comp continuous_subtype_val
  hasCompactSupport' := by
    let F := fun z : EuclideanSpace ℝ (Fin N) ×
      Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ tangentialDivergence X z.1 z.2
    have hcompact : IsCompact (tsupport F) :=
      hasCompactSupport_tangentialDivergence X X.compactSupport
    have hsupport : tsupport F ⊆ U ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
      apply (closure_minimal (support_tangentialDivergence_subset X)
        ((isClosed_tsupport X).prod isClosed_univ)).trans
      exact Set.prod_mono X.support_subset (subset_refl _)
    have hK : IsCompact ((Subtype.val :
        U ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) →
        EuclideanSpace ℝ (Fin N) ×
          Grassmannian n (EuclideanSpace ℝ (Fin N))) ⁻¹' tsupport F) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hcompact (by
        intro z hz
        exact ⟨⟨z, hsupport hz⟩, rfl⟩)
    exact hK.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset_preimage F continuous_subtype_val)

theorem integral_divergenceDomainTest (V : Varifold n U)
    (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) :
    (∫ z, divergenceDomainTest X z ∂V.domainMeasure) = V.firstVariation X := by
  rw [firstVariation, ← V.map_domainMeasure,
    (MeasurableEmbedding.subtype_coe
      (V.isOpen_domain.measurableSet.prod MeasurableSet.univ)).integral_map]
  rfl

theorem radonConverges.firstVariation_tendsto
    {Vi : ℕ → Varifold n U} {V : Varifold n U} (h : radonConverges Vi V)
    (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) :
    Tendsto (fun i ↦ (Vi i).firstVariation X) atTop (𝓝 (V.firstVariation X)) := by
  simpa only [integral_divergenceDomainTest] using h (divergenceDomainTest X)

theorem radonConverges.firstVariationNormOn_le_liminf
    {Vi : ℕ → Varifold n U} {V : Varifold n U} (h : radonConverges Vi V)
    (W : Set (EuclideanSpace ℝ (Fin N))) :
    V.firstVariationNormOn W ≤ liminf (fun i ↦ (Vi i).firstVariationNormOn W) atTop := by
  classical
  change (⨆ X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U,
    if X.unitSupportedIn W then ENNReal.ofReal |V.firstVariation X| else 0) ≤
    liminf (fun i ↦ (Vi i).firstVariationNormOn W) atTop
  refine iSup_le fun X ↦ ?_
  by_cases hX : X.unitSupportedIn W
  · rw [ite_eq_left hX]
    calc
      ENNReal.ofReal |V.firstVariation X| =
          liminf (fun i ↦ ENNReal.ofReal |(Vi i).firstVariation X|) atTop :=
        (ENNReal.tendsto_ofReal (h.firstVariation_tendsto X).abs).liminf_eq.symm
      _ ≤ liminf (fun i ↦ (Vi i).firstVariationNormOn W) atTop :=
        liminf_le_liminf (Eventually.of_forall fun i ↦ le_firstVariationNormOn (Vi i) W X hX)
  · rw [ite_eq_right hX]
    exact zero_le

theorem radonConverges.hasLocallyBoundedFirstVariation
    {Vi : ℕ → Varifold n U} {V : Varifold n U} (h : radonConverges Vi V)
    (hbound : ∀ W : Set (EuclideanSpace ℝ (Fin N)), IsOpen W →
      (IsCompact (closure W) ∧ closure W ⊆ U) →
      liminf (fun i ↦ (Vi i).firstVariationNormOn W) atTop ≠ ∞) :
    V.hasLocallyBoundedFirstVariation := by
  intro W hW hWU
  exact ne_top_of_le_ne_top (hbound W hW hWU) (h.firstVariationNormOn_le_liminf W)

theorem radonConverges.totalVariationMeasure_le_liminf
    {Vi : ℕ → Varifold n U} {V : Varifold n U} (h : radonConverges Vi V)
    (hi : ∀ i, (Vi i).hasLocallyBoundedFirstVariation)
    (hbound : ∀ W : Set (EuclideanSpace ℝ (Fin N)), IsOpen W →
      (IsCompact (closure W) ∧ closure W ⊆ U) →
      liminf (fun i ↦ (Vi i).firstVariationNormOn W) atTop ≠ ∞)
    (W : Set (EuclideanSpace ℝ (Fin N))) (hW : IsOpen W)
    (hWU : IsCompact (closure W) ∧ closure W ⊆ U) :
    V.totalVariationMeasure (h.hasLocallyBoundedFirstVariation hbound) W ≤
      liminf (fun i ↦ (Vi i).totalVariationMeasure (hi i) W) atTop := by
  have h2 : (fun i ↦ (Vi i).totalVariationMeasure (hi i) W) =
      fun i => (Vi i).firstVariationNormOn W :=
    funext fun i => (Vi i).totalVariationMeasure_eq_norm (hi i) W hW hWU
  rw [V.totalVariationMeasure_eq_norm _ W hW hWU, h2]
  exact h.firstVariationNormOn_le_liminf W

theorem exists_radonConverges_of_uniform_mass (hU : IsOpen U) (Vi : ℕ → Varifold n U)
    (hmass : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i, (Vi i).massOn K ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ V : Varifold n U, radonConverges (fun i => Vi (φ i)) V := by
  classical
  let G := Grassmannian n (EuclideanSpace ℝ (Fin N))
  let X : Set (EuclideanSpace ℝ (Fin N) × G) := U ×ˢ (univ : Set G)
  have hX : LocallyCompactSpace ↥X := (hU.prod isOpen_univ).locallyCompactSpace
  let μ : ℕ → OuterMeasure ↥X := fun i => ((Vi i).domainMeasure).toOuterMeasure
  have hμ (i : ℕ) : IsRadonOuterMeasure (μ i) := by
    have hreg : (Vi i).domainMeasure.Regular := inferInstance
    exact isRadonOuterMeasure_toOuterMeasure _
  have hbound : ∀ K : Set ↥X, IsCompact K → ⨆ k, μ k K < ∞ := by
    intro K hK
    have hK' : IsCompact ((fun z : ↥X => (z : EuclideanSpace ℝ (Fin N) × G).1) '' K) :=
      hK.image (continuous_fst.comp continuous_subtype_val)
    have hK'U : ((fun z : ↥X => (z : EuclideanSpace ℝ (Fin N) × G).1) '' K) ⊆ U := by
      rintro _ ⟨z, _, rfl⟩
      exact z.2.1
    obtain ⟨C, hC, hb⟩ := hmass _ hK' hK'U
    have hsub : (Subtype.val : ↥X → EuclideanSpace ℝ (Fin N) × G) '' K ⊆
        ((fun z : ↥X => (z : EuclideanSpace ℝ (Fin N) × G).1) '' K) ×ˢ (univ : Set G) := by
      rintro w ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, mem_univ _⟩
    refine lt_of_le_of_lt (iSup_le fun i => ?_) (lt_top_iff_ne_top.mpr hC)
    change ((Vi i).domainMeasure) K ≤ C
    rw [domainMeasure_apply]
    refine (measure_mono hsub).trans ?_
    rw [← Varifold.massOn_eq (Vi i) (hK'.measurableSet)]
    exact hb i
  obtain ⟨φ, hφ, μlim, hμlim, hconv⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Varifold.radon_compactness μ hμ hbound
  have hXm : MeasurableSet X := hU.measurableSet.prod MeasurableSet.univ
  have hborel : (borel ↥X : MeasurableSpace ↥X) ≤ μlim.caratheodory :=
    hμlim.borel_regular.borel_le_caratheodory
  have hmeas : @Measurable ↥X (EuclideanSpace ℝ (Fin N) × G) μlim.caratheodory _
      (Subtype.val : ↥X → EuclideanSpace ℝ (Fin N) × G) :=
    Measurable.mono measurable_subtype_coe (BorelSpace.measurable_eq (α := ↥X) ▸ hborel) le_rfl
  let νcar := μlim.toCaratheodoryMeasure
  let ν : Measure (EuclideanSpace ℝ (Fin N) × G) :=
    @Measure.map ↥X (EuclideanSpace ℝ (Fin N) × G) μlim.caratheodory _ Subtype.val νcar
  have hν : ∀ s : Set (EuclideanSpace ℝ (Fin N) × G), MeasurableSet s →
      ν s = μlim (Subtype.val ⁻¹' s) := by
    intro s hs
    rw [show ν s = νcar (Subtype.val ⁻¹' s) from Measure.map_apply hmeas hs]
    exact hμlim.toCaratheodoryMeasure_apply_all _
  let V : Varifold n U :=
    { isOpen_domain := hU
      toMeasure := ν
      supported := by
        rw [hν _ (hU.measurableSet.compl.prod MeasurableSet.univ)]
        have hempty : (Subtype.val : ↥X → EuclideanSpace ℝ (Fin N) × G) ⁻¹'
            (Uᶜ ×ˢ (univ : Set G)) = (∅ : Set ↥X) := by
          ext z
          simp only [mem_preimage, mem_empty_iff_false, iff_false]
          exact fun h => h.1 z.2.1
        rw [hempty, measure_empty]
      finite_on_compact := by
        intro K hK hKU
        rw [hν _ (hK.measurableSet.prod MeasurableSet.univ)]
        have hcomp : IsCompact ((Subtype.val : ↥X → EuclideanSpace ℝ (Fin N) × G) ⁻¹'
            (K ×ˢ (univ : Set G))) := by
          refine Topology.IsInducing.subtypeVal.isCompact_preimage'
            (hK.prod isCompact_univ) ?_
          rintro ⟨x, S⟩ ⟨hxK, -⟩
          exact ⟨⟨(x, S), hKU hxK, mem_univ S⟩, rfl⟩
        exact (hμlim.finite_compacts hcomp).ne }
  refine ⟨φ, hφ, V, fun f => ?_⟩
  have h1 : ∀ k, (∫ z, f z ∂(@OuterMeasure.toMeasure ↥X (μ (φ k)).caratheodory
      (μ (φ k)) le_rfl)) = ∫ z, f z ∂((Vi (φ k)).domainMeasure) := fun k =>
    MeasureTheory.integral_radonCaratheodoryMeasure ((Vi (φ k)).domainMeasure)
      f.continuous.stronglyMeasurable
  have h2 : (∫ z, f z ∂(@OuterMeasure.toMeasure ↥X μlim.caratheodory μlim le_rfl)) =
      ∫ z, f z ∂V.domainMeasure := by
    change (∫ z, f z ∂νcar) = ∫ z, f z ∂V.domainMeasure
    have hF : ∀ z : ↥X, (Subtype.val.extend (fun z : ↥X => f z) (fun _ => (0 : ℝ)))
        (Subtype.val z) = f z := fun z => Subtype.val_injective.extend_apply _ _ z
    have hzero : ∀ x : EuclideanSpace ℝ (Fin N) × G, x ∉ X →
        (Subtype.val.extend (fun z : ↥X => f z) (fun _ => (0 : ℝ))) x = 0 := by
      intro x hx
      apply Function.extend_apply'
      rintro ⟨y, rfl⟩
      exact hx y.2
    have hFmeas : Measurable (Subtype.val.extend (fun z : ↥X => f z) (fun _ => (0 : ℝ))) :=
      (MeasurableEmbedding.subtype_coe hXm).measurable_extend f.continuous.measurable
        measurable_const
    rw [show V.domainMeasure = ν.comap Subtype.val from rfl]
    rw [show (∫ z : ↥X, f z ∂(ν.comap Subtype.val)) =
      ∫ z : ↥X, (Subtype.val.extend (fun z : ↥X => f z) (fun _ => (0 : ℝ))) ↑z
        ∂(ν.comap Subtype.val) from
      integral_congr_ae (Eventually.of_forall fun z => (hF z).symm)]
    rw [integral_subtype_comap hXm (Subtype.val.extend (fun z : ↥X => f z) (fun _ => (0 : ℝ)))]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    rw [show ν = @Measure.map ↥X (EuclideanSpace ℝ (Fin N) × G) μlim.caratheodory _
      Subtype.val νcar from rfl]
    rw [integral_map hmeas.aemeasurable hFmeas.stronglyMeasurable.aestronglyMeasurable]
    exact (integral_congr_ae (Eventually.of_forall fun z => hF z)).symm
  simpa only [h1, h2] using hconv f

end
end Varifold

end DifferentialGeometry.Analysis.GeometricMeasure
