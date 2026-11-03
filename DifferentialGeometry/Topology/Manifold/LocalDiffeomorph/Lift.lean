module

public import Mathlib.Topology.Path
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.IntermediateValue
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Sequences

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace DifferentialGeometry

theorem contMDiff_of_continuous_of_comp_isLocalDiffeomorph {E F G H H' H'' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace H''] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {K : ModelWithCorners ℝ G H''} {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
    {f : M → N} (hf : ∀ x, IsLocalDiffeomorphAt I J ∞ f x) {g : P → M}
    (hg : Continuous g) (hfg : ContMDiff K J ∞ (f ∘ g)) : ContMDiff K I ∞ g := by
  intro z
  have hl := hf (g z)
  have h1 : ContMDiffAt K I ∞ (hl.localInverse ∘ (f ∘ g)) z :=
    ContMDiffAt.comp z hl.contMDiffAt_localInverse (hfg z)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.eventually hl.localInverse_eventuallyEq_left] with y hy
  exact hy.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

def isLiftOn
    (F : E → M) (γ : Real → M) (U : Set E)
    (e₀ : E) (a t : Real) (η : Real → E) : Prop :=
  ContinuousOn η (Set.Icc a t) ∧
    η a = e₀ ∧
    ∀ s ∈ Set.Icc a t, η s ∈ U ∧ F (η s) = γ s

namespace isLiftOn

variable {F : E → M} {γ : Real → M} {U : Set E}
  {e₀ : E} {a b : Real} {η ζ : Real → E}

omit [NormedSpace Real E] [TopologicalSpace M] in
theorem continuousOn
    (hη : isLiftOn F γ U e₀ a b η) :
    ContinuousOn η (Set.Icc a b) :=
  hη.1

omit [NormedSpace Real E] [TopologicalSpace M] in
theorem mapsTo
    (hη : isLiftOn F γ U e₀ a b η) :
    Set.MapsTo η (Set.Icc a b) U :=
  fun s hs ↦ (hη.2.2 s hs).1

omit [IsManifold I ∞ M] in
theorem extend
    {t u : Real}
    (hat : a ≤ t)
    (hγ : ContinuousOn γ (Set.Icc a u))
    (hη : isLiftOn F γ U e₀ a t η)
    (φ : PartialDiffeomorph 𝓘(Real, E) I E M ∞)
    (htφ : η t ∈ φ.source)
    (hφeq : Set.EqOn F φ φ.source)
    (hγtarget : Set.MapsTo γ (Set.Icc t u) φ.target)
    (hbranchU :
      Set.MapsTo ((φ.symm : M → E) ∘ γ) (Set.Icc t u) U) :
    ∃ ζ : Real → E, isLiftOn F γ U e₀ a u ζ := by
  classical
  let branch : Real → E := (φ.symm : M → E) ∘ γ
  let ζ : Real → E := Set.piecewise (Set.Iic t) η branch
  have hγtu : ContinuousOn γ (Set.Icc t u) :=
    hγ.mono fun s hs ↦ ⟨hat.trans hs.1, hs.2⟩
  have hbranch_cont : ContinuousOn branch (Set.Icc t u) :=
    φ.contMDiffOn_invFun.continuousOn.comp hγtu hγtarget
  have hjoin : η t = branch t := by
    change η t = φ.symm (γ t)
    rw [← (hη.2.2 t ⟨hat, le_rfl⟩).2, hφeq htφ]
    exact (φ.left_inv htφ).symm
  have hζcont : ContinuousOn ζ (Set.Icc a u) := by
    apply ContinuousOn.piecewise
    · intro s hs
      have hs_eq : s = t := by
        exact Set.mem_singleton_iff.mp (frontier_Iic_subset t hs.2)
      simpa only [hs_eq] using hjoin
    · rw [closure_Iic]
      exact hη.continuousOn.mono fun s hs ↦
        ⟨hs.1.1, hs.2⟩
    · rw [compl_Iic, closure_Ioi]
      exact hbranch_cont.mono fun s hs ↦
        ⟨hs.2, hs.1.2⟩
  refine ⟨ζ, hζcont, ?_, ?_⟩
  · change Set.piecewise (Set.Iic t) η branch a = e₀
    rw [(Set.Iic t).piecewise_eq_of_mem η branch
      (show a ∈ Set.Iic t from hat)]
    exact hη.2.1
  · intro s hs
    rcases le_total s t with hst | hts
    · have hs_old : s ∈ Set.Icc a t := ⟨hs.1, hst⟩
      have hζs : ζ s = η s := by
        exact (Set.Iic t).piecewise_eq_of_mem η branch
          (show s ∈ Set.Iic t from hst)
      rw [hζs]
      exact hη.2.2 s hs_old
    · have hs_new : s ∈ Set.Icc t u := ⟨hts, hs.2⟩
      have hζs : ζ s = branch s := by
        rcases hts.eq_or_lt with rfl | hlt
        · change Set.piecewise (Set.Iic t) η branch t = branch t
          rw [(Set.Iic t).piecewise_eq_of_mem η branch
            (Set.mem_Iic.mpr (le_refl t)), hjoin]
        · exact (Set.Iic t).piecewise_eq_of_notMem η branch
            (show s ∉ Set.Iic t from not_le.mpr hlt)
      rw [hζs]
      refine ⟨hbranchU hs_new, ?_⟩
      have htarget : γ s ∈ φ.target := hγtarget hs_new
      have hsource : branch s ∈ φ.source := φ.map_target htarget
      rw [hφeq hsource]
      exact φ.right_inv htarget

omit [IsManifold I ∞ M] in
theorem contDiffOn
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞ F U)
    (hγ :
      ContMDiffOn 𝓘(Real, Real) I 1 γ (Set.Icc a b))
    (hη : isLiftOn F γ U e₀ a b η) :
    ContDiffOn Real 1 η (Set.Icc a b) := by
  intro x hx
  have hxU : η x ∈ U := hη.mapsTo hx
  obtain ⟨φ, hxφ, hφeq⟩ := hloc ⟨η x, hxU⟩
  have hxTarget : γ x ∈ φ.target := by
    rw [← (hη.2.2 x hx).2, hφeq hxφ]
    exact φ.map_source hxφ
  have hφsymm :
      ContMDiffAt I 𝓘(Real, E) 1 (φ.symm : M → E) (γ x) :=
    (φ.contMDiffOn_invFun.contMDiffAt
      (φ.open_target.mem_nhds hxTarget)).of_le (by norm_num)
  have hbranch :
      ContDiffWithinAt Real 1 ((φ.symm : M → E) ∘ γ)
        (Set.Icc a b) x :=
    (hφsymm.comp_contMDiffWithinAt x (hγ x hx)).contDiffWithinAt
  have hevSource : ∀ᶠ y in 𝓝[Set.Icc a b] x, η y ∈ φ.source :=
    (hη.continuousOn x hx).preimage_mem_nhdsWithin
      (φ.open_source.mem_nhds hxφ)
  have heq :
      η =ᶠ[𝓝[Set.Icc a b] x] ((φ.symm : M → E) ∘ γ) := by
    filter_upwards [hevSource, self_mem_nhdsWithin] with y hySource hy
    change η y = φ.symm (γ y)
    rw [← (hη.2.2 y hy).2, hφeq hySource]
    exact (φ.left_inv hySource).symm
  exact hbranch.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hx)

omit [IsManifold I ∞ M] in
theorem eqOn_of_eq
    {e₁ e₂ : E} {t₀ : Real}
    (hU : IsOpen U)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞ F U)
    (hη : isLiftOn F γ U e₁ a b η)
    (hζ : isLiftOn F γ U e₂ a b ζ)
    (ht₀ : t₀ ∈ Set.Icc a b)
    (heq₀ : η t₀ = ζ t₀) :
    Set.EqOn η ζ (Set.Icc a b) := by
  let Uo : Opens E := ⟨U, hU⟩
  let fU : Uo → M := fun x ↦ F x
  have hlocU :
      IsLocalDiffeomorph 𝓘(Real, E) I ∞ fU :=
    isLocalDiffeomorph_restrict_open Uo hloc
  let ηU : Set.Icc a b → Uo :=
    fun s ↦ ⟨η s, hη.mapsTo s.property⟩
  let ζU : Set.Icc a b → Uo :=
    fun s ↦ ⟨ζ s, hζ.mapsTo s.property⟩
  have hηU : Continuous ηU := by
    exact (continuousOn_iff_continuous_domRestrict.mp hη.continuousOn).codRestrict
      (fun s ↦ hη.mapsTo s.property)
  have hζU : Continuous ζU := by
    exact (continuousOn_iff_continuous_domRestrict.mp hζ.continuousOn).codRestrict
      (fun s ↦ hζ.mapsTo s.property)
  have hcomp : fU ∘ ηU = fU ∘ ζU := by
    funext s
    exact (hη.2.2 s s.property).2.trans (hζ.2.2 s s.property).2.symm
  let : PreconnectedSpace (Set.Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hpoint : ηU ⟨t₀, ht₀⟩ = ζU ⟨t₀, ht₀⟩ := by
    apply Subtype.ext
    exact heq₀
  have heq : ηU = ζU :=
    (T2Space.isSeparatedMap fU).eq_of_comp_eq
      hlocU.isLocalHomeomorph.isLocallyInjective
      hηU hζU hcomp ⟨t₀, ht₀⟩ hpoint
  intro s hs
  have := congrFun heq ⟨s, hs⟩
  exact congrArg Subtype.val this

omit [IsManifold I ∞ M] in
theorem eqOn
    (hab : a ≤ b) (hU : IsOpen U)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞ F U)
    (hη : isLiftOn F γ U e₀ a b η)
    (hζ : isLiftOn F γ U e₀ a b ζ) :
    Set.EqOn η ζ (Set.Icc a b) :=
  eqOn_of_eq hU hloc hη hζ ⟨le_rfl, hab⟩
    (hη.2.1.trans hζ.2.1.symm)

omit [IsManifold I ∞ M] in
theorem exists_of_compact
    [T2Space M]
    {K : Set E}
    (hab : a ≤ b) (hU : IsOpen U)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞ F U)
    (hγ : ContinuousOn γ (Set.Icc a b))
    (he₀U : e₀ ∈ U) (hγa : F e₀ = γ a)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hfence :
      ∀ {t : Real}, t ∈ Set.Icc a b →
        ∀ {η : Real → E}, isLiftOn F γ U e₀ a t η → η t ∈ K) :
    ∃ η : Real → E, isLiftOn F γ U e₀ a b η := by
  classical
  let S : Set Real :=
    {t | t ∈ Set.Icc a b ∧ ∃ η : Real → E, isLiftOn F γ U e₀ a t η}
  have haS : a ∈ S := by
    refine ⟨⟨le_rfl, hab⟩, fun _ ↦ e₀, continuousOn_const, rfl, ?_⟩
    intro s hs
    have hs_eq : s = a := le_antisymm hs.2 hs.1
    subst s
    exact ⟨he₀U, hγa⟩
  have hSne : S.Nonempty := ⟨a, haS⟩
  have hSbdd : BddAbove S := ⟨b, fun t ht ↦ ht.1.2⟩
  let t₀ : Real := sSup S
  have hat₀ : a ≤ t₀ := le_csSup hSbdd haS
  have ht₀b : t₀ ≤ b := csSup_le hSne (fun t ht ↦ ht.1.2)
  have ht₀Icc : t₀ ∈ Set.Icc a b := ⟨hat₀, ht₀b⟩
  have ht₀S : t₀ ∈ S := by
    rcases hat₀.eq_or_lt with hat₀eq | hat₀lt
    · rw [← hat₀eq]
      exact haS
    · have ht₀cl : t₀ ∈ closure S := csSup_mem_closure hSne hSbdd
      obtain ⟨u, huS, hutend⟩ := mem_closure_iff_seq_limit.mp ht₀cl
      let ηn : Nat → Real → E := fun n ↦ Classical.choose (huS n).2
      have hηn : ∀ n, isLiftOn F γ U e₀ a (u n) (ηn n) :=
        fun n ↦ Classical.choose_spec (huS n).2
      let zseq : Nat → E := fun n ↦ ηn n (u n)
      have hzseqK : ∀ n, zseq n ∈ K :=
        fun n ↦ hfence (huS n).1 (hηn n)
      obtain ⟨z, hzK, ψ, hψmono, hzψtend⟩ :=
        hK.tendsto_subseq hzseqK
      have hzU : z ∈ U := hKU hzK
      have huψtend : Tendsto (u ∘ ψ) atTop (𝓝 t₀) :=
        hutend.comp hψmono.tendsto_atTop
      have huψIcc : ∀ n, u (ψ n) ∈ Set.Icc a b :=
        fun n ↦ (huS (ψ n)).1
      have hγψtend : Tendsto (γ ∘ u ∘ ψ) atTop (𝓝 (γ t₀)) := by
        exact (hγ t₀ ht₀Icc).tendsto.comp <|
          tendsto_nhdsWithin_iff.mpr
            ⟨huψtend, Filter.Eventually.of_forall huψIcc⟩
      have hFψtend :
          Tendsto (F ∘ zseq ∘ ψ) atTop (𝓝 (F z)) := by
        exact (hloc ⟨z, hzU⟩).contMDiffAt.continuousAt.tendsto.comp hzψtend
      have hFz : F z = γ t₀ := by
        apply tendsto_nhds_unique hFψtend
        convert hγψtend using 1
        funext n
        exact (hηn (ψ n)).2.2 (u (ψ n))
          ⟨(huS (ψ n)).1.1, le_rfl⟩ |>.2
      obtain ⟨φ, hzφ, hφeq⟩ := hloc ⟨z, hzU⟩
      let V : Set M := φ.target ∩ (φ.symm : M → E) ⁻¹' U
      have hVopen : IsOpen V := by
        exact φ.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
          φ.open_target hU
      have hγt₀V : γ t₀ ∈ V := by
        refine ⟨?_, ?_⟩
        · rw [← hFz, hφeq hzφ]
          exact φ.map_source hzφ
        · change φ.symm (γ t₀) ∈ U
          rw [← hFz, hφeq hzφ]
          have hleft : φ.symm (φ z) = z := by
            change φ.toPartialEquiv.symm (φ.toPartialEquiv z) = z
            exact φ.toPartialEquiv.left_inv hzφ
          rw [hleft]
          exact hzU
      have hpre : γ ⁻¹' V ∈ 𝓝[Set.Icc a b] t₀ :=
        (hγ t₀ ht₀Icc).preimage_mem_nhdsWithin
          (hVopen.mem_nhds hγt₀V)
      rw [mem_nhdsWithin] at hpre
      obtain ⟨W, hWopen, ht₀W, hWsub⟩ := hpre
      obtain ⟨c, d, ht₀cd, hcdW⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (hWopen.mem_nhds ht₀W)
      have hzψsource : ∀ᶠ n in atTop, zseq (ψ n) ∈ φ.source :=
        hzψtend (φ.open_source.mem_nhds hzφ)
      have huψcd : ∀ᶠ n in atTop, u (ψ n) ∈ Set.Ioo c d :=
        huψtend (isOpen_Ioo.mem_nhds ht₀cd)
      obtain ⟨n, hnz, hnu⟩ := (hzψsource.and huψcd).exists
      have hun_le : u (ψ n) ≤ t₀ :=
        le_csSup hSbdd (huS (ψ n))
      rcases hun_le.eq_or_lt with hun_eq | hun_lt
      · rw [← hun_eq]
        exact huS (ψ n)
      · have hgood :
            ∀ s ∈ Set.Icc (u (ψ n)) t₀, γ s ∈ V := by
          intro s hs
          apply hWsub
          refine ⟨hcdW ?_, ?_⟩
          · exact ⟨hnu.1.trans_le hs.1, hs.2.trans_lt ht₀cd.2⟩
          · exact ⟨(huS (ψ n)).1.1.trans hs.1, hs.2.trans ht₀b⟩
        obtain ⟨η₀, hη₀⟩ :=
          (hηn (ψ n)).extend (huS (ψ n)).1.1
            (hγ.mono (Set.Icc_subset_Icc le_rfl ht₀b))
            φ hnz hφeq
            (fun s hs ↦ (hgood s hs).1)
            (fun s hs ↦ (hgood s hs).2)
        exact ⟨ht₀Icc, η₀, hη₀⟩
  have ht₀eq : t₀ = b := by
    apply le_antisymm ht₀b
    by_contra hnot
    have ht₀ltb : t₀ < b := lt_of_not_ge hnot
    obtain ⟨η₀, hη₀⟩ := ht₀S.2
    have hzU : η₀ t₀ ∈ U :=
      hη₀.mapsTo ⟨hat₀, le_rfl⟩
    obtain ⟨φ, hzφ, hφeq⟩ := hloc ⟨η₀ t₀, hzU⟩
    let V : Set M := φ.target ∩ (φ.symm : M → E) ⁻¹' U
    have hVopen : IsOpen V := by
      exact φ.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
        φ.open_target hU
    have hγt₀V : γ t₀ ∈ V := by
      refine ⟨?_, ?_⟩
      · rw [← (hη₀.2.2 t₀ ⟨hat₀, le_rfl⟩).2, hφeq hzφ]
        exact φ.map_source hzφ
      · change φ.symm (γ t₀) ∈ U
        rw [← (hη₀.2.2 t₀ ⟨hat₀, le_rfl⟩).2, hφeq hzφ]
        have hleft : φ.symm (φ (η₀ t₀)) = η₀ t₀ := by
          change φ.toPartialEquiv.symm (φ.toPartialEquiv (η₀ t₀)) = η₀ t₀
          exact φ.toPartialEquiv.left_inv hzφ
        rw [hleft]
        exact hzU
    have hpre : γ ⁻¹' V ∈ 𝓝[Set.Icc a b] t₀ :=
      (hγ t₀ ht₀Icc).preimage_mem_nhdsWithin
        (hVopen.mem_nhds hγt₀V)
    have hIcoSub : Set.Ico t₀ b ⊆ Set.Icc a b :=
      fun s hs ↦ ⟨hat₀.trans hs.1, hs.2.le⟩
    have hright : γ ⁻¹' V ∈ 𝓝[Set.Ico t₀ b] t₀ :=
      (nhdsWithin_mono t₀ hIcoSub) hpre
    rw [nhdsWithin_Ico_eq_nhdsGE ht₀ltb,
      mem_nhdsGE_iff_exists_Icc_subset] at hright
    obtain ⟨u, ht₀u, huV⟩ := hright
    let u₁ : Real := min u b
    have ht₀u₁ : t₀ < u₁ := lt_min ht₀u ht₀ltb
    have hu₁b : u₁ ≤ b := min_le_right _ _
    have hu₁u : u₁ ≤ u := min_le_left _ _
    have hgood : ∀ s ∈ Set.Icc t₀ u₁, γ s ∈ V :=
      fun s hs ↦ huV ⟨hs.1, hs.2.trans hu₁u⟩
    obtain ⟨η₁, hη₁⟩ :=
      hη₀.extend hat₀
        (hγ.mono (Set.Icc_subset_Icc le_rfl hu₁b))
        φ hzφ hφeq
        (fun s hs ↦ (hgood s hs).1)
        (fun s hs ↦ (hgood s hs).2)
    have hu₁S : u₁ ∈ S :=
      ⟨⟨hat₀.trans ht₀u₁.le, hu₁b⟩, η₁, hη₁⟩
    exact (not_le.mpr ht₀u₁) (le_csSup hSbdd hu₁S)
  rw [← ht₀eq]
  exact ht₀S.2

end isLiftOn

namespace isLiftOn

theorem append_mid_eq
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace Real E₁]
    {H₁ : Type*} [TopologicalSpace H₁]
    {J : ModelWithCorners Real E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {F : E₁ → M₁} {U : Set E₁} {x y z : M₁}
    {p : Path x y} {c : Path y z}
    {A P : Real → E₁} {e₀ : E₁}
    (hU : IsOpen U)
    (hloc : IsLocalDiffeomorphOn 𝓘(Real, E₁) J ∞ F U)
    (hA : isLiftOn F p.extend U e₀ 0 1 A)
    (hP : isLiftOn F (p.trans c).extend U e₀ 0 1 P) :
    P (1 / 2) = A 1 := by
  let γp : Real → M₁ := fun t => p.extend (2 * t)
  have hscale : Set.MapsTo (fun t : Real => 2 * t)
      (Set.Icc 0 (1 / 2)) (Set.Icc 0 1) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hA' : isLiftOn F γp U e₀ 0 (1 / 2) (fun t => A (2 * t)) := by
    refine ⟨hA.continuousOn.comp
      (continuous_const.mul continuous_id).continuousOn hscale, ?_, ?_⟩
    · simpa only [mul_zero] using hA.2.1
    · intro t ht
      have ht' : 2 * t ∈ Set.Icc (0 : Real) 1 := hscale ht
      exact ⟨hA.mapsTo ht', hA.2.2 (2 * t) ht' |>.2⟩
  have hPleft : isLiftOn F γp U e₀ 0 (1 / 2) P := by
    refine ⟨hP.continuousOn.mono ?_, hP.2.1, ?_⟩
    · intro t ht
      exact ⟨ht.1, ht.2.trans (by norm_num)⟩
    · intro t ht
      have ht' : t ∈ Set.Icc (0 : Real) 1 :=
        ⟨ht.1, ht.2.trans (by norm_num)⟩
      refine ⟨hP.mapsTo ht', ?_⟩
      change F (P t) = p.extend (2 * t)
      rw [← Path.extend_trans_of_le_half p c ht.2]
      exact hP.2.2 t ht' |>.2
  have heq := hPleft.eqOn (by norm_num) hU hloc hA'
  convert heq ⟨by norm_num, le_rfl⟩ using 1
  all_goals norm_num

theorem cancel_right
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace Real E₁]
    {H₁ : Type*} [TopologicalSpace H₁]
    {J : ModelWithCorners Real E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {F : E₁ → M₁} {U : Set E₁} {x y z : M₁}
    {p q : Path x y} {c : Path y z}
    {P Q : Real → E₁} {e₀ e₁ : E₁}
    (hU : IsOpen U)
    (hloc : IsLocalDiffeomorphOn 𝓘(Real, E₁) J ∞ F U)
    (hP : isLiftOn F (p.trans c).extend U e₀ 0 1 P)
    (hQ : isLiftOn F (q.trans c).extend U e₁ 0 1 Q)
    (hend : P 1 = Q 1) :
    P (1 / 2) = Q (1 / 2) := by
  let γc : Real → M₁ := fun t => c.extend (2 * t - 1)
  have hsub : Set.Icc (1 / 2 : Real) 1 ⊆ Set.Icc (0 : Real) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hPright : isLiftOn F γc U (P (1 / 2)) (1 / 2) 1 P := by
    refine ⟨hP.continuousOn.mono hsub, rfl, ?_⟩
    intro t ht
    have ht' : t ∈ Set.Icc (0 : Real) 1 := hsub ht
    refine ⟨hP.mapsTo ht', ?_⟩
    change F (P t) = c.extend (2 * t - 1)
    rw [← Path.extend_trans_of_half_le p c ht.1]
    exact hP.2.2 t ht' |>.2
  have hQright : isLiftOn F γc U (Q (1 / 2)) (1 / 2) 1 Q := by
    refine ⟨hQ.continuousOn.mono hsub, rfl, ?_⟩
    intro t ht
    have ht' : t ∈ Set.Icc (0 : Real) 1 := hsub ht
    refine ⟨hQ.mapsTo ht', ?_⟩
    change F (Q t) = c.extend (2 * t - 1)
    rw [← Path.extend_trans_of_half_le q c ht.1]
    exact hQ.2.2 t ht' |>.2
  exact hPright.eqOn_of_eq hU hloc hQright
    ⟨by norm_num, le_rfl⟩ hend ⟨le_rfl, by norm_num⟩

theorem end_eq_of_append
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace Real E₁]
    {H₁ : Type*} [TopologicalSpace H₁]
    {J : ModelWithCorners Real E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {F : E₁ → M₁} {U : Set E₁} {x y z : M₁}
    {p q : Path x y} {c : Path y z}
    {A B P Q : Real → E₁} {e₀ e₁ : E₁}
    (hU : IsOpen U)
    (hloc : IsLocalDiffeomorphOn 𝓘(Real, E₁) J ∞ F U)
    (hA : isLiftOn F p.extend U e₀ 0 1 A)
    (hB : isLiftOn F q.extend U e₁ 0 1 B)
    (hP : isLiftOn F (p.trans c).extend U e₀ 0 1 P)
    (hQ : isLiftOn F (q.trans c).extend U e₁ 0 1 Q)
    (hend : P 1 = Q 1) :
    A 1 = B 1 := by
  exact (append_mid_eq hU hloc hA hP).symm.trans
    ((cancel_right hU hloc hP hQ hend).trans (append_mid_eq hU hloc hB hQ))

end isLiftOn

end DifferentialGeometry
