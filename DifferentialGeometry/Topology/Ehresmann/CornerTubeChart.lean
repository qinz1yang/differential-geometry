module

public import DifferentialGeometry.Analysis.LinearAlgebra.RankTwoSurjective
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.InverseFunction
public import DifferentialGeometry.Topology.RelativeInterior.RelativeInteriorRemoval
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Ehresmann

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

theorem exists_rankTwo_descended_chart (hEB : Module.finrank ℝ EB = 2) {f : Y → B} {x₀ : Y}
    (hf : MDifferentiableAt I IB f x₀) {T h : Y → ℝ} {V : TopologicalSpace.Opens B}
    (hx₀ : f x₀ ∈ V) {Tb hb : B → ℝ} (hTb : ContMDiffOn IB 𝓘(ℝ) ∞ Tb V)
    (hhb : ContMDiffOn IB 𝓘(ℝ) ∞ hb V)
    (hdesc : (fun z => (T z, h z)) =ᶠ[𝓝 x₀] fun z => (Tb (f z), hb (f z)))
    (hrank : Surjective (mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun z => (T z, h z)) x₀)) :
    ∃ Φ : PartialDiffeomorph IB 𝓘(ℝ, ℝ × ℝ) B (ℝ × ℝ) ∞,
      f x₀ ∈ Φ.source ∧ Φ.source ⊆ V ∧ ∀ c ∈ Φ.source, Φ c = (Tb c, hb c) := by
  have : CompleteSpace EB := FiniteDimensional.completeSpace ℝ EB
  let Q : B → ℝ × ℝ := fun c => (Tb c, hb c)
  have hQ : ContMDiffOn IB 𝓘(ℝ, ℝ × ℝ) ∞ Q V := hTb.prodMk_space hhb
  have hQd : MDifferentiableAt IB 𝓘(ℝ, ℝ × ℝ) Q (f x₀) :=
    ((hQ (f x₀) hx₀).contMDiffAt (V.isOpen.mem_nhds hx₀)).mdifferentiableAt (by simp)
  have hcomp : mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun z => (T z, h z)) x₀ =
      (mfderiv IB 𝓘(ℝ, ℝ × ℝ) Q (f x₀)).comp (mfderiv I IB f x₀) := by
    rw [hdesc.mfderiv_eq]
    exact mfderiv_comp x₀ hQd hf
  have hsurj : Surjective ((mfderiv IB 𝓘(ℝ, ℝ × ℝ) Q (f x₀) : EB →L[ℝ] ℝ × ℝ).toLinearMap ∘ₗ
      (mfderiv I IB f x₀ : E →L[ℝ] EB).toLinearMap) := by
    intro v
    obtain ⟨w, hw⟩ := hrank v
    refine ⟨w, ?_⟩
    rw [hcomp] at hw
    exact hw
  have hbij := Analysis.LinearAlgebra.bijective_of_comp_surjective_of_finrank_eq_two hEB _ _ hsurj
  have hinv : (mfderiv IB 𝓘(ℝ, ℝ × ℝ) Q (f x₀)).IsInvertible := by
    let L : EB →L[ℝ] ℝ × ℝ := mfderiv IB 𝓘(ℝ, ℝ × ℝ) Q (f x₀)
    have hL : Bijective L := hbij
    exact ⟨(LinearEquiv.ofBijective (L : EB →ₗ[ℝ] ℝ × ℝ) hL).toContinuousLinearEquiv, rfl⟩
  obtain ⟨Φ', hx₀Φ', hEq⟩ :=
    DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      V.isOpen hx₀ hQ hinv
  refine ⟨DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ' (Φ'.source ∩ V)
    (Φ'.open_source.inter V.isOpen), ?_, ?_, ?_⟩
  · change f x₀ ∈ Φ'.source ∩ (Φ'.source ∩ V)
    exact ⟨hx₀Φ', hx₀Φ', hx₀⟩
  · intro c hc
    exact hc.2.2
  · intro c hc
    exact (hEq hc.1).symm

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [IsManifold IB ∞ B] in
theorem exists_open_tube_subset {f : Y → B} (hf : IsClosedMap f) {N : Set Y} (hN : IsOpen N)
    {c₀ : B} (hfib : f ⁻¹' {c₀} ⊆ N) {V : Set B} (hV : IsOpen V) (hc₀ : c₀ ∈ V) :
    ∃ U : Set B, IsOpen U ∧ c₀ ∈ U ∧ U ⊆ V ∧ f ⁻¹' U ⊆ N := by
  refine ⟨V ∩ (f '' Nᶜ)ᶜ, hV.inter (hf _ hN.isClosed_compl).isOpen_compl, ⟨hc₀, ?_⟩,
    inter_subset_left, ?_⟩
  · rintro ⟨y, hy, hyc⟩
    exact hy (hfib hyc)
  · intro y hy
    by_contra hyN
    exact hy.2 ⟨y, hyN, rfl⟩

theorem exists_corner_chart_of_surjective_mfderiv (hEB : Module.finrank ℝ EB = 2) {f : Y → B}
    (hfc : Continuous f) (hfcl : IsClosedMap f) {c₀ : B} {T h : Y → ℝ}
    {V : TopologicalSpace.Opens B} (hc₀ : c₀ ∈ V) {Tb hb : B → ℝ}
    (hTb : ContMDiffOn IB 𝓘(ℝ) ∞ Tb V) (hhb : ContMDiffOn IB 𝓘(ℝ) ∞ hb V)
    (hdesc : ∀ y, f y ∈ V → T y = Tb (f y) ∧ h y = hb (f y)) (hcen : Tb c₀ = 0 ∧ hb c₀ = 0)
    {x₀ : Y} (hx₀ : f x₀ = c₀) (hf : MDifferentiableAt I IB f x₀)
    (hrank : Surjective (mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun z => (T z, h z)) x₀))
    {N : Set Y} (hN : IsOpen N) (hfib : f ⁻¹' {c₀} ⊆ N) {Vtx Edg Reg : Set Y}
    (hsign : ∀ y ∈ N, (y ∈ Vtx ↔ h y ≤ 0) ∧ (y ∈ Edg ↔ 0 ≤ h y ∧ T y ≤ 0) ∧
      (y ∈ Reg ↔ 0 ≤ T y ∧ 0 ≤ h y)) :
    ∃ Φ : PartialDiffeomorph IB 𝓘(ℝ, ℝ × ℝ) B (ℝ × ℝ) ∞,
      c₀ ∈ Φ.source ∧ Φ.source ⊆ V ∧ Φ c₀ = (0, 0) ∧ f ⁻¹' Φ.source ⊆ N ∧
      (∀ y, f y ∈ Φ.source → (Φ (f y)).1 = T y ∧ (Φ (f y)).2 = h y) ∧
      ∀ y, f y ∈ Φ.source → (y ∈ Vtx ↔ (Φ (f y)).2 ≤ 0) ∧
        (y ∈ Edg ↔ 0 ≤ (Φ (f y)).2 ∧ (Φ (f y)).1 ≤ 0) ∧
        (y ∈ Reg ↔ 0 ≤ (Φ (f y)).1 ∧ 0 ≤ (Φ (f y)).2) := by
  have hx₀V : f x₀ ∈ V := hx₀ ▸ hc₀
  have hev : (fun z => (T z, h z)) =ᶠ[𝓝 x₀] fun z => (Tb (f z), hb (f z)) := by
    filter_upwards [hfc.continuousAt.preimage_mem_nhds (V.isOpen.mem_nhds hx₀V)] with z hz
    obtain ⟨h1, h2⟩ := hdesc z hz
    rw [h1, h2]
  obtain ⟨Φ₀, hΦ₀x, hΦ₀V, hΦ₀eq⟩ :=
    exists_rankTwo_descended_chart hEB hf hx₀V hTb hhb hev hrank
  rw [hx₀] at hΦ₀x
  obtain ⟨U, hU, hc₀U, hUΦ, hUN⟩ :=
    exists_open_tube_subset hfcl hN hfib Φ₀.open_source hΦ₀x
  let Φ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ₀ U hU
  have hsrc : Φ.source = Φ₀.source ∩ U := rfl
  have happ : ∀ c, Φ c = Φ₀ c := fun _ => rfl
  have hsrcU : Φ.source = U := by rw [hsrc]; exact inter_eq_right.mpr hUΦ
  have hcoord : ∀ y, f y ∈ Φ.source → (Φ (f y)).1 = T y ∧ (Φ (f y)).2 = h y := by
    intro y hy
    rw [hsrcU] at hy
    have hyV : f y ∈ V := hΦ₀V (hUΦ hy)
    rw [happ, hΦ₀eq (f y) (hUΦ hy)]
    obtain ⟨h1, h2⟩ := hdesc y hyV
    exact ⟨h1.symm, h2.symm⟩
  refine ⟨Φ, hsrcU ▸ hc₀U, fun c hc => hΦ₀V (hUΦ (hsrcU ▸ hc)), ?_, ?_, hcoord, ?_⟩
  · rw [happ, hΦ₀eq c₀ hΦ₀x, hcen.1, hcen.2]
  · rw [hsrcU]
    exact hUN
  · intro y hy
    obtain ⟨h1, h2⟩ := hcoord y hy
    have hyN : y ∈ N := hUN (hsrcU ▸ hy)
    rw [h1, h2]
    exact hsign y hyN


private theorem relInterior_edge_iff_of_cornerTube {Y : Type*} [TopologicalSpace Y]
    {M₂ Medge U : Set Y} (hU : IsOpen U) {F : Y → ℝ × ℝ} (hF : ContinuousOn F U)
    (hopen : ∀ p ∈ U, ∀ W ∈ 𝓝 p, F '' W ∈ 𝓝 (F p))
    (hM₂ : ∀ p ∈ U, p ∈ M₂ ↔ 0 ≤ (F p).2)
    (hE : ∀ p ∈ U, p ∈ Medge ↔ 0 ≤ (F p).2 ∧ (F p).1 ≤ 0) {p : Y} (hp : p ∈ U) :
    (p ∈ Subtype.val '' interior (Subtype.val ⁻¹' Medge : Set M₂) ↔
      0 ≤ (F p).2 ∧ (F p).1 < 0) ∧
    (p ∈ M₂ \ Subtype.val '' interior (Subtype.val ⁻¹' Medge : Set M₂) ↔
      0 ≤ (F p).1 ∧ 0 ≤ (F p).2) := by
  have key : p ∈ Subtype.val '' interior (Subtype.val ⁻¹' Medge : Set M₂) ↔
      0 ≤ (F p).2 ∧ (F p).1 < 0 :=
    DifferentialGeometry.Topology.relInterior_edge_iff_of_cornerModel hU hF hopen hM₂ hE hp
  refine ⟨key, ?_⟩
  rw [Set.mem_sdiff, key, hM₂ p hp]
  constructor
  · rintro ⟨hy, hn⟩
    refine ⟨?_, hy⟩
    by_contra hneg
    exact hn ⟨hy, lt_of_not_ge hneg⟩
  · rintro ⟨hx, hy⟩
    exact ⟨hy, fun h => absurd h.2 (not_lt.mpr hx)⟩

theorem relInterior_of_wholeCornerTube (hEB : Module.finrank ℝ EB = 2) {f : Y → B}
    (hfc : Continuous f) (hfcl : IsClosedMap f) (hfo : IsOpenMap f) {c₀ : B} {T h : Y → ℝ}
    {V : TopologicalSpace.Opens B} (hc₀ : c₀ ∈ V) {Tb hb : B → ℝ}
    (hTb : ContMDiffOn IB 𝓘(ℝ) ∞ Tb V) (hhb : ContMDiffOn IB 𝓘(ℝ) ∞ hb V)
    (hdesc : ∀ y, f y ∈ V → T y = Tb (f y) ∧ h y = hb (f y)) (hcen : Tb c₀ = 0 ∧ hb c₀ = 0)
    {x₀ : Y} (hx₀ : f x₀ = c₀) (hf : MDifferentiableAt I IB f x₀)
    (hrank : Surjective (mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun z => (T z, h z)) x₀))
    {N : Set Y} (hN : IsOpen N) (hfib : f ⁻¹' {c₀} ⊆ N) {M₂ Medge : Set Y}
    (hsign : ∀ y ∈ N, (y ∈ M₂ ↔ 0 ≤ h y) ∧ (y ∈ Medge ↔ 0 ≤ h y ∧ T y ≤ 0)) :
    ∃ U : Set B, IsOpen U ∧ c₀ ∈ U ∧ ∀ p, f p ∈ U →
      (p ∈ Subtype.val '' interior (Subtype.val ⁻¹' Medge : Set M₂) ↔ 0 ≤ h p ∧ T p < 0) ∧
      (p ∈ M₂ \ Subtype.val '' interior (Subtype.val ⁻¹' Medge : Set M₂) ↔
        0 ≤ T p ∧ 0 ≤ h p) := by
  obtain ⟨Φ, hc₀Φ, -, -, htube, hcoord, hside⟩ := exists_corner_chart_of_surjective_mfderiv hEB hfc hfcl hc₀
    hTb hhb hdesc hcen hx₀ hf hrank hN hfib (Vtx := {y | h y ≤ 0}) (Edg := Medge)
    (Reg := {y | 0 ≤ T y ∧ 0 ≤ h y}) (fun y hy => ⟨Iff.rfl, (hsign y hy).2, Iff.rfl⟩)
  refine ⟨Φ.source, Φ.open_source, hc₀Φ, fun p hp => ?_⟩
  let U' : Set Y := f ⁻¹' Φ.source
  have hU' : IsOpen U' := Φ.open_source.preimage hfc
  have hFc : ContinuousOn (fun y => Φ (f y)) U' :=
    Φ.contMDiffOn.continuousOn.comp hfc.continuousOn (fun y hy => hy)
  have hopen : ∀ q ∈ U', ∀ W ∈ 𝓝 q, (fun y => Φ (f y)) '' W ∈ 𝓝 (Φ (f q)) := by
    intro q hq W hW
    have h1 : f '' (W ∩ U') ∈ 𝓝 (f q) :=
      hfo.image_mem_nhds (inter_mem hW (hU'.mem_nhds hq))
    have h2 : f '' (W ∩ U') ∩ Φ.source ∈ 𝓝 (f q) := inter_mem h1 (Φ.open_source.mem_nhds hq)
    have h3 := Φ.toOpenPartialHomeomorph.image_mem_nhds hq h2
    refine Filter.mem_of_superset h3 ?_
    rintro _ ⟨c, ⟨⟨y, ⟨hyW, -⟩, rfl⟩, -⟩, rfl⟩
    exact ⟨y, hyW, rfl⟩
  have hM₂' : ∀ q ∈ U', q ∈ M₂ ↔ 0 ≤ (Φ (f q)).2 := by
    intro q hq
    rw [(hcoord q hq).2]
    exact (hsign q (htube hq)).1
  have hE' : ∀ q ∈ U', q ∈ Medge ↔ 0 ≤ (Φ (f q)).2 ∧ (Φ (f q)).1 ≤ 0 := by
    intro q hq
    exact (hside q hq).2.1
  have hres := relInterior_edge_iff_of_cornerTube hU' hFc hopen hM₂' hE' hp
  rw [(hcoord p hp).1, (hcoord p hp).2] at hres
  exact hres

end DifferentialGeometry.Topology.Ehresmann
