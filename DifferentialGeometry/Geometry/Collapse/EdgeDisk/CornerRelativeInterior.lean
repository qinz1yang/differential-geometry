module

public import DifferentialGeometry.Topology.Ehresmann.CornerTubeChart
public import DifferentialGeometry.Topology.Maps.RelativeInteriorRemoval

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse.EdgeDisk

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Ehresmann

theorem relInterior_edge_iff_of_cornerTube {Y : Type*} [TopologicalSpace Y]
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

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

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

end DifferentialGeometry.Geometry.Collapse.EdgeDisk
