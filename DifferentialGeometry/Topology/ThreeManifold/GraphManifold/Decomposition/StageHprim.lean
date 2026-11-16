module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageFaceDisjoint
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageFaceModel
public import DifferentialGeometry.Topology.Ehresmann.DiskPieceCompactDomain
public import DifferentialGeometry.Topology.Maps.Proper.FibreNeighborhood
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}}

theorem exists_edge_tube (P : EdgeBundle W) {Ω : Set W.Carrier} (hΩ : IsOpen Ω)
    {c : P.Base} (hc : P.disk c ⊆ Ω) :
    ∃ V : TopologicalSpace.Opens P.Base, c ∈ V ∧ ∀ c' ∈ V, P.disk c' ⊆ Ω := by
  have : LocallyCompactSpace P.Base :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 1)) P.Base
  let Y := {x : P.source // P.height x ≤ P.level}
  let g : Y → W.Carrier := fun y => (y.1 : W.Carrier)
  let f : Y → P.Base := fun y => P.proj y.1
  have hg : Topology.IsInducing g :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  have hfc : Continuous f := P.proj.continuous.comp continuous_subtype_val
  have hproper : IsProperMap f := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hfc, fun K hK => ?_⟩
    have h := P.proper K hK
    rw [hg.isCompact_iff]
    have heq : g '' (f ⁻¹' K) =
        Subtype.val '' {x : P.source | P.proj x ∈ K ∧ P.height x ≤ P.level} := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.1, ⟨hy, y.2⟩, rfl⟩
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        exact ⟨⟨x, hx2⟩, hx1, rfl⟩
    rw [heq]
    exact h
  let N : Set Y := {y | (y.1 : W.Carrier) ∈ Ω}
  have hN : IsOpen N := hΩ.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hfib : f ⁻¹' {c} ⊆ N := by
    rintro ⟨x, hxlevel⟩ hx
    exact hc ⟨x, ⟨hx, hxlevel⟩, rfl⟩
  obtain ⟨V, hV, hcV, hVsub⟩ :=
    DifferentialGeometry.Topology.exists_isOpen_fibre_subset_of_isClosedMap
      hproper.isClosedMap hN hfib
  refine ⟨⟨V, hV⟩, hcV, ?_⟩
  intro c' hc' z hz
  obtain ⟨x, ⟨hxproj, hxlevel⟩, rfl⟩ := hz
  have hyV : (⟨x, hxlevel⟩ : Y) ∈ f ⁻¹' V := by
    change P.proj x ∈ V
    rw [hxproj]
    exact hc'
  exact hVsub hyV

variable {n : ℕ} {E : BoundaryTori W n} {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
  (R : CutRows A D)

namespace CutRows

open DifferentialGeometry.Topology.Handle in
theorem disk_nonempty (c : R.edge.Base) : (R.edge.disk c).Nonempty := by
  obtain ⟨φ, -, hφ⟩ := R.edge.fibre_disk c
  exact ⟨φ ⟨0, by simp⟩, hφ ▸ mem_range_self _⟩

theorem label_eq_of_disk [IsEmpty (Fin n)]
    (hKR : ∀ i, pieceBoundary (A.zero.piece i) ∩ D.slimSet ⊆
      Topology.relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet)
    (hNew : ∀ e : R.slimPieces.NewEnd, R.slimPieces.endSet e.1 ⊆ D.M₂) (c : R.edge.Base)
    {F₁ F₂ : R.slimPieces.ResidualFace} (h₁ : R.edge.disk c ⊆ R.slimPieces.residualSet F₁)
    (h₂ : R.edge.disk c ⊆ R.slimPieces.residualSet F₂) : F₁ = F₂ := by
  by_contra hne
  obtain ⟨z, hz⟩ := R.disk_nonempty c
  exact disjoint_left.1 (residualSet_disjoint R hKR hNew hne) (h₁ hz) (h₂ hz)

theorem mfderiv_ne_zero_of_eq (e : R.edge.EdgeEnd) (Fl : R.slimPieces.ResidualFace)
    (hdisk : R.edge.disk e.1 ⊆ R.slimPieces.residualSet Fl) (b : R.edge.Base → ℝ)
    (U₀ : TopologicalSpace.Opens R.edge.Base) (heU₀ : e.1 ∈ U₀)
    (hb : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U₀)
    (hEq : ∀ x (hx : x ∈ R.edge.source), x ∈ (R.slimPieces.residualNear Fl : Set W.Carrier) →
      R.slimPieces.residualFn Fl x = b (R.edge.proj ⟨x, hx⟩)) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e.1 ≠ 0 := by
  obtain ⟨z, hzdisk⟩ := R.disk_nonempty e.1
  have hmem := hdisk hzdisk
  obtain ⟨x, ⟨hxc, hxh⟩, rfl⟩ := hzdisk
  have hFne := R.slimPieces.residualFn_mfderiv_ne_zero Fl hmem
  have hF : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (R.slimPieces.residualFn Fl) (x : W.Carrier) := by
    by_contra hn
    exact hFne (mfderiv_zero_of_not_mdifferentiableAt hn)
  have hnear : (x : W.Carrier) ∈ (R.slimPieces.residualNear Fl : Set W.Carrier) :=
    R.slimPieces.residualSet_subset_residualNear Fl hmem
  have hev : (fun w : R.edge.source => R.slimPieces.residualFn Fl w) =ᶠ[nhds x]
      b ∘ R.edge.proj := by
    have hopen : IsOpen {w : R.edge.source |
        (w.1 : W.Carrier) ∈ (R.slimPieces.residualNear Fl : Set W.Carrier)} :=
      (R.slimPieces.residualNear Fl).isOpen.preimage continuous_subtype_val
    filter_upwards [hopen.mem_nhds hnear] with w hw
    exact hEq w.1 w.2 hw
  have hpd : MDifferentiableAt W.model (𝓡 1) R.edge.proj x :=
    (R.edge.proj_smooth x).mdifferentiableAt (by simp)
  have hbd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) b (R.edge.proj x) :=
    (hb.contMDiffAt (U₀.isOpen.mem_nhds (by rw [hxc]; exact heU₀))).mdifferentiableAt (by simp)
  have h := DifferentialGeometry.Geometry.Collapse.EdgeDisk.mfderiv_ne_zero_of_descent
    R.edge.source x hpd hbd hF hFne hev
  rwa [hxc] at h

theorem hprim_of_eq [IsEmpty (Fin n)] (F : JunctionFaceFacts A D R)
    (hKR : ∀ i, pieceBoundary (A.zero.piece i) ∩ D.slimSet ⊆
      Topology.relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet)
    (hCM : ∀ c : R.edge.Base, c ∈ R.edge.cbase ↔ ∃ x ∈ R.edge.disk c, x ∈ D.M₂)
    (e : R.edge.EdgeEnd) (b : R.edge.Base → ℝ) (U₀ : TopologicalSpace.Opens R.edge.Base)
    (heU₀ : e.1 ∈ U₀) (hb : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U₀)
    (hEq : ∀ x (hx : x ∈ R.edge.source),
      x ∈ (R.slimPieces.residualNear (F.horizontal e) : Set W.Carrier) →
      R.slimPieces.residualFn (F.horizontal e) x = b (R.edge.proj ⟨x, hx⟩)) :
    ∃ U : TopologicalSpace.Opens R.edge.Base, e.1 ∈ U ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e.1 ≠ 0 ∧
      R.edge.cbase ∩ U = {c | c ∈ U ∧ 0 ≤ b c} ∧
      ∃ N' : Set W.Carrier, IsOpen N' ∧ R.edge.rim e.1 ⊆ N' ∧ ∀ x ∈ N',
        ∃ hx : x ∈ R.edge.source,
          R.slimPieces.residualFn (F.horizontal e) x = b (R.edge.proj ⟨x, hx⟩) := by
  have hmodel : ∀ x ∈ R.edge.disk e.1, ∃ O : Set W.Carrier,
      IsOpen O ∧ x ∈ O ∧ O ⊆ (R.slimPieces.residualNear (F.horizontal e) : Set W.Carrier) ∧
      (∀ y ∈ O, y ∈ D.M₂ ↔ 0 ≤ R.slimPieces.residualFn (F.horizontal e) y) ∧
      ∀ y ∈ O, R.slimPieces.residualFn (F.horizontal e) y = 0 →
        y ∈ R.slimPieces.residualSet (F.horizontal e) :=
    fun x hx => exists_faceModel R F hKR (F.horizontal e) (F.horizontal_disk e hx)
  choose! O hOo hxO hOn hOM hO0 using hmodel
  let Ω : Set W.Carrier := ⋃ x ∈ R.edge.disk e.1, O x
  have hΩo : IsOpen Ω := isOpen_biUnion fun x hx => hOo x hx
  have hdΩ : R.edge.disk e.1 ⊆ Ω := fun x hx => mem_biUnion hx (hxO x hx)
  have hΩ : ∀ z ∈ Ω, z ∈ (R.slimPieces.residualNear (F.horizontal e) : Set W.Carrier) ∧
      (z ∈ D.M₂ ↔ 0 ≤ R.slimPieces.residualFn (F.horizontal e) z) := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
    exact ⟨hOn x hx hzx, hOM x hx z hzx⟩
  obtain ⟨V, heV, hV⟩ := exists_edge_tube R.edge hΩo hdΩ
  have hdiskb : ∀ c : R.edge.Base, ∀ x ∈ R.edge.disk c, ∃ hx : x ∈ R.edge.source,
      R.edge.proj ⟨x, hx⟩ = c := by
    rintro c x ⟨z, ⟨hz, -⟩, rfl⟩
    exact ⟨z.2, hz⟩
  have hbval : ∀ c ∈ V, ∀ x ∈ R.edge.disk c, R.slimPieces.residualFn (F.horizontal e) x = b c := by
    intro c hc x hx
    obtain ⟨hxs, hxc⟩ := hdiskb c x hx
    rw [← hxc]
    exact hEq x hxs (hΩ x (hV c hc hx)).1
  refine ⟨V ⊓ U₀, ⟨heV, heU₀⟩, hb.mono inf_le_right,
    R.mfderiv_ne_zero_of_eq e (F.horizontal e) (F.horizontal_disk e) b U₀ heU₀ hb hEq,
    ?_, ?_⟩
  · ext c
    constructor
    · rintro ⟨hcb, hcU⟩
      obtain ⟨x, hx, hxM⟩ := (hCM c).1 hcb
      have h1 := (hΩ x (hV c hcU.1 hx)).2.1 hxM
      rw [hbval c hcU.1 x hx] at h1
      exact ⟨hcU, h1⟩
    · rintro ⟨hcU, hc0⟩
      obtain ⟨x, hx⟩ := R.disk_nonempty c
      refine ⟨(hCM c).2 ⟨x, hx, ?_⟩, hcU⟩
      refine (hΩ x (hV c hcU.1 hx)).2.2 ?_
      rw [hbval c hcU.1 x hx]
      exact hc0
  · refine ⟨(R.slimPieces.residualNear (F.horizontal e) : Set W.Carrier) ∩ R.edge.source,
      (R.slimPieces.residualNear (F.horizontal e)).isOpen.inter R.edge.source.isOpen, ?_,
      fun x hx => ⟨hx.2, hEq x hx.2 hx.1⟩⟩
    rintro x ⟨z, ⟨hz, hh⟩, rfl⟩
    exact ⟨R.slimPieces.residualSet_subset_residualNear (F.horizontal e)
      (F.horizontal_disk e ⟨z, ⟨hz, hh.le⟩, rfl⟩), z.2⟩

end CutRows

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
