module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFaceFunctionsWithCorners
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import DifferentialGeometry.Topology.Ehresmann.CornerTubeChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerPatch
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Topology.Maps.ClosedMap
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} {A : SmoothDecompositionGeometry W E}
  {D : CutChoice A}

namespace CutRows

variable (R : CutRows A D)

theorem fibre_nonempty (c : R.circle.Base) : (R.circle.fibre c).Nonempty := by
  obtain ⟨x, hx⟩ := R.circle.proj_surjective c
  exact ⟨x, x, hx, rfl⟩

variable {R} {c : R.circle.Base} in
theorem mem_cbase_iff_fibre_subset :
    c ∈ R.circle.cbase ↔ R.circle.fibre c ⊆ D.M₃ := by
  have hreg := D.region_circleBundleOfCut_eq_M₃ R.circleFacts
  constructor
  · rintro hc _ ⟨x, hx, rfl⟩
    rw [← hreg]
    have hx' : R.circle.proj x = c := hx
    exact ⟨x, by change R.circle.proj x ∈ R.circle.cbase; rw [hx']; exact hc, rfl⟩
  · intro h
    obtain ⟨_, x, hx, rfl⟩ := R.fibre_nonempty c
    have hm : (x : W.Carrier) ∈ R.circle.region := by
      rw [hreg]
      exact h ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hm
    have : y = x := Subtype.ext hyx
    subst this
    rw [← hx]
    exact hy

theorem exists_frontier_fibre_point {c : R.circle.Base} (hc : c ∈ frontier R.circle.cbase) :
    ∃ x ∈ R.circle.fibre c, x ∉ interior D.M₃ := by
  let M : Set R.circle.domain := R.circle.proj ⁻¹' R.circle.cbase
  have hreg : R.circle.region = D.M₃ := D.region_circleBundleOfCut_eq_M₃ R.circleFacts
  have hMclosed : IsClosed M :=
    R.circle.cbase_compact.isClosed.preimage R.circle.proj.continuous
  have hsurj : Surjective R.circle.proj := R.circle.proj_surjective
  have hsat : R.circle.proj ⁻¹' (R.circle.proj '' M) = M := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      change R.circle.proj x ∈ R.circle.cbase
      change R.circle.proj y ∈ R.circle.cbase at hy
      rw [← hxy]
      exact hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have himg : R.circle.proj '' M = R.circle.cbase := by
    ext b
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hb
      obtain ⟨x, hx⟩ := hsurj b
      exact ⟨x, by simpa [M, hx] using hb, hx⟩
  have hfr : c ∈ frontier (R.circle.proj '' M) := by
    simpa [himg] using hc
  obtain ⟨x, hxfr, hxc⟩ :=
    DifferentialGeometry.Topology.frontier_image_subset_image_frontier_of_isClosedMap
      (isClosedMap_circleBundle_proj R.circleFacts) hsurj
      hMclosed hsat hfr
  refine ⟨x, ?_, ?_⟩
  · exact ⟨x, hxc, rfl⟩
  · intro hxInt
    have hxrel : x ∈ interior M := by
      rw [mem_interior_iff_mem_nhds]
      have hopen : (R.circle.domain : Set W.Carrier) ∩ interior D.M₃ ∈
          𝓝 (x : W.Carrier) :=
        (R.circle.domain.isOpen.inter isOpen_interior).mem_nhds
          ⟨x.property, hxInt⟩
      refine (mem_nhds_subtype _ _ _).2 ⟨_, hopen, ?_⟩
      rintro ⟨y, hyD⟩ ⟨_, hyIntM⟩
      have hyM3 : y ∈ D.M₃ := interior_subset hyIntM
      rw [← hreg] at hyM3
      obtain ⟨z, hz, hzy⟩ := hyM3
      have hzEq : z = ⟨y, hyD⟩ := Subtype.ext hzy
      simpa [M, hzEq] using hz
    exact hxfr.2 hxrel

theorem relInt_edgeSet_eq (hreg : D.edgeSet ∩ D.M₃ = R.edge.vertical)
    (hsub : D.edgeSet ⊆ D.M₂) :
    Topology.relInterior D.M₂ D.edgeSet = D.edgeSet \ R.edge.vertical := by
  ext x
  constructor
  · intro hx
    have hxE : x ∈ D.edgeSet := by
      obtain ⟨y, hy, rfl⟩ := hx
      exact interior_subset (s := Subtype.val ⁻¹' D.edgeSet) hy
    refine ⟨hxE, fun hv => ?_⟩
    rw [← hreg] at hv
    exact hv.2.2 hx
  · rintro ⟨hxE, hxv⟩
    by_contra hx
    apply hxv
    rw [← hreg]
    exact ⟨hxE, hsub hxE, hx⟩

end CutRows

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
