module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapChainTransition
public import DifferentialGeometry.Geometry.Neck.AxialReflection
public import DifferentialGeometry.Topology.SphereSeparation.SourceTheorems
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section


noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

section NeckReflection

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps t : ℝ} {x : M}

noncomputable def StrongNeck.axialReflection (nk : StrongNeck S D eps x t) :
    StrongNeck S D eps x t := by
  have hU : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹,
      Geometry.Neck.cylinderAxialReflection y ∈ Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹ := by
    intro y hy
    refine ⟨trivial, ?_⟩
    have h2 : y.2 ∈ Set.Ioo (-eps⁻¹) eps⁻¹ := hy.2
    simp only [Geometry.Neck.cylinderAxialReflection_apply, Set.mem_Ioo] at *
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
  have hF : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹,
      MDifferentiableAt Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (nk.map : Geometry.Neck.Cylinder → M) (Geometry.Neck.cylinderAxialReflection y) :=
    fun y hy => nk.map.mdifferentiableAt (by decide) (nk.domain (hU y hy))
  have hiso : ∀ s ∈ Set.Icc (-1 : ℝ) 0, ∀ y : Geometry.Neck.Cylinder, ∀ v w : TangentSpace Geometry.Neck.CylinderModel y,
      (nk.cylinder.metric s).inner (Geometry.Neck.cylinderAxialReflection y)
          (mfderiv Geometry.Neck.CylinderModel Geometry.Neck.CylinderModel (Geometry.Neck.cylinderAxialReflection : Geometry.Neck.Cylinder → Geometry.Neck.Cylinder) y v)
          (mfderiv Geometry.Neck.CylinderModel Geometry.Neck.CylinderModel (Geometry.Neck.cylinderAxialReflection : Geometry.Neck.Cylinder → Geometry.Neck.Cylinder) y w) =
        (nk.cylinder.metric s).inner y v w := fun s hs y v w => by
    rw [Geometry.Neck.cylinderAxialReflection_mfderiv, Geometry.Neck.cylinderAxialReflection_mfderiv]
    exact Geometry.Neck.CylinderReference.inner_axialReflection nk.cylinder hs.2 y v w
  refine
    { eps_pos := nk.eps_pos
      eps_small := nk.eps_small
      Q_pos := nk.Q_pos
      cylinder := nk.cylinder
      map := Geometry.Neck.cylinderAxialReflection.trans nk.map
      center := nk.center
      center_eq := ?_
      domain := ?_
      time_domain := nk.time_domain
      comparison := ?_ }
  · change nk.map (Geometry.Neck.cylinderAxialReflection (nk.center, 0)) = x
    rw [Geometry.Neck.cylinderAxialReflection_apply]
    simpa using nk.center_eq
  · intro y hy
    exact ⟨mem_univ y, nk.domain (hU y hy)⟩
  · exact Geometry.Neck.axialReflectionMetricComparison hiso hU hF nk.comparison

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.axialReflection_map (nk : StrongNeck S D eps x t) :
    nk.axialReflection.map = Geometry.Neck.cylinderAxialReflection.trans nk.map := rfl

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.axialReflection_transition_axial_fderiv (nk : StrongNeck S D eps x t) :
    fderiv ℝ (fun a : ℝ => (nk.axialReflection.map.symm (nk.map (nk.center, a))).2) 0 1 =
      -1 := by
  have hz : (nk.center, (0 : ℝ)) ∈ nk.map.source := by
    refine nk.domain ⟨trivial, ?_⟩
    have hpos : (0 : ℝ) < eps⁻¹ := inv_pos.mpr nk.eps_pos
    exact ⟨by linarith, by linarith⟩
  exact StrongNeck.transition_axial_fderiv_eq_neg_one_of_axialReflection (nk₀ := nk)
    (nk₁ := nk.axialReflection) rfl hz

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.not_forall_transition_axial_fderiv_pos (nk : StrongNeck S D eps x t) :
    ¬ (∀ (nk₀ nk₁ : StrongNeck S D eps x t), ∀ z ∈ nk₀.map.source,
        nk₀.map z ∈ nk₁.map.target →
          0 < fderiv ℝ (fun a : ℝ => (nk₁.map.symm (nk₀.map (z.1, a))).2) z.2 1) := by
  intro h
  have hz : (nk.center, (0 : ℝ)) ∈ nk.map.source := by
    refine nk.domain ⟨trivial, ?_⟩
    have hpos : (0 : ℝ) < eps⁻¹ := inv_pos.mpr nk.eps_pos
    exact ⟨by linarith, by linarith⟩
  have hzt : nk.map (nk.center, 0) ∈ nk.axialReflection.map.target := by
    change nk.map (nk.center, 0) ∈ (Geometry.Neck.cylinderAxialReflection.trans nk.map).target
    rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_target]
    exact ⟨nk.map.map_source' hz, mem_univ _⟩
  exact (StrongNeck.not_transition_axial_fderiv_pos_of_axialReflection (nk₀ := nk)
    (nk₁ := nk.axialReflection) rfl hz)
    (h nk nk.axialReflection (nk.center, 0) hz hzt)

end NeckReflection

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Topology (SphereTwo)
open DifferentialGeometry.Topology.SphereSeparation (AxialInterval axialZero)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  {D : RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps t : ℝ} {x : M}

def StrongNeck.bicollar (nk : StrongNeck S D eps x t) :
    SphereTwo × AxialInterval eps⁻¹ → M :=
  fun z => nk.map (z.1, (z.2 : ℝ))

theorem StrongNeck.bicollar_isSmoothEmbedding (nk : StrongNeck S D eps x t) :
    Manifold.IsSmoothEmbedding Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ nk.bicollar := by
  let inc : PartialDiffeomorph Geometry.Neck.CylinderModel Geometry.Neck.CylinderModel (SphereTwo × AxialInterval eps⁻¹) Geometry.Neck.Cylinder ∞ :=
    DifferentialGeometry.Topology.PartialDiffeomorph.prod
      (Diffeomorph.refl DifferentialGeometry.Geometry.Neck.SphereModel SphereTwo ∞).toPartialDiffeomorph
      (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
        (I := 𝓘(ℝ, ℝ)) (AxialInterval eps⁻¹)
        ⟨axialZero (inv_pos.mpr nk.eps_pos)⟩)
  have hsource (z : SphereTwo × AxialInterval eps⁻¹) :
      (z.1, (z.2 : ℝ)) ∈ nk.map.source :=
    nk.domain ⟨Set.mem_univ _, z.2.property⟩
  have hlocal : IsLocalDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ nk.bicollar := by
    intro z
    refine ⟨inc.trans nk.map, ?_, ?_⟩
    · change (True ∧ True) ∧ (z.1, (z.2 : ℝ)) ∈ nk.map.source
      exact ⟨⟨trivial, trivial⟩, hsource z⟩
    · intro p _
      rfl
  apply Topology.Manifold.localDiffeomorph_isSmoothEmbedding_of_injective hlocal
  intro z w hzw
  have hcoords : (z.1, (z.2 : ℝ)) = (w.1, (w.2 : ℝ)) :=
    nk.map.toPartialEquiv.injOn (hsource z) (hsource w) hzw
  apply Prod.ext
  · exact congrArg (fun p : Geometry.Neck.Cylinder => p.1) hcoords
  · exact Subtype.ext (congrArg (fun p : Geometry.Neck.Cylinder => p.2) hcoords)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Topology (SphereTwo)
open DifferentialGeometry.Topology.SphereSeparation

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  {D : RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps t : ℝ} {x : M}

namespace StrongNeck

def bicollarSides (nk : StrongNeck S D eps x t)
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞)
    (c : AxialInterval eps⁻¹) : SphereSides (sliceImage nk.bicollar c) :=
  bicollarSliceSidesOpenThreeSpace nk.bicollar nk.bicollar_isSmoothEmbedding ψ c

theorem axialReflection_bicollar (nk : StrongNeck S D eps x t) :
    nk.axialReflection.bicollar = nk.bicollar ∘ reverseAxialSource eps⁻¹ := by
  funext p
  change nk.map (Geometry.Neck.cylinderAxialReflection (p.1, (p.2 : ℝ))) =
    nk.map (p.1, -(p.2 : ℝ))
  rw [Geometry.Neck.cylinderAxialReflection_apply]

theorem axialReflection_bicollar_zero_slice (nk : StrongNeck S D eps x t) :
    sliceImage nk.axialReflection.bicollar (axialZero (inv_pos.mpr nk.eps_pos)) =
      sliceImage nk.bicollar (axialZero (inv_pos.mpr nk.eps_pos)) := by
  have hzero : ∀ p : SphereTwo,
      nk.axialReflection.bicollar (p, axialZero (inv_pos.mpr nk.eps_pos)) =
        nk.bicollar (p, axialZero (inv_pos.mpr nk.eps_pos)) := by
    intro p
    change nk.map (Geometry.Neck.cylinderAxialReflection (p, 0)) = nk.map (p, 0)
    rw [Geometry.Neck.cylinderAxialReflection_apply, neg_zero]
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hpzero : p.2 = axialZero (inv_pos.mpr nk.eps_pos) := hp.2
    refine ⟨(p.1, axialZero (inv_pos.mpr nk.eps_pos)), ⟨mem_univ _, rfl⟩, ?_⟩
    simpa only [← hpzero] using (hzero p.1).symm
  · rintro ⟨p, hp, rfl⟩
    have hpzero : p.2 = axialZero (inv_pos.mpr nk.eps_pos) := hp.2
    refine ⟨(p.1, axialZero (inv_pos.mpr nk.eps_pos)), ⟨mem_univ _, rfl⟩, ?_⟩
    simpa only [← hpzero] using hzero p.1

theorem axialReflection_bicollar_zero_sides (nk : StrongNeck S D eps x t)
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞) :
    (nk.axialReflection.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide =
        (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide ∧
      (nk.axialReflection.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).endSide =
        (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).endSide := by
  let d := nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))
  let d' := nk.axialReflection.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))
  apply d.side_sets_unique_of_core_properties d'.compactSide d'.endSide
    d'.isOpen_compactSide d'.isOpen_endSide
    d'.isConnected_compactSide d'.disjoint
  · exact d'.union_eq_compl.trans (congrArg compl nk.axialReflection_bicollar_zero_slice)
  · exact d'.isCompact_closure_compactSide

theorem axialReflection_bicollar_lower_half (nk : StrongNeck S D eps x t) :
    lowerHalfImage nk.axialReflection.bicollar (axialZero (inv_pos.mpr nk.eps_pos)) =
      upperHalfImage nk.bicollar (axialZero (inv_pos.mpr nk.eps_pos)) := by
  have hzero : DifferentialGeometry.Topology.SphereSeparation.axialReflection eps⁻¹
      (axialZero (inv_pos.mpr nk.eps_pos)) =
      axialZero (inv_pos.mpr nk.eps_pos) := by
    apply Subtype.ext
    exact neg_zero
  rw [axialReflection_bicollar, lowerHalfImage, Set.image_comp,
    reverseAxialSource_image_lowerHalfDomain, hzero]
  rfl

theorem axialReflection_bicollar_upper_half (nk : StrongNeck S D eps x t) :
    upperHalfImage nk.axialReflection.bicollar (axialZero (inv_pos.mpr nk.eps_pos)) =
      lowerHalfImage nk.bicollar (axialZero (inv_pos.mpr nk.eps_pos)) := by
  have hzero : DifferentialGeometry.Topology.SphereSeparation.axialReflection eps⁻¹
      (axialZero (inv_pos.mpr nk.eps_pos)) =
      axialZero (inv_pos.mpr nk.eps_pos) := by
    apply Subtype.ext
    exact neg_zero
  rw [axialReflection_bicollar, upperHalfImage, Set.image_comp,
    reverseAxialSource_image_upperHalfDomain, hzero]
  rfl

theorem exists_axially_oriented (nk : StrongNeck S D eps x t)
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞) :
    ∃ neck : StrongNeck S D eps x t,
      (neck = nk ∨ neck = nk.axialReflection) ∧
        IsAxiallyOriented neck.bicollar (neck.bicollarSides ψ) := by
  let _ : T2Space M := ψ.symm.toHomeomorph.t2Space
  have ha : 0 < eps⁻¹ := inv_pos.mpr nk.eps_pos
  rcases (bicollar_sides_openThreeSpace ha nk.bicollar
    nk.bicollar_isSmoothEmbedding ψ).or with h | h
  · refine ⟨nk, Or.inl rfl, axiallyOriented_of_atZero ha nk.bicollar
      nk.bicollar_isSmoothEmbedding (nk.bicollarSides ψ) ?_⟩
    exact ⟨h.1, h.2⟩
  · refine ⟨nk.axialReflection, Or.inr rfl,
      axiallyOriented_of_atZero ha nk.axialReflection.bicollar
        nk.axialReflection.bicollar_isSmoothEmbedding
        (nk.axialReflection.bicollarSides ψ) ?_⟩
    obtain ⟨hcompact, hend⟩ := nk.axialReflection_bicollar_zero_sides ψ
    constructor
    · rw [nk.axialReflection_bicollar_lower_half, hcompact]
      exact h.2
    · rw [nk.axialReflection_bicollar_upper_half, hend]
      exact h.1

theorem bicollar_closed_slab (nk : StrongNeck S D eps x t)
    (a b : AxialInterval eps⁻¹) :
    closedSlabImage nk.bicollar a b =
      nk.map '' (Set.univ ×ˢ Set.Icc (a : ℝ) (b : ℝ)) := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, (p.2 : ℝ)), ⟨mem_univ _, hp.2⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    let c : AxialInterval eps⁻¹ :=
      ⟨p.2, lt_of_lt_of_le a.2.1 hp.2.1, lt_of_le_of_lt hp.2.2 b.2.2⟩
    exact ⟨(p.1, c), ⟨mem_univ _, hp.2⟩, rfl⟩

theorem exists_oriented_slab_decomposition (nk : StrongNeck S D eps x t)
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞) :
    ∃ neck : StrongNeck S D eps x t,
      (neck = nk ∨ neck = nk.axialReflection) ∧
        ∀ a b : AxialInterval eps⁻¹, a < b →
          closure (neck.bicollarSides ψ b).compactSide =
              closure (neck.bicollarSides ψ a).compactSide ∪
                neck.map '' (Set.univ ×ˢ Set.Icc (a : ℝ) (b : ℝ)) ∧
          closure (neck.bicollarSides ψ a).compactSide ⊂
              (neck.bicollarSides ψ b).compactSide ∧
          closure (neck.bicollarSides ψ a).compactSide ⊂
              closure (neck.bicollarSides ψ b).compactSide ∧
          (neck.map '' (Set.univ ×ˢ Set.Icc (a : ℝ) (b : ℝ)))ᶜ =
              (neck.bicollarSides ψ a).compactSide ∪ (neck.bicollarSides ψ b).endSide ∧
          Disjoint (neck.bicollarSides ψ a).compactSide
            (neck.bicollarSides ψ b).endSide := by
  let _ : T2Space M := ψ.symm.toHomeomorph.t2Space
  obtain ⟨neck, hneck, haxial⟩ := nk.exists_axially_oriented ψ
  refine ⟨neck, hneck, ?_⟩
  intro a b hab
  have ha : 0 < eps⁻¹ := inv_pos.mpr neck.eps_pos
  obtain ⟨_, hslab, hsplit, hstrict, hstrictClosure⟩ :=
    bicollar_order_of_atZero ha neck.bicollar neck.bicollar_isSmoothEmbedding
      (neck.bicollarSides ψ) ⟨(haxial.at_zero ha).1, (haxial.at_zero ha).2⟩ hab
  rw [neck.bicollar_closed_slab] at hslab hsplit
  exact ⟨hslab, hstrict, hstrictClosure, hsplit.1, hsplit.2⟩

end StrongNeck

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end
