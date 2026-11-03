module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialFibreFaces

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand

theorem radial_cbase_iff {b : radialCircleBase} : b ∈ radialCircleBundle.cbase ↔
    ∀ l : Fin 2, radialCircleDefining l b ≤ 0 := by
  change b ∈ radialCircleCornerBase ↔ _
  rw [radialCircleCornerBase_eq]
  rfl

theorem radial_frontier_active (b : radialCircleBase)
    (hb : b ∈ frontier radialCircleBundle.cbase) :
    ∃ l : Fin 2, radialCircleDefining l b = 0 := by
  have hm : b ∈ radialCircleBundle.cbase := by
    change b ∈ radialCircleCornerBase
    have hcl : IsClosed radialCircleCornerBase :=
      (isClosed_le continuous_const radialBaseNorm_smooth.continuous).inter
        (isClosed_le radialBaseNorm_smooth.continuous continuous_const)
    exact hcl.frontier_subset hb
  have hle := radial_cbase_iff.mp hm
  by_contra hz
  have hs0 : radialCircleDefining (0 : Fin 2) b < 0 :=
    lt_of_le_of_ne (hle 0) fun h => hz ⟨0, h⟩
  have hs1 : radialCircleDefining (1 : Fin 2) b < 0 :=
    lt_of_le_of_ne (hle 1) fun h => hz ⟨1, h⟩
  have ho : IsOpen {c : radialCircleBase | radialCircleDefining 0 c < 0 ∧
      radialCircleDefining 1 c < 0} :=
    (isOpen_lt (radialCircleDefining_smooth 0).continuous continuous_const).inter
      (isOpen_lt (radialCircleDefining_smooth 1).continuous continuous_const)
  have hsub : {c : radialCircleBase | radialCircleDefining 0 c < 0 ∧
      radialCircleDefining 1 c < 0} ⊆ radialCircleBundle.cbase := by
    intro c hc
    exact radial_cbase_iff.mpr (Fin.forall_fin_two.mpr ⟨hc.1.le, hc.2.le⟩)
  exact hb.2 (interior_maximal hsub ho ⟨hs0, hs1⟩)

def radialOtherFace (l : Fin 2) : Fin 2 := if l = 0 then 1 else 0

theorem radialOtherFace_ne (l : Fin 2) : radialOtherFace l ≠ l := by
  fin_cases l <;> decide

def radialFaceNeighbourhood (l : Fin 2) : TopologicalSpace.Opens radialCircleBase :=
  ⟨{b | radialCircleDefining (radialOtherFace l) b < 0},
    isOpen_lt (radialCircleDefining_smooth _).continuous continuous_const⟩

theorem radial_active_neighbourhood (b : radialCircleBase) (l : Fin 2)
    (hb : b ∈ radialCircleBundle.cbase) (hl : radialCircleDefining l b = 0) :
    b ∈ radialFaceNeighbourhood l := by
  exact lt_of_le_of_ne (radial_cbase_iff.mp hb (radialOtherFace l))
    fun h => radialCircleDefining_no_double b (radialOtherFace_ne l) h hl

theorem radial_local_cbase (l : Fin 2) :
    radialCircleBundle.cbase ∩ (radialFaceNeighbourhood l : Set radialCircleBase) =
      {b | b ∈ radialFaceNeighbourhood l ∧ radialCircleDefining l b ≤ 0} := by
  ext b
  constructor
  · intro hb
    exact ⟨hb.2, radial_cbase_iff.mp hb.1 l⟩
  · rintro ⟨hn, hl⟩
    refine ⟨radial_cbase_iff.mpr (Fin.forall_fin_two.mpr ?_), hn⟩
    fin_cases l
    · exact ⟨hl, by simpa [radialOtherFace] using hn.le⟩
    · exact ⟨by simpa [radialOtherFace] using hn.le, hl⟩

theorem radial_defining_onto (l : Fin 2) (b : radialCircleBase) :
    Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (radialCircleDefining l) b) := by
  let d : TangentSpace (𝓡 2) b →L[ℝ] ℝ :=
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (radialCircleDefining l) b
  change Surjective d
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp (radialCircleDefining_regular l b)
  have hn : d v ≠ 0 := hv
  intro r
  refine ⟨(r / d v) • v, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]

theorem radial_local_faces : ∀ c ∈ frontier radialCircleBundle.cbase,
    ∃ U : TopologicalSpace.Opens radialCircleBase, c ∈ U ∧
      ∃ (L : Finset (CircleFaceLabel radialSlims.ResidualFace
          radialEdgeBundle.EdgeBaseComponent))
        (φ : CircleFaceLabel radialSlims.ResidualFace radialEdgeBundle.EdgeBaseComponent →
          radialCircleBase → ℝ),
        1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
          {c' | c' ∈ U ∧ c' ∈ radialCircleBundle.cbase ∧ φ f c' = 0} =
            {c' | c' ∈ U ∧ c' ∈ radialCircleBundle.cbase ∧
              radialCircleBundle.fibre c' ⊆ circleFaceSet radialSlims radialEdgeBundle f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
        radialCircleBundle.cbase ∩ (U : Set radialCircleBase) =
          {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} := by
  classical
  intro c hc
  obtain ⟨l, hl⟩ := radial_frontier_active c hc
  have hm : c ∈ radialCircleBundle.cbase := by
    change c ∈ radialCircleCornerBase
    have hcl : IsClosed radialCircleCornerBase :=
      (isClosed_le continuous_const radialBaseNorm_smooth.continuous).inter
        (isClosed_le radialBaseNorm_smooth.continuous continuous_const)
    exact hcl.frontier_subset hc
  let L : Finset (CircleFaceLabel radialSlims.ResidualFace
      radialEdgeBundle.EdgeBaseComponent) := {radialFaceEquiv l}
  let φ : CircleFaceLabel radialSlims.ResidualFace radialEdgeBundle.EdgeBaseComponent →
      radialCircleBase → ℝ := fun f => radialCircleDefining (radialFaceEquiv.symm f)
  have hφ : φ (radialFaceEquiv l) = radialCircleDefining l := by
    change radialCircleDefining (radialFaceEquiv.symm (radialFaceEquiv l)) = _
    rw [radialFaceEquiv.symm_apply_apply]
  refine ⟨radialFaceNeighbourhood l, radial_active_neighbourhood c l hm hl,
    L, φ, ?_, ?_, ?_, ?_, ?_⟩
  · simp [L]
  · simp [L]
  · intro f hf
    rw [Finset.mem_singleton.mp hf, hφ]
    refine ⟨(radialCircleDefining_smooth l).contMDiffOn, hl, ?_⟩
    ext b
    simp only [mem_ofPred_eq]
    rw [radial_fibre_face_iff]
  · intro g
    let k : L := ⟨radialFaceEquiv l, Finset.mem_singleton_self _⟩
    obtain ⟨w, hw⟩ := radial_defining_onto l c (g k)
    refine ⟨w, funext fun f => ?_⟩
    rw [show f = k from Subtype.ext (Finset.mem_singleton.mp f.property)]
    change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ (radialFaceEquiv l)) c w = g k
    rw [hφ]
    exact hw
  · rw [radial_local_cbase]
    ext b
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hn, hb⟩
      refine ⟨hn, ?_⟩
      intro f hf
      rw [Finset.mem_singleton.mp hf, hφ]
      exact hb
    · rintro ⟨hn, hb⟩
      refine ⟨hn, ?_⟩
      have h := hb (radialFaceEquiv l) (Finset.mem_singleton_self _)
      rwa [hφ] at h

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand
