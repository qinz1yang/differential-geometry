import DifferentialGeometry.Geometry.Fibration.ActualStageChainSlimZeroFaces
import DifferentialGeometry.Topology.Manifold.OneManifold.CompactOneManifoldChoiceBCF

/-!
# ZSP04 (closed binding of the shared `K₃` kernel) and ZSP05 (RC)/(RF)

Lane C14-ZSP35d. Blueprint `master207B.tex`, ZSP04 (B:6531–6595) and ZSP05 (B:6597–6640); review 74
D74-9 (the shared kernel `GraphAtlas1_BCF.exists_compact_oneManifold_choice_BCF` of lane B-BCF134,
circle components KEPT on the closed route). Inputs on the chain with (JA): the closed atlas of
`Bs = W₃ ∩ R₃` (G10), `C₃`, `F₃` and their regularity / finiteness (G11).

* `Gaf02ChainE.slimPiece_ZSP35 K = f⁻¹(K ∩ C₃)` (`M^slim = f₃⁻¹(D₃)`, `D₃ = K₃ ∩ C₃`).
* `Gaf02ChainEJA.slimPiece_spec_ZSP35` (for every compact `K ⊆ Bs` with `F₃ ⊆ relint K` and
  `K ∩ C₃` regular): `M^slim = M₁ ∩ f⁻¹(K)`, compact, `cl(int M^slim) = M^slim`, `f(M^slim) = D₃`,
  the relative collar along `∂M₁`, `M^slim ∩ ∂Z` = union of ENTIRE zero faces, and ZSP05's
  `M₂ = M₁ ∖ int_{M₁} M^slim` with (RC)/(RF) (`relative_interior_removal`).
* `Gaf02ChainEJA.zsp04_row_ZSP35` (final family): there is a compact smooth one-dimensional
  `K₃ ⊆ Bs` (finitely many smooth regular arcs AND loops) with (SK) (slab image and `F₃` in
  `relint K₃`, `∂K₃ ∩ F₃ = ∅`), `D₃` compact and regular, `M^slim` compact, regular, saturated,
  containing every slab point of `M₁`, with the collar and whole-face clauses; empty slim family
  ⟹ empty piece.
* `Gaf02ChainEJA.zsp05_row_ZSP35` (final family): ZSP05 (RC)/(RF) for that piece: `M₂` compact,
  `M = Z ∪ M^slim ∪ M₂`, `∂M₂ = (∂M₁ ∖ M^slim) ⊔ (∂M^slim ∖ ∂M₁)`,
  `M^slim ∩ M₂ = ∂M^slim ∖ ∂M₁`, disjoint interiors.

Consumer: `zsp0405_C14Z_ZSP35`.
-/

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian GC.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

/-- ZSP04's slim piece over a base set `K`: `M^slim = f⁻¹(K ∩ C₃)`. -/
def Gaf02ChainE.slimPiece_ZSP35
    {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (C : Gaf02ChainE P Kj Ξ Γ S eg c cw)
    (Kb : Set (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))) : Set X :=
  C.slimMap_ZSP35 ⁻¹' (Kb ∩ C.slimC3_ZSP35)

namespace Gaf02ChainEJA

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartPacketsC14Z X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

private theorem slimPiece_topological_spec_ZSP35
    {A B : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [T2Space B] {I : Type*}
    (f : A → B) (Z : Set A) (U D F Kb : Set B) (faces : I → Set A)
    (hf : Continuous f) (hUo : IsOpen (f ⁻¹' U))
    (hrelOpen : ∀ {W : Set A}, W ⊆ f ⁻¹' U → IsOpen W →
      ∃ O, IsOpen O ∧ O ∩ U = f '' W)
    (hsat : (interior Z)ᶜ ∩ f ⁻¹' U = f ⁻¹' U ∩ f ⁻¹' D)
    (hDU : D ⊆ U) (hDimage : D ⊆ range f)
    (hfront : frontier Z = ⋃ k, faces k)
    (hfacePoints : ∀ k x, x ∈ faces k → f x ∈ U → f x ∈ F)
    (hfibre : ∀ k x, x ∈ faces k → f x ∈ U → f ⁻¹' {f x} = faces k)
    (hKc : IsCompact Kb) (hKB : Kb ⊆ U)
    (hFK : F ⊆ Subtype.val '' interior (Subtype.val ⁻¹' Kb : Set U))
    (hDreg : Kb ∩ D ⊆ closure (Subtype.val '' interior
      (Subtype.val ⁻¹' (Kb ∩ D) : Set U))) :
    f ⁻¹' (Kb ∩ D) = (interior Z)ᶜ ∩ f ⁻¹' Kb ∧
    IsCompact (f ⁻¹' (Kb ∩ D)) ∧
    closure (interior (f ⁻¹' (Kb ∩ D))) = f ⁻¹' (Kb ∩ D) ∧
    f '' (f ⁻¹' (Kb ∩ D)) = Kb ∩ D ∧
    f ⁻¹' (Kb ∩ D) ∩ frontier (interior Z)ᶜ ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' (f ⁻¹' (Kb ∩ D)) :
        Set ↥(interior Z)ᶜ) ∧
    f ⁻¹' (Kb ∩ D) ∩ frontier Z =
      ⋃ k ∈ {k : I | (faces k ∩ f ⁻¹' (Kb ∩ D)).Nonempty}, faces k ∧
    (let M₁ : Set A := (interior Z)ᶜ
     let M₂ : Set A := M₁ \ Subtype.val '' interior
       (Subtype.val ⁻¹' (f ⁻¹' (Kb ∩ D)) : Set M₁)
     IsCompact M₂ ∧ Z ∪ f ⁻¹' (Kb ∩ D) ∪ M₂ = univ ∧
      frontier M₂ = (frontier M₁ \ f ⁻¹' (Kb ∩ D)) ∪
        (frontier (f ⁻¹' (Kb ∩ D)) \ frontier M₁) ∧
      Disjoint (frontier M₁ \ f ⁻¹' (Kb ∩ D))
        (frontier (f ⁻¹' (Kb ∩ D)) \ frontier M₁) ∧
      f ⁻¹' (Kb ∩ D) ∩ M₂ = frontier (f ⁻¹' (Kb ∩ D)) \ frontier M₁ ∧
      Disjoint (interior Z) (interior (f ⁻¹' (Kb ∩ D))) ∧
      Disjoint (interior (f ⁻¹' (Kb ∩ D))) (interior M₂) ∧
      Disjoint (interior Z) (interior M₂)) := by
  have hSeq : f ⁻¹' (Kb ∩ D) = (interior Z)ᶜ ∩ f ⁻¹' Kb := by
    ext y
    constructor
    · rintro ⟨hyK, hyD⟩
      have hy : y ∈ f ⁻¹' U ∩ f ⁻¹' D := ⟨hDU hyD, hyD⟩
      rw [← hsat] at hy
      exact ⟨hy.1, hyK⟩
    · rintro ⟨hyM, hyK⟩
      have hy : y ∈ (interior Z)ᶜ ∩ f ⁻¹' U := ⟨hyM, hKB hyK⟩
      rw [hsat] at hy
      exact ⟨hyK, hy.2⟩
  have hSM : f ⁻¹' (Kb ∩ D) ⊆ (interior Z)ᶜ := by
    rw [hSeq]
    exact inter_subset_left
  have hScl : IsClosed (f ⁻¹' (Kb ∩ D)) := by
    rw [hSeq]
    exact isOpen_interior.isClosed_compl.inter (hKc.isClosed.preimage hf)
  have hSc : IsCompact (f ⁻¹' (Kb ∩ D)) := hScl.isCompact
  have hSreg : f ⁻¹' (Kb ∩ D) ⊆ closure (interior (f ⁻¹' (Kb ∩ D))) := by
    intro x hx
    rw [_root_.mem_closure_iff]
    intro N hN hxN
    have hxU : f x ∈ U := hDU hx.2
    obtain ⟨O, hO, hOB⟩ := hrelOpen
      (W := N ∩ f ⁻¹' U) inter_subset_right (hN.inter hUo)
    have hxO : f x ∈ O ∩ U := by
      rw [hOB]
      exact ⟨x, ⟨hxN, hxU⟩, rfl⟩
    obtain ⟨w', hw'O, hw'I⟩ := _root_.mem_closure_iff.mp (hDreg hx) O hO hxO.1
    obtain ⟨hw'U, O', hO', hw'O', hO'D⟩ :=
      DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp hw'I
    have hw' : w' ∈ O ∩ U := ⟨hw'O, hw'U⟩
    rw [hOB] at hw'
    obtain ⟨y, ⟨hyN, hyU⟩, rfl⟩ := hw'
    refine ⟨y, hyN, ?_⟩
    rw [mem_interior]
    exact ⟨f ⁻¹' U ∩ f ⁻¹' O', fun z hz => hO'D ⟨hz.2, hz.1⟩,
      hUo.inter (hO'.preimage hf), hyU, hw'O'⟩
  have hreg : closure (interior (f ⁻¹' (Kb ∩ D))) = f ⁻¹' (Kb ∩ D) :=
    Subset.antisymm (closure_minimal interior_subset hScl) hSreg
  have hfrM : frontier (interior Z)ᶜ ⊆ frontier Z := by
    rw [frontier_compl]
    exact frontier_interior_subset
  have hcollar : f ⁻¹' (Kb ∩ D) ∩ frontier (interior Z)ᶜ ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' (f ⁻¹' (Kb ∩ D)) :
        Set ↥(interior Z)ᶜ) := by
    rintro x ⟨hxS, hxF⟩
    have hxZ := hfrM hxF
    rw [hfront] at hxZ
    obtain ⟨k, hk⟩ := mem_iUnion.mp hxZ
    have hxU : f x ∈ U := hDU hxS.2
    obtain ⟨-, O, hO, hxO, hOK⟩ :=
      DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp
        (hFK (hfacePoints k x hk hxU))
    refine DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mpr
      ⟨hSM hxS, f ⁻¹' U ∩ f ⁻¹' O, hUo.inter (hO.preimage hf),
        ⟨hxU, hxO⟩, fun y hy => ?_⟩
    rw [hSeq]
    exact ⟨hy.2, hOK ⟨hy.1.2, hy.1.1⟩⟩
  have himg : f '' (f ⁻¹' (Kb ∩ D)) = Kb ∩ D := by
    refine Subset.antisymm (image_preimage_subset _ _) ?_
    rintro w ⟨hwK, hwD⟩
    obtain ⟨p, hpw⟩ := hDimage hwD
    refine ⟨p, ?_, hpw⟩
    change f p ∈ Kb ∩ D
    rw [hpw]
    exact ⟨hwK, hwD⟩
  have hfaces : f ⁻¹' (Kb ∩ D) ∩ frontier Z =
      ⋃ k ∈ {k : I | (faces k ∩ f ⁻¹' (Kb ∩ D)).Nonempty}, faces k := by
    ext x
    constructor
    · rintro ⟨hxS, hxZ⟩
      rw [hfront] at hxZ
      obtain ⟨k, hk⟩ := mem_iUnion.mp hxZ
      exact mem_iUnion₂.mpr ⟨k, ⟨x, hk, hxS⟩, hk⟩
    · intro hx
      obtain ⟨k, ⟨p, hpF, hpS⟩, hxk⟩ := mem_iUnion₂.mp hx
      have hpU : f p ∈ U := hDU hpS.2
      have hxp : f x = f p := by
        have : x ∈ f ⁻¹' {f p} := by
          rw [hfibre k p hpF hpU]
          exact hxk
        exact this
      refine ⟨?_, ?_⟩
      · change f x ∈ Kb ∩ D
        rw [hxp]
        exact hpS
      · rw [hfront]
        exact mem_iUnion.mpr ⟨k, hxk⟩
  obtain ⟨-, hcov, hfr2, hdisj, hshared, hd1, hd2, hd3⟩ :=
    DifferentialGeometry.Topology.relative_interior_removal Z (f ⁻¹' (Kb ∩ D))
      hSM hreg hcollar
  exact ⟨hSeq, hSc, hreg, himg, hcollar, hfaces,
    DifferentialGeometry.Topology.isCompact_relative_interior_removal _ _,
    hcov, hfr2, hdisj, hshared, hd1, hd2, hd3⟩

/-- **The slim piece over a compact base domain and ZSP05's remainder** (B:6553–6595, 6597–6640):
for a compact `Kb ⊆ Bs` containing the face set `F₃` in its relative interior and meeting `C₃` in a
regular set, `M^slim = f⁻¹(Kb ∩ C₃)` equals `M₁ ∩ f⁻¹(Kb)`, is compact and regular closed, maps onto
`Kb ∩ C₃`, contains its relative collar along `∂M₁`, meets `∂Z` in a union of ENTIRE zero faces,
and `M₂ = M₁ ∖ int_{M₁} M^slim` satisfies (RC)/(RF). -/
theorem slimPiece_spec_ZSP35
    (C : Gaf02ChainEJA P.toLocalChartPacketsC14D.toLocalChartPacketsC14 Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) {Kb : Set (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))}
    (hKc : IsCompact Kb) (hKB : Kb ⊆ C.slimBs_ZSP35)
    (hFK : C.slimFacePoints_ZSP35 ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' Kb : Set C.slimBs_ZSP35))
    (hDreg : Kb ∩ C.slimC3_ZSP35 ⊆ closure (Subtype.val '' interior
      (Subtype.val ⁻¹' (Kb ∩ C.slimC3_ZSP35) : Set C.slimBs_ZSP35))) :
    C.slimPiece_ZSP35 Kb = (interior C.zeroUnion_ZSP35)ᶜ ∩ C.slimMap_ZSP35 ⁻¹' Kb ∧
    IsCompact (C.slimPiece_ZSP35 Kb) ∧
    closure (interior (C.slimPiece_ZSP35 Kb)) = C.slimPiece_ZSP35 Kb ∧
    C.slimMap_ZSP35 '' C.slimPiece_ZSP35 Kb = Kb ∩ C.slimC3_ZSP35 ∧
    C.slimPiece_ZSP35 Kb ∩ frontier (interior C.zeroUnion_ZSP35)ᶜ ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' C.slimPiece_ZSP35 Kb :
        Set ↥(interior C.zeroUnion_ZSP35)ᶜ) ∧
    C.slimPiece_ZSP35 Kb ∩ frontier C.zeroUnion_ZSP35 =
      ⋃ k ∈ {k : P.zero.finite_centres.toFinset |
          (frontier (zspDomain_ZSP35 P.toLocalChartFamily P.zero k C.E) ∩
            C.slimPiece_ZSP35 Kb).Nonempty},
        frontier (zspDomain_ZSP35 P.toLocalChartFamily P.zero k C.E) ∧
    (let M₁ : Set X := (interior C.zeroUnion_ZSP35)ᶜ
     let M₂ : Set X := M₁ \ Subtype.val '' interior (Subtype.val ⁻¹' C.slimPiece_ZSP35 Kb : Set M₁)
     IsCompact M₂ ∧ C.zeroUnion_ZSP35 ∪ C.slimPiece_ZSP35 Kb ∪ M₂ = univ ∧
      frontier M₂ = (frontier M₁ \ C.slimPiece_ZSP35 Kb) ∪
        (frontier (C.slimPiece_ZSP35 Kb) \ frontier M₁) ∧
      Disjoint (frontier M₁ \ C.slimPiece_ZSP35 Kb)
        (frontier (C.slimPiece_ZSP35 Kb) \ frontier M₁) ∧
      C.slimPiece_ZSP35 Kb ∩ M₂ = frontier (C.slimPiece_ZSP35 Kb) \ frontier M₁ ∧
      Disjoint (interior C.zeroUnion_ZSP35) (interior (C.slimPiece_ZSP35 Kb)) ∧
      Disjoint (interior (C.slimPiece_ZSP35 Kb)) (interior M₂) ∧
      Disjoint (interior C.zeroUnion_ZSP35) (interior M₂)) := by
  obtain ⟨hsatEq, hC3B, -, -, -⟩ := C.zsp03_slim_saturated_ZSP35 hεr
  have hclk : ∀ k : P.zero.finite_centres.toFinset,
      IsClosed (zspDomain_ZSP35 P.toLocalChartFamily P.zero k C.E) := fun k =>
    (C.toGaf02ChainE.zsp02_domain_ZSP35 hεr k).1.isClosed
  obtain ⟨-, hfrU⟩ := frontier_disjoint_iUnion_ZSP35
    (fun k : P.zero.finite_centres.toFinset => zspDomain_ZSP35 P.toLocalChartFamily P.zero k C.E)
    hclk (fun k k' hkk => C.toGaf02ChainE.zsp02_disjoint_ZSP35 hεr hkk)
  exact slimPiece_topological_spec_ZSP35 C.slimMap_ZSP35 C.zeroUnion_ZSP35
    C.slimBs_ZSP35 C.slimC3_ZSP35 C.slimFacePoints_ZSP35 Kb
    (fun k : P.zero.finite_centres.toFinset =>
      frontier (zspDomain_ZSP35 P.toLocalChartFamily P.zero k C.E))
    C.continuous_slimMap_ZSP35 C.isOpen_slimSource_ZSP35
    (fun {W} hW hWo => C.slim_relOpen_ZSP35 (W := W) hW hWo) hsatEq hC3B
    (by rintro w ⟨p, -, hpw⟩; exact ⟨p, hpw⟩)
    hfrU
    (fun k x hx hxU => mem_iUnion.mpr ⟨k, x, ⟨hx, hxU⟩, rfl⟩)
    (fun k x hx hxU => C.zsp03_slim_face_fibre_ZSP35 hεr k hx hxU)
    hKc hKB hFK hDreg

/-- **ZSP04, closed binding of the shared `K₃` kernel** (B:6531–6595, D74-9): on the final family,
there is a compact smooth one-dimensional domain `K₃ ⊆ Bs` — finitely many smooth regular arcs AND
loops (`SmoothCompactOneDomain_BCF`) — with (SK) `f(⋃ slabs) ∪ F₃ ⊆ int_{Bs} K₃` and
`∂_{Bs}K₃ ∩ F₃ = ∅` (`∂C₃ ⊆ F₃`); `D₃ = K₃ ∩ C₃` is compact and regular in `Bs`; `M^slim = f⁻¹(D₃)
= M₁ ∩ f⁻¹(K₃)` is compact, regular closed, saturated with image `D₃`, contains every slab point
of `M₁`, contains its relative collar along `∂M₁`, meets `∂Z` in a union of ENTIRE zero faces; an
empty slim family gives the empty piece. -/
theorem zsp04_row_ZSP35
    (C : Gaf02ChainEJA P.toLocalChartPacketsC14D.toLocalChartPacketsC14 Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    ∃ K₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain_BCF C.slimBs_ZSP35,
      C.toChain.slimSlabImage_ZSP35 ∪ C.slimFacePoints_ZSP35 ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs_ZSP35) ∧
      Disjoint (K₃.carrier \
          Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs_ZSP35))
        C.slimFacePoints_ZSP35 ∧
      IsCompact (K₃.carrier ∩ C.slimC3_ZSP35) ∧
      K₃.carrier ∩ C.slimC3_ZSP35 ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' (K₃.carrier ∩ C.slimC3_ZSP35) : Set C.slimBs_ZSP35)) ∧
      C.slimPiece_ZSP35 K₃.carrier =
        (interior C.zeroUnion_ZSP35)ᶜ ∩ C.slimMap_ZSP35 ⁻¹' K₃.carrier ∧
      IsCompact (C.slimPiece_ZSP35 K₃.carrier) ∧
      closure (interior (C.slimPiece_ZSP35 K₃.carrier)) = C.slimPiece_ZSP35 K₃.carrier ∧
      C.slimMap_ZSP35 '' C.slimPiece_ZSP35 K₃.carrier = K₃.carrier ∩ C.slimC3_ZSP35 ∧
      zsp04SlimSlabs_ZSP35 P.toLocalChartPackets ∩ (interior C.zeroUnion_ZSP35)ᶜ ⊆
        C.slimPiece_ZSP35 K₃.carrier ∧
      C.slimPiece_ZSP35 K₃.carrier ∩ frontier (interior C.zeroUnion_ZSP35)ᶜ ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' C.slimPiece_ZSP35 K₃.carrier :
          Set ↥(interior C.zeroUnion_ZSP35)ᶜ) ∧
      C.slimPiece_ZSP35 K₃.carrier ∩ frontier C.zeroUnion_ZSP35 =
        ⋃ k ∈ {k : P.zero.finite_centres.toFinset |
            (frontier (zspDomain_ZSP35 P.toLocalChartFamily P.zero k C.E) ∩
              C.slimPiece_ZSP35 K₃.carrier).Nonempty},
          frontier (zspDomain_ZSP35 P.toLocalChartFamily P.zero k C.E) ∧
      (P.slim.centres = ∅ → C.slimPiece_ZSP35 K₃.carrier = ∅) := by
  have hsat := C.zsp03_slim_saturated_ZSP35 hεr
  have hC3B := hsat.2.1
  have hfront := hsat.2.2.2.2
  have hI := C.toChain.zsp04_slab_image_ZSP35.2.1
  have hFfin := (C.zsp03_slim_face_points_ZSP35 hεr).2
  have hFB : C.slimFacePoints_ZSP35 ⊆ C.slimBs_ZSP35 := by
    intro w hw
    obtain ⟨k, p, ⟨-, hpU⟩, rfl⟩ := mem_iUnion.mp hw
    exact hpU
  obtain ⟨K₃, hK⟩ := C.slimAtlas_ZSP35.exists_compact_oneManifold_choice_BCF
    (hI.union hFfin.isCompact)
    (union_subset C.slimSlabImage_subset_slimBs_ZSP35 hFB) hFfin
    (C.zsp03_slim_regular_ZSP35 hεr) (hfront.trans subset_union_right)
  have hKs := hK.1
  have hKF := hK.2.1
  have hKreg := hK.2.2
  have hKc := K₃.isCompact_carrier_BCF
  have hKB := K₃.subset_base
  have hspec := C.slimPiece_spec_ZSP35 hεr hKc hKB
    (subset_union_right.trans hKs) hKreg
  have hSeq := hspec.1
  have hSc := hspec.2.1
  have hreg := hspec.2.2.1
  have himg := hspec.2.2.2.1
  have hcollar := hspec.2.2.2.2.1
  have hfaces := hspec.2.2.2.2.2.1
  have hDc : IsCompact (K₃.carrier ∩ C.slimC3_ZSP35) := by
    rw [← himg]
    exact hSc.image C.continuous_slimMap_ZSP35
  refine ⟨K₃, hKs, hKF, hDc, hKreg, hSeq, hSc, hreg, himg, ?_, hcollar, hfaces, fun h0 => ?_⟩
  · rintro p ⟨hp, hpM⟩
    rw [hSeq]
    refine ⟨hpM, ?_⟩
    have hw : C.slimMap_ZSP35 p ∈ C.toChain.slimSlabImage_ZSP35 := ⟨p, hp, rfl⟩
    obtain ⟨hwB, O, -, hwO, hOK⟩ :=
      DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp (hKs (Or.inl hw))
    exact hOK ⟨hwO, hwB⟩
  · refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨i, -⟩ := mem_iUnion.mp (hC3B hp.2).2
    have hi := (Set.Finite.mem_toFinset _).mp i.2
    exact (Set.eq_empty_iff_forall_notMem.mp h0) _ hi

/-- **ZSP05 (RC)/(RF) on the final family** (B:6597–6640): for the `K₃` of ZSP04 (the shared
kernel's output on the closed atlas, with (SK)), the relative removal
`M₂ = M₁ ∖ int_{M₁} M^slim` is compact, `M = Z ∪ M^slim ∪ M₂`,
`∂M₂ = (∂M₁ ∖ M^slim) ⊔ (∂M^slim ∖ ∂M₁)`, `M^slim ∩ M₂ = ∂M^slim ∖ ∂M₁`, and the three pieces have
disjoint interiors. -/
theorem zsp05_row_ZSP35
    (C : Gaf02ChainEJA P.toLocalChartPacketsC14D.toLocalChartPacketsC14 Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    ∃ K₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain_BCF C.slimBs_ZSP35,
      C.toChain.slimSlabImage_ZSP35 ∪ C.slimFacePoints_ZSP35 ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs_ZSP35) ∧
      Disjoint (K₃.carrier \
          Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs_ZSP35))
        C.slimFacePoints_ZSP35 ∧
      IsCompact (C.slimPiece_ZSP35 K₃.carrier) ∧
      closure (interior (C.slimPiece_ZSP35 K₃.carrier)) = C.slimPiece_ZSP35 K₃.carrier ∧
      (let M₁ : Set X := (interior C.zeroUnion_ZSP35)ᶜ
       let M₂ : Set X := M₁ \ Subtype.val '' interior
         (Subtype.val ⁻¹' C.slimPiece_ZSP35 K₃.carrier : Set M₁)
       IsCompact M₂ ∧ C.zeroUnion_ZSP35 ∪ C.slimPiece_ZSP35 K₃.carrier ∪ M₂ = univ ∧
        frontier M₂ = (frontier M₁ \ C.slimPiece_ZSP35 K₃.carrier) ∪
          (frontier (C.slimPiece_ZSP35 K₃.carrier) \ frontier M₁) ∧
        Disjoint (frontier M₁ \ C.slimPiece_ZSP35 K₃.carrier)
          (frontier (C.slimPiece_ZSP35 K₃.carrier) \ frontier M₁) ∧
        C.slimPiece_ZSP35 K₃.carrier ∩ M₂ =
          frontier (C.slimPiece_ZSP35 K₃.carrier) \ frontier M₁ ∧
        Disjoint (interior C.zeroUnion_ZSP35) (interior (C.slimPiece_ZSP35 K₃.carrier)) ∧
        Disjoint (interior (C.slimPiece_ZSP35 K₃.carrier)) (interior M₂) ∧
        Disjoint (interior C.zeroUnion_ZSP35) (interior M₂)) := by
  obtain ⟨K₃, h04⟩ := C.zsp04_row_ZSP35 hεr
  have hspec := C.slimPiece_spec_ZSP35 hεr K₃.isCompact_carrier_BCF
    K₃.subset_base (subset_union_right.trans h04.1) h04.2.2.2.1
  exact ⟨K₃, h04.1, h04.2.1, h04.2.2.2.2.2.1, h04.2.2.2.2.2.2.1,
    hspec.2.2.2.2.2.2⟩

end Gaf02ChainEJA

/-- **Consumer: the closed decomposition `M = Z ∪ M^slim ∪ M₂`** for a chain with (JA) on the final
family: a compact smooth one-dimensional `K₃` (arcs and loops) covering the slab image and the face
points, a compact regular slim piece, a compact remainder `M₂`, and the three pieces cover `M`. -/
theorem zsp0405_C14Z_ZSP35 {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
    {P : LocalChartPacketsC14Z X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (C : Gaf02ChainEJA P.toLocalChartPacketsC14D.toLocalChartPacketsC14 Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    ∃ K₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain_BCF C.slimBs_ZSP35,
      C.toChain.slimSlabImage_ZSP35 ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs_ZSP35) ∧
      IsCompact (C.slimPiece_ZSP35 K₃.carrier) ∧
      IsCompact ((interior C.zeroUnion_ZSP35)ᶜ \ Subtype.val '' interior
        (Subtype.val ⁻¹' C.slimPiece_ZSP35 K₃.carrier : Set ↥(interior C.zeroUnion_ZSP35)ᶜ)) ∧
      C.zeroUnion_ZSP35 ∪ C.slimPiece_ZSP35 K₃.carrier ∪
        ((interior C.zeroUnion_ZSP35)ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' C.slimPiece_ZSP35 K₃.carrier : Set ↥(interior C.zeroUnion_ZSP35)ᶜ)) =
        univ := by
  obtain ⟨K₃, h05⟩ := C.zsp05_row_ZSP35 hεr
  exact ⟨K₃, subset_union_left.trans h05.1, h05.2.2.1,
    h05.2.2.2.2.1, h05.2.2.2.2.2.1⟩

end DifferentialGeometry.Geometry.Collapse
