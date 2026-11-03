module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamCollar
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Core

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S : Type*} [TopologicalSpace S] [ChartedSpace HS S]
  [CompactSpace S] [Nonempty S]

theorem exists_signedCollar_of_isolated_interior_level (W : CompactCarrier.{u})
    (O : TopologicalSpace.Opens W.Carrier) (f : W.Carrier → ℝ) (c : ℝ)
    (hf : ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ f (W.pieceInterior O))
    (pO : S → W.pieceInterior O)
    (hpO : letI := interiorSeamCharts W O
      IsSmoothEmbedding IS interiorSeamModel ∞ pO)
    (hc : ∀ z, f (pO z) = c)
    (hlev : ∀ x : W.pieceInterior O, f x = c → x ∈ range pO)
    (hreg : ∀ z, mfderiv W.model 𝓘(ℝ, ℝ) f (pO z) ≠ 0) :
    ∃ (δ : ℝ) (_ : 0 < δ)
      (Φ : PartialDiffeomorph (IS.prod 𝓘(ℝ, ℝ)) W.model (S × ℝ) W.Carrier ∞),
      Φ.source = univ ×ˢ Ioo (-1) 1 ∧ Φ.target ⊆ W.pieceInterior O ∧
      (∀ z, Φ (z, 0) = pO z) ∧ ∀ p ∈ Φ.source, f (Φ p) = c + δ * p.2 := by
  classical
  let _ := interiorSeamCharts W O
  have hM3 : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (W.pieceInterior O) :=
    interiorSeamCharts_isManifold W O
  let f' : W.pieceInterior O → ℝ := fun x => f x
  have hfat : ∀ x : W.pieceInterior O, ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ f x :=
    fun x => hf.contMDiffAt ((W.pieceInterior O).isOpen.mem_nhds x.2)
  have hf' : ContMDiff interiorSeamModel 𝓘(ℝ, ℝ) ∞ f' :=
    fun x => (hfat x).comp x (contMDiff_val_interiorSeamModel W O x)
  have hreg' : ∀ z, mfderiv interiorSeamModel 𝓘(ℝ, ℝ) f' (pO z) ≠ 0 :=
    fun z => mfderiv_interiorSeamModel_ne_zero W O (pO z) (hfat (pO z)) (hreg z)
  have hlevel' : ∀ x ∈ (⊤ : TopologicalSpace.Opens (W.pieceInterior O)),
      f' x = c ↔ x ∈ range pO := by
    intro x _
    constructor
    · exact hlev x
    · rintro ⟨z, rfl⟩
      exact hc z
  obtain ⟨δ, hδ, Φ, hsrc, htgt, hzero, hval⟩ :=
    DifferentialGeometry.Manifold.RegularLevel.exists_signed_collar_of_isolated_level
      (m := 2) (ContinuousLinearEquiv.refl ℝ (MorseModel 3))
      (⊤ : TopologicalSpace.Opens (W.pieceInterior O)) f' c hf'.contMDiffOn pO hpO
      (by simp) hlevel' hreg'
  let x₀ : W.pieceInterior O := pO (Classical.arbitrary S)
  let toO : W.Carrier → W.pieceInterior O := fun y => if h : y ∈ W.pieceInterior O then ⟨y, h⟩ else x₀
  have htoO : ∀ x : W.pieceInterior O, toO x.val = x := fun x => by
    simp only [toO]
    split_ifs with h
    · rfl
    · exact (h x.2).elim
  have htoO_W : ContMDiffOn W.model W.model ∞ toO
      (Subtype.val '' (Φ.target : Set (W.pieceInterior O))) := by
    rintro y ⟨x, hx, rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (ContMDiffAt.subtypeVal_comp_iff (W.pieceInterior O) toO x.val).mp
    have heq : (Subtype.val ∘ toO) =ᶠ[𝓝 x.val] id := by
      filter_upwards [(W.pieceInterior O).isOpen.mem_nhds x.2] with y hy
      change (if h : y ∈ W.pieceInterior O then (⟨y, h⟩ : W.pieceInterior O) else x₀).val = y
      split_ifs with h
      · rfl
      · exact (h hy).elim
    exact contMDiffAt_id.congr_of_eventuallyEq heq
  have hTargetOpen : IsOpen (Subtype.val '' (Φ.target : Set (W.pieceInterior O))) :=
    (W.pieceInterior O).isOpen.isOpenMap_subtype_val _ Φ.open_target
  have htoO_smooth : ContMDiffOn W.model interiorSeamModel ∞ toO
      (Subtype.val '' (Φ.target : Set (W.pieceInterior O))) := by
    intro y hy
    have h1 : ContMDiffAt W.model W.model ∞ toO y :=
      (htoO_W y hy).contMDiffAt (hTargetOpen.mem_nhds hy)
    exact (((contMDiff_id_interiorSeamModel W O) (toO y)).comp y h1).contMDiffWithinAt
  let toFun : S × ℝ → W.Carrier := fun p => (Φ p : W.Carrier)
  let invFun : W.Carrier → S × ℝ := fun y => Φ.symm (toO y)
  have hmapS : ∀ p ∈ Φ.source,
      toFun p ∈ Subtype.val '' (Φ.target : Set (W.pieceInterior O)) := by
    intro p hp
    exact ⟨Φ p, Φ.map_source hp, rfl⟩
  have hmapT : ∀ y ∈ Subtype.val '' (Φ.target : Set (W.pieceInterior O)),
      invFun y ∈ (univ ×ˢ Ioo (-1 : ℝ) 1 : Set (S × ℝ)) := by
    rintro y ⟨x, hx, rfl⟩
    have hxsrc : Φ.symm x ∈ Φ.source := Φ.map_target hx
    rw [hsrc] at hxsrc
    simpa only [invFun, htoO x] using hxsrc
  have hleft : ∀ p ∈ Φ.source, invFun (toFun p) = p := by
    intro p hp
    simp only [invFun, toFun]
    rw [htoO]
    exact Φ.left_inv' hp
  have hright : ∀ y ∈ Subtype.val '' (Φ.target : Set (W.pieceInterior O)),
      toFun (invFun y) = y := by
    rintro y ⟨x, hx, rfl⟩
    simp only [invFun, toFun]
    rw [htoO]
    exact congrArg Subtype.val (Φ.right_inv' hx)
  let Ψ0 : PartialEquiv (S × ℝ) W.Carrier :=
    { toFun := toFun
      invFun := invFun
      source := Φ.source
      target := Subtype.val '' (Φ.target : Set (W.pieceInterior O))
      map_source' := hmapS
      map_target' := by
        intro y hy
        rw [hsrc]
        exact hmapT y hy
      left_inv' := hleft
      right_inv' := hright }
  let Ψ : PartialDiffeomorph (IS.prod 𝓘(ℝ, ℝ)) W.model (S × ℝ) W.Carrier ∞ :=
    { toPartialEquiv := Ψ0
      open_source := Φ.open_source
      open_target := hTargetOpen
      contMDiffOn_toFun :=
        (contMDiff_val_interiorSeamModel W O).contMDiffOn.comp (t := univ) Φ.contMDiffOn_toFun
          (by intro x hx; exact mem_univ _)
      contMDiffOn_invFun :=
        Φ.contMDiffOn_invFun.comp htoO_smooth (by
          rintro y ⟨x, hx, rfl⟩
          change toO x.val ∈ Φ.target
          rw [htoO x]
          exact hx) }
  refine ⟨δ, hδ, Ψ, ?_, ?_, ?_, ?_⟩
  · exact hsrc
  · rintro y ⟨x, -, rfl⟩
    exact x.2
  · intro z
    change (Φ (z, 0) : W.Carrier) = (pO z : W.Carrier)
    rw [hzero]
  · intro p hp
    change f (Φ p) = c + δ * p.2
    exact hval p hp

end Core

theorem exists_torusSeam_of_interior_level (W : CompactCarrier.{u})
    (O : TopologicalSpace.Opens W.Carrier) (f : W.Carrier → ℝ) (c : ℝ)
    (hf : ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ f (W.pieceInterior O))
    (pO : Torus → W.pieceInterior O)
    (hpO : letI := interiorSeamCharts W O
      IsSmoothEmbedding torusModel interiorSeamModel ∞ pO)
    (hc : ∀ t, f (pO t) = c)
    (hlev : ∀ x : W.pieceInterior O, f x = c → x ∈ range pO)
    (hreg : ∀ t, mfderiv W.model 𝓘(ℝ, ℝ) f (pO t) ≠ 0) :
    ∃ (δ : ℝ) (_ : 0 < δ) (T : TorusSeam W),
      T.collar.target ⊆ W.pieceInterior O ∧ (∀ t, T.collar (t, 0) = pO t) ∧
      ∀ p ∈ signedCollarSource, f (T.collar p) = c + δ * p.2 := by
  have : Nonempty Torus := ⟨(1, 1)⟩
  obtain ⟨δ, hδ, Φ, hsrc, htgt, hzero, hval⟩ :=
    exists_signedCollar_of_isolated_interior_level W O f c hf pO hpO hc hlev hreg
  have hsrc' : Φ.source = signedCollarSource := hsrc.trans univ_prod_Ioo_eq_signedCollarSource
  exact ⟨δ, hδ, ⟨Φ, hsrc', fun y hy => (htgt hy).2⟩, htgt, hzero,
    fun p hp => hval p (hsrc'.symm ▸ hp)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
