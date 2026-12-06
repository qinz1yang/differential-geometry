module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import DifferentialGeometry.Topology.FundamentalGroup.MarkedMapComposition
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CellAttachmentKernel

@[expose] public section

open Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology

universe u

def attachedCellUnionInclusion
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y} :
    C(X, AttachedCellUnion X D) :=
  ContinuousMap.inclusion subset_union_left

theorem fundamentalGroupChangeBasepoint_map_continuousMap
    {A C : Type u} [TopologicalSpace A] [TopologicalSpace C]
    {a₀ a₁ : A} (f : C(A, C)) (q : Path a₀ a₁)
    (g : FundamentalGroup A a₁) :
    fundamentalGroupChangeBasepoint (q.map f.continuous)
        (FundamentalGroup.map f a₁ g) =
      FundamentalGroup.map f a₀ (fundamentalGroupChangeBasepoint q g) := by
  exact (congrArg (fun k : FundamentalGroup A a₁ →* FundamentalGroup C (f a₀) => k g)
    (fundamentalGroupChangeBasepoint_naturality f q)).symm

noncomputable def attachedCellOverlapBasepoint
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) :
    ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D) := by
  let _ : PathConnectedSpace
      ↑(attachedCellOuter (X := X) e ∩ attachedCellInner X D) :=
    pathConnectedSpace_attachedCellOverlap_two e hboundary
  exact Classical.choice inferInstance

private noncomputable def attachedCellBaseToOuterHomotopyEquivAux
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) :
    X ≃ₕ ↑(attachedCellOuter (X := X) e) := by
  let h := (attachedCellOuterHomotopyEquivBase e hX hD hboundary).symm
  have hfun : h.toFun = attachedCellBaseToOuter e hboundary := by
    ext x
    rfl
  exact {
    toFun := attachedCellBaseToOuter e hboundary
    invFun := h.invFun
    left_inv := by simpa [← hfun] using h.left_inv
    right_inv := by simpa [← hfun] using h.right_inv
  }

theorem bijective_fundamentalGroupMap_attachedCellBaseToOuterAux
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (p : X) :
    Function.Bijective
      (FundamentalGroup.map (attachedCellBaseToOuter e hboundary) p) := by
  let hbase : attachedCellBaseToOuter e hboundary p =
      attachedCellBaseToOuter e hboundary p := rfl
  have hbij := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    (attachedCellBaseToOuterHomotopyEquivAux e hX hD hboundary) p
    (attachedCellBaseToOuter e hboundary p) hbase
  change Function.Bijective
    (FundamentalGroup.mapOfEq (attachedCellBaseToOuter e hboundary) hbase) at hbij
  have hmaps :
      FundamentalGroup.mapOfEq (attachedCellBaseToOuter e hboundary) hbase =
        FundamentalGroup.map (attachedCellBaseToOuter e hboundary) p := by
    ext g
    rw [FundamentalGroup.mapOfEq_apply]
    rw [show hbase = rfl from Subsingleton.elim _ _,
      Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [hmaps] at hbij
  exact hbij

noncomputable def attachedCellBaseToOuterEquiv
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (p : X) :
    FundamentalGroup X p ≃*
      FundamentalGroup (attachedCellOuter (X := X) e)
        (attachedCellBaseToOuter e hboundary p) :=
  MulEquiv.ofBijective (FundamentalGroup.map (attachedCellBaseToOuter e hboundary) p)
    (bijective_fundamentalGroupMap_attachedCellBaseToOuterAux e hX hD hboundary p)

theorem ker_fundamentalGroupMap_changeBasepoint
    {Z : Type u} [TopologicalSpace Z] {A : Set Z}
    (j : C(A, Z)) {a₀ a₁ : A} (q : Path a₀ a₁) :
    MonoidHom.ker (FundamentalGroup.map j a₁) =
      (MonoidHom.ker (FundamentalGroup.map j a₀)).comap
        (fundamentalGroupChangeBasepoint q) := by
  ext g
  rw [Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.mem_ker]
  have hmap : fundamentalGroupChangeBasepoint (q.map j.continuous)
      (FundamentalGroup.map j a₁ g) =
      FundamentalGroup.map j a₀ (fundamentalGroupChangeBasepoint q g) :=
    DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint_map_continuousMap j q g
  change (FundamentalGroup.map j a₁) g = 1 ↔
    (FundamentalGroup.map j a₀) (fundamentalGroupChangeBasepoint q g) = 1
  constructor
  · intro hg
    rw [← hmap, hg, map_one]
  · intro hg
    apply (fundamentalGroupChangeBasepoint (q.map j.continuous)).injective
    rw [hmap, hg, map_one]

noncomputable def attachedCellBoundaryGeneratorClass
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (x : AttachedCellUnion X D)
    (hx : x ∈ attachedCellOuter (X := X) e ∩ attachedCellInner X D) :
    FundamentalGroup (attachedCellOuter (X := X) e)
      (VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x hx.1) :=
  (VanKampen.fundamentalGroupInterToLeft
    (attachedCellOuter (X := X) e) (attachedCellInner X D) x hx).hom
    (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
      (VanKampen.overlapBasepoint
        (attachedCellOuter (X := X) e) (attachedCellInner X D) x hx))

noncomputable def attachedCellBoundaryConnector
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (p : X) :
    Path
      (VanKampen.leftBasepoint (attachedCellOuter (X := X) e)
        (attachedCellOverlapBasepoint e hboundary).1
        (attachedCellOverlapBasepoint e hboundary).2.1)
      (attachedCellBaseToOuter e hboundary p) := by
  let _ : PathConnectedSpace (attachedCellOuter (X := X) e) :=
    pathConnectedSpace_attachedCellOuter e hX hD hboundary
  exact PathConnectedSpace.somePath _ _

noncomputable def boundaryLoopClass
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (p : X) :
    FundamentalGroup X p := by
  classical
  let U := attachedCellOuter (X := X) e
  let _ : PathConnectedSpace U :=
    pathConnectedSpace_attachedCellOuter e hX hD hboundary
  let x₀ := attachedCellOverlapBasepoint e hboundary
  let xU₀ : ↑(attachedCellOuter (X := X) e) :=
    VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀.1 x₀.2.1
  let xU : ↑(attachedCellOuter (X := X) e) :=
    attachedCellBaseToOuter e hboundary p
  let q : Path xU₀ xU := attachedCellBoundaryConnector e hX hD hboundary p
  let γ : FundamentalGroup (attachedCellOuter (X := X) e) xU₀ :=
    (VanKampen.fundamentalGroupInterToLeft
      (attachedCellOuter (X := X) e) (attachedCellInner X D)
      x₀.1 x₀.2).hom
      (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
        (VanKampen.overlapBasepoint
          (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀.1 x₀.2))
  let c : FundamentalGroup (attachedCellOuter (X := X) e) xU :=
    (fundamentalGroupChangeBasepoint q).symm γ
  exact (attachedCellBaseToOuterEquiv e hX hD hboundary p).symm c

theorem ker_fundamentalGroupMap_attachedCellOuter_at_eq_normalClosure
    {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (p : X) :
    MonoidHom.ker
        (FundamentalGroup.map
          (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
          (attachedCellBaseToOuter e hboundary p)) =
      Subgroup.normalClosure
        ({(attachedCellBaseToOuterEquiv e hX hD hboundary p)
            (boundaryLoopClass e hX hD hboundary p)} :
          Set (FundamentalGroup
            (attachedCellOuter (X := X) e)
            (attachedCellBaseToOuter e hboundary p))) := by
  classical
  let U := attachedCellOuter (X := X) e
  let _ : PathConnectedSpace U :=
    pathConnectedSpace_attachedCellOuter e hX hD hboundary
  let x₀ := attachedCellOverlapBasepoint e hboundary
  let xU₀ : ↑(attachedCellOuter (X := X) e) :=
    VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀.1 x₀.2.1
  let xU : ↑(attachedCellOuter (X := X) e) :=
    attachedCellBaseToOuter e hboundary p
  let q : Path xU₀ xU := PathConnectedSpace.somePath xU₀ xU
  let γ : FundamentalGroup (attachedCellOuter (X := X) e) xU₀ :=
    (VanKampen.fundamentalGroupInterToLeft
      (attachedCellOuter (X := X) e) (attachedCellInner X D)
      x₀.1 x₀.2).hom
      (attachedCellOverlapTwoFundamentalGroupGenerator e hboundary
        (VanKampen.overlapBasepoint
          (attachedCellOuter (X := X) e) (attachedCellInner X D) x₀.1 x₀.2))
  let c : FundamentalGroup (attachedCellOuter (X := X) e) xU :=
    (fundamentalGroupChangeBasepoint q).symm γ
  let k := attachedCellBaseToOuterEquiv e hX hD hboundary p
  have hbc : k (boundaryLoopClass e hX hD hboundary p) = c := by
    change k (k.symm c) = c
    exact k.apply_symm_apply c
  have hmaps :
      (VanKampen.fundamentalGroupLeftToAmbient
        (attachedCellOuter (X := X) e) x₀.1 x₀.2.1).hom =
        FundamentalGroup.map
          (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
          (VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀.1 x₀.2.1) := by
    ext1 g
    exact eq_of_heq
      (VanKampen.fundamentalGroup_mapOfEq_heq_map
        (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
        (VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀.1 x₀.2.1)
        x₀.1
        (VanKampen.leftBasepoint_toAmbient
          (attachedCellOuter (X := X) e) x₀.1 x₀.2.1) g)
  have houter0 :=
    ker_fundamentalGroup_attachedCellOuterToUnion_eq_normalClosure
      e hX hD hboundary x₀.1 x₀.2
  rw [hmaps] at houter0
  have houter0' :
      MonoidHom.ker
        (FundamentalGroup.map
          (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
          xU₀) =
        Subgroup.normalClosure ({γ} : Set (FundamentalGroup
          (attachedCellOuter (X := X) e) xU₀)) := houter0
  have hU : MonoidHom.ker
      (FundamentalGroup.map
        (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
        (attachedCellBaseToOuter e hboundary p)) =
      Subgroup.normalClosure ({c} : Set (FundamentalGroup
        (attachedCellOuter (X := X) e)
        (attachedCellBaseToOuter e hboundary p))) := by
    calc
      MonoidHom.ker
          (FundamentalGroup.map
            (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
            (attachedCellBaseToOuter e hboundary p)) =
          (MonoidHom.ker
            (FundamentalGroup.map
              (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
              (VanKampen.leftBasepoint (attachedCellOuter (X := X) e)
                x₀.1 x₀.2.1))).comap
            (fundamentalGroupChangeBasepoint q) :=
        ker_fundamentalGroupMap_changeBasepoint
          (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e)) q
      _ = (Subgroup.normalClosure
            ({γ} : Set (FundamentalGroup
              (attachedCellOuter (X := X) e)
              (VanKampen.leftBasepoint (attachedCellOuter (X := X) e)
                x₀.1 x₀.2.1)))).comap
            (fundamentalGroupChangeBasepoint q) := by
        rw [houter0']
      _ = Subgroup.normalClosure
          ((fundamentalGroupChangeBasepoint q) ⁻¹'
            ({γ} : Set (FundamentalGroup
              (attachedCellOuter (X := X) e)
              (VanKampen.leftBasepoint (attachedCellOuter (X := X) e)
                x₀.1 x₀.2.1)))) := by
        rw [Subgroup.comap_normalClosure]
      _ = Subgroup.normalClosure ({c} : Set (FundamentalGroup
            (attachedCellOuter (X := X) e)
            (attachedCellBaseToOuter e hboundary p))) := by
        congr 1
        ext g
        change (fundamentalGroupChangeBasepoint q) g = γ ↔
          g = (fundamentalGroupChangeBasepoint q).symm γ
        exact (MulEquiv.eq_symm_apply (fundamentalGroupChangeBasepoint q)).symm
  rw [hbc]
  exact hU

theorem map_attachedCellUnionInclusion
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (p : X) :
    FundamentalGroup.map (attachedCellUnionInclusion (X := X) (D := D)) p =
      (FundamentalGroup.map
        (VanKampen.subsetToAmbient (attachedCellOuter (X := X) e))
        (attachedCellBaseToOuter e hboundary p)).comp
        (FundamentalGroup.map (attachedCellBaseToOuter e hboundary) p) := by
  rw [← fundamentalGroup_map_comp]
  rfl

theorem ker_fundamentalGroupMap_attachedCell_eq_normalClosure
    {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (p : X) :
    MonoidHom.ker
        (FundamentalGroup.map (attachedCellUnionInclusion (X := X) (D := D)) p) =
      Subgroup.normalClosure ({boundaryLoopClass e hX hD hboundary p} :
        Set (FundamentalGroup X p)) := by
  classical
  let U := attachedCellOuter (X := X) e
  let xU : ↑(attachedCellOuter (X := X) e) := attachedCellBaseToOuter e hboundary p
  let k := attachedCellBaseToOuterEquiv e hX hD hboundary p
  calc
    MonoidHom.ker (FundamentalGroup.map (attachedCellUnionInclusion (X := X) (D := D)) p) =
        MonoidHom.ker
          ((FundamentalGroup.map (VanKampen.subsetToAmbient U) xU).comp
            (FundamentalGroup.map (attachedCellBaseToOuter e hboundary) p)) := by
      rw [map_attachedCellUnionInclusion e hboundary p]
      rfl
    _ = (MonoidHom.ker
          (FundamentalGroup.map (VanKampen.subsetToAmbient U) xU)).comap
        (FundamentalGroup.map (attachedCellBaseToOuter e hboundary) p) :=
      (MonoidHom.comap_ker _ _).symm
    _ = (Subgroup.normalClosure
          ({k (boundaryLoopClass e hX hD hboundary p)} :
            Set (FundamentalGroup U xU))).comap k := by
      rw [ker_fundamentalGroupMap_attachedCellOuter_at_eq_normalClosure
        e hX hD hboundary p]
      rfl
    _ = Subgroup.normalClosure
        (k ⁻¹' ({k (boundaryLoopClass e hX hD hboundary p)} :
          Set (FundamentalGroup U xU))) := by
      rw [Subgroup.comap_normalClosure]
    _ = Subgroup.normalClosure ({boundaryLoopClass e hX hD hboundary p} :
        Set (FundamentalGroup X p)) := by
      congr 1
      ext g
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using
        (k.injective.eq_iff (a := g)
          (b := boundaryLoopClass e hX hD hboundary p))

theorem isConj_map_boundaryLoopClass
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (p : X)
    (q : Path
      (VanKampen.leftBasepoint (attachedCellOuter (X := X) e)
        (attachedCellOverlapBasepoint e hboundary).1
        (attachedCellOverlapBasepoint e hboundary).2.1)
      (attachedCellBaseToOuter e hboundary p)) :
    IsConj
      ((attachedCellBaseToOuterEquiv e hX hD hboundary p)
        (boundaryLoopClass e hX hD hboundary p))
      ((fundamentalGroupChangeBasepoint q).symm
        (attachedCellBoundaryGeneratorClass e hboundary
          (attachedCellOverlapBasepoint e hboundary).1
          (attachedCellOverlapBasepoint e hboundary).2)) := by
  classical
  let U := attachedCellOuter (X := X) e
  let _ : PathConnectedSpace U :=
    pathConnectedSpace_attachedCellOuter e hX hD hboundary
  let x₀ := attachedCellOverlapBasepoint e hboundary
  let xU₀ : ↑(attachedCellOuter (X := X) e) :=
    VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀.1 x₀.2.1
  let xU : ↑(attachedCellOuter (X := X) e) :=
    attachedCellBaseToOuter e hboundary p
  let q₀ : Path xU₀ xU := attachedCellBoundaryConnector e hX hD hboundary p
  let γ : FundamentalGroup (attachedCellOuter (X := X) e) xU₀ :=
    attachedCellBoundaryGeneratorClass e hboundary x₀.1 x₀.2
  have hb : (attachedCellBaseToOuterEquiv e hX hD hboundary p)
        (boundaryLoopClass e hX hD hboundary p) =
      (fundamentalGroupChangeBasepoint q₀).symm γ := by
    change (attachedCellBaseToOuterEquiv e hX hD hboundary p)
      ((attachedCellBaseToOuterEquiv e hX hD hboundary p).symm
        ((fundamentalGroupChangeBasepoint q₀).symm γ)) =
      (fundamentalGroupChangeBasepoint q₀).symm γ
    exact (attachedCellBaseToOuterEquiv e hX hD hboundary p).apply_symm_apply _
  rw [hb]
  rw [← fundamentalGroupChangeBasepoint_symm q₀]
  rw [← fundamentalGroupChangeBasepoint_symm q]
  change IsConj ((fundamentalGroupChangeBasepoint q₀.symm) γ)
    ((fundamentalGroupChangeBasepoint q.symm) γ)
  exact isConj_iff.mpr
    ⟨(connectorLoop q₀.symm q.symm)⁻¹,
      (fundamentalGroupChangeBasepoint_connector q₀.symm q.symm γ).symm⟩

theorem surjective_fundamentalGroupMap_attachedCell
    {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (p : X) :
    Function.Surjective
      (FundamentalGroup.map (attachedCellUnionInclusion (X := X) (D := D)) p) := by
  classical
  let U := attachedCellOuter (X := X) e
  let _ : PathConnectedSpace U :=
    pathConnectedSpace_attachedCellOuter e hX hD hboundary
  let x₀ := attachedCellOverlapBasepoint e hboundary
  let xU₀ : ↑(attachedCellOuter (X := X) e) :=
    VanKampen.leftBasepoint (attachedCellOuter (X := X) e) x₀.1 x₀.2.1
  let xU : ↑(attachedCellOuter (X := X) e) :=
    attachedCellBaseToOuter e hboundary p
  let q : Path xU₀ xU := PathConnectedSpace.somePath xU₀ xU
  let jU := VanKampen.subsetToAmbient (attachedCellOuter (X := X) e)
  let k := attachedCellBaseToOuterEquiv e hX hD hboundary p
  have hmaps :
      (VanKampen.fundamentalGroupLeftToAmbient
        (attachedCellOuter (X := X) e) x₀.1 x₀.2.1).hom =
        FundamentalGroup.map jU xU₀ := by
    ext1 g
    exact eq_of_heq
      (VanKampen.fundamentalGroup_mapOfEq_heq_map
        jU xU₀ x₀.1
        (VanKampen.leftBasepoint_toAmbient
          (attachedCellOuter (X := X) e) x₀.1 x₀.2.1) g)
  have hsurj₀ : Function.Surjective (FundamentalGroup.map jU xU₀) := by
    rw [← hmaps]
    exact surjective_fundamentalGroup_attachedCellOuterToUnion
      e hX hD hboundary x₀.1 x₀.2
  have hmap := map_attachedCellUnionInclusion e hboundary p
  rw [hmap]
  change Function.Surjective (fun g : FundamentalGroup X p =>
    FundamentalGroup.map jU xU
      ((k : FundamentalGroup X p →* FundamentalGroup
        (attachedCellOuter (X := X) e) xU) g))
  intro y
  let qA : Path (jU xU₀) (jU xU) := q.map jU.continuous
  let y₀ : FundamentalGroup (AttachedCellUnion X D) (jU xU₀) :=
    fundamentalGroupChangeBasepoint qA y
  obtain ⟨g₀, hg₀⟩ := hsurj₀ y₀
  refine ⟨k.symm ((fundamentalGroupChangeBasepoint q).symm g₀), ?_⟩
  have hk : (↑k : FundamentalGroup X p →*
      FundamentalGroup (attachedCellOuter (X := X) e) xU)
        (k.symm ((fundamentalGroupChangeBasepoint q).symm g₀)) =
      (fundamentalGroupChangeBasepoint q).symm g₀ :=
    k.apply_symm_apply _
  change FundamentalGroup.map jU xU
      ((↑k : FundamentalGroup X p →*
        FundamentalGroup (attachedCellOuter (X := X) e) xU)
        (k.symm ((fundamentalGroupChangeBasepoint q).symm g₀))) = y
  rw [hk]
  have hchange := DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint_map_continuousMap jU q.symm g₀
  rw [← Path.map_symm] at hchange
  rw [fundamentalGroupChangeBasepoint_symm q] at hchange
  rw [fundamentalGroupChangeBasepoint_symm (q.map jU.continuous)] at hchange
  calc
    FundamentalGroup.map jU xU
        ((fundamentalGroupChangeBasepoint q).symm g₀) =
        (fundamentalGroupChangeBasepoint (q.map jU.continuous)).symm
          (FundamentalGroup.map jU xU₀ g₀) := hchange.symm
    _ = (fundamentalGroupChangeBasepoint (q.map jU.continuous)).symm y₀ := by
      rw [hg₀]
    _ = y := by
      dsimp only [y₀, qA]
      exact (fundamentalGroupChangeBasepoint (q.map jU.continuous)).symm_apply_apply y

end DifferentialGeometry.Topology
