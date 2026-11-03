module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UnitInterval
public import DifferentialGeometry.Topology.Attachment.Basic
public import DifferentialGeometry.Topology.Handle.Defs
public import DifferentialGeometry.Topology.Homotopy.ClosedCell
public import DifferentialGeometry.Topology.Homotopy.EquivUnder

@[expose] public section

namespace DifferentialGeometry.Topology

open ContinuousMap
open unitInterval

universe uA uB uX uY

noncomputable def adjunction_prod_homotopyEquivUnder
    {A : Type uA} {B : Type uB} {X : Type uX} {Y : Type uY}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (i : A → B) (psi : A → X) (y₀ : Y)
    (κ : ContinuousMap.Homotopy (ContinuousMap.const Y y₀) (ContinuousMap.id Y)) :
    Homotopy.HomotopyEquivUnder
      ⟨adjunctionLower (i := fun p : A × Y => (i p.1, p.2)) (fun p : A × Y => psi p.1),
        continuous_adjunctionLower (i := fun p : A × Y => (i p.1, p.2)) (fun p : A × Y => psi p.1)⟩
      ⟨adjunctionLower (i := i) psi, continuous_adjunctionLower (i := i) psi⟩ := by
  let j : A × Y → B × Y := fun p => (i p.1, p.2)
  let phi : A × Y → X := fun p => psi p.1
  let S₁ := AdjunctionSpace j phi
  let S₀ := AdjunctionSpace i psi
  let base₁ : C(X, S₁) :=
    ⟨adjunctionLower (i := j) phi, continuous_adjunctionLower (i := j) phi⟩
  let base₀ : C(X, S₀) :=
    ⟨adjunctionLower (i := i) psi, continuous_adjunctionLower (i := i) psi⟩
  let toMap : (B × Y) ⊕ X → S₀ :=
    Sum.elim (fun p => adjunctionCell i psi p.1) (adjunctionLower (i := i) psi)
  have htoRel : ∀ a b : (B × Y) ⊕ X, adjunctionRel j phi a b → toMap a = toMap b := by
    rintro a b ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact adjunction_coherence i psi z.1
    · exact (adjunction_coherence i psi z.1).symm
  let toFun : C(S₁, S₀) :=
    ⟨Quot.lift toMap htoRel,
      continuous_adjunction_lift j phi htoRel (by
        dsimp [toMap]
        refine Continuous.sumElim ?_ ?_
        · exact (continuous_adjunctionCell i psi).comp continuous_fst
        · exact continuous_adjunctionLower (i := i) psi)⟩
  let fromMap : B ⊕ X → S₁ :=
    Sum.elim (fun b => adjunctionCell j phi (b, y₀)) (adjunctionLower (i := j) phi)
  have hfromRel : ∀ a b : B ⊕ X, adjunctionRel i psi a b → fromMap a = fromMap b := by
    rintro a b ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact adjunction_coherence j phi (z, y₀)
    · exact (adjunction_coherence j phi (z, y₀)).symm
  let fromFun : C(S₀, S₁) :=
    ⟨Quot.lift fromMap hfromRel,
      continuous_adjunction_lift i psi hfromRel (by
        dsimp [fromMap]
        refine Continuous.sumElim ?_ ?_
        · exact (continuous_adjunctionCell j phi).comp (continuous_id.prodMk continuous_const)
        · exact continuous_adjunctionLower (i := j) phi)⟩
  let Hmap : I × ((B × Y) ⊕ X) → S₁ :=
    fun p => Sum.elim
      (fun q : B × Y => adjunctionCell j phi (q.1, κ (p.1, q.2)))
      (fun x : X => adjunctionLower (i := j) phi x) p.2
  have hHrel : ∀ (t : I) (a b : (B × Y) ⊕ X),
      adjunctionRel j phi a b → Hmap (t, a) = Hmap (t, b) := by
    rintro t a b ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact adjunction_coherence j phi (z.1, κ (t, z.2))
    · exact (adjunction_coherence j phi (z.1, κ (t, z.2))).symm
  have hHcont : Continuous Hmap := by
    let hcell : I × (B × Y) → S₁ :=
      fun p => adjunctionCell j phi (p.2.1, κ (p.1, p.2.2))
    let hlower : I × X → S₁ := fun p => adjunctionLower (i := j) phi p.2
    have hcellc : Continuous hcell :=
      (continuous_adjunctionCell j phi).comp
        ((continuous_fst.comp continuous_snd).prodMk
          (κ.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    have hlowerc : Continuous hlower :=
      (continuous_adjunctionLower (i := j) phi).comp continuous_snd
    have hf_eq : Hmap =
        (Sum.elim hcell hlower) ∘
          (Homeomorph.prodSumDistrib (X := I) (Y := B × Y) (Z := X)) := by
      funext p
      rcases p with ⟨t, z⟩
      cases z with
      | inl q => rfl
      | inr x => rfl
    rw [hf_eq]
    exact (Continuous.sumElim hcellc hlowerc).comp
      (Homeomorph.prodSumDistrib (X := I) (Y := B × Y) (Z := X)).continuous
  let H : ContinuousMap.Homotopy (fromFun.comp toFun) (ContinuousMap.id S₁) :=
    { toContinuousMap :=
        ⟨fun p : I × S₁ =>
          Quot.lift (fun z : (B × Y) ⊕ X => Hmap (p.1, z)) (hHrel p.1) p.2,
          (Topology.IsQuotientMap.continuous_lift_prod_right
            (isQuotientMap_adjunctionMk j phi) (g := fun p : I × S₁ =>
              Quot.lift (fun z : (B × Y) ⊕ X => Hmap (p.1, z)) (hHrel p.1) p.2)
            (by
              change Continuous (fun p : I × ((B × Y) ⊕ X) => Hmap (p.1, p.2))
              exact hHcont))⟩
      map_zero_left := by
        intro q
        revert q
        apply Quot.ind
        intro z
        cases z with
        | inl p =>
          change adjunctionCell j phi (p.1, κ (0, p.2)) =
            Quot.mk (adjunctionRel j phi) (Sum.inl (p.1, y₀))
          have hzero : κ (0, p.2) = y₀ := κ.map_zero_left p.2
          rw [hzero]
          rfl
        | inr x => rfl
      map_one_left := by
        intro q
        revert q
        apply Quot.ind
        intro z
        cases z with
        | inl p =>
          change adjunctionCell j phi (p.1, κ (1, p.2)) =
            Quot.mk (adjunctionRel j phi) (Sum.inl p)
          have hone : κ (1, p.2) = p.2 := κ.map_one_left p.2
          rw [hone]
          rfl
        | inr x =>
          change adjunctionLower (i := j) phi x =
            Quot.mk (adjunctionRel j phi) (Sum.inr x)
          rfl }
  have hto_from : toFun.comp fromFun = ContinuousMap.id S₀ := by
    apply ContinuousMap.ext
    refine Quot.ind ?_
    intro z
    cases z with
    | inl b => rfl
    | inr x => rfl
  refine
    { toFun := toFun
      invFun := fromFun
      map_toBase := ?_
      map_fromBase := ?_
      leftInv :=
        { toHomotopy := H
          prop' := ?_ }
      rightInv := (ContinuousMap.HomotopyRel.refl (ContinuousMap.id S₀) (Set.range base₀)).cast
        hto_from.symm rfl }
  · apply ContinuousMap.ext
    intro x
    rfl
  · apply ContinuousMap.ext
    intro x
    rfl
  · intro t q hq
    rcases hq with ⟨x, rfl⟩
    change Quot.lift (fun z : (B × Y) ⊕ X => Hmap (t, z)) (hHrel t)
        (adjunctionLower (i := j) phi x) = adjunctionLower (i := j) phi x
    rfl

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.Handle

universe u

open DifferentialGeometry.Topology.Homotopy
open ContinuousMap
open unitInterval

def coreProjectionAttachingMap (k l : ℕ) {X : Type u} (psi : CellBoundary k → X) : AttachingRegion k l → X :=
  fun p => psi p.1

@[simp]
theorem coreProjectionAttachingMap_apply (k l : ℕ) {X : Type u} (psi : CellBoundary k → X)
    (s : CellBoundary k) (y : ClosedCell l) : coreProjectionAttachingMap k l psi (s, y) = psi s := by
  rfl

theorem continuous_coreProjectionAttachingMap {k l : ℕ} {X : Type u} [TopologicalSpace X]
    (psi : CellBoundary k → X) (hpsi : Continuous psi) : Continuous (coreProjectionAttachingMap k l psi) := by
  change Continuous (fun p : AttachingRegion k l => psi (p.1 : CellBoundary k))
  exact hpsi.comp continuous_fst

def collapseMap (k l : ℕ) {X : Type u} (psi : CellBoundary k → X) :
    StandardHandle k l ⊕ X → CellAdjunctionSpace k psi :=
  Sum.elim (fun p : StandardHandle k l =>
    DifferentialGeometry.Topology.adjunctionCell (cellBoundaryInclusion k) psi p.1)
    (DifferentialGeometry.Topology.adjunctionLower (i := cellBoundaryInclusion k) psi)

theorem collapseMap_rel (k l : ℕ) {X : Type u} (psi : CellBoundary k → X)
    (a b : StandardHandle k l ⊕ X)
    (h : DifferentialGeometry.Topology.adjunctionRel (attachingInclusion k l) (coreProjectionAttachingMap k l psi) a b) :
    collapseMap k l psi a = collapseMap k l psi b := by
  rcases h with ⟨x, hx | hx⟩
  · rcases hx with ⟨ha, hb⟩
    subst a
    subst b
    rcases x with ⟨s, y⟩
    change DifferentialGeometry.Topology.adjunctionCell (cellBoundaryInclusion k) psi
        (cellBoundaryInclusion k s) =
      DifferentialGeometry.Topology.adjunctionLower (i := cellBoundaryInclusion k) psi (psi s)
    exact DifferentialGeometry.Topology.adjunction_coherence (cellBoundaryInclusion k) psi s
  · rcases hx with ⟨hb, ha⟩
    subst a
    subst b
    rcases x with ⟨s, y⟩
    change DifferentialGeometry.Topology.adjunctionLower (i := cellBoundaryInclusion k) psi (psi s) =
      DifferentialGeometry.Topology.adjunctionCell (cellBoundaryInclusion k) psi
        (cellBoundaryInclusion k s)
    exact (DifferentialGeometry.Topology.adjunction_coherence (cellBoundaryInclusion k) psi s).symm

def thickenMap (k l : ℕ) {X : Type u} (psi : CellBoundary k → X) :
    ClosedCell k ⊕ X → AdjunctionSpace k l (coreProjectionAttachingMap k l psi) :=
  Sum.elim (fun x : ClosedCell k =>
    DifferentialGeometry.Topology.adjunctionCell (attachingInclusion k l) (coreProjectionAttachingMap k l psi)
      (x, closedCellCenter l))
    (DifferentialGeometry.Topology.adjunctionLower (i := attachingInclusion k l) (coreProjectionAttachingMap k l psi))

theorem thickenMap_rel (k l : ℕ) {X : Type u} (psi : CellBoundary k → X)
    (a b : ClosedCell k ⊕ X)
    (h : DifferentialGeometry.Topology.adjunctionRel (cellBoundaryInclusion k) psi a b) :
    thickenMap k l psi a = thickenMap k l psi b := by
  rcases h with ⟨x, hx | hx⟩
  · rcases hx with ⟨ha, hb⟩
    subst a
    subst b
    change DifferentialGeometry.Topology.adjunctionCell (attachingInclusion k l) (coreProjectionAttachingMap k l psi)
        (cellBoundaryInclusion k x, closedCellCenter l) =
      DifferentialGeometry.Topology.adjunctionLower (i := attachingInclusion k l) (coreProjectionAttachingMap k l psi)
        (psi x)
    exact DifferentialGeometry.Topology.adjunction_coherence (attachingInclusion k l)
      (coreProjectionAttachingMap k l psi) (x, closedCellCenter l)
  · rcases hx with ⟨hb, ha⟩
    subst a
    subst b
    change DifferentialGeometry.Topology.adjunctionLower (i := attachingInclusion k l) (coreProjectionAttachingMap k l psi)
        (psi x) =
      DifferentialGeometry.Topology.adjunctionCell (attachingInclusion k l) (coreProjectionAttachingMap k l psi)
        (cellBoundaryInclusion k x, closedCellCenter l)
    exact (DifferentialGeometry.Topology.adjunction_coherence (attachingInclusion k l)
      (coreProjectionAttachingMap k l psi) (x, closedCellCenter l)).symm

noncomputable def inverseMetricContraction (k l : ℕ) {X : Type u} [TopologicalSpace X]
    (psi : CellBoundary k → X) : C(AdjunctionSpace k l (coreProjectionAttachingMap k l psi), CellAdjunctionSpace k psi) :=
  ⟨Quot.lift (collapseMap k l psi) (collapseMap_rel k l psi),
    continuous_adjunction_lift (attachingInclusion k l) (coreProjectionAttachingMap k l psi) (collapseMap_rel k l psi)
      (by
        dsimp [collapseMap]
        refine Continuous.sumElim ?_ ?_
        · exact (continuous_adjunctionCell (cellBoundaryInclusion k) psi).comp continuous_fst
        · exact continuous_adjunctionLower (i := cellBoundaryInclusion k) psi)⟩

noncomputable def thicken (k l : ℕ) {X : Type u} [TopologicalSpace X]
    (psi : CellBoundary k → X) : C(CellAdjunctionSpace k psi, AdjunctionSpace k l (coreProjectionAttachingMap k l psi)) :=
  ⟨Quot.lift (thickenMap k l psi) (thickenMap_rel k l psi),
    continuous_adjunction_lift (cellBoundaryInclusion k) psi (thickenMap_rel k l psi)
      (by
        dsimp [thickenMap]
        refine Continuous.sumElim ?_ ?_
        · exact (continuous_adjunctionCell (attachingInclusion k l) (coreProjectionAttachingMap k l psi)).comp
            (continuous_id.prodMk continuous_const)
        · exact continuous_adjunctionLower (i := attachingInclusion k l) (coreProjectionAttachingMap k l psi))⟩

theorem collapse_lower {k l : ℕ} {X : Type u} [TopologicalSpace X]
    (psi : CellBoundary k → X) (x : X) :
    inverseMetricContraction k l psi (lower (coreProjectionAttachingMap k l psi) x) =
      DifferentialGeometry.Topology.adjunctionLower (i := cellBoundaryInclusion k) psi x := by
  rfl

theorem collapse_cell {k l : ℕ} {X : Type u} [TopologicalSpace X]
    (psi : CellBoundary k → X) (p : StandardHandle k l) :
    inverseMetricContraction k l psi (cell (coreProjectionAttachingMap k l psi) p) =
      DifferentialGeometry.Topology.adjunctionCell (cellBoundaryInclusion k) psi p.1 := by
  rfl

theorem thicken_lower {k l : ℕ} {X : Type u} [TopologicalSpace X]
    (psi : CellBoundary k → X) (x : X) :
    thicken k l psi (DifferentialGeometry.Topology.adjunctionLower (i := cellBoundaryInclusion k) psi x) =
      lower (coreProjectionAttachingMap k l psi) x := by
  rfl

theorem thicken_cell {k l : ℕ} {X : Type u} [TopologicalSpace X]
    (psi : CellBoundary k → X) (x : ClosedCell k) :
    thicken k l psi (DifferentialGeometry.Topology.adjunctionCell (cellBoundaryInclusion k) psi x) =
      cell (coreProjectionAttachingMap k l psi) (x, closedCellCenter l) := by
  rfl

theorem collapse_comp_thicken {k l : ℕ} {X : Type u} [TopologicalSpace X]
    (psi : CellBoundary k → X) :
    (inverseMetricContraction k l psi).comp (thicken k l psi) = ContinuousMap.id (CellAdjunctionSpace k psi) := by
  apply ContinuousMap.ext
  refine Quot.ind ?_
  intro z
  cases z with
  | inl x =>
    simp [inverseMetricContraction, thicken, collapseMap, thickenMap, adjunctionCell, adjunctionMk]
  | inr x =>
    simp [inverseMetricContraction, thicken, collapseMap, thickenMap, adjunctionCell, adjunctionLower,
      adjunctionMk]

def homotopyCellMap (k l : ℕ) {X : Type u} (psi : CellBoundary k → X) :
    I × StandardHandle k l → AdjunctionSpace k l (coreProjectionAttachingMap k l psi) :=
  fun p => DifferentialGeometry.Topology.adjunctionCell (attachingInclusion k l)
    (coreProjectionAttachingMap k l psi) (p.2.1, radialStep l p.1 p.2.2)

def homotopyLowerMap (k l : ℕ) {X : Type u} (psi : CellBoundary k → X) :
    I × X → AdjunctionSpace k l (coreProjectionAttachingMap k l psi) :=
  fun p => DifferentialGeometry.Topology.adjunctionLower (i := attachingInclusion k l)
    (coreProjectionAttachingMap k l psi) p.2

def homotopyRep (k l : ℕ) {X : Type u} (psi : CellBoundary k → X) (t : I) :
    StandardHandle k l ⊕ X → AdjunctionSpace k l (coreProjectionAttachingMap k l psi) :=
  Sum.elim (fun q : StandardHandle k l => homotopyCellMap k l psi (t, q))
    (fun x : X => homotopyLowerMap k l psi (t, x))

theorem homotopyRep_rel (k l : ℕ) {X : Type u} (psi : CellBoundary k → X) (t : I)
    (a b : StandardHandle k l ⊕ X)
    (h : DifferentialGeometry.Topology.adjunctionRel (attachingInclusion k l)
      (coreProjectionAttachingMap k l psi) a b) :
    homotopyRep k l psi t a = homotopyRep k l psi t b := by
  rcases h with ⟨x, hx | hx⟩
  · rcases hx with ⟨ha, hb⟩
    subst a
    subst b
    rcases x with ⟨s, y⟩
    change DifferentialGeometry.Topology.adjunctionCell (attachingInclusion k l)
      (coreProjectionAttachingMap k l psi)
        (attachingInclusion k l (s, radialStep l t y)) =
      DifferentialGeometry.Topology.adjunctionLower (i := attachingInclusion k l)
        (coreProjectionAttachingMap k l psi) (psi s)
    exact DifferentialGeometry.Topology.adjunction_coherence (attachingInclusion k l)
      (coreProjectionAttachingMap k l psi) (s, radialStep l t y)
  · rcases hx with ⟨hb, ha⟩
    subst a
    subst b
    rcases x with ⟨s, y⟩
    change DifferentialGeometry.Topology.adjunctionLower (i := attachingInclusion k l)
      (coreProjectionAttachingMap k l psi) (psi s) =
      DifferentialGeometry.Topology.adjunctionCell (attachingInclusion k l)
        (coreProjectionAttachingMap k l psi)
          (attachingInclusion k l (s, radialStep l t y))
    exact (DifferentialGeometry.Topology.adjunction_coherence (attachingInclusion k l)
      (coreProjectionAttachingMap k l psi) (s, radialStep l t y)).symm

noncomputable def thickenCollapseHomotopy (k l : ℕ) {X : Type u} [TopologicalSpace X]
    (psi : CellBoundary k → X) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (AdjunctionSpace k l (coreProjectionAttachingMap k l psi)))
      ((thicken k l psi).comp (inverseMetricContraction k l psi))
      (Set.range (lower (coreProjectionAttachingMap k l psi))) where
  toHomotopy := {
    toContinuousMap := ⟨fun p : I × AdjunctionSpace k l (coreProjectionAttachingMap k l psi) =>
      Quot.lift (fun z : StandardHandle k l ⊕ X => homotopyRep k l psi p.1 z)
        (homotopyRep_rel k l psi p.1) p.2, by
          have hCell : Continuous (homotopyCellMap k l psi) := by
            change Continuous (fun p : I × StandardHandle k l =>
              DifferentialGeometry.Topology.adjunctionCell (attachingInclusion k l)
                (coreProjectionAttachingMap k l psi) (p.2.1, radialStep l p.1 p.2.2))
            exact (continuous_adjunctionCell (attachingInclusion k l) (coreProjectionAttachingMap k l psi)).comp
              ((continuous_fst.comp continuous_snd).prodMk
                ((continuous_radialStep l).comp (continuous_fst.prodMk
                  (continuous_snd.comp continuous_snd))))
          have hLower : Continuous (homotopyLowerMap k l psi) := by
            change Continuous (fun p : I × X =>
              DifferentialGeometry.Topology.adjunctionLower (i := attachingInclusion k l)
                (coreProjectionAttachingMap k l psi) p.2)
            exact (continuous_adjunctionLower (i := attachingInclusion k l)
              (coreProjectionAttachingMap k l psi)).comp continuous_snd
          have hf_eq : (fun p : I × (StandardHandle k l ⊕ X) => homotopyRep k l psi p.1 p.2) =
              (Sum.elim (homotopyCellMap k l psi) (homotopyLowerMap k l psi)) ∘
                (Homeomorph.prodSumDistrib (X := I) (Y := StandardHandle k l) (Z := X)) := by
            funext p
            rcases p with ⟨t, z⟩
            cases z with
            | inl q =>
              change homotopyCellMap k l psi (t, q) = homotopyCellMap k l psi (t, q)
              rfl
            | inr x =>
              change homotopyLowerMap k l psi (t, x) = homotopyLowerMap k l psi (t, x)
              rfl
          have hcont_f : Continuous
              (fun p : I × (StandardHandle k l ⊕ X) => homotopyRep k l psi p.1 p.2) := by
            rw [hf_eq]
            exact (Continuous.sumElim hCell hLower).comp
              (Homeomorph.prodSumDistrib (X := I) (Y := StandardHandle k l) (Z := X)).continuous
          exact (Topology.IsQuotientMap.continuous_lift_prod_right
            (isQuotientMap_quot_mk (r := DifferentialGeometry.Topology.adjunctionRel
              (attachingInclusion k l) (coreProjectionAttachingMap k l psi))) (Y := I)
            (g := fun p : I × AdjunctionSpace k l (coreProjectionAttachingMap k l psi) =>
              Quot.lift (fun z : StandardHandle k l ⊕ X => homotopyRep k l psi p.1 z)
                (homotopyRep_rel k l psi p.1) p.2) hcont_f)⟩
    map_zero_left := by
      apply Quot.ind
      intro z
      cases z with
      | inl p =>
        simp [homotopyRep, homotopyCellMap, radialStep_zero, adjunctionCell, adjunctionMk]
      | inr x =>
        simp [homotopyRep, homotopyLowerMap, adjunctionLower, adjunctionMk]
    map_one_left := by
      apply Quot.ind
      intro z
      cases z with
      | inl p =>
        simp [homotopyRep, homotopyCellMap, radialStep_one, inverseMetricContraction, thicken, collapseMap,
          thickenMap, adjunctionCell, adjunctionMk]
      | inr x =>
        simp [homotopyRep, homotopyLowerMap, inverseMetricContraction, thicken, collapseMap, thickenMap,
          adjunctionLower, adjunctionMk]
  }
  prop' := by
    intro t q hq
    rcases hq with ⟨x, rfl⟩
    change Quot.lift (fun z : StandardHandle k l ⊕ X => homotopyRep k l psi t z)
        (homotopyRep_rel k l psi t) (lower (coreProjectionAttachingMap k l psi) x) =
      lower (coreProjectionAttachingMap k l psi) x
    simp [homotopyRep, homotopyLowerMap, lower, adjunctionLower, adjunctionMk]

theorem thickenCollapseHomotopy_apply_cell {k l : ℕ} {X : Type u} [TopologicalSpace X]
    (psi : CellBoundary k → X) (t : I) (p : StandardHandle k l) :
    thickenCollapseHomotopy k l psi (t, cell (coreProjectionAttachingMap k l psi) p) =
      cell (coreProjectionAttachingMap k l psi) (p.1, radialStep l t p.2) := by
  rfl

theorem thickenCollapseHomotopy_apply_lower {k l : ℕ} {X : Type u} [TopologicalSpace X]
    (psi : CellBoundary k → X) (t : I) (x : X) :
    thickenCollapseHomotopy k l psi (t, lower (coreProjectionAttachingMap k l psi) x) =
      lower (coreProjectionAttachingMap k l psi) x := by
  rfl

theorem collapse_comp_lower {k l : ℕ} {X : Type u} [TopologicalSpace X]
    (psi : CellBoundary k → X) :
    (inverseMetricContraction k l psi).comp ⟨lower (coreProjectionAttachingMap k l psi),
        continuous_adjunctionLower (i := attachingInclusion k l) (coreProjectionAttachingMap k l psi)⟩ =
      ⟨DifferentialGeometry.Topology.adjunctionLower (i := cellBoundaryInclusion k) psi,
        continuous_adjunctionLower (i := cellBoundaryInclusion k) psi⟩ := by
  apply ContinuousMap.ext
  intro x
  exact collapse_lower (k := k) (l := l) psi x

theorem thicken_comp_lower {k l : ℕ} {X : Type u} [TopologicalSpace X]
    (psi : CellBoundary k → X) :
    (thicken k l psi).comp
        ⟨DifferentialGeometry.Topology.adjunctionLower (i := cellBoundaryInclusion k) psi,
          continuous_adjunctionLower (i := cellBoundaryInclusion k) psi⟩ =
      ⟨lower (coreProjectionAttachingMap k l psi),
        continuous_adjunctionLower (i := attachingInclusion k l) (coreProjectionAttachingMap k l psi)⟩ := by
  apply ContinuousMap.ext
  intro x
  exact thicken_lower (k := k) (l := l) psi x

noncomputable def handleCellAdjunctionHomotopyEquivUnder (k l : ℕ) {X : Type u}
    [TopologicalSpace X] (psi : CellBoundary k → X) :
    HomotopyEquivUnder
      ⟨lower (coreProjectionAttachingMap k l psi),
        continuous_adjunctionLower (i := attachingInclusion k l) (coreProjectionAttachingMap k l psi)⟩
      ⟨DifferentialGeometry.Topology.adjunctionLower (i := cellBoundaryInclusion k) psi,
        continuous_adjunctionLower (i := cellBoundaryInclusion k) psi⟩ := by
  let κ : ContinuousMap.Homotopy
      (ContinuousMap.const (ClosedCell l) (closedCellCenter l))
      (ContinuousMap.id (ClosedCell l)) :=
    { toContinuousMap :=
        ⟨fun p : I × ClosedCell l => radialStep l (unitInterval.symm p.1) p.2,
          (continuous_radialStep l).comp
            ((continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
      map_zero_left := by
        intro x
        simp
      map_one_left := by
        intro x
        simp }
  exact adjunction_prod_homotopyEquivUnder (A := CellBoundary k)
    (B := ClosedCell k) (X := X) (Y := ClosedCell l) (cellBoundaryInclusion k) psi
      (closedCellCenter l) κ

@[simp]
theorem handleCellAdjunctionHomotopyEquivUnder_toFun (k l : ℕ) {X : Type u}
    [TopologicalSpace X] (psi : CellBoundary k → X) :
    (handleCellAdjunctionHomotopyEquivUnder k l psi).toFun = inverseMetricContraction k l psi := rfl

@[simp]
theorem handleCellAdjunctionHomotopyEquivUnder_invFun (k l : ℕ) {X : Type u}
    [TopologicalSpace X] (psi : CellBoundary k → X) :
    (handleCellAdjunctionHomotopyEquivUnder k l psi).invFun = thicken k l psi := rfl

@[simp]
theorem handleCellAdjunctionHomotopyEquivUnder_left_inv (k l : ℕ) {X : Type u}
    [TopologicalSpace X] (psi : CellBoundary k → X) :
    (handleCellAdjunctionHomotopyEquivUnder k l psi).leftInv =
      (thickenCollapseHomotopy k l psi).symm := rfl

end DifferentialGeometry.Topology.Handle
