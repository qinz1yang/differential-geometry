module

public import DifferentialGeometry.Topology.Manifold.LocallyPathConnected
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Finite
public import DifferentialGeometry.Topology.VanKampen.ConnectedSumNeckRealization
public import DifferentialGeometry.Topology.VanKampen.FiniteConnectedSum

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff ContinuousMap

universe u

namespace DifferentialGeometry.Algebra.Group

noncomputable def coprodIFinConsEquivCoprod {n : ℕ} (G : Fin (n + 1) → Type u)
    [∀ i, Group (G i)] :
    Monoid.CoprodI G ≃*
      Monoid.Coprod (G 0) (Monoid.CoprodI (fun i : Fin n => G i.succ)) :=
  MonoidHom.toMulEquiv
    (Monoid.CoprodI.lift fun i => Fin.cases Monoid.Coprod.inl
      (fun j => Monoid.Coprod.inr.comp
        (Monoid.CoprodI.of (M := fun i : Fin n => G i.succ) (i := j))) i)
    (Monoid.Coprod.lift (Monoid.CoprodI.of (M := G) (i := 0))
      (Monoid.CoprodI.lift fun j => Monoid.CoprodI.of (M := G) (i := j.succ)))
    (by
      apply Monoid.CoprodI.ext_hom
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · ext g
        simp [Monoid.CoprodI.lift_of]
      · ext g
        simp [Monoid.CoprodI.lift_of])
    (by
      apply Monoid.Coprod.hom_ext
      · ext g
        simp [Monoid.CoprodI.lift_of]
      · apply Monoid.CoprodI.ext_hom
        intro j
        ext g
        simp [Monoid.CoprodI.lift_of])

noncomputable def coprodIFinOneEquiv {H : Fin 1 → Type u} [∀ i, Group (H i)] :
    Monoid.CoprodI H ≃* H 0 :=
  MonoidHom.toMulEquiv
    (Monoid.CoprodI.lift fun i =>
      (MulEquiv.cast (Subsingleton.elim i (0 : Fin 1))).toMonoidHom)
    (Monoid.CoprodI.of (M := H) (i := 0))
    (by
      apply Monoid.CoprodI.ext_hom
      intro i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst hi
      ext g
      simp [Monoid.CoprodI.lift_of])
    (by
      ext g
      simp)

end DifferentialGeometry.Algebra.Group

namespace DifferentialGeometry.Topology

instance instLocallyPathConnectedSpaceCarrier (M : ConnectedClosedOrientedManifold.{u} 3) :
    LocallyPathConnectedSpace M.Carrier :=
  Manifold.locallyPathConnectedSpace_of_modelWithCorners (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))

instance instPathConnectedSpaceCarrier (M : ConnectedClosedOrientedManifold.{u} 3) :
    PathConnectedSpace M.Carrier :=
  PathConnectedSpace.of_locallyPathConnectedSpace

noncomputable def chosenPoint (M : ConnectedClosedOrientedManifold.{u} 3) : M.Carrier :=
  Classical.choice (inferInstance : Nonempty M.Carrier)

def connectedSumBasedFreeProduct (M N : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  Nonempty (FundamentalGroup (connectedSum M N).Carrier (chosenPoint (connectedSum M N)) ≃*
    Monoid.Coprod (FundamentalGroup M.Carrier (chosenPoint M))
      (FundamentalGroup N.Carrier (chosenPoint N)))

def FiniteConnectedSumStatement (L : List (ConnectedClosedOrientedManifold.{u} 3)) : Prop :=
  ∀ (x : (i : Fin L.length) → (L.get i).Carrier)
    (y : (finiteConnectedSum L).Carrier),
    Nonempty (FundamentalGroup (finiteConnectedSum L).Carrier y ≃*
      Monoid.CoprodI (fun i : Fin L.length =>
        FundamentalGroup (L.get i).Carrier (x i)))

def FiniteConnectedSumFreeProduct : Prop :=
  ∀ L : List (ConnectedClosedOrientedManifold.{u} 3), FiniteConnectedSumStatement L

theorem finiteConnectedSumStatement_nil :
    FiniteConnectedSumStatement ([] : List (ConnectedClosedOrientedManifold.{u} 3)) := by
  intro x y
  refine ⟨?_⟩
  letI : SimplyConnectedSpace
      (finiteConnectedSum ([] : List (ConnectedClosedOrientedManifold.{u} 3))).Carrier :=
    (Homeomorph.ulift (X := SphereThree)).toHomotopyEquiv.simplyConnectedSpace
  letI : Subsingleton
      (FundamentalGroup
        (finiteConnectedSum ([] : List (ConnectedClosedOrientedManifold.{u} 3))).Carrier y) :=
    inferInstance
  letI : Unique
      (FundamentalGroup
        (finiteConnectedSum ([] : List (ConnectedClosedOrientedManifold.{u} 3))).Carrier y) :=
    { default := 1, uniq := fun a => Subsingleton.elim a 1 }
  letI : Subsingleton
      (Monoid.CoprodI (fun i : Fin ([] : List (ConnectedClosedOrientedManifold.{u} 3)).length =>
        FundamentalGroup (([] : List (ConnectedClosedOrientedManifold.{u} 3)).get i).Carrier (x i))) :=
    (DifferentialGeometry.Algebra.Group.coprodI_subsingleton_iff _).mpr
      (fun i => Fin.elim0 i)
  letI : Unique
      (Monoid.CoprodI (fun i : Fin ([] : List (ConnectedClosedOrientedManifold.{u} 3)).length =>
        FundamentalGroup (([] : List (ConnectedClosedOrientedManifold.{u} 3)).get i).Carrier (x i))) :=
    { default := 1, uniq := fun a => Subsingleton.elim a 1 }
  exact MulEquiv.ofUnique

theorem finiteConnectedSumStatement_singleton (M : ConnectedClosedOrientedManifold.{u} 3) :
    FiniteConnectedSumStatement [M] := by
  intro x y
  refine ⟨?_⟩
  let : LocallyPathConnectedSpace (finiteConnectedSum [M]).Carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
      (finiteConnectedSum [M]).Carrier
  let : PathConnectedSpace (finiteConnectedSum [M]).Carrier :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y (x 0)).trans
    (DifferentialGeometry.Algebra.Group.coprodIFinOneEquiv
      (H := fun i : Fin 1 =>
        FundamentalGroup (((M :: []) : List (ConnectedClosedOrientedManifold.{u} 3)).get i).Carrier
          (x i))).symm

theorem finiteConnectedSumFreeProduct_of_connectedSumBased
    (h : ∀ M N : ConnectedClosedOrientedManifold.{u} 3, connectedSumBasedFreeProduct M N) :
    FiniteConnectedSumFreeProduct.{u} := by
  intro L
  induction L with
  | nil =>
      exact finiteConnectedSumStatement_nil
  | cons M R ih =>
      cases R with
      | nil =>
          exact finiteConnectedSumStatement_singleton M
      | cons N R' =>
          intro x y
          refine ⟨?_⟩
          let : LocallyPathConnectedSpace M.Carrier :=
            ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.Carrier
          let : PathConnectedSpace M.Carrier := PathConnectedSpace.of_locallyPathConnectedSpace
          let : LocallyPathConnectedSpace (finiteConnectedSum (N :: R')).Carrier :=
            ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
              (finiteConnectedSum (N :: R')).Carrier
          let : PathConnectedSpace (finiteConnectedSum (N :: R')).Carrier :=
            PathConnectedSpace.of_locallyPathConnectedSpace
          let : LocallyPathConnectedSpace (finiteConnectedSum (M :: N :: R')).Carrier :=
            ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
              (finiteConnectedSum (M :: N :: R')).Carrier
          let : PathConnectedSpace (finiteConnectedSum (M :: N :: R')).Carrier :=
            PathConnectedSpace.of_locallyPathConnectedSpace
          let q : (finiteConnectedSum (N :: R')).Carrier :=
            Classical.choice (inferInstance : Nonempty (finiteConnectedSum (N :: R')).Carrier)
          let xtail : (i : Fin (N :: R').length) → ((N :: R').get i).Carrier :=
            fun i => x i.succ
          have hbase := (h M (finiteConnectedSum (N :: R'))).some
          have hM := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y
              (chosenPoint (connectedSum M (finiteConnectedSum (N :: R'))))).trans
            (hbase.trans
              ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
                  (chosenPoint M) (x 0)).coprodCongr
                (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
                  (chosenPoint (finiteConnectedSum (N :: R'))) q)))
          have htail := (ih xtail q).some
          exact hM.trans
            (((MulEquiv.refl (FundamentalGroup M.Carrier (x 0))).coprodCongr htail).trans
              (DifferentialGeometry.Algebra.Group.coprodIFinConsEquivCoprod
                (G := fun i : Fin (M :: N :: R').length =>
                  FundamentalGroup ((M :: N :: R').get i).Carrier (x i))).symm)

theorem finiteConnectedSumFreeProduct_of_connectedSum
    (h : ∀ (M N : ConnectedClosedOrientedManifold.{u} 3) (p : M.Carrier) (q : N.Carrier)
      (z : (connectedSum M N).Carrier),
      Nonempty (FundamentalGroup (connectedSum M N).Carrier z ≃*
        Monoid.Coprod (FundamentalGroup M.Carrier p) (FundamentalGroup N.Carrier q))) :
    FiniteConnectedSumFreeProduct.{u} :=
  finiteConnectedSumFreeProduct_of_connectedSumBased fun M N => h M N _ _ _

theorem finiteConnectedSum_freeProduct_of_connectedSumBased
    (h : ∀ M N : ConnectedClosedOrientedManifold.{u} 3, connectedSumBasedFreeProduct M N) :
    ∀ (L : List (ConnectedClosedOrientedManifold.{u} 3))
      (x : (i : Fin L.length) → (L.get i).Carrier)
      (y : (finiteConnectedSum L).Carrier),
      Nonempty (FundamentalGroup (finiteConnectedSum L).Carrier y ≃*
        Monoid.CoprodI (fun i : Fin L.length =>
          FundamentalGroup (L.get i).Carrier (x i))) :=
  finiteConnectedSumFreeProduct_of_connectedSumBased h

theorem connectedSumBasedFreeProduct_of_open_cover
    (h : ∀ (M N : ConnectedClosedOrientedManifold.{u} 3),
      ∃ (BM : ThreeManifold.SmoothEmbeddedClosedThreeCellWithCollar M.Carrier)
        (BN : ThreeManifold.SmoothEmbeddedClosedThreeCellWithCollar N.Carrier)
        (U V : Set (connectedSum M N).Carrier),
        IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
          chosenPoint (connectedSum M N) ∈ U ∩ V ∧
          Nonempty (BM.complement ≃ₕ U) ∧ Nonempty (BN.complement ≃ₕ V) ∧
          SimplyConnectedSpace (↑(U ∩ V))) :
    ∀ M N : ConnectedClosedOrientedManifold.{u} 3,
      connectedSumBasedFreeProduct M N := by
  intro M N
  let : LocallyPathConnectedSpace M.Carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.Carrier
  let : PathConnectedSpace M.Carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let : LocallyPathConnectedSpace N.Carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N.Carrier
  let : PathConnectedSpace N.Carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨BM, BN, U, V, hU, hV, hUV, hx, ⟨eU⟩, ⟨eV⟩, hUVsconn⟩ := h M N
  refine ⟨?_⟩
  letI : PathConnectedSpace BM.complement :=
    ThreeManifold.pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BM.toFun BM.injective_toFun BM.continuous_toFun BM.isSmoothEmbedding_interior
      BM.twoSidedCollar
  letI : PathConnectedSpace BN.complement :=
    ThreeManifold.pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BN.toFun BN.injective_toFun BN.continuous_toFun BN.isSmoothEmbedding_interior
      BN.twoSidedCollar
  let k₀ : BM.complement := Classical.choice (inferInstance : Nonempty BM.complement)
  let l₀ : BN.complement := Classical.choice (inferInstance : Nonempty BN.complement)
  have hUpath : PathConnectedSpace U := ThreeManifold.pathConnectedSpace_of_homotopyEquiv eU
  have hVpath : PathConnectedSpace V := ThreeManifold.pathConnectedSpace_of_homotopyEquiv eV
  letI := hUpath
  letI := hVpath
  letI := hUVsconn
  refine ((DifferentialGeometry.Topology.VanKampen.fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors
      U V hU hV hUV (chosenPoint (connectedSum M N)) hx k₀ l₀ eU
      (PathConnectedSpace.joined (VanKampen.leftBasepoint U (chosenPoint (connectedSum M N)) hx.1)
        (eU k₀)).somePath eV
      (PathConnectedSpace.joined (VanKampen.rightBasepoint V (chosenPoint (connectedSum M N)) hx.2)
        (eV l₀)).somePath).symm.trans
    ((ThreeManifold.fundamentalGroupSourceFreeProductEquivCoprod k₀ l₀).trans
      ((BM.fundamentalGroupComplementEquiv k₀).coprodCongr
        (BN.fundamentalGroupComplementEquiv l₀)))).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (k₀ : M.Carrier)
        (chosenPoint M)).coprodCongr
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (l₀ : N.Carrier)
        (chosenPoint N)))

theorem connectedSumBasedFreeProduct_of_neck_realization
    (h : ∀ (M N : ConnectedClosedOrientedManifold.{u} 3),
      ∃ (BM : ThreeManifold.SmoothEmbeddedClosedThreeCellWithCollar M.Carrier)
        (BN : ThreeManifold.SmoothEmbeddedClosedThreeCellWithCollar N.Carrier)
        (glue : CellBoundary 3 ≃ₜ CellBoundary 3),
        Nonempty (ThreeManifold.EmbeddedCellConnectedSum BM BN glue ≃ₜ
          (connectedSum M N).Carrier)) :
    ∀ M N : ConnectedClosedOrientedManifold.{u} 3,
      connectedSumBasedFreeProduct M N := by
  intro M N
  let : LocallyPathConnectedSpace M.Carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.Carrier
  let : PathConnectedSpace M.Carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let : LocallyPathConnectedSpace N.Carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N.Carrier
  let : PathConnectedSpace N.Carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (connectedSum M N).Carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
      (connectedSum M N).Carrier
  let : PathConnectedSpace (connectedSum M N).Carrier :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨BM, BN, glue, ⟨φ⟩⟩ := h M N
  let b : CellBoundary 3 := ThreeManifold.connectedSumNeckBoundaryBasepoint
  refine ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (φ (ThreeManifold.connectedSumNeckMidpoint BM.boundaryMap BN.boundaryMap glue b))
      (chosenPoint (connectedSum M N))).symm.trans
    (((ThreeManifold.fundamentalGroupEquivConnectedSum BM BN glue b).trans
      (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
        φ.toHomotopyEquiv
        (ThreeManifold.connectedSumNeckMidpoint BM.boundaryMap BN.boundaryMap glue b)
        (φ (ThreeManifold.connectedSumNeckMidpoint BM.boundaryMap BN.boundaryMap glue b))
        rfl)).symm.trans
      ((ThreeManifold.fundamentalGroupSourceFreeProductEquivCoprod
          (BM.boundaryMap b : M.Carrier) (BN.boundaryMap (glue b) : N.Carrier)).trans
        ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
            (BM.boundaryMap b : M.Carrier) (chosenPoint M)).coprodCongr
          (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
            (BN.boundaryMap (glue b) : N.Carrier) (chosenPoint N)))))⟩

theorem connectedSumBasedFreeProduct_of_orientedBallCharts
    (M N : ConnectedClosedOrientedManifold.{u} 3) :
    connectedSumBasedFreeProduct M N :=
  connectedSumBasedFreeProduct_of_neck_realization
    (fun M N =>
      ⟨ThreeManifold.smoothEmbeddedClosedThreeCellWithCollarOfBallChart
          (orientedBallChart M).toBallChart,
        ThreeManifold.smoothEmbeddedClosedThreeCellWithCollarOfBallChart
          (orientedBallChart N).toBallChart,
        CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.trans
          (boundaryAttachment.1.toHomeomorph.trans
            CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.symm),
        ThreeManifold.exists_embeddedCellConnectedSum_homeomorph_connectedSum M N _ _
          (ThreeManifold.embeddedCellChartIdentification_smoothEmbeddedClosedThreeCellWithCollarOfBallChart
            (orientedBallChart M).toBallChart)
          (ThreeManifold.embeddedCellAttachingCompatibility_smoothEmbeddedClosedThreeCellWithCollarOfBallChart
            (orientedBallChart N).toBallChart
            boundaryAttachment.1.toHomeomorph)⟩)
    M N

noncomputable def fundamentalGroupFiniteConnectedSumFreeProduct
    {L : List (ConnectedClosedOrientedManifold.{u} 3)}
    (x : (i : Fin L.length) → (L.get i).Carrier)
    (y : (finiteConnectedSum L).Carrier) :
    FundamentalGroup (finiteConnectedSum L).Carrier y ≃*
      Monoid.CoprodI (fun i : Fin L.length =>
        FundamentalGroup (L.get i).Carrier (x i)) :=
  (finiteConnectedSumFreeProduct_of_connectedSumBased
    connectedSumBasedFreeProduct_of_orientedBallCharts L x y).some

theorem fundamental_group_finite_connected_sum_free_product
    {L : List (ConnectedClosedOrientedManifold.{u} 3)}
    (x : (i : Fin L.length) → (L.get i).Carrier)
    (y : (finiteConnectedSum L).Carrier) :
    Nonempty (FundamentalGroup (finiteConnectedSum L).Carrier y ≃*
      Monoid.CoprodI (fun i : Fin L.length =>
        FundamentalGroup (L.get i).Carrier (x i))) :=
  ⟨fundamentalGroupFiniteConnectedSumFreeProduct x y⟩

theorem connectedSumBasedFreeProduct_of_finite_connected_sum
    (M N : ConnectedClosedOrientedManifold.{u} 3) :
    connectedSumBasedFreeProduct M N := by
  let x : (i : Fin (M :: [N]).length) → ((M :: [N]).get i).Carrier := fun i =>
    Fin.cases (chosenPoint M)
      (fun j => cast (by
        have hj : j = (0 : Fin 1) := Fin.ext (by simp)
        rw [List.get_cons_succ', hj, List.get_cons_zero])
        (chosenPoint N)) i
  let G : Fin 2 → Type u := fun i =>
    FundamentalGroup ((M :: [N]).get i).Carrier (x i)
  refine ⟨((fundamental_group_finite_connected_sum_free_product
    (L := [M, N]) x (chosenPoint (connectedSum M N))).some).trans ?_⟩
  exact (DifferentialGeometry.Algebra.Group.coprodIFinConsEquivCoprod
      (G := G)).trans
    ((MulEquiv.refl (G 0)).coprodCongr
      (DifferentialGeometry.Algebra.Group.coprodIFinOneEquiv
        (H := fun i : Fin 1 => G i.succ)))

end DifferentialGeometry.Topology
