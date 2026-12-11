module

public import DifferentialGeometry.Topology.Algebra.Group.TorusIntersection
public import DifferentialGeometry.Topology.FundamentalGroup.TorusHomeomorphMatrixCoherence
public import DifferentialGeometry.Topology.FundamentalGroup.TorusDiffeomorphMatrix
public import DifferentialGeometry.Topology.Manifold.ProductSectionEmbedding
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransportTarget
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SolidTorusCarrier
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClassicalInputs
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsDegrees
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def closedSolidTorusBoundaryTori : Geometrization.GraphPresentation.BoundaryTori closedSolidTorusCarrier 1 where
  collar _ := closedSolidTorusCarrierCollar
  source_eq _ := closedSolidTorusCarrierCollar_source
  boundary_zero _ z := by
    change closedSolidTorusCarrierCollar (z, halfZero) ∈
      closedSolidTorusCarrier.model.boundary closedSolidTorusCarrier.Carrier
    rw [closedSolidTorusCarrierCollar_zero, closedSolidTorusCarrier_boundary]
    exact closedDiskBoundary_norm z.1
  disjoint i j hij := (hij (Subsingleton.elim i j)).elim

theorem closedSolidTorusBoundaryTori_torusMap (i : Fin 1) (z : Torus) :
    closedSolidTorusBoundaryTori.torusMap i z = closedSolidTorusBoundary z :=
  closedSolidTorusCarrierCollar_zero z

theorem closedSolidTorusBoundaryTori_image :
    closedSolidTorusBoundaryTori.image = Set.range closedSolidTorusBoundary := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp hx
    exact ⟨z, (closedSolidTorusBoundaryTori_torusMap i z).symm.trans hz⟩
  · rintro x ⟨z, rfl⟩
    exact Set.mem_iUnion.mpr ⟨0, z, closedSolidTorusBoundaryTori_torusMap 0 z⟩

theorem closedSolidTorusBoundaryTori_exhausted :
    closedSolidTorusCarrier.model.boundary closedSolidTorusCarrier.Carrier =
      closedSolidTorusBoundaryTori.image :=
  closedSolidTorusCarrier_boundary.trans
    (range_closedSolidTorusBoundary.symm.trans closedSolidTorusBoundaryTori_image.symm)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
end
end

section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

def closedSolidTorusMeridianDisk (w : Circle) (x : ClosedCell 2) :
    closedSolidTorusCarrier.Carrier := closedSolidTorusCarrierDiffeomorph (x, w)

theorem closedSolidTorusMeridianDisk_apply (w : Circle) (x : ClosedCell 2) :
    closedSolidTorusMeridianDisk w x = (x, w) := rfl

theorem closedSolidTorusMeridianDisk_contMDiff (w : Circle) :
    ContMDiff (𝓡∂ 2) closedSolidTorusCarrier.model ∞ (closedSolidTorusMeridianDisk w) :=
  closedSolidTorusCarrierDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

theorem closedSolidTorusMeridianDisk_isSmoothEmbedding (w : Circle) :
    Manifold.IsSmoothEmbedding (𝓡∂ 2) closedSolidTorusCarrier.model ∞
      (closedSolidTorusMeridianDisk w) :=
  DifferentialGeometry.Manifold.isSmoothEmbedding_chartedSpaceTransHomeomorph_target
    (M := ClosedCell 2) (N := ClosedCell 2 × Circle)
    ((𝓡∂ 2).prod (𝓡 1)) (𝓡∂ 3)
    (DifferentialGeometry.Manifold.euclideanHalfSpaceProdLeftHomeomorph 1 1)
    (DifferentialGeometry.Manifold.euclideanHalfSpaceProdLeftCoordinates 1 1)
    (DifferentialGeometry.Manifold.euclideanHalfSpaceProdLeftHomeomorph_model 1 1) (𝓡∂ 2)
    (Manifold.isSmoothEmbedding_prodMk_const (M := ClosedCell 2) (I := 𝓡∂ 2) (n := ∞) w)

theorem closedSolidTorusMeridianDisk_boundary (w z : Circle) :
    closedSolidTorusMeridianDisk w (closedDiskBoundary z) =
      closedSolidTorusBoundary (z, w) := rfl

theorem closedSolidTorusMeridianDisk_boundary_slope (w z : Circle) :
    closedSolidTorusMeridianDisk w (closedDiskBoundary z) =
      closedSolidTorusBoundary (Circle.slopeMap ![1, 0] z * (1, w)) := by
  rw [closedSolidTorusMeridianDisk_boundary]
  congr 1
  apply Prod.ext <;> simp [Circle.slopeMap]

theorem closedSolidTorusMeridianDisk_preimage_boundary (w : Circle) :
    closedSolidTorusMeridianDisk w ⁻¹'
      closedSolidTorusCarrier.model.boundary closedSolidTorusCarrier.Carrier =
        (𝓡∂ 2).boundary (ClosedCell 2) := by
  rw [closedSolidTorusCarrier_boundary, closedCell_boundary_eq_sphere 1]
  rfl

theorem range_closedSolidTorusMeridianDisk (w : Circle) :
    Set.range (closedSolidTorusMeridianDisk w) = {x | x.2 = w} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro hx
    exact ⟨x.1, Prod.ext rfl hx.symm⟩

end DifferentialGeometry.Topology.ThreeManifold
end
end


set_option autoImplicit false

noncomputable section
open Multiplicative
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.FundamentalGroup
open scoped Manifold ContDiff Matrix

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

section CircleDegree

def circleDegreeHom : C(Circle, Circle) →* Multiplicative ℤ :=
  MonoidHom.mk' (fun u => ofAdd (circleDegree u)) fun u v => by rw [circleDegree_mul, ofAdd_add]

theorem circleDegree_zpow (u : C(Circle, Circle)) (k : ℤ) :
    circleDegree (u ^ k) = k * circleDegree u := by
  have h := congrArg toAdd (map_zpow circleDegreeHom u k)
  simpa [circleDegreeHom, toAdd_zpow, smul_eq_mul] using h

theorem circleDegree_circlePowerMap (k : ℤ) : circleDegree (circlePowerMap k) = k := by
  rw [DifferentialGeometry.Topology.circlePowerMap_eq_zpow, circleDegree_zpow, circleDegree_id, mul_one]

end CircleDegree

section TorusMatrix

theorem linearTorusDiffeomorph_eq_matrixDiffeomorph (A : GL (Fin 2) ℤ) :
    linearTorusDiffeomorph A = Circle.matrixDiffeomorph A :=
  Diffeomorph.ext fun _ => rfl

theorem torusMatrix_linearTorusDiffeomorph (A : GL (Fin 2) ℤ) :
    DehnFilling.torusMatrix (linearTorusDiffeomorph A) = A := by
  rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.torusMatrix_eq_torusHomeomorphMatrix, linearTorusDiffeomorph_eq_matrixDiffeomorph,
    DifferentialGeometry.Topology.torusHomeomorphMatrix_matrixDiffeomorph]

theorem torusUnit_linearTorusDiffeomorph (A : GL (Fin 2) ℤ) :
    torusUnit (linearTorusDiffeomorph A) = A :=
  Units.ext (torusMatrix_linearTorusDiffeomorph A)

theorem torusMatrixLinear : TorusMatrixLinear :=
  torusMatrix_linearTorusDiffeomorph

theorem surjective_torusUnit : Function.Surjective torusUnit :=
  torusUnit_surjective torusMatrixLinear

end TorusMatrix

section MarkedMaps

theorem torusMapMatrix_matrixContinuousMap (A : Matrix (Fin 2) (Fin 2) ℤ) :
    DehnFilling.torusMapMatrix (Circle.matrixContinuousMap A) = A := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  obtain ⟨g, rfl⟩ := exists_toAdd_torusCoordinates v
  rw [torusMapMatrix_mulVec, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.torusAut_eq_mapOfEq _ (Circle.matrixContinuousMap_one A),
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.toAdd_torusCoordinates_eq, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.toAdd_torusCoordinates_eq,
    DifferentialGeometry.Topology.torusFundamentalGroup_map_matrix]
  ext i
  fin_cases i <;> rfl

private def circleSlice : C(Circle, Torus) := ⟨fun z => (z, 1), by fun_prop⟩

private theorem map_fst_mapOfEq_circleMapTorus (u : C(Circle, Circle)) (hu : u 1 = 1)
    (hf : circleMapTorus u DehnFilling.torusBase = DehnFilling.torusBase) (g : FundamentalGroup Torus DehnFilling.torusBase) :
    FundamentalGroup.map ContinuousMap.fst DehnFilling.torusBase
        (FundamentalGroup.mapOfEq (circleMapTorus u) hf g) =
      FundamentalGroup.mapOfEq u hu (FundamentalGroup.map ContinuousMap.fst DehnFilling.torusBase g) := by
  obtain ⟨g⟩ := g
  induction g using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [FundamentalGroup.mapOfEq_apply]
    refine Eq.trans ?_ (FundamentalGroup.mapOfEq_apply u hu
      (FundamentalGroup.map ContinuousMap.fst DehnFilling.torusBase (.of (Path.Homotopic.Quotient.mk p)))).symm
    rfl

theorem fundamentalGroupCircleEquivInt_mapOfEq (u : C(Circle, Circle)) (hu : u 1 = 1)
    (a : FundamentalGroup Circle 1) :
    fundamentalGroupCircleEquivInt (FundamentalGroup.mapOfEq u hu a) =
      ofAdd (circleDegree u * toAdd (fundamentalGroupCircleEquivInt a)) := by
  have hf : circleMapTorus u DehnFilling.torusBase = DehnFilling.torusBase := by simp [circleMapTorus, hu]
  let g : FundamentalGroup Torus DehnFilling.torusBase := FundamentalGroup.map circleSlice 1 a
  have h1 : FundamentalGroup.map ContinuousMap.fst DehnFilling.torusBase g = a := by
    obtain ⟨a⟩ := a
    induction a using Path.Homotopic.Quotient.ind
    rfl
  have h := congrFun (torusMapMatrix_mulVec (circleMapTorus u) g) 0
  rw [torusMapMatrix_circleMapTorus, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.torusAut_eq_mapOfEq _ hf, toAdd_torusCoordinates,
    toAdd_torusCoordinates, map_fst_mapOfEq_circleMapTorus u hu, h1] at h
  have h' : circleDegree u * toAdd (fundamentalGroupCircleEquivInt a) =
      toAdd (fundamentalGroupCircleEquivInt (FundamentalGroup.mapOfEq u hu a)) := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  rw [h', ofAdd_toAdd]

end MarkedMaps

section Slopes

private theorem vec_neg (v : ℤ × ℤ) : ![(-v).1, (-v).2] = -![v.1, v.2] := by
  ext i
  fin_cases i <;> simp

def primitivePairEquiv : {v : ℤ × ℤ // DehnFilling.IsPrimitive v} ≃ Int.PrimitivePair :=
  (finTwoArrowEquiv ℤ).symm.subtypeEquiv fun v => by
    simp [DehnFilling.IsPrimitive, Int.isCoprime_iff_gcd_eq_one]

def primitiveSlopeEquiv : DehnFilling.PrimitiveSlope ≃ Int.PrimitiveSlope :=
  Quotient.congr primitivePairEquiv fun v w => by
    have hinj : ∀ a b : ℤ × ℤ, ![a.1, a.2] = ![b.1, b.2] ↔ a = b := fun a b =>
      (finTwoArrowEquiv ℤ).symm.injective.eq_iff
    change (w.1 = v.1 ∨ w.1 = -v.1) ↔
      (![v.1.1, v.1.2] = ![w.1.1, w.1.2] ∨ ![v.1.1, v.1.2] = -![w.1.1, w.1.2])
    rw [← vec_neg, hinj, hinj, eq_comm]
    exact or_congr_right ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩

theorem primitiveSlopeEquiv_mk {v : ℤ × ℤ} (hv : DehnFilling.IsPrimitive v) :
    primitiveSlopeEquiv (DehnFilling.PrimitiveSlope.mk v hv) =
      Int.PrimitiveSlope.mk ![v.1, v.2] (Int.isCoprime_iff_gcd_eq_one.mpr hv) :=
  rfl

theorem primitiveSlopeEquiv_symm_mk (v : Fin 2 → ℤ) (hv : IsCoprime (v 0) (v 1)) :
    primitiveSlopeEquiv.symm (Int.PrimitiveSlope.mk v hv) =
      DehnFilling.PrimitiveSlope.mk (v 0, v 1) (Int.isCoprime_iff_gcd_eq_one.mp hv) :=
  rfl

theorem primitiveSlopeEquiv_meridianSlope :
    primitiveSlopeEquiv meridianSlope = Int.PrimitiveSlope.mk ![1, 0] isCoprime_one_left :=
  rfl

theorem primitiveSlopeEquiv_fiberSlope :
    primitiveSlopeEquiv fiberSlope = Int.PrimitiveSlope.mk ![0, 1] isCoprime_one_right :=
  rfl

theorem natCast_delta (a b : DehnFilling.PrimitiveSlope) :
    (DehnFilling.PrimitiveSlope.delta a b : ℤ) =
      Int.PrimitiveSlope.delta (primitiveSlopeEquiv a) (primitiveSlopeEquiv b) := by
  induction a using DehnFilling.PrimitiveSlope.ind with | h v hv => ?_
  induction b using DehnFilling.PrimitiveSlope.ind with | h w hw => ?_
  rw [DehnFilling.PrimitiveSlope.delta_mk, primitiveSlopeEquiv_mk, primitiveSlopeEquiv_mk,
    Int.PrimitiveSlope.delta_mk, Int.natCast_natAbs]
  rfl

theorem delta_eq_toNat (a b : DehnFilling.PrimitiveSlope) :
    DehnFilling.PrimitiveSlope.delta a b =
      (Int.PrimitiveSlope.delta (primitiveSlopeEquiv a) (primitiveSlopeEquiv b)).toNat := by
  rw [← natCast_delta, Int.toNat_natCast]

theorem primitiveSlopeEquiv_smul (A : GL (Fin 2) ℤ) (s : DehnFilling.PrimitiveSlope) :
    primitiveSlopeEquiv (A • s) = Int.PrimitiveSlope.map A (primitiveSlopeEquiv s) := by
  induction s using DehnFilling.PrimitiveSlope.ind with | h v hv => ?_
  rw [DehnFilling.PrimitiveSlope.smul_mk, primitiveSlopeEquiv_mk, primitiveSlopeEquiv_mk,
    Int.PrimitiveSlope.map_mk, Int.PrimitiveSlope.mk_eq_mk_iff]
  left
  ext i
  fin_cases i <;> simp [DehnFilling.smulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem primitiveSlopeEquiv_torusUnit_smul (φ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
    (s : DehnFilling.PrimitiveSlope) :
    primitiveSlopeEquiv (torusUnit φ • s) =
      Int.PrimitiveSlope.map (DifferentialGeometry.Topology.torusHomeomorphMatrix φ.toHomeomorph)
        (primitiveSlopeEquiv s) := by
  rw [primitiveSlopeEquiv_smul, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.torusUnit_eq_torusHomeomorphMatrix]

theorem slopeSet_primitiveSlopeEquiv_mk {p q : ℤ} (h : DehnFilling.IsPrimitive (p, q)) :
    Circle.slopeSet (primitiveSlopeEquiv (DehnFilling.PrimitiveSlope.mk (p, q) h)) =
      Set.range fun z : Circle => ((z ^ p, z ^ q) : Torus) :=
  rfl

theorem card_slopeSet_inter {a b : DehnFilling.PrimitiveSlope} (h : a ≠ b) :
    Nat.card ↥(Circle.slopeSet (primitiveSlopeEquiv a) ∩
      Circle.slopeSet (primitiveSlopeEquiv b)) = DehnFilling.PrimitiveSlope.delta a b := by
  rw [Circle.card_slopeSet_intersection (primitiveSlopeEquiv.injective.ne h), delta_eq_toNat]

theorem linearTorusDiffeomorph_image_slopeSet (A : GL (Fin 2) ℤ) (s : DehnFilling.PrimitiveSlope) :
    linearTorusDiffeomorph A '' Circle.slopeSet (primitiveSlopeEquiv s) =
      Circle.slopeSet (primitiveSlopeEquiv (A • s)) := by
  rw [linearTorusDiffeomorph_eq_matrixDiffeomorph, Circle.matrixDiffeomorph_image_slopeSet,
    primitiveSlopeEquiv_smul]

end Slopes

section SolidTorus

universe u

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

open DifferentialGeometry.Topology.Manifold

def unitDiscClosedCell : UnitDisc.{u} ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ClosedCell 2 where
  toFun w := ⟨Complex.orthonormalBasisOneI.repr w.down.val, by
    rw [LinearIsometryEquiv.norm_map]
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp w.down.2⟩
  invFun x := ULift.up ⟨Complex.orthonormalBasisOneI.repr.symm x.val, by
    change ‖_‖ ^ 2 ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact (sq_le_one_iff₀ (norm_nonneg _)).mpr x.2⟩
  left_inv w := ULift.ext (Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply _))
  right_inv x := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply x.val)
  contMDiff_toFun := by
    have h : ContMDiff (𝓡∂ 2) (𝓡 2) ∞
        (fun w : UnitDisc.{u} => Complex.orthonormalBasisOneI.repr w.down.val) :=
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp
        contMDiff_disc_val
    apply (ContMDiff.iff_comp_isImmersion
      (isSmoothEmbedding_closedCell_inclusion 1).isImmersion).mpr
    exact ⟨h.continuous.subtype_mk _, h⟩
  contMDiff_invFun := by
    have h : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (fun x : ClosedCell 2 =>
        (⟨Complex.orthonormalBasisOneI.repr.symm x.val, by
          change ‖_‖ ^ 2 ≤ 1
          rw [LinearIsometryEquiv.norm_map]
          exact (sq_le_one_iff₀ (norm_nonneg _)).mpr x.2⟩ : unitDiscSet)) :=
      (unitDiscAtlas.contMDiff_iff_subtype_val _).mpr
        (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
          (isSmoothEmbedding_closedCell_inclusion 1).contMDiff)
    exact (uliftDiffeomorph (𝓡∂ 2) unitDiscSet).contMDiff.comp h

theorem unitDiscClosedCell_apply (w : UnitDisc.{u}) :
    (unitDiscClosedCell w).val = Complex.orthonormalBasisOneI.repr w.down.val :=
  rfl

theorem unitDiscClosedCell_symm_apply (x : ClosedCell 2) :
    (unitDiscClosedCell.{u}.symm x).down.val = Complex.orthonormalBasisOneI.repr.symm x.val :=
  rfl

def solidTorusClosedSolidTorus :
    solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, closedSolidTorusCarrier.model⟯
      closedSolidTorusCarrier.Carrier :=
  (solidTorusDiscCircle.trans
    (unitDiscClosedCell.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞))).trans
    closedSolidTorusCarrierDiffeomorph

theorem solidTorusClosedSolidTorus_apply (p : solidTorusCarrier.{u}.Carrier) :
    solidTorusClosedSolidTorus p =
      (unitDiscClosedCell (solidTorusDiscCircle p).1, (solidTorusDiscCircle p).2) :=
  rfl

theorem solidTorusClosedSolidTorus_torusMap (z : Torus) :
    solidTorusClosedSolidTorus (solidTorusBoundary.{u}.torusMap 0 z) =
      closedSolidTorusBoundaryTori.torusMap 0 z := by
  rw [closedSolidTorusBoundaryTori_torusMap]
  have h0 : -halfZero.val 0 = 0 := by
    rw [show halfZero.val 0 = 0 from rfl, neg_zero]
  have hfirst : (√2 : ℝ) * seamFirst (-halfZero.val 0) = 1 := by
    rw [h0, seamFirst, seamClamp_of_mem (by norm_num) (by norm_num),
      ← Real.sqrt_mul (by norm_num)]
    norm_num
  refine Prod.ext (Subtype.ext ?_) ?_
  · change Complex.orthonormalBasisOneI.repr
        ((√2 : ℝ) • sphereFirst (cliffordSeamMap.{u} (z, -halfZero.val 0))) =
      Complex.orthonormalBasisOneI.repr (z.1 : ℂ)
    rw [sphereFirst_cliffordSeamMap, smul_smul, hfirst, one_smul]
  · change unitOf (sphereSecond (cliffordSeamMap.{u} (z, -halfZero.val 0))) = z.2
    rw [sphereSecond_cliffordSeamMap]
    exact unitOf_smul (seamSecond_pos (by rw [h0]; norm_num)) z.2

theorem solidTorusClosedSolidTorus_symm_meridianDisk (w z : Circle) :
    solidTorusClosedSolidTorus.{u}.symm (closedSolidTorusMeridianDisk w (closedDiskBoundary z)) =
      solidTorusBoundary.{u}.torusMap 0 (z, w) := by
  rw [closedSolidTorusMeridianDisk_boundary, ← closedSolidTorusBoundaryTori_torusMap 0,
    ← solidTorusClosedSolidTorus_torusMap, Diffeomorph.symm_apply_apply]

end SolidTorus

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
