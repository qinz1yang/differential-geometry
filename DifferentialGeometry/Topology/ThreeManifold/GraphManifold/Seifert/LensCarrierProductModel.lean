module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LensCarrierArithmetic
public import DifferentialGeometry.Geometry.Coordinates.SphereHemisphere
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

abbrev ProductSphere := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

def productSphereCoordinates : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
  DifferentialGeometry.Geometry.spherePlaneHeightCoordinates

theorem productSphereCoordinates_norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = ‖(productSphereCoordinates x).1‖ ^ 2 + (productSphereCoordinates x).2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm]
  have he : productSphereCoordinates x = (⟨x 0, x 1⟩, x 2) := rfl
  rw [he, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

def productSphereOfCoordinates (z : ℂ) (h : ℝ) (he : ‖z‖ ^ 2 + h ^ 2 = 1) :
    ProductSphere :=
  ⟨productSphereCoordinates.symm (z, h), by
    rw [mem_sphere_zero_iff_norm]
    have hs : ‖productSphereCoordinates.symm (z, h)‖ ^ 2 = 1 := by
      rw [productSphereCoordinates_norm_sq, ContinuousLinearEquiv.apply_symm_apply]
      exact he
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hs⟩

def productSpherePlane (x : ProductSphere) : ℂ := (productSphereCoordinates x.val).1

def productSphereHeight (x : ProductSphere) : ℝ := (productSphereCoordinates x.val).2

theorem productSphere_coordinates (x : ProductSphere) :
    ‖productSpherePlane x‖ ^ 2 + productSphereHeight x ^ 2 = 1 := by
  rw [productSpherePlane, productSphereHeight, ← productSphereCoordinates_norm_sq,
    mem_sphere_zero_iff_norm.mp x.property, one_pow]

theorem productSphere_ext {x y : ProductSphere} (hz : productSpherePlane x = productSpherePlane y)
    (hh : productSphereHeight x = productSphereHeight y) : x = y := by
  apply Subtype.ext
  apply productSphereCoordinates.injective
  exact Prod.ext hz hh

theorem productSpherePlane_ofCoordinates (z : ℂ) (h : ℝ) (he : ‖z‖ ^ 2 + h ^ 2 = 1) :
    productSpherePlane (productSphereOfCoordinates z h he) = z :=
  congrArg Prod.fst (productSphereCoordinates.apply_symm_apply (z, h))

theorem productSphereHeight_ofCoordinates (z : ℂ) (h : ℝ) (he : ‖z‖ ^ 2 + h ^ 2 = 1) :
    productSphereHeight (productSphereOfCoordinates z h he) = h :=
  congrArg Prod.snd (productSphereCoordinates.apply_symm_apply (z, h))

theorem productSphereHeight_bounds (x : ProductSphere) :
    -1 ≤ productSphereHeight x ∧ productSphereHeight x ≤ 1 := by
  have he := productSphere_coordinates x
  have hp := sq_nonneg ‖productSpherePlane x‖
  constructor <;> nlinarith

instance productSphere_fact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem productSpherePlane_smooth :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ productSpherePlane :=
  let c := (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
    productSphereCoordinates.toContinuousLinearMap
  c.contDiff.contMDiff.comp contMDiff_coe_sphere

theorem productSphereHeight_smooth :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ productSphereHeight :=
  let c := (ContinuousLinearMap.snd ℝ ℂ ℝ).comp
    productSphereCoordinates.toContinuousLinearMap
  c.contDiff.contMDiff.comp contMDiff_coe_sphere

def productHemisphere (b : Bool) (z : UnitDisc.{0}) : ProductSphere :=
  DifferentialGeometry.Geometry.discToClosedHemisphere b z

theorem productHemisphere_plane (b : Bool) (z : UnitDisc.{0}) :
    productSpherePlane (productHemisphere b z) =
      Real.sqrt (2 - ‖z.down.val‖ ^ 2) • (if b then z.down.val else star z.down.val) := by
  simpa [productHemisphere, productSpherePlane, productSphereCoordinates,
    DifferentialGeometry.Geometry.spherePlane] using
    DifferentialGeometry.Geometry.discToClosedHemisphere_plane b z

theorem productHemisphere_height (b : Bool) (z : UnitDisc.{0}) :
    productSphereHeight (productHemisphere b z) =
      if b then ‖z.down.val‖ ^ 2 - 1 else 1 - ‖z.down.val‖ ^ 2 := by
  simpa [productHemisphere, productSphereHeight, productSphereCoordinates,
    DifferentialGeometry.Geometry.sphereHeight] using
    DifferentialGeometry.Geometry.discToClosedHemisphere_height b z

theorem productHemisphere_smooth (b : Bool) :
    ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (productHemisphere b) := by
  change ContMDiff (𝓡∂ 2) (𝓡 2) ∞
    (DifferentialGeometry.Geometry.discToClosedHemisphere b)
  exact DifferentialGeometry.Geometry.discToClosedHemisphere_smooth b

def productHemisphereInverse (b : Bool) (x : ProductSphere) : ℂ :=
  let v := (Real.sqrt (if b then 1 - productSphereHeight x else
    1 + productSphereHeight x))⁻¹ • productSpherePlane x
  if b then v else star v

theorem productHemisphereInverse_apply (b : Bool) (z : UnitDisc.{0}) :
    productHemisphereInverse b (productHemisphere b z) = z.down.val := by
  have hp : 0 < Real.sqrt (2 - ‖z.down.val‖ ^ 2) :=
    Real.sqrt_pos.mpr (by have hz : ‖z.down.val‖ ^ 2 ≤ 1 := z.down.property; linarith)
  rw [productHemisphereInverse, productHemisphere_plane, productHemisphere_height]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [show 1 + (1 - ‖z.down.val‖ ^ 2) = 2 - ‖z.down.val‖ ^ 2 by ring,
      smul_smul, inv_mul_cancel₀ hp.ne', one_smul, star_star]
  · rw [show 1 - (‖z.down.val‖ ^ 2 - 1) = 2 - ‖z.down.val‖ ^ 2 by ring,
      smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

theorem productHemisphereInverse_smoothAt (b : Bool) (x : ProductSphere)
    (hp : 0 < if b then 1 - productSphereHeight x else 1 + productSphereHeight x) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (productHemisphereInverse b) x := by
  have hh : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun y => if b then 1 - productSphereHeight y else 1 + productSphereHeight y) x := by
    cases b
    · exact (contMDiff_const.add productSphereHeight_smooth).contMDiffAt
    · exact (contMDiff_const.sub productSphereHeight_smooth).contMDiffAt
  have hs := (Real.contDiffAt_sqrt hp.ne').contMDiffAt.comp x hh
  have hv := (hs.inv₀ (Real.sqrt_pos.mpr hp).ne').smul productSpherePlane_smooth.contMDiffAt
  cases b
  · exact Complex.conjCLE.contDiff.contMDiff.contMDiffAt.comp x hv
  · exact hv

theorem productHemisphere_mfderiv_bijective (b : Bool) (z : UnitDisc.{0}) :
    Function.Bijective (mfderiv (𝓡∂ 2) (𝓡 2) (productHemisphere b) z) := by
  change Function.Bijective (mfderiv (𝓡∂ 2) (𝓡 2)
    (DifferentialGeometry.Geometry.discToClosedHemisphere b) z)
  exact DifferentialGeometry.Geometry.discToClosedHemisphere_mfderiv_bijective b z

def productHemisphereSide (b : Bool) (x : ProductSphere) : Prop :=
  if b then productSphereHeight x ≤ 0 else 0 ≤ productSphereHeight x

theorem productHemisphere_mem_side (b : Bool) (z : UnitDisc.{0}) :
    productHemisphereSide b (productHemisphere b z) := by
  rw [productHemisphereSide, productHemisphere_height]
  have hb : ‖z.down.val‖ ^ 2 ≤ 1 := z.down.property
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

theorem productHemisphereInverse_norm_sq (b : Bool) (x : ProductSphere)
    (hx : productHemisphereSide b x) :
    ‖productHemisphereInverse b x‖ ^ 2 =
      if b then 1 + productSphereHeight x else 1 - productSphereHeight x := by
  have hcoords := productSphere_coordinates x
  unfold productHemisphereSide at hx
  unfold productHemisphereInverse
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
  · rw [norm_star, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by linarith : 0 ≤ 1 + productSphereHeight x)]
    rw [inv_mul_eq_div]
    apply (div_eq_iff (by linarith : 1 + productSphereHeight x ≠ 0)).mpr
    nlinarith
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by linarith : 0 ≤ 1 - productSphereHeight x)]
    rw [inv_mul_eq_div]
    apply (div_eq_iff (by linarith : 1 - productSphereHeight x ≠ 0)).mpr
    nlinarith

def productHemispherePreimage (b : Bool) (x : ProductSphere)
    (hx : productHemisphereSide b x) : UnitDisc.{0} :=
  ⟨⟨productHemisphereInverse b x, by
    change ‖productHemisphereInverse b x‖ ^ 2 ≤ 1
    rw [productHemisphereInverse_norm_sq b x hx]
    unfold productHemisphereSide at hx
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢ <;> linarith⟩⟩

theorem productHemisphere_preimage (b : Bool) (x : ProductSphere)
    (hx : productHemisphereSide b x) :
    productHemisphere b (productHemispherePreimage b x hx) = x := by
  have hn := productHemisphereInverse_norm_sq b x hx
  have hs := hx
  unfold productHemisphereSide at hs
  apply productSphere_ext
  · rw [productHemisphere_plane]
    change Real.sqrt (2 - ‖productHemisphereInverse b x‖ ^ 2) •
      (if b then productHemisphereInverse b x else star (productHemisphereInverse b x)) = _
    rw [hn, productHemisphereInverse]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, star_star] at hs ⊢
    · rw [show 2 - (1 - productSphereHeight x) = 1 + productSphereHeight x by ring,
        smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne', one_smul]
    · rw [show 2 - (1 + productSphereHeight x) = 1 - productSphereHeight x by ring,
        smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne', one_smul]
  · rw [productHemisphere_height]
    change (if b then ‖productHemisphereInverse b x‖ ^ 2 - 1
      else 1 - ‖productHemisphereInverse b x‖ ^ 2) = _
    rw [hn]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem productHemisphere_injective (b : Bool) : Injective (productHemisphere b) := by
  change Function.Injective (DifferentialGeometry.Geometry.discToClosedHemisphere b)
  exact DifferentialGeometry.Geometry.discToClosedHemisphere_injective b

theorem productHemisphere_covers (x : ProductSphere) :
    ∃ b z, productHemisphere b z = x := by
  simpa [productHemisphere] using
    DifferentialGeometry.Geometry.discToClosedHemisphere_covers x

theorem productDiscCollar_norm_sq (t : Circle) (h : EuclideanHalfSpace 1)
    (hh : h.val 0 < 1) :
    ‖(cliffordDiscCollarMap.{0} (t, h)).down.val‖ ^ 2 = 1 - h.val 0 := by
  rw [cliffordDiscCollarMap_val, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Circle.norm_coe, one_pow, mul_one, mul_pow, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.sqrt_two_sq, seamFirst_sq,
    seamClamp_of_mem (by linarith) (by linarith [h.property])]
  ring

def productCarrierCoordinatesDiffeomorph : (ProductSphere × Circle) ≃ₘ⟮
    (𝓡 2).prod (𝓡 1), (NoCuts.carrier sphereTwoTimesCircleLift).model⟯
      (NoCuts.carrier sphereTwoTimesCircleLift).Carrier :=
  ((Diffeomorph.refl (𝓡 2) ProductSphere ∞).prodCongr
    sphereOneDiffeomorphCircle.symm).trans sphereTwoTimesCircleModelCopy.equiv

def productCarrierHemisphere (b : Bool) (p : UnitDisc.{0} × Circle) :
    (NoCuts.carrier sphereTwoTimesCircleLift).Carrier :=
  productCarrierCoordinatesDiffeomorph (productHemisphere b p.1, p.2)

theorem productCarrierHemisphere_smooth (b : Bool) :
    ContMDiff ((𝓡∂ 2).prod (𝓡 1)) (NoCuts.carrier sphereTwoTimesCircleLift).model ∞
      (productCarrierHemisphere b) :=
  productCarrierCoordinatesDiffeomorph.contMDiff.comp
    (((productHemisphere_smooth b).comp contMDiff_fst).prodMk contMDiff_snd)

theorem productCarrierHemisphere_mfderiv_bijective (b : Bool) (p : UnitDisc.{0} × Circle) :
    Function.Bijective (mfderiv ((𝓡∂ 2).prod (𝓡 1))
      (NoCuts.carrier sphereTwoTimesCircleLift).model (productCarrierHemisphere b) p) := by
  change Function.Bijective (mfderiv ((𝓡∂ 2).prod (𝓡 1))
    (NoCuts.carrier sphereTwoTimesCircleLift).model
      (productCarrierCoordinatesDiffeomorph ∘ Prod.map (productHemisphere b) id) p)
  have hprod : ContMDiff ((𝓡∂ 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞
      (Prod.map (productHemisphere b) (id : Circle → Circle)) :=
    (productHemisphere_smooth b).prodMap contMDiff_id
  rw [mfderiv_comp p
    (productCarrierCoordinatesDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    (hprod.mdifferentiableAt (by simp)),
    mfderiv_prodMap ((productHemisphere_smooth b).mdifferentiableAt (by simp))
      (mdifferentiableAt_id (I := 𝓡 1)), mfderiv_id]
  exact (productCarrierCoordinatesDiffeomorph.mfderivToContinuousLinearEquiv
    (by simp) _).bijective.comp
      ((productHemisphere_mfderiv_bijective b p.1).prodMap bijective_id)

theorem productCarrierHemisphere_injective (b : Bool) :
    Injective (productCarrierHemisphere b) := by
  intro p q he
  have hv := productCarrierCoordinatesDiffeomorph.injective he
  apply Prod.ext
  · exact (productHemisphere_injective b) (congrArg Prod.fst hv)
  · exact congrArg (fun y : ProductSphere × Circle => y.2) hv

theorem productCarrierHemisphere_covers
    (x : (NoCuts.carrier sphereTwoTimesCircleLift).Carrier) :
    ∃ b p, productCarrierHemisphere b p = x := by
  let y := productCarrierCoordinatesDiffeomorph.symm x
  obtain ⟨b, z, hz⟩ := productHemisphere_covers y.1
  refine ⟨b, (z, y.2), ?_⟩
  change productCarrierCoordinatesDiffeomorph (productHemisphere b z, y.2) = x
  rw [hz]
  exact productCarrierCoordinatesDiffeomorph.apply_symm_apply x

def productSphereEquator (t : Circle) : ProductSphere :=
  productSphereOfCoordinates t 0 (by rw [Circle.norm_coe]; norm_num)

private theorem productSphereEquator_eq_sphereEquator (t : Circle) :
    productSphereEquator t = DifferentialGeometry.Geometry.sphereEquator t := by
  apply productSphere_ext
  · rw [productSphereEquator, productSpherePlane_ofCoordinates]
    change (t : ℂ) = DifferentialGeometry.Geometry.spherePlane
      (DifferentialGeometry.Geometry.sphereEquator t)
    rw [DifferentialGeometry.Geometry.sphereEquator_plane]
  · rw [productSphereEquator, productSphereHeight_ofCoordinates]
    change 0 = DifferentialGeometry.Geometry.sphereHeight
      (DifferentialGeometry.Geometry.sphereEquator t)
    rw [DifferentialGeometry.Geometry.sphereEquator_height]

theorem productSphere_eq_equator_of_height_zero (x : ProductSphere)
    (hx : productSphereHeight x = 0) :
    x = productSphereEquator (unitOf (productSpherePlane x)) := by
  rw [productSphereEquator_eq_sphereEquator]
  exact DifferentialGeometry.Geometry.sphere_eq_sphereEquator_of_height_zero x
    (by
      simpa [productSphereHeight, productSphereCoordinates,
        DifferentialGeometry.Geometry.sphereHeight] using hx)

theorem productDiscCollar_scale (t : Circle) (h : EuclideanHalfSpace 1)
    (hh : h.val 0 < 1) :
    Real.sqrt (2 - ‖(cliffordDiscCollarMap.{0} (t, h)).down.val‖ ^ 2) *
      ((√2 : ℝ) * seamFirst (-h.val 0)) = Real.sqrt (1 - (h.val 0) ^ 2) := by
  have ha : 0 ≤ ((√2 : ℝ) * seamFirst (-h.val 0)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs : ((√2 : ℝ) * seamFirst (-h.val 0)) ^ 2 = 1 - h.val 0 := by
    rw [mul_pow, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.sqrt_two_sq, seamFirst_sq,
      seamClamp_of_mem (by linarith) (by linarith [h.property])]
    ring
  rw [productDiscCollar_norm_sq t h hh]
  have hp : 0 ≤ 2 - (1 - h.val 0) := by linarith [h.property]
  have ht : 0 ≤ 1 - (h.val 0) ^ 2 := by nlinarith [h.property]
  have hleft := mul_nonneg (Real.sqrt_nonneg (2 - (1 - h.val 0))) ha
  have hright := Real.sqrt_nonneg (1 - (h.val 0) ^ 2)
  have hsq : (Real.sqrt (2 - (1 - h.val 0)) * ((√2 : ℝ) * seamFirst (-h.val 0))) ^ 2 =
      (Real.sqrt (1 - (h.val 0) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hp, hs, Real.sq_sqrt ht]
    ring
  nlinarith

theorem productHemisphere_collar_plane (b : Bool) (t : Circle) (h : EuclideanHalfSpace 1)
    (hh : h.val 0 < 1) :
    productSpherePlane (productHemisphere b (cliffordDiscCollarMap (t, h))) =
      Real.sqrt (1 - (h.val 0) ^ 2) • (if b then (t : ℂ) else star (t : ℂ)) := by
  rw [productHemisphere_plane]
  have hs := productDiscCollar_scale t h hh
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [cliffordDiscCollarMap_val, star_smul, star_trivial, smul_smul]
    rw [← cliffordDiscCollarMap_val (t, h), hs]
  · rw [cliffordDiscCollarMap_val, smul_smul]
    rw [← cliffordDiscCollarMap_val (t, h), hs]

theorem productHemisphere_collar_height (b : Bool) (t : Circle) (h : EuclideanHalfSpace 1)
    (hh : h.val 0 < 1) :
    productSphereHeight (productHemisphere b (cliffordDiscCollarMap (t, h))) =
      if b then -h.val 0 else h.val 0 := by
  rw [productHemisphere_height, productDiscCollar_norm_sq t h hh]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem productCarrier_matching_apply (t : Torus) :
    linearTorusDiffeomorph lensZeroMatrixUnit t = (t.1⁻¹, t.2) := by
  change linearTorusMap lensZeroMatrixUnit t = _
  simp [linearTorusMap, lensZeroMatrixUnit, PrimitiveSlope.val_unitOfDet]

theorem productCarrier_matching_conj (t : Torus) :
    ((linearTorusDiffeomorph lensZeroMatrixUnit t).1 : ℂ) = star (t.1 : ℂ) := by
  rw [productCarrier_matching_apply]
  exact Circle.coe_inv_eq_conj t.1

def productCarrierKind : Fin 2 → ℕ := Function.const _ 1

def productCarrierSide : Fin 1 → Bool → Σ j : Fin 2, Fin (productCarrierKind j) :=
  Function.const _ (fun b => ⟨if b then 0 else 1, ⟨0, by change 0 < 1; decide⟩⟩)

theorem productCarrierSide_bijective :
    Function.Bijective (Sum.elim (Function.uncurry productCarrierSide)
      (Fin.elim0 : Fin 0 → Σ j : Fin 2, Fin (productCarrierKind j))) := by
  constructor
  · intro x y he
    rcases x with ⟨c, b⟩ | x
    · rcases y with ⟨d, a⟩ | y
      · fin_cases c
        fin_cases d
        cases b <;> cases a <;> simp_all [productCarrierSide]
      · exact y.elim0
    · exact x.elim0
  · rintro ⟨j, k⟩
    fin_cases j <;> fin_cases k
    · exact ⟨.inl (0, true), rfl⟩
    · exact ⟨.inl (0, false), rfl⟩

def productEquatorRadius (s : ℝ) : ℝ := √(1 - seamClamp s ^ 2)

theorem productEquatorRadius_sq (s : ℝ) :
    productEquatorRadius s ^ 2 = 1 - seamClamp s ^ 2 := by
  simpa [productEquatorRadius, DifferentialGeometry.Geometry.sphereEquatorRadius] using
    DifferentialGeometry.Geometry.sphereEquatorRadius_sq s

theorem productEquatorRadius_pos {s : ℝ} (hs : s ∈ Ioo (-1) 1) :
    0 < productEquatorRadius s := by
  simpa [productEquatorRadius, DifferentialGeometry.Geometry.sphereEquatorRadius] using
    DifferentialGeometry.Geometry.sphereEquatorRadius_pos hs

def productEquatorMap (y : Circle × ℝ) : ProductSphere :=
  productSphereOfCoordinates (productEquatorRadius y.2 • (y.1 : ℂ)) (seamClamp y.2) (by
    have hr : 0 ≤ productEquatorRadius y.2 := Real.sqrt_nonneg _
    rw [norm_smul, Real.norm_of_nonneg hr, Circle.norm_coe, mul_one,
      productEquatorRadius_sq]
    ring)

def productEquatorInv (x : ProductSphere) : Circle × ℝ :=
  (unitOf (productSpherePlane x), productSphereHeight x)

private theorem productEquatorRadius_eq_sphereEquatorRadius (s : ℝ) :
    productEquatorRadius s =
      DifferentialGeometry.Geometry.sphereEquatorRadius s := rfl

private theorem productEquatorMap_eq_sphereEquatorMap (y : Circle × ℝ) :
    productEquatorMap y = DifferentialGeometry.Geometry.sphereEquatorMap y := by
  apply Subtype.ext
  rfl

theorem productEquatorMap_plane (y : Circle × ℝ) :
    productSpherePlane (productEquatorMap y) = productEquatorRadius y.2 • (y.1 : ℂ) := by
  rw [productEquatorMap_eq_sphereEquatorMap]
  change DifferentialGeometry.Geometry.spherePlane
      (DifferentialGeometry.Geometry.sphereEquatorMap y) =
    productEquatorRadius y.2 • (y.1 : ℂ)
  rw [productEquatorRadius_eq_sphereEquatorRadius]
  exact DifferentialGeometry.Geometry.sphereEquatorMap_plane y

theorem productEquatorMap_height (y : Circle × ℝ) :
    productSphereHeight (productEquatorMap y) = seamClamp y.2 := by
  rw [productEquatorMap_eq_sphereEquatorMap]
  change DifferentialGeometry.Geometry.sphereHeight
      (DifferentialGeometry.Geometry.sphereEquatorMap y) = seamClamp y.2
  exact DifferentialGeometry.Geometry.sphereEquatorMap_height y

theorem productEquator_height_mem {x : ProductSphere} (hx : productSpherePlane x ≠ 0) :
    productSphereHeight x ∈ Ioo (-1) 1 := by
  simpa [productSpherePlane, productSphereHeight, productSphereCoordinates,
    DifferentialGeometry.Geometry.spherePlane,
    DifferentialGeometry.Geometry.sphereHeight] using
    DifferentialGeometry.Geometry.sphereEquator_height_mem
      (x := x) (by
        simpa [productSpherePlane, productSphereCoordinates,
          DifferentialGeometry.Geometry.spherePlane] using hx)

theorem productEquatorRadius_height (x : ProductSphere) :
    productEquatorRadius (productSphereHeight x) = ‖productSpherePlane x‖ := by
  simpa [productEquatorRadius, DifferentialGeometry.Geometry.sphereEquatorRadius,
    productSpherePlane, productSphereHeight, productSphereCoordinates,
    DifferentialGeometry.Geometry.spherePlane,
    DifferentialGeometry.Geometry.sphereHeight] using
    DifferentialGeometry.Geometry.sphereEquatorRadius_height x

theorem productEquatorRadius_smooth :
    ContDiffOn ℝ ∞ productEquatorRadius (Ioo (-1) 1) := by
  change ContDiffOn ℝ ∞ DifferentialGeometry.Geometry.sphereEquatorRadius (Ioo (-1) 1)
  exact DifferentialGeometry.Geometry.sphereEquatorRadius_smooth

def productEquator :
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) (Circle × ℝ) ProductSphere ∞ :=
  DifferentialGeometry.Geometry.sphereEquatorCoordinates

theorem productEquator_source :
    productEquator.source = {y | -1 < y.2 ∧ y.2 < 1} := rfl

theorem productEquator_apply (y : Circle × ℝ) : productEquator y = productEquatorMap y := rfl

def productEquatorSigned :
    PartialDiffeomorph signedCollarModel ((𝓡 2).prod (𝓡 1))
      (Torus × ℝ) (ProductSphere × Circle) ∞ where
  toFun := fun y => (productEquator (y.1.1, y.2), y.1.2)
  invFun := fun x => (((productEquator.symm x.1).1, x.2),
    (productEquator.symm x.1).2)
  source := signedCollarSource
  target := {x | productSpherePlane x.1 ≠ 0}
  map_source' := fun y hy => productEquator.map_source hy
  map_target' := fun x hx => productEquator.map_target hx
  left_inv' := by
    intro y hy
    have he := productEquator.left_inv (x := (y.1.1, y.2)) hy
    have hf : (productEquator.symm (productEquator (y.1.1, y.2))).1 = y.1.1 :=
      congrArg (fun z : Circle × ℝ => z.1) he
    have hs : (productEquator.symm (productEquator (y.1.1, y.2))).2 = y.2 :=
      congrArg (fun z : Circle × ℝ => z.2) he
    exact Prod.ext (Prod.ext hf rfl) hs
  right_inv' := by
    intro x hx
    exact Prod.ext (productEquator.right_inv hx) rfl
  open_source := isOpen_signedCollarSource
  open_target := (isOpen_ne.preimage productSpherePlane_smooth.continuous).preimage continuous_fst
  contMDiffOn_toFun :=
    (productEquator.contMDiffOn.comp
      ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun y hy => hy)).prodMk (contMDiff_snd.comp contMDiff_fst).contMDiffOn
  contMDiffOn_invFun := by
    have hi : ContMDiffOn ((𝓡 2).prod (𝓡 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : ProductSphere × Circle => productEquator.symm x.1)
        {x | productSpherePlane x.1 ≠ 0} :=
      productEquator.symm.contMDiffOn.comp contMDiff_fst.contMDiffOn (fun x hx => hx)
    exact ((contMDiff_fst.comp_contMDiffOn hi).prodMk contMDiff_snd.contMDiffOn).prodMk
      (contMDiff_snd.comp_contMDiffOn hi)

theorem productEquatorSigned_source :
    productEquatorSigned.source = signedCollarSource := rfl

theorem productEquatorSigned_apply (y : Torus × ℝ) :
    productEquatorSigned y = (productEquator (y.1.1, y.2), y.1.2) := rfl

def productCarrierSeam : PartialDiffeomorph signedCollarModel
    (NoCuts.carrier sphereTwoTimesCircleLift).model (Torus × ℝ)
      (NoCuts.carrier sphereTwoTimesCircleLift).Carrier ∞ :=
  productEquatorSigned.trans productCarrierCoordinatesDiffeomorph.toPartialDiffeomorph

theorem productCarrierSeam_source : productCarrierSeam.source = signedCollarSource := by
  ext y
  change (y ∈ signedCollarSource ∧ productEquatorSigned y ∈ Set.univ) ↔ _
  simp only [mem_univ, and_true]

theorem productCarrierSeam_apply (t : Torus) (s : ℝ) :
    productCarrierSeam (t, s) =
      productCarrierCoordinatesDiffeomorph (productEquatorMap (t.1, s), t.2) := by
  rw [productCarrierSeam, PartialDiffeomorph.trans_apply]
  rfl

theorem productCarrierSeam_zero (t : Torus) :
    productCarrierSeam (t, 0) =
      productCarrierCoordinatesDiffeomorph (productSphereEquator t.1, t.2) := by
  rw [productCarrierSeam_apply]
  apply congrArg productCarrierCoordinatesDiffeomorph
  apply Prod.ext
  · apply productSphere_ext
    · rw [productEquatorMap_plane, productSphereEquator, productSpherePlane_ofCoordinates]
      simp [productEquatorRadius, seamClamp_of_mem (by norm_num : (-1 : ℝ) ≤ 0)
        (by norm_num : (0 : ℝ) ≤ 1)]
    · rw [productEquatorMap_height, productSphereEquator, productSphereHeight_ofCoordinates]
      exact seamClamp_of_mem (by norm_num) (by norm_num)
  · rfl

theorem productCarrierSeam_neg (t : Torus) (s : ℝ) (hs : s ≤ 0) (h1 : -1 < s) :
    productCarrierSeam (t, s) = productCarrierHemisphere true
      (cliffordDiscCollarMap (t.1, halfSpacePoint (-s) (neg_nonneg.mpr hs)), t.2) := by
  rw [productCarrierSeam_apply]
  apply congrArg productCarrierCoordinatesDiffeomorph
  apply Prod.ext
  · apply productSphere_ext
    · rw [productEquatorMap_plane, productHemisphere_collar_plane true t.1
        (halfSpacePoint (-s) (neg_nonneg.mpr hs)) (by change -s < 1; linarith)]
      change productEquatorRadius s • (t.1 : ℂ) = Real.sqrt (1 - (-s) ^ 2) • (t.1 : ℂ)
      rw [productEquatorRadius, seamClamp_of_mem h1.le (by linarith), neg_sq]
    · rw [productEquatorMap_height, productHemisphere_collar_height true t.1
        (halfSpacePoint (-s) (neg_nonneg.mpr hs)) (by change -s < 1; linarith)]
      change seamClamp s = -(-s)
      rw [seamClamp_of_mem h1.le (by linarith), neg_neg]
  · rfl

theorem productCarrierSeam_pos (t : Torus) (s : ℝ) (hs : 0 ≤ s) (h1 : s < 1) :
    productCarrierSeam (t, s) = productCarrierHemisphere false
      (cliffordDiscCollarMap ((linearTorusDiffeomorph lensZeroMatrixUnit t).1,
        halfSpacePoint s hs), (linearTorusDiffeomorph lensZeroMatrixUnit t).2) := by
  rw [productCarrierSeam_apply, productCarrier_matching_apply]
  apply congrArg productCarrierCoordinatesDiffeomorph
  apply Prod.ext
  · apply productSphere_ext
    · rw [productEquatorMap_plane, productHemisphere_collar_plane false t.1⁻¹
        (halfSpacePoint s hs) h1]
      change productEquatorRadius s • (t.1 : ℂ) =
        Real.sqrt (1 - s ^ 2) • star ((t.1⁻¹ : Circle) : ℂ)
      rw [productEquatorRadius, seamClamp_of_mem (by linarith) h1.le,
        Circle.coe_inv_eq_conj]
      change Real.sqrt (1 - s ^ 2) • (t.1 : ℂ) =
        Real.sqrt (1 - s ^ 2) • star (star (t.1 : ℂ))
      rw [star_star]
    · rw [productEquatorMap_height, productHemisphere_collar_height false t.1⁻¹
        (halfSpacePoint s hs) h1]
      exact seamClamp_of_mem (by linarith) h1.le
  · rfl

theorem productCarrierHemisphere_cross_overlap (b : Bool) (p q : UnitDisc.{0} × Circle)
    (he : productCarrierHemisphere b p = productCarrierHemisphere (!b) q) :
    ∃ t, productCarrierHemisphere b p = productCarrierSeam (t, 0) := by
  have hpoint : productHemisphere b p.1 = productHemisphere (!b) q.1 :=
    congrArg Prod.fst (productCarrierCoordinatesDiffeomorph.injective he)
  have hh : productSphereHeight (productHemisphere b p.1) = 0 := by
    have hl := productHemisphere_mem_side b p.1
    have hr : productHemisphereSide (!b) (productHemisphere b p.1) :=
      hpoint.symm ▸ productHemisphere_mem_side (!b) q.1
    cases b
    · exact le_antisymm hr hl
    · exact le_antisymm hl hr
  let t : Torus := (unitOf (productSpherePlane (productHemisphere b p.1)), p.2)
  refine ⟨t, ?_⟩
  exact (congrArg (fun x : ProductSphere => productCarrierCoordinatesDiffeomorph (x, p.2))
    (productSphere_eq_equator_of_height_zero _ hh)).trans
      (productCarrierSeam_zero t).symm

def productCarrierEmbeddedPieces :
    EmbeddedPieceSystem (NoCuts.carrier sphereTwoTimesCircleLift) where
  count := 2
  count_pos := by decide
  kind := productCarrierKind
  kind_mem j := by simp [productCarrierKind]
  base := Function.const _ unitDiscPlanarBase
  map j := productCarrierHemisphere (decide (j = 0))
  smooth j := productCarrierHemisphere_smooth (decide (j = 0))
  mfderiv_bijective j := productCarrierHemisphere_mfderiv_bijective (decide (j = 0))
  covers := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨b, p, hp⟩ := productCarrierHemisphere_covers x
    cases b
    · exact mem_iUnion.mpr ⟨1, p, hp⟩
    · exact mem_iUnion.mpr ⟨0, p, hp⟩
  seamCount := 1
  side := productCarrierSide
  externalCount := 0
  externalSide := Fin.elim0
  sides_bijective := productCarrierSide_bijective
  matching := Function.const _ (linearTorusDiffeomorph lensZeroMatrixUnit)
  seam := Function.const _ productCarrierSeam
  seam_source c := by
    change (Function.const (Fin 1) productCarrierSeam c).source = signedCollarSource
    exact productCarrierSeam_source
  seam_neg c t s hs h1 := by
    change productCarrierSeam (t, s) = productCarrierHemisphere
      (decide ((productCarrierSide c true).1 = 0)) _
    exact productCarrierSeam_neg t s hs h1
  seam_pos c t s hs h1 := by
    change productCarrierSeam (t, s) = productCarrierHemisphere
      (decide ((productCarrierSide c false).1 = 0)) _
    exact productCarrierSeam_pos t s hs h1
  seam_interior c := by
    change (Function.const (Fin 1) productCarrierSeam c).target ⊆ (𝓡 3).interior _
    rw [ModelWithCorners.interior_eq_univ]
    exact subset_univ _
  external_local i := i.elim0
  overlap := by
    intro j k p q he
    fin_cases j <;> fin_cases k
    · left
      have hp := productCarrierHemisphere_injective true he
      cases hp
      rfl
    · right
      obtain ⟨t, ht⟩ := productCarrierHemisphere_cross_overlap true p q he
      exact ⟨0, t, ht⟩
    · right
      obtain ⟨t, ht⟩ := productCarrierHemisphere_cross_overlap false p q he
      exact ⟨0, t, ht⟩
    · left
      have hp := productCarrierHemisphere_injective false he
      cases hp
      rfl

def productCarrierTorusPresentation :
    TorusPresentation (NoCuts.carrier sphereTwoTimesCircleLift) :=
  productCarrierEmbeddedPieces.toCutSystem.toTorusPresentation

def productCarrierSeamIndex : Fin productCarrierTorusPresentation.pairing.count :=
  ⟨0, by change 0 < 1; decide⟩

theorem productCarrier_components_count : productCarrierTorusPresentation.components.count = 2 :=
  rfl

theorem productCarrier_pairing_count : productCarrierTorusPresentation.pairing.count = 1 := rfl

theorem productCarrier_matching :
    productCarrierTorusPresentation.pairing.matching productCarrierSeamIndex =
      linearTorusDiffeomorph lensZeroMatrixUnit := rfl

theorem productCarrier_left_ne_right :
    productCarrierTorusPresentation.leftPiece productCarrierSeamIndex ≠
      productCarrierTorusPresentation.rightPiece productCarrierSeamIndex := by
  change (0 : Fin 2) ≠ 1
  decide

def productCarrierLeftSide : productCarrierTorusPresentation.OwnedSide
    (productCarrierTorusPresentation.leftPiece productCarrierSeamIndex) :=
  ⟨.inl productCarrierSeamIndex, rfl⟩

def productCarrierRightSide : productCarrierTorusPresentation.OwnedSide
    (productCarrierTorusPresentation.rightPiece productCarrierSeamIndex) :=
  ⟨.inr (.inl productCarrierSeamIndex), rfl⟩

def productCarrierPieceDiffeomorph (j : Fin productCarrierTorusPresentation.components.count) :
    (UnitDisc.{0} × Circle) ≃ₘ⟮(𝓡∂ 2).prod (𝓡 1),
      productCarrierTorusPresentation.cutCarrier.model⟯
        productCarrierTorusPresentation.components.piece j :=
  (productCarrierEmbeddedPieces.certificate.piece j).trivialization

theorem productCarrierLeft_collar (r : Torus × EuclideanHalfSpace 1)
    (hr : r ∈ halfCollarSource) :
    productCarrierTorusPresentation.pieceCollar
      (productCarrierTorusPresentation.leftPiece productCarrierSeamIndex) productCarrierLeftSide r =
        productCarrierPieceDiffeomorph
          (productCarrierTorusPresentation.leftPiece productCarrierSeamIndex)
            (cliffordDiscCollarMap (r.1.1, r.2), r.1.2) := by
  apply Subtype.ext
  rw [TorusPresentation.pieceCollar_apply productCarrierTorusPresentation
    (productCarrierTorusPresentation.leftPiece productCarrierSeamIndex)
      productCarrierLeftSide hr]
  exact productCarrierEmbeddedPieces.toCutSystem.sideCollar_apply
    (productCarrierEmbeddedPieces.toCutSystem.side productCarrierSeamIndex true) r

theorem productCarrierRight_collar (r : Torus × EuclideanHalfSpace 1)
    (hr : r ∈ halfCollarSource) :
    productCarrierTorusPresentation.pieceCollar
      (productCarrierTorusPresentation.rightPiece productCarrierSeamIndex)
        productCarrierRightSide r =
        productCarrierPieceDiffeomorph
          (productCarrierTorusPresentation.rightPiece productCarrierSeamIndex)
            (cliffordDiscCollarMap (r.1.1, r.2), r.1.2) := by
  apply Subtype.ext
  rw [TorusPresentation.pieceCollar_apply productCarrierTorusPresentation
    (productCarrierTorusPresentation.rightPiece productCarrierSeamIndex)
      productCarrierRightSide hr]
  exact productCarrierEmbeddedPieces.toCutSystem.sideCollar_apply
    (productCarrierEmbeddedPieces.toCutSystem.side productCarrierSeamIndex false) r

theorem exists_productCarrierLeft_germ :
    ∃ δ > (0 : ℝ), ∃ Θ : (UnitDisc.{0} × Circle) ≃ₘ⟮(𝓡∂ 2).prod (𝓡 1),
      productCarrierTorusPresentation.cutCarrier.model⟯
        productCarrierTorusPresentation.components.piece
          (productCarrierTorusPresentation.leftPiece productCarrierSeamIndex),
      ∀ r, r ∈ halfCollarSource → r.2.val 0 < δ →
        productCarrierTorusPresentation.pieceCollar
          (productCarrierTorusPresentation.leftPiece productCarrierSeamIndex)
            productCarrierLeftSide r = Θ (cliffordDiscCollarMap (r.1.1, r.2), r.1.2) := by
  refine ⟨1, by norm_num, productCarrierPieceDiffeomorph _, ?_⟩
  intro r hr hlt
  exact productCarrierLeft_collar r (lt_of_lt_of_le (lt_min hr hlt) (min_le_left _ _))

theorem exists_productCarrierRight_germ :
    ∃ δ > (0 : ℝ), ∃ Θ : (UnitDisc.{0} × Circle) ≃ₘ⟮(𝓡∂ 2).prod (𝓡 1),
      productCarrierTorusPresentation.cutCarrier.model⟯
        productCarrierTorusPresentation.components.piece
          (productCarrierTorusPresentation.rightPiece productCarrierSeamIndex),
      ∀ r, r ∈ halfCollarSource → r.2.val 0 < δ →
        productCarrierTorusPresentation.pieceCollar
          (productCarrierTorusPresentation.rightPiece productCarrierSeamIndex)
            productCarrierRightSide r = Θ (cliffordDiscCollarMap (r.1.1, r.2), r.1.2) := by
  refine ⟨1, by norm_num, productCarrierPieceDiffeomorph _, ?_⟩
  intro r hr hlt
  exact productCarrierRight_collar r (lt_of_lt_of_le (lt_min hr hlt) (min_le_left _ _))

end DifferentialGeometry.Topology.ThreeManifold.Seifert
