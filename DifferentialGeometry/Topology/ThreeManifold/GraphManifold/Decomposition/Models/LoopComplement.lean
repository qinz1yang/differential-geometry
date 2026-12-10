module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopOrbit
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Sphere
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SolidTorus
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopRimProduct
import all DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.CycleRim
import all DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopRimProduct
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section
section

set_option autoImplicit false
noncomputable section
open Set Metric Manifold Module DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

open scoped EuclideanSpace

def loopHandleChart : PartialDiffeomorph 𝓘(ℝ, ModelSpace) (𝓡 3)
    ModelSpace SphereCarrier.{0} ∞ :=
  modelHandleChart (ε := 1 / 16) (by norm_num) (by norm_num) (by norm_num) (0 : Fin 1)

theorem loopHandleChart_source : loopHandleChart.source = zoneDomain :=
  modelHandleChart_source _ _ _ _

theorem loopHandleChart_handle (y : ClosedCell 2 × Set.Icc (0 : ℝ) 1) :
    loopHandleChart (y.1.val, y.2.val) =
      (standardLoopBallHandleCycle.handle ⟨0, standardLoopBallHandleCycle.len_pos⟩).map y := by
  rw [loopHandleChart, modelHandleChart_apply]
  rfl

private theorem handleScale_pos : (0 : ℝ) < 1 / 16 := by norm_num

private theorem handleScale_le : (1 / 16 : ℝ) ≤ 1 / 8 := by norm_num

theorem neckRim_mem_neckDomain (θ : Circle) {v : ℝ × ℝ} (hv : v ∈ rimBox 2) :
    neckRim (1 / 16) (θ, v) ∈ neckDomain (1 / 16) := by
  have hθ := norm_planeOfCircle_eq_one θ
  have hx := abs_lt.mp hv.1
  have hy := abs_lt.mp hv.2
  have hp : 0 < 1 + (1 / 16 : ℝ) * v.1 := by linarith [hx.1]
  constructor
  · change ‖(1 + (1 / 16 : ℝ) * v.1) • planeOfCircle θ‖ < 1 + 2 * (1 / 16)
    rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg hp.le]
    linarith [hx.2]
  · change |(1 / 16 : ℝ) * v.2| < 2 * (1 / 16)
    rw [abs_lt]
    constructor <;> linarith [hy.1, hy.2]

private theorem handleRim_neckFlip_mem (b : Bool) (θ : Circle) {v : ℝ × ℝ} (hv : v ∈ rimBox 2) :
    neckFlip b (neckRim (1 / 16) (θ, v)) ∈ loopHandleChart.source := by
  rw [loopHandleChart_source]
  exact neckFlip_mapsTo handleScale_pos handleScale_le b (neckRim_mem_neckDomain θ hv)

private theorem handleRim_point (b : Bool) (θ : Circle) (v : ℝ × ℝ) :
    loopHandleChart (neckFlip b (neckRim (1 / 16) (θ, v))) =
      standardLoopBallHandleCycle.rimChart ⟨0, standardLoopBallHandleCycle.len_pos⟩ b (θ, v) := by
  rw [loopHandleChart, modelHandleChart_apply]
  change zoneSphere.{0} 1 (1 / 16) (modelBase (0 : Fin 1))
    (neckFlip b (neckRim (1 / 16) (θ, v))) =
    modelNeck (ε := (1/16 : ℝ)) Nat.one_pos handleScale_pos handleScale_le
      (0 : Fin 1) b (neckRim (1 / 16) (θ, v))
  rw [modelNeck_apply]

theorem loopHandleChart_rim (b : Bool) (θ : Circle) {v : ℝ × ℝ} (hv : v ∈ rimBox 2) :
    standardLoopBallHandleCycle.rimChart ⟨0, standardLoopBallHandleCycle.len_pos⟩ b (θ, v)
      ∈ loopHandleChart.target := by
  rw [← handleRim_point b θ v]
  exact loopHandleChart.map_source (handleRim_neckFlip_mem b θ hv)

theorem loopHandleChart_inverse_rim (b : Bool) (θ : Circle) {v : ℝ × ℝ}
    (hv : v ∈ rimBox 2) : loopHandleChart.symm (standardLoopBallHandleCycle.rimChart
      ⟨0, standardLoopBallHandleCycle.len_pos⟩ b (θ, v)) =
      neckFlip b (neckRim (1 / 16) (θ, v)) := by
  rw [← handleRim_point b θ v]
  exact loopHandleChart.left_inv (handleRim_neckFlip_mem b θ hv)

theorem loopHandleChart_inverse_rim_norm (b : Bool) (θ : Circle) {v : ℝ × ℝ}
    (hv : v ∈ rimBox 2) : ‖(loopHandleChart.symm (standardLoopBallHandleCycle.rimChart
      ⟨0, standardLoopBallHandleCycle.len_pos⟩ b (θ, v))).1‖ = 1 + (1 / 16) * v.1 := by
  rw [loopHandleChart_inverse_rim b θ hv]
  have hθ := norm_planeOfCircle_eq_one θ
  have hp : 0 < 1+(1/16 : ℝ)*v.1 := by linarith [(abs_lt.mp hv.1).1]
  cases b <;> simp only [neckFlip_false, neckFlip_true, neckRim, norm_smul, hθ, mul_one,
    Real.norm_of_nonneg hp.le]

theorem loopHandleChart_inverse_rim_time (b : Bool) (θ : Circle) {v : ℝ × ℝ}
    (hv : v ∈ rimBox 2) : (loopHandleChart.symm (standardLoopBallHandleCycle.rimChart
      ⟨0, standardLoopBallHandleCycle.len_pos⟩ b (θ, v))).2 =
      if b then 1 - (1 / 16) * v.2 else (1 / 16) * v.2 := by
  rw [loopHandleChart_inverse_rim b θ hv]
  cases b <;> rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
end
end

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def complementBaseScale : (EuclideanSpace ℝ (Fin 2) × Circle)
    ≃ₘ⟮(𝓡 2).prod (𝓡 1), (𝓡 2).prod (𝓡 1)⟯ (EuclideanSpace ℝ (Fin 2) × Circle) :=
  Diffeomorph.prodCongr
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) (1 / 2)
      (by norm_num)).toContinuousLinearEquiv.toDiffeomorph
    (Diffeomorph.refl (𝓡 1) Circle ∞)

private theorem complementBaseScale_apply (p : EuclideanSpace ℝ (Fin 2) × Circle) :
    complementBaseScale p = ((1 / 2 : ℝ) • p.1, p.2) := rfl

def complementChart : PartialDiffeomorph (𝓡 3) (𝓡 3)
    SphereCarrier.{0} SphereCarrier.{0} ∞ :=
  sphereSwap.toPartialDiffeomorph.trans
    (loopCircleCoordinates.symm.trans
      (complementBaseScale.toPartialDiffeomorph.trans loopCircleCoordinates))

private theorem complementChart_source (p : solidTorusSet.{0}) :
    p.val ∈ complementChart.source := by
  have hne : sphereFirst (sphereSwap p.val) ≠ 0 := by
    rw [sphereFirst_sphereSwap]
    exact sphereSecond_ne_zero_of_mem p.2
  have hn : ‖(loopCircleCoordinates.symm (sphereSwap p.val)).1‖ < 1 :=
    loopCircleCoordinates.symm.map_source hne
  refine ⟨trivial, hne, trivial, ?_⟩
  change ‖(1 / 2 : ℝ) • (loopCircleCoordinates.symm (sphereSwap p.val)).1‖ < 1
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith [norm_nonneg (loopCircleCoordinates.symm (sphereSwap p.val)).1]

private theorem complementChart_second (p : solidTorusSet.{0}) :
    sphereSecond (complementChart p.val) = (1 / 2 : ℝ) • sphereFirst p.val := by
  have hp := complementChart_source p
  change sphereSecond (loopCircleCoordinates
    (complementBaseScale (loopCircleCoordinates.symm (sphereSwap p.val)))) = _
  have hh : ‖(complementBaseScale
      (loopCircleCoordinates.symm (sphereSwap p.val))).1‖ < 1 := hp.2.2.2
  rw [loopCircleCoordinates_second hh, complementBaseScale_apply,
    loopCircleCoordinates_inverse, sphereSecond_sphereSwap, map_smul,
    LinearIsometryEquiv.apply_symm_apply]

theorem complementMap_smooth : ContMDiff (𝓡∂ 3) (𝓡 3) ∞
    (fun p : solidTorusSet.{0} => complementChart p.val) := by
  intro p
  exact (complementChart.contMDiffOn_toFun.contMDiffAt
    (complementChart.open_source.mem_nhds (complementChart_source p))).comp p
    (contMDiff_solidTorus_val p)

theorem complementMap_bijective (p : solidTorusSet.{0}) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡 3)
      (fun p : solidTorusSet.{0} => complementChart p.val) p) := by
  change Bijective (mfderiv (𝓡∂ 3) (𝓡 3)
    ((complementChart : SphereCarrier.{0} → SphereCarrier.{0}) ∘
      (Subtype.val : solidTorusSet.{0} → SphereCarrier.{0})) p)
  rw [mfderiv_comp p (complementChart.mdifferentiableAt (by simp) (complementChart_source p))
    (contMDiff_solidTorus_val.mdifferentiable (by simp) p)]
  have hloc := complementChart.isLocalDiffeomorphAt _ _ _ (complementChart_source p)
  exact (hloc.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
    (solidTorusAtlas.mfderiv_subtypeVal_bijective p)

def loopComplementVertex : PieceEmbedding (Geometrization.carrier standardThreeSphereLift.{0}) where
  Piece := solidTorusSet.{0}
  map := fun p => complementChart p.val
  smooth := complementMap_smooth
  mfderiv_bijective := complementMap_bijective
  injective := by
    intro p q h
    apply Subtype.ext
    exact complementChart.injOn (complementChart_source p) (complementChart_source q) h

private theorem complementMap_height (p : solidTorusSet.{0}) :
    3 / 4 ≤ cliffordHeight (loopComplementVertex.map p) := by
  have hh := norm_sphereSecond_sq_eq (loopComplementVertex.map p)
  have hs := complementChart_second p
  change sphereSecond (loopComplementVertex.map p) = (1 / 2 : ℝ) • sphereFirst p.val at hs
  rw [hs, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow] at hh
  have hfirst := norm_sphereFirst_sq_eq p.val
  have hp : cliffordHeight p.val ≤ 0 := p.2
  nlinarith

theorem loopComplementVertex_range : Set.range loopComplementVertex.map =
    {p | 3 / 4 ≤ cliffordHeight p} := by
  apply Set.Subset.antisymm
  · rintro q ⟨p, rfl⟩
    exact complementMap_height p
  · intro q hq
    have hsec : ‖sphereSecond q‖ ^ 2 ≤ 1 / 8 := by
      have hh := norm_sphereSecond_sq_eq q
      change 3 / 4 ≤ cliffordHeight q at hq
      linarith
    have hne : sphereFirst q ≠ 0 := by
      intro he
      have hh := norm_sphereFirst_sq_add q
      rw [he, norm_zero, zero_pow (by decide), zero_add] at hh
      linarith
    let z : EuclideanSpace ℝ (Fin 2) := SolidTorus.modelPlaneComplex.symm (sphereSecond q)
    have hz : ‖z‖ ^ 2 ≤ 1 / 8 := by
      simpa only [z, LinearIsometryEquiv.norm_map] using hsec
    have hsource : ‖(2 : ℝ) • z‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [norm_nonneg z]
    let w : SphereCarrier.{0} := loopCircleCoordinates ((2 : ℝ) • z, unitOf (sphereFirst q))
    have hwsec : sphereSecond w = SolidTorus.modelPlaneComplex ((2 : ℝ) • z) :=
      loopCircleCoordinates_second hsource
    have hwheight : 0 ≤ cliffordHeight w := by
      have hh := norm_sphereSecond_sq_eq w
      rw [hwsec, SolidTorus.modelPlaneComplex.norm_map, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow] at hh
      nlinarith
    have hwmem : sphereSwap w ∈ solidTorusSet.{0} := by
      change cliffordHeight (sphereSwap w) ≤ 0
      rw [cliffordHeight_sphereSwap]
      linarith
    refine ⟨⟨sphereSwap w, hwmem⟩, ?_⟩
    change loopCircleCoordinates
      (complementBaseScale (loopCircleCoordinates.symm (sphereSwap (sphereSwap w)))) = q
    rw [sphereSwap_sphereSwap]
    have hwcoord : loopCircleCoordinates.symm w = ((2 : ℝ) • z, unitOf (sphereFirst q)) :=
      loopCircleCoordinates.left_inv hsource
    rw [hwcoord, complementBaseScale_apply]
    have hscale : (1 / 2 : ℝ) • (2 : ℝ) • z = z := by
      rw [smul_smul]
      norm_num
    change loopCircleCoordinates
      ((1 / 2 : ℝ) • (2 : ℝ) • z, unitOf (sphereFirst q)) = q
    rw [hscale]
    change loopCircleCoordinates (loopCircleCoordinates.symm q) = q
    exact loopCircleCoordinates.right_inv hne

theorem loopComplementVertex_disjoint :
    Disjoint (Set.range loopComplementVertex.map) solidTorusSet.{0} := by
  rw [loopComplementVertex_range]
  apply Set.disjoint_left.mpr
  intro p hp hs
  change 3 / 4 ≤ cliffordHeight p at hp
  change cliffordHeight p ≤ 0 at hs
  linarith

section
open DifferentialGeometry.Topology.ThreeManifold.SolidTorus

abbrev actualLoopRim (b : Bool) :=
  standardLoopBallHandleCycle.rimChart ⟨0, standardLoopBallHandleCycle.len_pos⟩ b

private def cornerRadius (v : ℝ × ℝ) : ℝ :=
  neckRadius (1 / 16) (1 + (1 / 16) * v.1) ((1 / 16) * v.2)

private def cornerHeight (b : Bool) (v : ℝ × ℝ) : ℝ :=
  if b then 4 - (1 + (1 / 16) * v.2) * capCos (1 + (1 / 16) * v.1)
  else (1 + (1 / 16) * v.2) * capCos (1 + (1 / 16) * v.1)

private theorem cornerRadius_pos {v : ℝ × ℝ} (hv : v ∈ rimBox 2) : 0 < cornerRadius v := by
  have hx := (abs_lt.mp hv.1).1
  have hy := (abs_lt.mp hv.2).1
  have hs : 0 < 1 + (1 / 16 : ℝ) * v.1 := by linarith
  rw [cornerRadius, ← neckRatio_mul hs.ne']
  exact mul_pos (neckRatio_pos (by norm_num) (by norm_num) (by linarith)) hs

private theorem cornerRadius_bound {v : ℝ × ℝ} (hv : v ∈ rimBox 2) :
    cornerRadius v < 9 / 8 := by
  have hr := neckRadius_le_left (ε := (1 / 16)) (by norm_num)
    (1 + (1 / 16 : ℝ) * v.1) ((1 / 16 : ℝ) * v.2)
  have hx := (abs_lt.mp hv.1).2
  change cornerRadius v ≤ 1 + (1 / 16 : ℝ) * v.1 at hr
  linarith

private theorem cornerPoint_eq (b : Bool) (θ : Circle) {v : ℝ × ℝ} (hv : v ∈ rimBox 2) :
    actualLoopRim b (θ, v) =
      cliffordParametrization.{0} 1 (cornerRadius v • planeOfCircle θ, cornerHeight b v) := by
  change (modelNeck.{0} (len := 1) (ε := (1 / 16 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 0 b) (neckRim (1 / 16) (θ, v)) = _
  rw [modelNeck_apply]
  change cliffordParametrization.{0} 1
    (zoneChartMap (1 / 16) (modelBase (0 : Fin 1))
      (neckFlip b (neckRim (1 / 16) (θ, v)))) = _
  have hb : modelBase (0 : Fin 1) = 0 := by norm_num [modelBase]
  rw [hb, zoneChartMap_neckFlip (by norm_num) (by norm_num) 0 b (neckRim_mem_neckDomain θ hv)]
  have hs : 0 ≤ 1 + (1 / 16 : ℝ) * v.1 := by linarith [(abs_lt.mp hv.1).1]
  have hn : ‖(neckRim (1 / 16) (θ, v)).1‖ = 1 + (1 / 16 : ℝ) * v.1 := by
    rw [neckRim, norm_smul, Real.norm_of_nonneg hs, norm_planeOfCircle_eq_one, mul_one]
  rw [hn]
  change cliffordParametrization.{0} 1
    (neckRatio (1 / 16) (1 + (1 / 16 : ℝ) * v.1) ((1 / 16 : ℝ) * v.2) •
      ((1 + (1 / 16 : ℝ) * v.1) • planeOfCircle θ),
      if b then 0 + 4 - (1 + (1 / 16 : ℝ) * v.2) * capCos (1 + (1 / 16 : ℝ) * v.1)
      else 0 + (1 + (1 / 16 : ℝ) * v.2) * capCos (1 + (1 / 16 : ℝ) * v.1)) = _
  rw [smul_smul, neckRatio_mul (by linarith [(abs_lt.mp hv.1).1])]
  cases b <;> simp [cornerHeight, cornerRadius] <;> rfl

private theorem cornerPoint_source (θ : Circle) {v : ℝ × ℝ} (hv : v ∈ rimBox 2) :
    ‖cornerRadius v • planeOfCircle θ‖ ^ 2 ≤ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (cornerRadius_pos hv).le, norm_planeOfCircle_eq_one, mul_one]
  nlinarith [cornerRadius_pos hv, cornerRadius_bound hv]

def loopRimOrbitBase (b : Bool) (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  modelPlaneComplex.symm (sphereSecond (actualLoopRim b (1, v)))

private theorem cornerBase_eq (b : Bool) (θ : Circle) {v : ℝ × ℝ} (hv : v ∈ rimBox 2) :
    loopRimOrbitBase b v = modelPlaneComplex.symm
      (modelSecond 1 (cornerRadius v • planeOfCircle θ, cornerHeight b v)) := by
  rw [loopRimOrbitBase, cornerPoint_eq b 1 hv]
  have hs := sphereSecond_modelSphere.{0} 1
    (p := (cornerRadius v • planeOfCircle 1, cornerHeight b v)) (cornerPoint_source 1 hv)
  rw [hs]
  congr 1
  simp only [modelSecond, norm_smul, norm_planeOfCircle_eq_one]

theorem loopRimOrbit_inverse (b : Bool) (θ : Circle) (v : ℝ × ℝ) (hv : v ∈ rimBox 2) :
    loopCircleCoordinates.symm (actualLoopRim b (θ, v)) = (loopRimOrbitBase b v, θ) := by
  rw [cornerPoint_eq b θ hv, loopCircleCoordinates_inverse]
  refine Prod.ext ?_ ?_
  · have hs := sphereSecond_modelSphere.{0} 1
      (p := (cornerRadius v • planeOfCircle θ, cornerHeight b v)) (cornerPoint_source θ hv)
    rw [hs]
    exact (cornerBase_eq b θ hv).symm
  · have hs := sphereFirst_modelSphere.{0} 1
      (p := (cornerRadius v • planeOfCircle θ, cornerHeight b v)) (cornerPoint_source θ hv)
    rw [hs, modelFirst, map_smul, smul_smul]
    have he : modelPlaneComplex (planeOfCircle θ) = (θ : ℂ) :=
      modelPlaneComplex.apply_symm_apply (θ : ℂ)
    rw [he]
    exact unitOf_smul (mul_pos (by positivity) (cornerRadius_pos hv)) θ

private theorem cornerPoint_target (b : Bool) (θ : Circle) {v : ℝ × ℝ}
    (hv : v ∈ rimBox 2) : sphereFirst (actualLoopRim b (θ, v)) ≠ 0 := by
  rw [cornerPoint_eq b θ hv]
  have hs := sphereFirst_modelSphere.{0} 1
    (p := (cornerRadius v • planeOfCircle θ, cornerHeight b v)) (cornerPoint_source θ hv)
  rw [hs, modelFirst]
  apply smul_ne_zero (by positivity)
  rw [← modelPlaneComplex.map_zero]
  apply modelPlaneComplex.injective.ne
  apply smul_ne_zero (cornerRadius_pos hv).ne'
  exact norm_ne_zero_iff.mp (by rw [norm_planeOfCircle_eq_one]; norm_num)

def cornerOrbit (b : Bool) :
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) ((𝓡 2).prod (𝓡 1))
      (Circle × (ℝ × ℝ)) (EuclideanSpace ℝ (Fin 2) × Circle) ∞ :=
  (actualLoopRim b).trans loopCircleCoordinates.symm

private theorem cornerOrbit_source (b : Bool) :
    (cornerOrbit b).source = Set.univ ×ˢ rimBox 2 := by
  ext p
  constructor
  · intro hp
    exact ⟨mem_univ p.1, (standardLoopBallHandleCycle.rim_source
      ⟨0, standardLoopBallHandleCycle.len_pos⟩ b (p := p)).mp hp.1⟩
  · rintro ⟨hu, hp⟩
    exact ⟨(standardLoopBallHandleCycle.rim_source
      ⟨0, standardLoopBallHandleCycle.len_pos⟩ b (p := p)).mpr hp,
      cornerPoint_target b p.1 hp⟩

private theorem cornerOrbit_apply (b : Bool) (θ : Circle) {v : ℝ × ℝ}
    (hv : v ∈ rimBox 2) : cornerOrbit b (θ, v) = (loopRimOrbitBase b v, θ) :=
  loopRimOrbit_inverse b θ v hv

theorem cornerBox_open : IsOpen (rimBox 2) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

def loopCornerChart (b : Bool) : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
    (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)) ∞ where
  toFun := loopRimOrbitBase b
  invFun z := ((cornerOrbit b).symm (z, 1)).2
  source := rimBox 2
  target := {z | (z, (1 : Circle)) ∈ (cornerOrbit b).target}
  map_source' := by
    intro v hv
    have hf := (cornerOrbit b).map_source
      (show (1, v) ∈ (cornerOrbit b).source by rw [cornerOrbit_source]; exact ⟨trivial,hv⟩)
    rwa [cornerOrbit_apply b 1 hv] at hf
  map_target' := by
    intro z hz
    have hf := (cornerOrbit b).map_target hz
    rw [cornerOrbit_source] at hf
    exact hf.2
  left_inv' := by
    intro v hv
    have hf := (cornerOrbit b).left_inv
      (show (1, v) ∈ (cornerOrbit b).source by rw [cornerOrbit_source]; exact ⟨trivial,hv⟩)
    rw [cornerOrbit_apply b 1 hv] at hf
    exact congrArg Prod.snd hf
  right_inv' := by
    intro z hz
    have hs := (cornerOrbit b).map_target hz
    rw [cornerOrbit_source] at hs
    have hf := (cornerOrbit b).right_inv hz
    rw [cornerOrbit_apply b _ hs.2] at hf
    exact congrArg Prod.fst hf
  open_source := cornerBox_open
  open_target := (cornerOrbit b).open_target.preimage
    (continuous_id.prodMk continuous_const)
  contMDiffOn_toFun := by
    have hh : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡 1)) ∞
        (fun v : ℝ × ℝ => cornerOrbit b (1, v)) (rimBox 2) :=
      (cornerOrbit b).contMDiffOn_toFun.comp
        (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        (fun v hv => by rw [cornerOrbit_source]; exact ⟨trivial,hv⟩)
    apply (contMDiff_fst.comp_contMDiffOn hh).congr
    intro v hv
    exact (congrArg Prod.fst (cornerOrbit_apply b 1 hv)).symm
  contMDiffOn_invFun :=
    contMDiff_snd.comp_contMDiffOn
      ((cornerOrbit b).symm.contMDiffOn_toFun.comp
        (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun z hz => hz))

theorem loopCornerChart_source (b : Bool) : (loopCornerChart b).source = rimBox 2 := rfl

theorem loopCornerChart_apply (b : Bool) (v : ℝ × ℝ) :
    loopCornerChart b v = loopRimOrbitBase b v := rfl

theorem loopCornerChart_disjoint :
    Disjoint (loopCornerChart false).target (loopCornerChart true).target := by
  apply Set.disjoint_left.mpr
  intro z hf ht
  have hd := standardLoopBallHandleCycle.rim_disjoint
    ⟨0, standardLoopBallHandleCycle.len_pos⟩ false
    ⟨0, standardLoopBallHandleCycle.len_pos⟩ true (by simp)
  exact Set.disjoint_left.mp hd hf.2 ht.2

theorem loopCornerChart_unitDisc (b : Bool) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ (loopCornerChart b).target) : ‖z‖ < 1 := hz.1

theorem loopRim_core_disjoint (b : Bool) :
    Disjoint (actualLoopRim b).target (range loopComplementVertex.map) := by
  apply Set.disjoint_left.mpr
  intro p hp hc
  have hq := (actualLoopRim b).map_target hp
  have hv : ((actualLoopRim b).symm p).2 ∈ rimBox 2 :=
    (standardLoopBallHandleCycle.rim_source
      ⟨0, standardLoopBallHandleCycle.len_pos⟩ b).mp hq
  have he : p = cliffordParametrization.{0} 1
      (cornerRadius ((actualLoopRim b).symm p).2 •
        planeOfCircle ((actualLoopRim b).symm p).1,
        cornerHeight b ((actualLoopRim b).symm p).2) :=
    ((actualLoopRim b).right_inv hp).symm.trans
      (cornerPoint_eq b ((actualLoopRim b).symm p).1 hv)
  have hh := cliffordHeight_modelSphere.{0} 1
    (p := (cornerRadius ((actualLoopRim b).symm p).2 •
      planeOfCircle ((actualLoopRim b).symm p).1,
      cornerHeight b ((actualLoopRim b).symm p).2))
    (cornerPoint_source ((actualLoopRim b).symm p).1 hv)
  rw [norm_smul, Real.norm_of_nonneg (cornerRadius_pos hv).le,
    norm_planeOfCircle_eq_one, mul_one] at hh
  rw [loopComplementVertex_range] at hc
  change 3 / 4 ≤ cliffordHeight p at hc
  rw [he, hh] at hc
  nlinarith [cornerRadius_pos hv, cornerRadius_bound hv]

def loopInnerRounding (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  16 * (1 - Real.sqrt (2 * (1 - ‖z‖ ^ 2)))

theorem loopInnerRounding_smooth :
    ContDiffOn ℝ ∞ loopInnerRounding {z | ‖z‖ < 1} := by
  intro z hz
  have hp : 0 < 2 * (1 - ‖z‖ ^ 2) := by
    change ‖z‖ < 1 at hz
    nlinarith [norm_nonneg z]
  have hg : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) =>
      (2 : ℝ) * (1 - ‖w‖ ^ 2)) :=
    contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hs := (Real.contDiffAt_sqrt hp.ne').comp z hg.contDiffAt
  exact (contDiffAt_const.mul (contDiffAt_const.sub hs)).contDiffWithinAt

theorem loopInnerRounding_zero_iff {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ < 1) :
    loopInnerRounding z = 0 ↔ ‖z‖ ^ 2 = 1 / 2 := by
  have hp : 0 ≤ 2 * (1 - ‖z‖ ^ 2) := by nlinarith [norm_nonneg z]
  constructor
  · intro h
    have hs : Real.sqrt (2 * (1 - ‖z‖ ^ 2)) = 1 := by
      dsimp [loopInnerRounding] at h
      linarith
    have hh := Real.sq_sqrt hp
    rw [hs] at hh
    linarith
  · intro h
    have ha : (2 : ℝ) * (1 - ‖z‖ ^ 2) = 1 := by rw [h]; norm_num
    rw [loopInnerRounding, ha, Real.sqrt_one]
    ring

theorem loopInnerRounding_corner (b : Bool) (v : ℝ × ℝ) (hv : v ∈ rimBox 2) :
    loopInnerRounding (loopCornerChart b v) = -standardRimRounding v := by
  let q : ModelSpace := neckRim (1 / 16) (1, v)
  have hx := abs_lt.mp hv.1
  have hy := abs_lt.mp hv.2
  have hs : 0 < 1 + (1 / 16 : ℝ) * v.1 := by linarith [hx.1]
  have hn : ‖q.1‖ = 1 + (1 / 16 : ℝ) * v.1 := by
    change ‖(1 + (1 / 16 : ℝ) * v.1) • planeOfCircle 1‖ = _
    rw [norm_smul, Real.norm_of_nonneg hs.le, planeOfCircle,
      LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one]
  have hq : q ∈ neckDomain (1 / 16) := by
    change ‖q.1‖ < 1 + 2 * (1 / 16 : ℝ) ∧ |(1 / 16 : ℝ) * v.2| < 2 * (1 / 16 : ℝ)
    rw [hn, abs_lt]
    exact ⟨by linarith [hx.2], by constructor <;> linarith [hy.1, hy.2]⟩
  have hrpos : 0 < neckRadius (1 / 16) ‖q.1‖ q.2 := by
    rw [← neckRatio_mul (by rw [hn]; exact hs.ne')]
    apply mul_pos (neckRatio_pos (by norm_num) (by norm_num) (by
      change 1 / 4 ≤ 1 + (1 / 16 : ℝ) * v.2
      linarith [hy.1]))
    rw [hn]
    exact hs
  have hrbound : neckRadius (1 / 16) ‖q.1‖ q.2 < 9 / 8 := by
    have h := neckRadius_le_left (ε := (1 / 16)) (by norm_num) ‖q.1‖ q.2
    apply lt_of_le_of_lt h
    rw [hn]
    linarith [hx.2]
  let P : ModelSpace := zoneChartMap (1 / 16) (modelBase (0 : Fin 1)) (neckFlip b q)
  have hnP : ‖P.1‖ = neckRadius (1 / 16) ‖q.1‖ q.2 :=
    modelNeck_fst_norm (by norm_num) (by norm_num) (0 : Fin 1) b hq
  have hP : ‖P.1‖ ^ 2 ≤ 2 := by
    rw [hnP]
    nlinarith
  have he : standardLoopBallHandleCycle.rimChart
      ⟨0, standardLoopBallHandleCycle.len_pos⟩ b (1, v) = cliffordParametrization.{0} 1 P := by
    change (modelNeck.{0} (len := 1) (ε := (1 / 16 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 0 b) q = _
    rw [modelNeck_apply]
    rfl
  have hh := norm_sphereSecond_sq_eq (cliffordParametrization.{0} 1 P)
  rw [cliffordHeight_modelSphere 1 hP, hnP] at hh
  have hz : ‖loopCornerChart b v‖ ^ 2 =
      (1 - (neckRadius (1 / 16) ‖q.1‖ q.2 ^ 2 - 1)) / 2 := by
    rw [loopCornerChart_apply, loopRimOrbitBase, modelPlaneComplex.symm.norm_map]
    rw [he]
    exact hh
  have ha : 2 * (1 - ‖loopCornerChart b v‖ ^ 2) =
      neckRadius (1 / 16) ‖q.1‖ q.2 ^ 2 := by rw [hz]; ring
  have hround : neckRounding (1 / 16) q = standardRimRounding v := by
    rw [neckRounding, hn]
    change standardRimRounding
      (((1 + (1 / 16 : ℝ) * v.1 - 1) / (1 / 16)),
        (((1 / 16 : ℝ) * v.2) / (1 / 16))) = _
    have he1 : (1 + (1 / 16 : ℝ) * v.1 - 1) / (1 / 16) = v.1 := by ring
    have he2 : ((1 / 16 : ℝ) * v.2) / (1 / 16) = v.2 := by ring
    rw [he1, he2]
  have hr := one_add_mul_neckRounding (ε := (1 / 16)) (by norm_num) q
  rw [hround] at hr
  rw [loopInnerRounding, ha, Real.sqrt_sq hrpos.le, ← hr]
  ring

end

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
