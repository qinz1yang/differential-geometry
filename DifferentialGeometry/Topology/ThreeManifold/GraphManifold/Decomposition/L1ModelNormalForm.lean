module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Topology.Manifold.ClosedCellOrientation
public import DifferentialGeometry.Topology.Attachment.ClosedCellBall
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1ModelCharts
public import DifferentialGeometry.Analysis.Combinatorics.FinRotate
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NeckBox
public import DifferentialGeometry.Topology.ThreeManifold.SolidTorus.CliffordModel
public import DifferentialGeometry.Analysis.Calculus.Real.Elementary
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1GluingSmooth
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Sphere
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1ModelZone

@[expose] public section

set_option autoImplicit false

noncomputable section

section
open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped ContDiff Topology Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {ε : ℝ}

def modelBase {len : ℕ} (k : Fin len) : ℝ := 4 * (k : ℕ)

theorem eq_of_window {len : ℕ} {a b m : ℤ} {x y : ℝ}
    (h : 4 * (a : ℝ) + x = 4 * b + y + 4 * len * m) (hxy : |x - y| < 4) : a = b + len * m := by
  have h1 : (4 : ℝ) * ((a - b - len * m : ℤ) : ℝ) = y - x := by
    push_cast
    linarith
  have h2 : |((a - b - len * m : ℤ) : ℝ)| < 1 := by
    have : |(4 : ℝ) * ((a - b - len * m : ℤ) : ℝ)| < 4 := by
      rw [h1, abs_sub_comm]
      exact hxy
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
    linarith
  have h3 : |a - b - len * m| < 1 := by exact_mod_cast h2
  have := Int.abs_lt_one_iff.mp h3
  linarith

def modelFlip : ModelSpace ≃ₘ^∞⟮𝓘(ℝ, ModelSpace), 𝓘(ℝ, ModelSpace)⟯ ModelSpace where
  toFun y := (y.1, 1 - y.2)
  invFun y := (y.1, 1 - y.2)
  left_inv y := by simp
  right_inv y := by simp
  contMDiff_toFun := (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contMDiff

theorem modelFlip_apply (y : ModelSpace) : modelFlip y = (y.1, 1 - y.2) := rfl

abbrev modelId : ModelSpace ≃ₘ^∞⟮𝓘(ℝ, ModelSpace), 𝓘(ℝ, ModelSpace)⟯ ModelSpace :=
  Diffeomorph.refl 𝓘(ℝ, ModelSpace) ModelSpace ∞

def neckFlip (b : Bool) : ModelSpace ≃ₘ^∞⟮𝓘(ℝ, ModelSpace), 𝓘(ℝ, ModelSpace)⟯ ModelSpace :=
  if b then modelFlip else modelId

theorem neckFlip_false (y : ModelSpace) : neckFlip false y = y := rfl

theorem neckFlip_true (y : ModelSpace) : neckFlip true y = (y.1, 1 - y.2) := rfl

theorem neckFlip_mapsTo (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (b : Bool) :
    MapsTo (neckFlip b) (neckDomain ε) zoneDomain := by
  intro q hq
  obtain ⟨h1, h2⟩ := hq
  have h2' := abs_lt.mp h2
  cases b
  · rw [neckFlip_false]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [neckFlip_true]
    change ‖q.1‖ < 13 / 10 ∧ -1 / 4 < 1 - q.2 ∧ 1 - q.2 < 5 / 4
    exact ⟨by linarith, by linarith, by linarith⟩


theorem capCos_neck_bounds {s : ℝ} (hs : 0 ≤ s) (hs' : s < 5 / 4) :
    39 / 89 < capCos s ∧ capCos s ≤ 1 := by
  refine ⟨?_, capCos_le_one s⟩
  have h := capCos_lt_capCos hs hs'
  have h2 : capCos (5 / 4) = 39 / 89 := by norm_num [capCos]
  linarith

theorem zoneChartMap_neckFlip (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (c : ℝ) (b : Bool) {q : ModelSpace}
    (hq : q ∈ neckDomain ε) :
    zoneChartMap ε c (neckFlip b q) = (neckRatio ε ‖q.1‖ q.2 • q.1,
      if b then c + 4 - (1 + q.2) * capCos ‖q.1‖ else c + (1 + q.2) * capCos ‖q.1‖) := by
  obtain ⟨h1, h2⟩ := hq
  have h2' := abs_lt.mp h2
  cases b
  · rw [neckFlip_false, zoneChartMap_neck hε hε' c (by linarith) (by linarith) (by linarith)]
    rfl
  · rw [neckFlip_true, zoneChartMap_neck_flip hε hε' c (by linarith) (by linarith) (by linarith)]
    rfl

theorem norm_neckRatio_smul (hε : 0 < ε) (hε' : ε ≤ 1 / 8) {z : ModelPlane} {τ : ℝ}
    (hτ : |τ| < 2 * ε) : ‖neckRatio ε ‖z‖ τ • z‖ = neckRadius ε ‖z‖ τ := by
  have hτ' := abs_lt.mp hτ
  have hpos := neckRatio_pos hε hε' (s := ‖z‖) (τ := τ) (by linarith)
  rw [norm_smul, Real.norm_of_nonneg hpos.le]
  by_cases hz : z = 0
  · rw [hz, norm_zero, mul_zero, neckRadius_eq_left hε (by linarith)]
  · rw [neckRatio_mul (norm_ne_zero_iff.mpr hz)]

theorem neck_height_mem (hε : 0 < ε) (hε' : ε ≤ 1 / 8) {q : ModelSpace} (hq : q ∈ neckDomain ε) :
    8 / 25 < (1 + q.2) * capCos ‖q.1‖ ∧ (1 + q.2) * capCos ‖q.1‖ < 5 / 4 := by
  obtain ⟨h1, h2⟩ := hq
  have h2' := abs_lt.mp h2
  have hc := capCos_neck_bounds (norm_nonneg q.1) (by linarith)
  constructor <;> nlinarith

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

section
open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open DifferentialGeometry.Topology.ThreeManifold.SolidTorus
open scoped ContDiff Topology Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance ballChartsM : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmoothM : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

local instance diskChartsM : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothM : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

local instance diskChartsSuccM :
    ChartedSpace (EuclideanHalfSpace (1 + 1)) (ClosedCell (1 + 1)) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothSuccM : IsManifold (𝓡∂ (1 + 1)) ∞ (ClosedCell (1 + 1)) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

local instance ballChartsSuccM :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (ClosedCell (2 + 1)) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballChartsMixM : ChartedSpace (EuclideanHalfSpace (2 + 1)) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

variable {len : ℕ} {ε : ℝ}

def modelNeck (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len) (b : Bool) :
    PartialDiffeomorph 𝓘(ℝ, ModelSpace) (𝓡 3) ModelSpace SphereCarrier.{u} ∞ :=
  zoneChart.{u} hε hε' hlen (modelBase k) (neckFlip b).toHomeomorph
    (fun x => (neckFlip b).isLocalDiffeomorph x) (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.isOpen_neckDomain ε) (neckFlip_mapsTo hε hε' b)

theorem modelNeck_source (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len)
    (b : Bool) : (modelNeck.{u} hlen hε hε' k b).source = neckDomain ε :=
  (zoneChart_spec.{u} hε hε' hlen (modelBase k) (neckFlip b).toHomeomorph
    (fun x => (neckFlip b).isLocalDiffeomorph x) (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.isOpen_neckDomain ε)
    (neckFlip_mapsTo hε hε' b)).1

theorem modelNeck_target (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len)
    (b : Bool) : (modelNeck.{u} hlen hε hε' k b).target =
      (fun q => zoneSphere.{u} len ε (modelBase k) (neckFlip b q)) '' neckDomain ε :=
  (zoneChart_spec.{u} hε hε' hlen (modelBase k) (neckFlip b).toHomeomorph
    (fun x => (neckFlip b).isLocalDiffeomorph x) (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.isOpen_neckDomain ε)
    (neckFlip_mapsTo hε hε' b)).2.1

theorem modelNeck_apply (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len) (b : Bool)
    (q : ModelSpace) :
    modelNeck.{u} hlen hε hε' k b q = zoneSphere.{u} len ε (modelBase k) (neckFlip b q) :=
  congrFun (zoneChart_spec.{u} hε hε' hlen (modelBase k) (neckFlip b).toHomeomorph
    (fun x => (neckFlip b).isLocalDiffeomorph x) (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.isOpen_neckDomain ε)
    (neckFlip_mapsTo hε hε' b)).2.2 q

def modelHandleChart (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len) :
    PartialDiffeomorph 𝓘(ℝ, ModelSpace) (𝓡 3) ModelSpace SphereCarrier.{u} ∞ :=
  zoneChart.{u} hε hε' hlen (modelBase k) modelId.toHomeomorph
    (fun x => modelId.isLocalDiffeomorph x) isOpen_zoneDomain (mapsTo_id _)

theorem modelHandleChart_source (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len) :
    (modelHandleChart.{u} hlen hε hε' k).source = zoneDomain :=
  (zoneChart_spec.{u} hε hε' hlen (modelBase k) modelId.toHomeomorph
    (fun x => modelId.isLocalDiffeomorph x) isOpen_zoneDomain (mapsTo_id _)).1

theorem modelHandleChart_apply (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len)
    (y : ModelSpace) : modelHandleChart.{u} hlen hε hε' k y = zoneSphere.{u} len ε (modelBase k) y :=
  congrFun (zoneChart_spec.{u} hε hε' hlen (modelBase k) modelId.toHomeomorph
    (fun x => modelId.isLocalDiffeomorph x) isOpen_zoneDomain (mapsTo_id _)).2.2 y

def modelBallChart (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) SphereCarrier.{u} ∞ :=
  ballChart'.{u} hε hε' hlen (modelBase k)

theorem modelBallChart_source (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len) :
    (modelBallChart.{u} hlen hε hε' k).source = ball 0 (6 / 5) :=
  (ballChart'_spec.{u} hε hε' hlen (modelBase k)).1

theorem modelBallChart_apply (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len)
    (x : EuclideanSpace ℝ (Fin 3)) :
    modelBallChart.{u} hlen hε hε' k x = ballSphere.{u} len ε (modelBase k) x :=
  congrFun (ballChart'_spec.{u} hε hε' hlen (modelBase k)).2.2 x

def modelBall (len : ℕ) (ε : ℝ) (k : Fin len) (x : ClosedCell 3) : SphereCarrier.{u} :=
  ballSphere.{u} len ε (modelBase k) (x : EuclideanSpace ℝ (Fin 3))

def modelHandle (len : ℕ) (ε : ℝ) (k : Fin len) (q : ClosedCell 2 × Icc (0 : ℝ) 1) :
    SphereCarrier.{u} :=
  zoneSphere.{u} len ε (modelBase k) ((q.1 : ModelPlane), (q.2 : ℝ))

theorem modelBall_smooth (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len) :
    ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (modelBall.{u} len ε k) := by
  intro x
  set C := modelBallChart.{u} hlen hε hε' k
  have hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ C.source := by
    rw [modelBallChart_source]
    exact closedCell_three_mem_ball x
  have hC := C.contMDiffOn.contMDiffAt (C.open_source.mem_nhds hx)
  have hval := (DifferentialGeometry.Topology.Handle.closedCellInclusion_contMDiff 2).contMDiffAt
    (x := x)
  have h := hC.comp x hval
  have heq : (C ∘ fun v : ClosedCell 3 => (v : EuclideanSpace ℝ (Fin 3))) = modelBall.{u} len ε k := by
    funext v
    simp only [Function.comp_apply, modelBall, C, modelBallChart_apply]
  rw [heq] at h
  exact h

theorem modelBall_mfderiv (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len)
    (x : ClosedCell 3) : Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (modelBall.{u} len ε k) x) := by
  set C := modelBallChart.{u} hlen hε hε' k
  have hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ C.source := by
    rw [modelBallChart_source]
    exact closedCell_three_mem_ball x
  have hC := C.contMDiffOn.contMDiffAt (C.open_source.mem_nhds hx)
  have hval := DifferentialGeometry.Topology.Handle.closedCellInclusion_contMDiff 2
  have heq : modelBall.{u} len ε k = C ∘ fun v : ClosedCell 3 => (v : EuclideanSpace ℝ (Fin 3)) := by
    funext v
    simp only [Function.comp_apply, modelBall, C, modelBallChart_apply]
  rw [heq, mfderiv_comp x (hC.mdifferentiableAt (by simp)) ((hval x).mdifferentiableAt (by simp))]
  have h1 := ((C.isLocalDiffeomorphAt _ _ _ hx).isInvertible_mfderiv (by simp)).bijective
  have h2 := DifferentialGeometry.Topology.Manifold.closedCell_inclusion_mfderiv_bijective 2 x
  exact h1.comp h2

theorem modelBall_injective (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len) :
    Injective (modelBall.{u} len ε k) := fun x x' h =>
  Subtype.ext (ballSphere_injOn hε hε' hlen (modelBase k) (closedCell_three_mem_ball x)
    (closedCell_three_mem_ball x') h)

def handleInclusion (q : ClosedCell 2 × Icc (0 : ℝ) 1) : ModelSpace :=
  ((q.1 : ModelPlane), (q.2 : ℝ))

theorem handleInclusion_mem_zoneDomain (q : ClosedCell 2 × Icc (0 : ℝ) 1) :
    handleInclusion q ∈ zoneDomain := by
  have h1 : ‖(q.1 : ModelPlane)‖ ≤ 1 := q.1.2
  have h2 := q.2.2
  exact ⟨by simp only [handleInclusion]; linarith, by simp only [handleInclusion]; linarith [h2.1],
    by simp only [handleInclusion]; linarith [h2.2]⟩

theorem handleInclusion_smooth :
    ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, ModelSpace) ∞ handleInclusion := by
  change ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, ModelPlane × ℝ) ∞ (Prod.map Subtype.val Subtype.val)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact
    (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion 1).contMDiff
      |>.prodMap (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞))

theorem handleInclusion_bijective (q : ClosedCell 2 × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, ModelSpace) handleInclusion q) := by
  change Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, ModelPlane × ℝ)
    (Prod.map Subtype.val Subtype.val) q)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have hi :=
    (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion 1).prodMap
      (isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1))
  exact DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt
    ((𝓡∂ 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Prod.map Subtype.val Subtype.val) q
    (hi.isImmersion.isImmersionAt q) (by simp)

theorem modelHandle_eq (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len) :
    modelHandle.{u} len ε k = modelHandleChart.{u} hlen hε hε' k ∘ handleInclusion := by
  funext q
  simp only [Function.comp_apply, modelHandle, modelHandleChart_apply, handleInclusion]

theorem modelHandle_smooth (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len) :
    ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) ∞ (modelHandle.{u} len ε k) := by
  intro q
  set C := modelHandleChart.{u} hlen hε hε' k
  have hq : handleInclusion q ∈ C.source := by
    rw [modelHandleChart_source]
    exact handleInclusion_mem_zoneDomain q
  have hC := C.contMDiffOn.contMDiffAt (C.open_source.mem_nhds hq)
  rw [modelHandle_eq hlen hε hε' k]
  exact hC.comp q (handleInclusion_smooth q)

theorem modelHandle_mfderiv (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len)
    (q : ClosedCell 2 × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) (modelHandle.{u} len ε k) q) := by
  set C := modelHandleChart.{u} hlen hε hε' k
  have hq : handleInclusion q ∈ C.source := by
    rw [modelHandleChart_source]
    exact handleInclusion_mem_zoneDomain q
  have hC := C.contMDiffOn.contMDiffAt (C.open_source.mem_nhds hq)
  rw [modelHandle_eq hlen hε hε' k, mfderiv_comp q (hC.mdifferentiableAt (by simp))
    ((handleInclusion_smooth q).mdifferentiableAt (by simp))]
  have h1 := ((C.isLocalDiffeomorphAt _ _ _ hq).isInvertible_mfderiv (by simp)).bijective
  exact h1.comp (handleInclusion_bijective q)

theorem handleInclusion_injective : Injective handleInclusion := by
  rintro ⟨z, t⟩ ⟨z', t'⟩ h
  simp only [handleInclusion, Prod.mk.injEq] at h
  rw [Subtype.ext h.1, Subtype.ext h.2]

theorem modelHandle_injective (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len) :
    Injective (modelHandle.{u} len ε k) := fun q q' h =>
  handleInclusion_injective (zoneSphere_injOn hε hε' hlen (modelBase k)
    (handleInclusion_mem_zoneDomain q) (handleInclusion_mem_zoneDomain q') h)

theorem modelSphere_eq_shift {len : ℕ} (hlen : 0 < len) {p p' : ModelSpace}
    (hp : ‖p.1‖ < 13 / 10) (hp' : ‖p'.1‖ < 13 / 10)
    (h : cliffordParametrization.{u} len p = cliffordParametrization.{u} len p') :
    p.1 = p'.1 ∧ ∃ m : ℤ, p'.2 = p.2 + 4 * len * m := by
  have h1 : ‖p.1‖ ^ 2 < 2 := by nlinarith [norm_nonneg p.1]
  have h2 : ‖p'.1‖ ^ 2 < 2 := by nlinarith [norm_nonneg p'.1]
  exact (modelSphere_eq_iff hlen h1 h2).mp h

theorem zoneChartMap_range (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (c : ℝ) {y : ModelSpace}
    (hy : y ∈ zoneDomain) :
    ‖(zoneChartMap ε c y).1‖ < 13 / 10 ∧ c + 3 / 10 < (zoneChartMap ε c y).2 ∧
      (zoneChartMap ε c y).2 < c + 37 / 10 := by
  have hU := zoneHeight_mem (norm_nonneg y.1) hy.1 hy.2.1 hy.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_zoneChartMap_fst hε hε' c hy]
    exact (zoneRadius_le hε hε' (norm_nonneg _) (by linarith [hy.1]) (by linarith [hU.1])
      (by linarith [hU.2])).trans_lt hy.1
  · rw [zoneChartMap_apply]
    simp only
    linarith [hU.1]
  · rw [zoneChartMap_apply]
    simp only
    linarith [hU.2]

theorem ballMap_range (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (c : ℝ) (x : ClosedCell 3) :
    ‖(ballMap ε c (x : EuclideanSpace ℝ (Fin 3))).1‖ ≤ 1 ∧
      c - 1 ≤ (ballMap ε c (x : EuclideanSpace ℝ (Fin 3))).2 ∧
      (ballMap ε c (x : EuclideanSpace ℝ (Fin 3))).2 ≤ c + 1 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := x.2
  have hh := abs_le.mp ((abs_ballCoord_snd_le (x : EuclideanSpace ℝ (Fin 3))).trans hx)
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_ballMap_fst hε hε']
    apply ballRadius_le_one hε hε' (norm_nonneg _)
    rw [norm_sq_ballCoord]
    nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin 3))]
  · rw [ballMap_snd]
    linarith
  · rw [ballMap_snd]
    linarith

theorem ballMap_add (ε c d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ballMap ε (c + d) x = ((ballMap ε c x).1, (ballMap ε c x).2 + d) := by
  rw [ballMap_apply, ballMap_apply]
  simp only
  congr 1
  ring

theorem modelBase_finRotate {len : ℕ} (hlen : 0 < len) (k : Fin len) (x : ModelPlane) (v : ℝ) :
    cliffordParametrization.{u} len (x, modelBase (finRotate len k) + v) =
      cliffordParametrization.{u} len (x, modelBase k + 4 + v) := by
  obtain ⟨m, hm⟩ := Fin.finRotate_eq_add_one k
  have hm' : modelBase (finRotate len k) = modelBase k + 4 + 4 * len * m := by
    unfold modelBase
    have : (((finRotate len k : Fin len) : ℕ) : ℝ) = (k : ℕ) + 1 + len * m := by exact_mod_cast hm
    rw [this]
    ring
  rw [hm', show modelBase k + 4 + 4 * len * m + v = (modelBase k + 4 + v) + 4 * len * m by ring]
  exact modelSphere_add_period hlen (x, modelBase k + 4 + v) m

theorem inner_capPole_false (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x ((capPole false : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) = -(ballCoord x).2 := by
  rw [ballCoord_snd, capPole]
  simp only [Bool.false_eq_true, ↓reduceIte, southPole_val]
  rw [inner_neg_right, real_inner_comm]
  rfl

theorem inner_capPole_true (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x ((capPole true : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) = (ballCoord x).2 := by
  rw [ballCoord_snd, real_inner_comm]
  rfl

theorem modelBall_cap (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len) (b : Bool)
    (x : ClosedCell 3) (hx : x ∈ neckCapRegion ε b) :
    modelBall.{u} len ε (rimBall len k b) x =
      modelNeck.{u} hlen hε hε' k b (capMap b (x : EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨hR, hpole, hs⟩ := hx
  have hx1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := x.2
  have hR' : 3 / 4 < ‖(x : EuclideanSpace ℝ (Fin 3))‖ := by linarith
  have hx0 : (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hR'
    linarith
  set ξ := (ballCoord (x : EuclideanSpace ℝ (Fin 3))).1
  set h := (ballCoord (x : EuclideanSpace ℝ (Fin 3))).2 with hh
  set R := ‖(x : EuclideanSpace ℝ (Fin 3))‖
  have hR2 : R ^ 2 = ‖ξ‖ ^ 2 + h ^ 2 := (norm_sq_ballCoord _).symm
  rw [modelNeck_apply]
  cases b
  · rw [inner_capPole_false] at hpole
    have hRh : 0 < R - h := by linarith
    have hcap := capMap_false_eq hx0 (by rw [← ballCoord_snd]; exact hRh.ne')
    have hsval : ‖(capMap false (x : EuclideanSpace ℝ (Fin 3))).1‖ = 2 * ‖ξ‖ / (R - h) := by
      rw [hcap, norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    have hcos := mul_capCos_south hR2 (norm_nonneg _) hRh
    have hq := (capCos_neck_bounds (s := 2 * ‖ξ‖ / (R - h)) (by positivity)
      (by rw [← hsval]; linarith)).1
    have hh4 : h ≤ -1 / 4 := by nlinarith
    rw [neckFlip_false, rimBall_false]
    unfold modelBall ballSphere zoneSphere
    rw [ballMap_eq_zoneChartMap_south hε hε' (modelBase k) hR' (by linarith) hh4
      (by rw [hsval]; rw [hsval] at hs; linarith)]
  · rw [inner_capPole_true] at hpole
    have hRh : 0 < R + h := by linarith
    have hcap := capMap_true_eq hx0 (by rw [← ballCoord_snd]; exact hRh.ne')
    have hsval : ‖(capMap true (x : EuclideanSpace ℝ (Fin 3))).1‖ = 2 * ‖ξ‖ / (R + h) := by
      rw [hcap, norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    have hR2' : R ^ 2 = ‖ξ‖ ^ 2 + (-h) ^ 2 := by rw [neg_sq]; exact hR2
    have hcos := mul_capCos_south hR2' (norm_nonneg _) (show 0 < R - -h by linarith)
    rw [sub_neg_eq_add, neg_neg] at hcos
    have hq := (capCos_neck_bounds (s := 2 * ‖ξ‖ / (R + h)) (by positivity)
      (by rw [← hsval]; linarith)).1
    have hh4 : 1 / 4 ≤ h := by nlinarith
    rw [neckFlip_true, rimBall_true]
    unfold modelBall ballSphere zoneSphere
    rw [← ballMap_eq_zoneChartMap_north hε hε' (modelBase k) hR' (by linarith) hh4
      (by rw [hsval]; rw [hsval] at hs; linarith)]
    rw [ballMap_apply, ballMap_apply]
    exact modelBase_finRotate hlen k _ _

theorem modelHandle_end (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len) (b : Bool)
    (q : ClosedCell 2 × Icc (0 : ℝ) 1) :
    modelHandle.{u} len ε k q = modelNeck.{u} hlen hε hε' k b (handleEnd b q) := by
  rw [modelNeck_apply]
  cases b
  · rfl
  · rw [neckFlip_true]
    simp only [handleEnd, endCoord, ↓reduceIte, sub_sub_cancel]
    rfl

theorem modelNeck_fst_norm (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len)
    (b : Bool) {q : ModelSpace} (hq : q ∈ neckDomain ε) :
    ‖(zoneChartMap ε (modelBase k) (neckFlip b q)).1‖ = neckRadius ε ‖q.1‖ q.2 := by
  rw [zoneChartMap_neckFlip hε hε' _ b hq]
  exact norm_neckRatio_smul hε hε' hq.2

theorem modelNeck_mem_solidTorusSet_iff (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (k : Fin len) (b : Bool) {q : ModelSpace} (hq : q ∈ neckDomain ε) :
    modelNeck.{u} hlen hε hε' k b q ∈ solidTorusSet.{u} ↔ neckRounding ε q ≤ 0 := by
  have hz := (zoneChartMap_range hε hε' (modelBase k) (neckFlip_mapsTo hε hε' b hq)).1
  rw [modelNeck_apply, zoneSphere, modelSphere_mem_solidTorusSet_iff len
    (by nlinarith [norm_nonneg (zoneChartMap ε (modelBase k) (neckFlip b q)).1]),
    modelNeck_fst_norm hε hε' k b hq, neckRounding_nonpos_iff hε]

theorem modelNeck_height (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (c : ℝ) (b : Bool) {q : ModelSpace}
    (hq : q ∈ neckDomain ε) :
    ∃ x : ℝ, (zoneChartMap ε c (neckFlip b q)).2 = c + x ∧
      (b = false → 8 / 25 < x ∧ x < 5 / 4) ∧ (b = true → 11 / 4 < x ∧ x < 92 / 25) := by
  have hm := neck_height_mem hε hε' hq
  rw [zoneChartMap_neckFlip hε hε' c b hq]
  cases b
  · exact ⟨(1 + q.2) * capCos ‖q.1‖, rfl, fun _ => hm, fun h => absurd h (by simp)⟩
  · refine ⟨4 - (1 + q.2) * capCos ‖q.1‖, by simp only [↓reduceIte]; ring,
      fun h => absurd h (by simp), fun _ => ⟨by linarith, by linarith⟩⟩

theorem modelNeck_disjoint (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len)
    (b : Bool) (k' : Fin len) (b' : Bool) (hne : (k, b) ≠ (k', b')) :
    Disjoint (modelNeck.{u} hlen hε hε' k b).target (modelNeck.{u} hlen hε hε' k' b').target := by
  rw [modelNeck_target, modelNeck_target, Set.disjoint_left]
  rintro p ⟨q, hq, rfl⟩ ⟨q', hq', hqq'⟩
  apply hne
  have hr := zoneChartMap_range hε hε' (modelBase k) (neckFlip_mapsTo hε hε' b hq)
  have hr' := zoneChartMap_range hε hε' (modelBase k') (neckFlip_mapsTo hε hε' b' hq')
  obtain ⟨-, m, hm⟩ := modelSphere_eq_shift hlen hr'.1 hr.1 hqq'
  obtain ⟨x, hx, hxf, hxt⟩ := modelNeck_height hε hε' (modelBase k) b hq
  obtain ⟨x', hx', hxf', hxt'⟩ := modelNeck_height hε hε' (modelBase k') b' hq'
  rw [hx, hx'] at hm
  have hxb : 8 / 25 < x ∧ x < 92 / 25 := by
    cases b
    · have := hxf rfl; constructor <;> linarith
    · have := hxt rfl; constructor <;> linarith
  have hxb' : 8 / 25 < x' ∧ x' < 92 / 25 := by
    cases b'
    · have := hxf' rfl; constructor <;> linarith
    · have := hxt' rfl; constructor <;> linarith
  unfold modelBase at hm
  have hwin := eq_of_window (len := len) (a := ((k : ℕ) : ℤ)) (b := ((k' : ℕ) : ℤ)) (m := m)
    (x := x) (y := x') (by push_cast; linarith) (by rw [abs_lt]; constructor <;> linarith)
  have hkk : k = k' := Fin.fin_eq_of_int_eq hwin
  subst hkk
  have hm0 : m = 0 := by
    have : ((len : ℤ) * m) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · omega
    · exact h0
  subst hm0
  have hxx : x = x' := by push_cast at hm; linarith
  subst hxx
  cases b <;> cases b'
  · rfl
  · have := hxf rfl; have := hxt' rfl; linarith
  · have := hxt rfl; have := hxf' rfl; linarith
  · rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

section
open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open DifferentialGeometry.Topology.ThreeManifold.SolidTorus
open DifferentialGeometry.Analysis
open scoped ContDiff Topology Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance diskChartsModelCycle : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

variable {len : ℕ} {ε : ℝ}

theorem modelBall_finRotate {len : ℕ} (hlen : 0 < len)
    (k : Fin len) (x : ClosedCell 3) :
    modelBall.{u} len ε (finRotate len k) x = cliffordParametrization.{u} len
      ((ballMap ε (modelBase k) (x : EuclideanSpace ℝ (Fin 3))).1,
        (ballMap ε (modelBase k) (x : EuclideanSpace ℝ (Fin 3))).2 + 4) := by
  unfold modelBall ballSphere
  rw [ballMap_apply, ballMap_apply]
  simp only
  rw [show modelBase k - (ballCoord (x : EuclideanSpace ℝ (Fin 3))).2 + 4 =
    modelBase k + 4 + -(ballCoord (x : EuclideanSpace ℝ (Fin 3))).2 by ring, sub_eq_add_neg]
  exact modelBase_finRotate hlen k _ _

theorem norm_ballMap_fst_le_sphere (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (c : ℝ) (x : ClosedCell 3)
    (hh : 1 / 4 ≤ |(ballCoord (x : EuclideanSpace ℝ (Fin 3))).2|) :
    ∃ s₀, 0 ≤ s₀ ∧ capCos s₀ = |(ballCoord (x : EuclideanSpace ℝ (Fin 3))).2| ∧
      ‖(ballMap ε c (x : EuclideanSpace ℝ (Fin 3))).1‖ ≤ neckRadius ε s₀ 0 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := x.2
  have hh1 := (abs_ballCoord_snd_le (x : EuclideanSpace ℝ (Fin 3))).trans hx
  obtain ⟨hr, hc⟩ := ballRadius_sphere hε hε' hh hh1
  refine ⟨_, by positivity, hc, ?_⟩
  rw [← hr]
  exact norm_ballMap_fst_le hε hε' c hx

theorem modelNeck_mem_range_ball_iff (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (k : Fin len) (b : Bool) {q : ModelSpace} (hq : q ∈ neckDomain ε) :
    modelNeck.{u} hlen hε hε' k b q ∈ range (modelBall.{u} len ε (rimBall len k b)) ↔ q.2 ≤ 0 := by
  constructor
  · rintro ⟨x, hx⟩
    by_contra hpos
    rw [not_le] at hpos
    set P := zoneChartMap ε (modelBase k) (neckFlip b q)
    set B := ballMap ε (modelBase k) (x : EuclideanSpace ℝ (Fin 3))
    have hPr := zoneChartMap_range hε hε' (modelBase k) (neckFlip_mapsTo hε hε' b hq)
    have hBr := ballMap_range hε hε' (modelBase k) x
    have hu := neck_height_mem hε hε' hq
    have hcos := capCos_neck_bounds (s := ‖q.1‖) (norm_nonneg _) (by linarith [hq.1])
    have hxB : ∃ d : ℝ, cliffordParametrization.{u} len (B.1, B.2 + d) = cliffordParametrization.{u} len P ∧
        (b = false → d = 0) ∧ (b = true → d = 4) := by
      cases b
      · refine ⟨0, ?_, fun _ => rfl, fun h => absurd h (by simp)⟩
        rw [add_zero]
        rw [modelNeck_apply] at hx
        exact hx
      · refine ⟨4, ?_, fun h => absurd h (by simp), fun _ => rfl⟩
        rw [modelNeck_apply, rimBall_true, modelBall_finRotate hlen] at hx
        exact hx
    obtain ⟨d, hdP, hd0, hd4⟩ := hxB
    obtain ⟨hw, m, hm⟩ := modelSphere_eq_shift hlen (p := (B.1, B.2 + d))
      (by exact hBr.1.trans_lt (by norm_num)) hPr.1 hdP
    have hPv : P.2 = modelBase k + (if b then 4 - (1 + q.2) * capCos ‖q.1‖ else
        (1 + q.2) * capCos ‖q.1‖) := by
      change (zoneChartMap ε (modelBase k) (neckFlip b q)).2 = _
      rw [zoneChartMap_neckFlip hε hε' _ b hq]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, add_sub_assoc]
    have hBv : B.2 = modelBase k - (ballCoord (x : EuclideanSpace ℝ (Fin 3))).2 := ballMap_snd _ _ _
    set h := (ballCoord (x : EuclideanSpace ℝ (Fin 3))).2
    have hh1 : |h| ≤ 1 := (abs_ballCoord_snd_le _).trans x.2
    have hh1' := abs_le.mp hh1
    have hheight : |h| = (1 + q.2) * capCos ‖q.1‖ := by
      cases b
      · rw [hd0 rfl] at hm
        simp only [Bool.false_eq_true, ↓reduceIte] at hPv
        rw [hPv, hBv] at hm
        simp only at hm
        have hm0 := eq_zero_of_abs_add_mul_lt hlen hm (by
          rw [show modelBase k + (1 + q.2) * capCos ‖q.1‖ - (modelBase k - h + 0) =
            (1 + q.2) * capCos ‖q.1‖ + h by ring, abs_lt]
          constructor <;> linarith)
        rw [hm0] at hm
        push_cast at hm
        rw [abs_of_neg (by linarith)]
        linarith
      · rw [hd4 rfl] at hm
        simp only [↓reduceIte] at hPv
        rw [hPv, hBv] at hm
        simp only at hm
        have hm0 := eq_zero_of_abs_add_mul_lt hlen hm (by
          rw [show modelBase k + (4 - (1 + q.2) * capCos ‖q.1‖) - (modelBase k - h + 4) =
            h - (1 + q.2) * capCos ‖q.1‖ by ring, abs_lt]
          constructor <;> linarith)
        rw [hm0] at hm
        push_cast at hm
        rw [abs_of_pos (by linarith)]
        linarith
    obtain ⟨s₀, hs₀, hcs₀, hle⟩ := norm_ballMap_fst_le_sphere hε hε' (modelBase k) x
      (by rw [hheight]; nlinarith)
    have hlt : s₀ < ‖q.1‖ := by
      apply (capCos_lt_capCos_iff hs₀ (norm_nonneg _)).mp
      rw [hcs₀, hheight]
      nlinarith
    have hrad := neckRadius_lt_of_lt ε hlt hpos
    have hPn : ‖P.1‖ = neckRadius ε ‖q.1‖ q.2 := modelNeck_fst_norm hε hε' k b hq
    have : ‖B.1‖ = ‖P.1‖ := by rw [hw]
    linarith
  · intro hq0
    obtain ⟨x, hx, hxq⟩ := exists_capRegion_capMap_eq hε hε' b hq hq0
    exact ⟨x, by rw [modelBall_cap hlen hε hε' k b x hx, hxq]⟩

theorem modelNeck_mem_range_handle_iff (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (k : Fin len) (b : Bool) {q : ModelSpace} (hq : q ∈ neckDomain ε) :
    modelNeck.{u} hlen hε hε' k b q ∈ range (modelHandle.{u} len ε k) ↔
      (0 ≤ q.2 ∧ ‖q.1‖ ≤ 1) := by
  have hτ := abs_lt.mp hq.2
  constructor
  · rintro ⟨q', hq'⟩
    rw [modelNeck_apply] at hq'
    have h := zoneSphere_injOn hε hε' hlen (modelBase k) (handleInclusion_mem_zoneDomain q')
      (neckFlip_mapsTo hε hε' b hq) hq'
    have h1 : ‖(q'.1 : ModelPlane)‖ ≤ 1 := q'.1.2
    have h2 := q'.2.2
    cases b
    · rw [neckFlip_false] at h
      rw [← h]
      exact ⟨h2.1, h1⟩
    · rw [neckFlip_true] at h
      simp only [handleInclusion, Prod.mk.injEq] at h
      refine ⟨by linarith [h2.2, h.2], by rw [← h.1]; exact h1⟩
  · rintro ⟨h0, h1⟩
    cases b
    · refine ⟨(⟨q.1, by simpa using h1⟩, ⟨q.2, h0, by linarith⟩), ?_⟩
      rw [modelNeck_apply, neckFlip_false]
      rfl
    · refine ⟨(⟨q.1, by simpa using h1⟩, ⟨1 - q.2, by linarith, by linarith⟩), ?_⟩
      rw [modelNeck_apply, neckFlip_true]
      rfl

theorem modelHandle_height (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len)
    (q : ClosedCell 2 × Icc (0 : ℝ) 1) :
    ‖(zoneChartMap ε (modelBase k) (handleInclusion q)).1‖ < 13 / 10 ∧
      (zoneChartMap ε (modelBase k) (handleInclusion q)).2 =
        modelBase k + zoneHeight ‖(q.1 : ModelPlane)‖ (q.2 : ℝ) ∧
      3 / 10 < zoneHeight ‖(q.1 : ModelPlane)‖ (q.2 : ℝ) ∧
        zoneHeight ‖(q.1 : ModelPlane)‖ (q.2 : ℝ) < 37 / 10 := by
  have hz := handleInclusion_mem_zoneDomain q
  have hU := zoneHeight_mem (norm_nonneg _) hz.1 hz.2.1 hz.2.2
  refine ⟨(zoneChartMap_range hε hε' _ hz).1, ?_, hU⟩
  rw [zoneChartMap_apply]
  rfl

theorem modelNeck_pieces (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len)
    (b : Bool) :
    (modelNeck.{u} hlen hε hε' k b).target ∩
        ((⋃ j, range (modelBall.{u} len ε j)) ∪ ⋃ j, range (modelHandle.{u} len ε j)) ⊆
      range (modelBall.{u} len ε (rimBall len k b)) ∪ range (modelHandle.{u} len ε k) := by
  rintro p ⟨hpT, hp⟩
  rw [modelNeck_target] at hpT
  obtain ⟨q, hq, rfl⟩ := hpT
  have hPr := zoneChartMap_range hε hε' (modelBase k) (neckFlip_mapsTo hε hε' b hq)
  obtain ⟨xb, hxb, hxf, hxt⟩ := modelNeck_height hε hε' (modelBase k) b hq
  rcases hp with hp | hp
  · obtain ⟨j, x, hx⟩ := Set.mem_iUnion.mp hp
    left
    have hBr := ballMap_range hε hε' (modelBase j) x
    obtain ⟨-, m, hm⟩ := modelSphere_eq_shift hlen (lt_of_le_of_lt hBr.1 (by norm_num)) hPr.1 hx
    rw [hxb] at hm
    have hBv : (ballMap ε (modelBase j) (x : EuclideanSpace ℝ (Fin 3))).2 =
        modelBase j - (ballCoord (x : EuclideanSpace ℝ (Fin 3))).2 := ballMap_snd _ _ _
    have hh1 := abs_le.mp ((abs_ballCoord_snd_le (x : EuclideanSpace ℝ (Fin 3))).trans x.2)
    rw [hBv] at hm
    unfold modelBase at hm
    cases b
    · have hx' := hxf rfl
      have hwin := eq_of_window (len := len) (a := ((k : ℕ) : ℤ)) (b := ((j : ℕ) : ℤ)) (m := m)
        (x := xb) (y := -(ballCoord (x : EuclideanSpace ℝ (Fin 3))).2)
        (by push_cast; linarith) (by rw [abs_lt]; constructor <;> linarith)
      have : j = k := Fin.fin_eq_of_int_eq (m := -m) (by linarith)
      subst this
      exact ⟨x, by rw [rimBall_false]; exact hx⟩
    · have hx' := hxt rfl
      have hwin := eq_of_window (len := len) (a := ((k : ℕ) : ℤ) + 1) (b := ((j : ℕ) : ℤ))
        (m := m) (x := xb - 4) (y := -(ballCoord (x : EuclideanSpace ℝ (Fin 3))).2)
        (by push_cast; linarith) (by rw [abs_lt]; constructor <;> linarith)
      have : j = finRotate len k := Fin.eq_finRotate_of_int_eq (m := -m) (by linarith)
      subst this
      exact ⟨x, by rw [rimBall_true]; exact hx⟩
  · obtain ⟨j, q', hq'⟩ := Set.mem_iUnion.mp hp
    right
    obtain ⟨hz, hv, hU⟩ := modelHandle_height hε hε' j q'
    obtain ⟨-, m, hm⟩ := modelSphere_eq_shift hlen hz hPr.1 hq'
    rw [hxb, hv] at hm
    unfold modelBase at hm
    have hxr : 8 / 25 < xb ∧ xb < 92 / 25 := by
      cases b
      · have := hxf rfl; constructor <;> linarith
      · have := hxt rfl; constructor <;> linarith
    have hwin := eq_of_window (len := len) (a := ((k : ℕ) : ℤ)) (b := ((j : ℕ) : ℤ)) (m := m)
      (x := xb) (y := zoneHeight ‖(q'.1 : ModelPlane)‖ (q'.2 : ℝ))
      (by push_cast; linarith) (by rw [abs_lt]; constructor <;> linarith)
    have : j = k := Fin.fin_eq_of_int_eq (m := -m) (by linarith)
    subst this
    exact ⟨q', hq'⟩

theorem modelBall_disjoint (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) :
    Pairwise fun j j' : Fin len => Disjoint (range (modelBall.{u} len ε j))
      (range (modelBall.{u} len ε j')) := by
  intro j j' hne
  rw [Set.disjoint_left]
  rintro p ⟨x, rfl⟩ ⟨x', hx'⟩
  apply hne
  have hBr := ballMap_range hε hε' (modelBase j) x
  have hBr' := ballMap_range hε hε' (modelBase j') x'
  obtain ⟨-, m, hm⟩ := modelSphere_eq_shift hlen (lt_of_le_of_lt hBr'.1 (by norm_num))
    (lt_of_le_of_lt hBr.1 (by norm_num)) hx'
  rw [ballMap_snd, ballMap_snd] at hm
  have hh1 := abs_le.mp ((abs_ballCoord_snd_le (x : EuclideanSpace ℝ (Fin 3))).trans x.2)
  have hh1' := abs_le.mp ((abs_ballCoord_snd_le (x' : EuclideanSpace ℝ (Fin 3))).trans x'.2)
  unfold modelBase at hm
  have hwin := eq_of_window (len := len) (a := ((j : ℕ) : ℤ)) (b := ((j' : ℕ) : ℤ)) (m := m)
    (x := -(ballCoord (x : EuclideanSpace ℝ (Fin 3))).2)
    (y := -(ballCoord (x' : EuclideanSpace ℝ (Fin 3))).2)
    (by push_cast; linarith) (by rw [abs_lt]; constructor <;> linarith)
  exact Fin.fin_eq_of_int_eq hwin

theorem modelHandle_disjoint (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) :
    Pairwise fun j j' : Fin len => Disjoint (range (modelHandle.{u} len ε j))
      (range (modelHandle.{u} len ε j')) := by
  intro j j' hne
  rw [Set.disjoint_left]
  rintro p ⟨q, rfl⟩ ⟨q', hq'⟩
  apply hne
  obtain ⟨hz, hv, hU⟩ := modelHandle_height hε hε' j q
  obtain ⟨hz', hv', hU'⟩ := modelHandle_height hε hε' j' q'
  obtain ⟨-, m, hm⟩ := modelSphere_eq_shift hlen hz' hz hq'
  rw [hv, hv'] at hm
  unfold modelBase at hm
  have hwin := eq_of_window (len := len) (a := ((j : ℕ) : ℤ)) (b := ((j' : ℕ) : ℤ)) (m := m)
    (x := zoneHeight ‖(q.1 : ModelPlane)‖ (q.2 : ℝ))
    (y := zoneHeight ‖(q'.1 : ModelPlane)‖ (q'.2 : ℝ))
    (by push_cast; linarith) (by rw [abs_lt]; constructor <;> linarith)
  exact Fin.fin_eq_of_int_eq hwin

theorem handleEnd_mem_neckDomain_of_end (hε : 0 < ε) (b : Bool) {q : ClosedCell 2 × Icc (0 : ℝ) 1}
    (hq : q.2 = iccEnd b) : handleEnd b q ∈ neckDomain ε ∧ (handleEnd b q).2 = 0 := by
  have h1 : ‖(q.1 : ModelPlane)‖ ≤ 1 := q.1.2
  have hv : (q.2 : ℝ) = if b then 1 else 0 := by
    rw [hq]
    cases b <;> rfl
  have h0 : (handleEnd b q).2 = 0 := by
    simp only [handleEnd, endCoord]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hv ⊢ <;> linarith
  refine ⟨⟨?_, ?_⟩, h0⟩
  · change ‖(q.1 : ModelPlane)‖ < 1 + 2 * ε
    linarith
  · rw [h0, abs_zero]
    linarith

theorem modelHandle_mem_range_ball_of_end (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (k : Fin len) (b : Bool) {q : ClosedCell 2 × Icc (0 : ℝ) 1} (hq : q.2 = iccEnd b) :
    modelHandle.{u} len ε k q ∈ range (modelBall.{u} len ε (rimBall len k b)) := by
  obtain ⟨hD, h0⟩ := handleEnd_mem_neckDomain_of_end hε b hq
  rw [modelHandle_end hlen hε hε' k b q]
  exact (modelNeck_mem_range_ball_iff hlen hε hε' k b hD).mpr h0.le

theorem modelHandle_ball_inter (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k j : Fin len) :
    range (modelHandle.{u} len ε k) ∩ range (modelBall.{u} len ε j) =
      (if j = k then modelHandle.{u} len ε k '' {q | q.2 = iccEnd false} else ∅) ∪
        (if j = finRotate len k then modelHandle.{u} len ε k '' {q | q.2 = iccEnd true}
          else ∅) := by
  ext p
  constructor
  · rintro ⟨⟨q, rfl⟩, ⟨x, hx⟩⟩
    obtain ⟨hz, hv, hU⟩ := modelHandle_height hε hε' k q
    have hBr := ballMap_range hε hε' (modelBase j) x
    obtain ⟨hw, m, hm⟩ := modelSphere_eq_shift hlen (p := ballMap ε (modelBase j)
      (x : EuclideanSpace ℝ (Fin 3))) (lt_of_le_of_lt hBr.1 (by norm_num)) hz hx
    rw [hv, ballMap_snd] at hm
    set s := ‖(q.1 : ModelPlane)‖ with hs
    set t := (q.2 : ℝ) with ht
    set U := zoneHeight s t with hUdef
    set h := (ballCoord (x : EuclideanSpace ℝ (Fin 3))).2 with hh
    have hs1 : s ≤ 1 := q.1.2
    have hs0 : 0 ≤ s := norm_nonneg _
    have ht01 := q.2.2
    have habs : |s| < 2 := by rw [abs_of_nonneg hs0]; linarith
    have hq35 : 3 / 5 ≤ capCos s := by
      have := capCos_le_capCos hs0 hs1
      rw [capCos_one] at this
      exact this
    have hq1 := capCos_le_one s
    have hU0 : capCos s ≤ U := by
      have := (zoneHeight_strictMono habs).monotone ht01.1
      rw [zoneHeight_of_le (by norm_num), add_zero, one_mul] at this
      exact this
    have hU1 : U ≤ 4 - capCos s := by
      have := (zoneHeight_strictMono habs).monotone ht01.2
      rw [zoneHeight_of_ge (s := s) (t := 1) (by norm_num), sub_self, add_zero, one_mul] at this
      exact this
    have hh1 := abs_le.mp ((abs_ballCoord_snd_le (x : EuclideanSpace ℝ (Fin 3))).trans x.2)
    have hnormZ : ‖(zoneChartMap ε (modelBase k) (handleInclusion q)).1‖ = zoneRadius ε s U :=
      norm_zoneChartMap_fst hε hε' _ (handleInclusion_mem_zoneDomain q)
    have hnormB : ‖(ballMap ε (modelBase j) (x : EuclideanSpace ℝ (Fin 3))).1‖ =
        zoneRadius ε s U := by rw [hw, hnormZ]
    unfold modelBase at hm
    rcases le_or_gt U 2 with hU2 | hU2
    · have hwin := eq_of_window (len := len) (a := ((k : ℕ) : ℤ)) (b := ((j : ℕ) : ℤ)) (m := m)
        (x := U) (y := -h) (by push_cast; linarith) (by rw [abs_lt]; constructor <;> linarith)
      have hjk : j = k := Fin.fin_eq_of_int_eq (m := -m) (by linarith)
      subst hjk
      have hm0 : m = 0 := by
        have : ((len : ℤ) * m) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · omega
        · exact h0
      subst hm0
      have hUh : U = -h := by push_cast at hm; linarith
      rcases eq_or_lt_of_le ht01.1 with ht0 | ht0
      · left
        rw [ite_eq_left rfl]
        refine ⟨q, ?_, rfl⟩
        change q.2 = iccEnd false
        apply Subtype.ext
        rw [← ht0]
        rfl
      · exfalso
        have hUq : capCos s < U := by
          have := zoneHeight_lt habs ht0
          rw [zoneHeight_of_le (by norm_num), add_zero, one_mul] at this
          exact this
        obtain ⟨s₀, hs₀, hcs₀, hle⟩ := norm_ballMap_fst_le_sphere hε hε' (modelBase j) x
          (by rw [← hh, abs_of_neg (by linarith)]; linarith)
        rw [← hh, abs_of_neg (by linarith), ← hUh] at hcs₀
        have hlt : s₀ < s := by
          apply (capCos_lt_capCos_iff hs₀ hs0).mp
          rw [hcs₀]
          exact hUq
        have hz0 : zoneRadius ε s₀ U = neckRadius ε s₀ 0 := by
          rw [zoneRadius_eq_lower hε hε' hs₀ (by linarith) hU2 (by linarith), ← hcs₀,
            div_self (by linarith), sub_self]
        have := zoneRadius_lt (u := U) hε hε' hs₀ hlt (by linarith) (by linarith) (by linarith)
        linarith
    · have hwin := eq_of_window (len := len) (a := ((k : ℕ) : ℤ) + 1) (b := ((j : ℕ) : ℤ))
        (m := m) (x := U - 4) (y := -h) (by push_cast; linarith)
        (by rw [abs_lt]; constructor <;> linarith)
      have hjk : j = finRotate len k := Fin.eq_finRotate_of_int_eq (m := -m) (by linarith)
      have hUh : U - 4 = -h := by
        have h4 : (4 : ℝ) * ((k : ℕ) + 1) = 4 * (j : ℕ) + 4 * len * m := by
          have : (((k : ℕ) : ℤ) + 1 : ℤ) = (j : ℕ) + len * m := hwin
          have : ((k : ℕ) : ℝ) + 1 = (j : ℕ) + len * m := by exact_mod_cast this
          linarith
        linarith
      rcases eq_or_lt_of_le ht01.2 with ht1 | ht1
      · right
        rw [ite_eq_left hjk]
        refine ⟨q, ?_, rfl⟩
        change q.2 = iccEnd true
        apply Subtype.ext
        rw [ht1]
        rfl
      · exfalso
        have hUq : U < 4 - capCos s := by
          have := zoneHeight_lt habs ht1
          rw [zoneHeight_of_ge (s := s) (t := 1) (by norm_num), sub_self, add_zero, one_mul] at this
          exact this
        obtain ⟨s₀, hs₀, hcs₀, hle⟩ := norm_ballMap_fst_le_sphere hε hε' (modelBase j) x
          (by rw [← hh, abs_of_pos (by linarith)]; linarith)
        rw [← hh, abs_of_pos (by linarith)] at hcs₀
        have hlt : s₀ < s := by
          apply (capCos_lt_capCos_iff hs₀ hs0).mp
          rw [hcs₀]
          linarith
        have hz0 : zoneRadius ε s₀ U = neckRadius ε s₀ 0 := by
          rw [zoneRadius_eq_upper hε hε' hs₀ (by linarith) hU2.le (by linarith),
            show 4 - U = h by linarith, ← hcs₀, div_self (by linarith), sub_self]
        have := zoneRadius_lt (u := U) hε hε' hs₀ hlt (by linarith) (by linarith) (by linarith)
        linarith
  · rintro (hp | hp)
    · split_ifs at hp with hjk
      · obtain ⟨q, hq, rfl⟩ := hp
        refine ⟨⟨q, rfl⟩, ?_⟩
        have := modelHandle_mem_range_ball_of_end hlen hε hε' k false hq
        rw [rimBall_false] at this
        rw [hjk]
        exact this
      · exact hp.elim
    · split_ifs at hp with hjk
      · obtain ⟨q, hq, rfl⟩ := hp
        refine ⟨⟨q, rfl⟩, ?_⟩
        have := modelHandle_mem_range_ball_of_end hlen hε hε' k true hq
        rw [rimBall_true] at this
        rw [hjk]
        exact this
      · exact hp.elim

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

section
open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open DifferentialGeometry.Topology.ThreeManifold.SolidTorus
open scoped ContDiff Topology Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance ballChartsU : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance diskChartsU : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

variable {len : ℕ} {ε : ℝ}

def modelUnion (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) : Set SphereCarrier.{u} :=
  ((⋃ k, range (modelBall.{u} len ε k)) ∪ ⋃ k, range (modelHandle.{u} len ε k)) ∪
    ⋃ k, ⋃ b, modelNeck.{u} hlen hε hε' k b '' {q | q ∈ neckDomain ε ∧ neckRounding ε q ≤ 0}

theorem modelBall_mem_solidTorusSet (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len)
    (x : ClosedCell 3) : modelBall.{u} len ε k x ∈ solidTorusSet.{u} := by
  have hB := ballMap_range hε hε' (modelBase k) x
  have h0 := norm_nonneg (ballMap ε (modelBase k) (x : EuclideanSpace ℝ (Fin 3))).1
  have h2 : ‖(ballMap ε (modelBase k) (x : EuclideanSpace ℝ (Fin 3))).1‖ ^ 2 ≤ 2 := by
    nlinarith [hB.1]
  unfold modelBall ballSphere
  rw [modelSphere_mem_solidTorusSet_iff len h2]
  exact hB.1

theorem norm_zoneChartMap_middle (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (c : ℝ) {y : ModelSpace}
    (hy : ‖y.1‖ ≤ 1 + ε / 2) (ht : ε ≤ y.2) (ht' : y.2 ≤ 1 - ε) :
    ‖(zoneChartMap ε c y).1‖ = ‖y.1‖ := by
  have hz : y ∈ zoneDomain := ⟨by linarith, by linarith, by linarith⟩
  rw [norm_zoneChartMap_fst hε hε' c hz]
  set s := ‖y.1‖
  have hs0 : 0 ≤ s := norm_nonneg _
  have hU := zoneHeight_mem hs0 hz.1 hz.2.1 hz.2.2
  have hq := capCos_gt_of_lt hs0 hz.1
  have hq1 := capCos_le_one s
  have hb0 := Real.smoothTransition.nonneg (3 * y.2 - 1)
  have hb1 := Real.smoothTransition.le_one (3 * y.2 - 1)
  have hUdef : zoneHeight s y.2 = (1 + y.2) * capCos s + VectorField.collarTransition y.2 * (4 - 3 * capCos s) := rfl
  have hblend : VectorField.collarTransition y.2 = Real.smoothTransition (3 * y.2 - 1) := rfl
  rcases le_total (zoneHeight s y.2) 2 with h2 | h2
  · rw [zoneRadius_eq_lower hε hε' hs0 (by linarith) h2 (by linarith [hU.1])]
    apply neckRadius_eq_left hε
    have : (1 + y.2) * capCos s ≤ zoneHeight s y.2 := by nlinarith
    have : 1 + y.2 ≤ zoneHeight s y.2 / capCos s := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  · rw [zoneRadius_eq_upper hε hε' hs0 (by linarith) h2 (by linarith [hU.2])]
    apply neckRadius_eq_left hε
    have : (2 - y.2) * capCos s ≤ 4 - zoneHeight s y.2 := by nlinarith
    have : 2 - y.2 ≤ (4 - zoneHeight s y.2) / capCos s := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith

theorem modelHandle_mem_solidTorusSet (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (k : Fin len)
    (q : ClosedCell 2 × Icc (0 : ℝ) 1) : modelHandle.{u} len ε k q ∈ solidTorusSet.{u} := by
  obtain ⟨hz, -, hU⟩ := modelHandle_height hε hε' k q
  have hz' := handleInclusion_mem_zoneDomain q
  have h0 := norm_nonneg (zoneChartMap ε (modelBase k) (handleInclusion q)).1
  have h2 : ‖(zoneChartMap ε (modelBase k) (handleInclusion q)).1‖ ^ 2 ≤ 2 := by nlinarith [hz]
  change cliffordParametrization.{u} len (zoneChartMap ε (modelBase k) (handleInclusion q)) ∈ solidTorusSet.{u}
  rw [modelSphere_mem_solidTorusSet_iff len h2]
  rw [norm_zoneChartMap_fst hε hε' _ hz']
  have hs1 : ‖(q.1 : ModelPlane)‖ ≤ 1 := q.1.2
  change zoneRadius ε ‖(q.1 : ModelPlane)‖ (zoneHeight ‖(q.1 : ModelPlane)‖ (q.2 : ℝ)) ≤ 1
  exact (zoneRadius_le hε hε' (norm_nonneg _) (by linarith) (by linarith [hU.1])
    (by linarith [hU.2])).trans hs1

theorem modelUnion_subset (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) :
    modelUnion.{u} hlen hε hε' ⊆ solidTorusSet.{u} := by
  rintro p ((hp | hp) | hp)
  · obtain ⟨k, x, rfl⟩ := Set.mem_iUnion.mp hp
    exact modelBall_mem_solidTorusSet hε hε' k x
  · obtain ⟨k, q, rfl⟩ := Set.mem_iUnion.mp hp
    exact modelHandle_mem_solidTorusSet hε hε' k q
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
    obtain ⟨b, q, ⟨hq, hψ⟩, rfl⟩ := Set.mem_iUnion.mp hk
    exact (modelNeck_mem_solidTorusSet_iff hlen hε hε' k b hq).mpr hψ

theorem modelUnion_eq_fillets (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) :
    modelUnion.{u} hlen hε hε' =
      ((⋃ k, range (modelBall.{u} len ε k)) ∪ ⋃ k, range (modelHandle.{u} len ε k)) ∪
        ⋃ k, ⋃ b, modelNeck.{u} hlen hε hε' k b '' (filletBox ε ∩ {q | neckRounding ε q ≤ 0}) := by
  apply Subset.antisymm
  · rintro p (hp | hp)
    · exact Or.inl hp
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
      obtain ⟨b, q, ⟨hq, hψ⟩, rfl⟩ := Set.mem_iUnion.mp hk
      by_cases h2 : q.2 ≤ 0
      · obtain ⟨x, hx⟩ := (modelNeck_mem_range_ball_iff hlen hε hε' k b hq).mpr h2
        exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨_, x, hx⟩))
      · by_cases h1 : ‖q.1‖ ≤ 1
        · obtain ⟨q', hq'⟩ := (modelNeck_mem_range_handle_iff hlen hε hε' k b hq).mpr
            ⟨(not_le.mp h2).le, h1⟩
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨_, q', hq'⟩))
        · exact Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨b, q,
            ⟨mem_filletBox_of_neckRounding_nonpos hε (not_le.mp h1) (not_le.mp h2) hψ, hψ⟩, rfl⟩⟩)
  · rintro p (hp | hp)
    · exact Or.inl hp
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
      obtain ⟨b, q, ⟨hq, hψ⟩, rfl⟩ := Set.mem_iUnion.mp hk
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨b, q,
        ⟨filletBox_subset_neckDomain hε hq, hψ⟩, rfl⟩⟩)

theorem isClosed_modelUnion (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) :
    IsClosed (modelUnion.{u} hlen hε hε') := by
  rw [modelUnion_eq_fillets]
  refine ((isClosed_iUnion_of_finite fun k =>
    (isCompact_range (modelBall_smooth hlen hε hε' k).continuous).isClosed).union
    (isClosed_iUnion_of_finite fun k =>
      (isCompact_range (modelHandle_smooth hlen hε hε' k).continuous).isClosed)).union ?_
  refine isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun b => ?_
  have hK : IsCompact (filletBox ε ∩ {q | neckRounding ε q ≤ 0}) := by
    apply (isCompact_filletBox ε).inter_right
    have hc : Continuous fun q : ModelSpace => neckRounding ε q := by
      have : (fun q : ModelSpace => neckRounding ε q) = fun q =>
          standardRimRounding ((‖q.1‖ - 1) / ε, q.2 / ε) := rfl
      rw [this]
      exact contDiff_standardRimRounding.continuous.comp
        ((((continuous_norm.comp continuous_fst).sub continuous_const).div_const ε).prodMk
          (continuous_snd.div_const ε))
    exact isClosed_le hc continuous_const
  apply IsCompact.isClosed
  apply hK.image_of_continuousOn
  apply (modelNeck.{u} hlen hε hε' k b).contMDiffOn.continuousOn.mono
  rw [modelNeck_source]
  exact fun q hq => filletBox_subset_neckDomain hε hq.1

theorem ballHeightAbs_le {h : ℝ} (hh : |h| ≤ 1 / 4) : ballHeightAbs h ≤ 1 / 4 := by
  have hmono := (Real.smoothAbs.strictMonoOn_Ici (show (0 : ℝ) < 1 / 4 by norm_num)).monotoneOn
    (abs_nonneg h) (show (0 : ℝ) ≤ 1 / 4 by norm_num) hh
  rw [Real.smoothAbs.abs (by norm_num), Real.smoothAbs.eq_self_of_le (by norm_num) le_rfl] at hmono
  exact hmono

theorem ballMargin_of_not_cap (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (x : ClosedCell 3)
    (hx1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1) (hS : x ∉ neckCapRegion ε false)
    (hN : x ∉ neckCapRegion ε true) :
    ‖(x : EuclideanSpace ℝ (Fin 3))‖ + ε / 4 <
      2 * ‖(ballCoord (x : EuclideanSpace ℝ (Fin 3))).1‖ /
        ballDen (‖(ballCoord (x : EuclideanSpace ℝ (Fin 3))).1‖ ^ 2)
          (ballCoord (x : EuclideanSpace ℝ (Fin 3))).2 := by
  set ξ := (ballCoord (x : EuclideanSpace ℝ (Fin 3))).1
  set h := (ballCoord (x : EuclideanSpace ℝ (Fin 3))).2 with hh
  have hR2 : ‖ξ‖ ^ 2 + h ^ 2 = 1 := by
    rw [norm_sq_ballCoord, hx1]
    norm_num
  have hcut : ballCutSq (‖ξ‖ ^ 2 + h ^ 2) = 1 := by
    rw [hR2, ballCutSq, Real.sqrt_one, ballCut_eq_self (by norm_num [ballCutCentre, ballCutWidth])]
  have hx0 : (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx1
    exact zero_ne_one hx1
  rw [ballDen, hcut, hx1]
  have hξ0 : 0 ≤ ‖ξ‖ := norm_nonneg _
  rcases le_or_gt (1 / 4) |h| with hh4 | hh4
  · rw [ballHeightAbs_eq hh4]
    rcases lt_or_gt_of_ne (show h ≠ 0 by intro h0; rw [h0, abs_zero] at hh4; norm_num at hh4)
      with hneg | hpos
    · have hRh : 0 < 1 - h := by linarith
      have hcap := capMap_false_eq hx0 (by rw [hx1, ← ballCoord_snd]; exact hRh.ne')
      have hnot : ¬ (1 - 2 * ε < ‖(x : EuclideanSpace ℝ (Fin 3))‖ ∧
          0 < inner ℝ (x : EuclideanSpace ℝ (Fin 3))
            ((capPole false : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3)) ∧
          ‖(capMap false (x : EuclideanSpace ℝ (Fin 3))).1‖ < 1 + 2 * ε) := hS
      rw [inner_capPole_false, hcap, hx1, norm_smul, Real.norm_of_nonneg (by positivity)] at hnot
      have hge : 1 + 2 * ε ≤ 2 / (1 - h) * ‖ξ‖ := by
        by_contra hlt
        exact hnot ⟨by linarith, by linarith, not_le.mp hlt⟩
      rw [abs_of_neg hneg]
      have : 2 * ‖ξ‖ / (1 + -h) = 2 / (1 - h) * ‖ξ‖ := by rw [← sub_eq_add_neg]; ring
      rw [this]
      linarith
    · have hRh : 0 < 1 + h := by linarith
      have hcap := capMap_true_eq hx0 (by rw [hx1, ← ballCoord_snd]; exact hRh.ne')
      have hnot : ¬ (1 - 2 * ε < ‖(x : EuclideanSpace ℝ (Fin 3))‖ ∧
          0 < inner ℝ (x : EuclideanSpace ℝ (Fin 3))
            ((capPole true : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3)) ∧
          ‖(capMap true (x : EuclideanSpace ℝ (Fin 3))).1‖ < 1 + 2 * ε) := hN
      rw [inner_capPole_true, hcap, hx1, norm_smul, Real.norm_of_nonneg (by positivity)] at hnot
      have hge : 1 + 2 * ε ≤ 2 / (1 + h) * ‖ξ‖ := by
        by_contra hlt
        exact hnot ⟨by linarith, by linarith, not_le.mp hlt⟩
      rw [abs_of_pos hpos]
      have : 2 * ‖ξ‖ / (1 + h) = 2 / (1 + h) * ‖ξ‖ := by ring
      rw [this]
      linarith
  · have hη := ballHeightAbs_le hh4.le
    have hηpos := ballHeightAbs_pos h
    have hh2 : h ^ 2 < 1 / 16 := by
      have := abs_lt.mp hh4
      nlinarith
    have hξ2 : 15 / 16 < ‖ξ‖ ^ 2 := by linarith
    have hξ : 31 / 33 < ‖ξ‖ := by nlinarith
    rw [lt_div_iff₀ (by linarith)]
    nlinarith

theorem continuous_ballMargin :
    Continuous fun y : EuclideanSpace ℝ (Fin 3) =>
      2 * ‖(ballCoord y).1‖ / ballDen (‖(ballCoord y).1‖ ^ 2) (ballCoord y).2 := by
  have hρ : Continuous fun y : EuclideanSpace ℝ (Fin 3) => ‖(ballCoord y).1‖ :=
    continuous_norm.comp (continuous_fst.comp ballCoord.continuous)
  have hh : Continuous fun y : EuclideanSpace ℝ (Fin 3) => (ballCoord y).2 :=
    continuous_snd.comp ballCoord.continuous
  have hD : Continuous fun y : EuclideanSpace ℝ (Fin 3) =>
      ballDen (‖(ballCoord y).1‖ ^ 2) (ballCoord y).2 := by
    have : (fun y : EuclideanSpace ℝ (Fin 3) => ballDen (‖(ballCoord y).1‖ ^ 2) (ballCoord y).2) =
        fun y => ballCutSq (‖(ballCoord y).1‖ ^ 2 + (ballCoord y).2 ^ 2) +
          Real.smoothAbs (1 / 4) (ballCoord y).2 := rfl
    rw [this]
    exact (contDiff_ballCutSq.continuous.comp ((hρ.pow 2).add (hh.pow 2))).add
      ((Real.smoothAbs.contDiff (1 / 4)).continuous.comp hh)
  exact (continuous_const.mul hρ).div hD fun y => (ballDen_pos _ _).ne'

theorem exists_open_subset_modelUnion (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    {p : SphereCarrier.{u}} (hp : p ∈ modelUnion.{u} hlen hε hε') :
    ∃ O : Set SphereCarrier.{u}, IsOpen O ∧ p ∈ O ∧
      O ∩ solidTorusSet.{u} ⊆ modelUnion.{u} hlen hε hε' := by
  by_cases hT : ∃ k b, p ∈ (modelNeck.{u} hlen hε hε' k b).target
  · obtain ⟨k, b, hk⟩ := hT
    refine ⟨_, (modelNeck.{u} hlen hε hε' k b).open_target, hk, ?_⟩
    rintro p' ⟨hp'T, hp'S⟩
    rw [modelNeck_target] at hp'T
    obtain ⟨q, hq, rfl⟩ := hp'T
    refine Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨b, q, ⟨hq, ?_⟩, ?_⟩⟩)
    · exact (modelNeck_mem_solidTorusSet_iff hlen hε hε' k b hq).mp
        (by rw [modelNeck_apply]; exact hp'S)
    · exact modelNeck_apply hlen hε hε' k b q
  push Not at hT
  have hneck : ∀ k b {q}, q ∈ neckDomain ε → modelNeck.{u} hlen hε hε' k b q ≠ p := by
    intro k b q hq h
    apply hT k b
    rw [← h]
    exact (modelNeck.{u} hlen hε hε' k b).map_source (by rw [modelNeck_source]; exact hq)
  rcases hp with (hp | hp) | hp
  · obtain ⟨j, x, rfl⟩ := Set.mem_iUnion.mp hp
    have hCs := modelBallChart_source.{u} hlen hε hε' j
    have hx1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := x.2
    rcases lt_or_eq_of_le hx1 with hlt | heq
    · refine ⟨(modelBallChart.{u} hlen hε hε' j).toOpenPartialHomeomorph '' ball 0 1,
        (modelBallChart.{u} hlen hε hε' j).toOpenPartialHomeomorph.isOpen_image_of_subset_source
          isOpen_ball (by
            change ball 0 1 ⊆ (modelBallChart.{u} hlen hε hε' j).source
            rw [hCs]
            exact _root_.Metric.ball_subset_ball (by norm_num)), ?_, ?_⟩
      · refine ⟨(x : EuclideanSpace ℝ (Fin 3)), mem_ball_zero_iff.mpr hlt, ?_⟩
        rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, modelBallChart_apply]
        rfl
      · rintro p' ⟨⟨y, hy, rfl⟩, -⟩
        rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
        refine Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, ⟨y, (mem_ball_zero_iff.mp hy).le⟩, ?_⟩))
        rw [modelBallChart_apply]
        rfl
    · have hS : x ∉ neckCapRegion ε false := by
        intro hc
        apply hneck j false (capMap_mem_neckDomain hc).1
        rw [← modelBall_cap hlen hε hε' j false x hc, rimBall_false]
      have hN : x ∉ neckCapRegion ε true := by
        intro hc
        apply hneck ((finRotate len).symm j) true (capMap_mem_neckDomain hc).1
        rw [← modelBall_cap hlen hε hε' _ true x hc, rimBall_true, Equiv.apply_symm_apply]
      have hmargin := ballMargin_of_not_cap hε hε' x heq hS hN
      set O' : Set (EuclideanSpace ℝ (Fin 3)) := {y | y ∈ ball 0 (6 / 5) ∧ 3 / 4 < ‖y‖ ∧
        ‖y‖ + ε / 4 < 2 * ‖(ballCoord y).1‖ / ballDen (‖(ballCoord y).1‖ ^ 2) (ballCoord y).2}
      have hO' : IsOpen O' :=
        isOpen_ball.inter ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt (continuous_norm.add continuous_const) continuous_ballMargin))
      have hxO' : (x : EuclideanSpace ℝ (Fin 3)) ∈ O' :=
        ⟨closedCell_three_mem_ball x, by rw [heq]; norm_num, hmargin⟩
      refine ⟨(modelBallChart.{u} hlen hε hε' j).toOpenPartialHomeomorph '' O',
        (modelBallChart.{u} hlen hε hε' j).toOpenPartialHomeomorph.isOpen_image_of_subset_source hO'
          (by
            change O' ⊆ (modelBallChart.{u} hlen hε hε' j).source
            rw [hCs]
            exact fun y hy => hy.1),
        ⟨(x : EuclideanSpace ℝ (Fin 3)), hxO', ?_⟩, ?_⟩
      · rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, modelBallChart_apply]
        rfl
      · rintro p' ⟨⟨y, ⟨hyb, hy34, hym⟩, rfl⟩, hp'S⟩
        rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, modelBallChart_apply] at hp'S ⊢
        have hR : Real.sqrt (‖(ballCoord y).1‖ ^ 2 + (ballCoord y).2 ^ 2) = ‖y‖ := sqrt_ballCoord y
        have hrad : ‖(ballMap ε (modelBase j) y).1‖ = ‖y‖ := by
          rw [norm_ballMap_fst hε hε', ballRadius_eq_radius hε hε' (norm_nonneg _)
            (by rw [hR]; norm_num [ballCutCentre, ballCutWidth]; linarith) (by rw [hR]; exact hym.le),
            hR]
        have hy2 : ‖(ballMap ε (modelBase j) y).1‖ ^ 2 ≤ 2 := by
          rw [hrad]
          have : ‖y‖ < 6 / 5 := mem_ball_zero_iff.mp hyb
          nlinarith [norm_nonneg y]
        unfold ballSphere at hp'S
        rw [modelSphere_mem_solidTorusSet_iff len hy2, hrad] at hp'S
        exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, ⟨y, hp'S⟩, rfl⟩))
  · obtain ⟨j, q, rfl⟩ := Set.mem_iUnion.mp hp
    have hCs := modelHandleChart_source.{u} hlen hε hε' j
    have hq1 : ‖(q.1 : ModelPlane)‖ ≤ 1 := q.1.2
    have ht := q.2.2
    have ht0 : 2 * ε ≤ (q.2 : ℝ) := by
      by_contra hlt
      push Not at hlt
      apply hneck j false (q := handleEnd false q)
        ⟨by change ‖(q.1 : ModelPlane)‖ < 1 + 2 * ε; linarith,
          by change |(q.2 : ℝ)| < 2 * ε; rw [abs_of_nonneg ht.1]; exact hlt⟩
      exact (modelHandle_end hlen hε hε' j false q).symm
    have ht1 : (q.2 : ℝ) ≤ 1 - 2 * ε := by
      by_contra hlt
      push Not at hlt
      apply hneck j true (q := handleEnd true q)
        ⟨by change ‖(q.1 : ModelPlane)‖ < 1 + 2 * ε; linarith,
          by change |1 - (q.2 : ℝ)| < 2 * ε; rw [abs_of_nonneg (by linarith [ht.2])]; linarith⟩
      exact (modelHandle_end hlen hε hε' j true q).symm
    set O' : Set ModelSpace := {y | ‖y.1‖ < 1 + ε / 2 ∧ ε < y.2 ∧ y.2 < 1 - ε}
    have hO' : IsOpen O' :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
    have hO'z : O' ⊆ zoneDomain := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2.1],
      by linarith [hy.2.2]⟩
    refine ⟨(modelHandleChart.{u} hlen hε hε' j).toOpenPartialHomeomorph '' O',
      (modelHandleChart.{u} hlen hε hε' j).toOpenPartialHomeomorph.isOpen_image_of_subset_source hO'
        (by
          change O' ⊆ (modelHandleChart.{u} hlen hε hε' j).source
          rw [hCs]
          exact hO'z),
      ⟨handleInclusion q, ⟨by change ‖(q.1 : ModelPlane)‖ < 1 + ε / 2; linarith,
        by change ε < (q.2 : ℝ); linarith, by change (q.2 : ℝ) < 1 - ε; linarith⟩, ?_⟩, ?_⟩
    · rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, modelHandleChart_apply]
      rfl
    · rintro p' ⟨⟨y, hy, rfl⟩, hp'S⟩
      rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, modelHandleChart_apply] at hp'S ⊢
      have hrad := norm_zoneChartMap_middle hε hε' (modelBase j) hy.1.le hy.2.1.le hy.2.2.le
      have hy2 : ‖(zoneChartMap ε (modelBase j) y).1‖ ^ 2 ≤ 2 := by
        rw [hrad]
        have := hy.1
        nlinarith [norm_nonneg y.1]
      unfold zoneSphere at hp'S
      rw [modelSphere_mem_solidTorusSet_iff len hy2, hrad] at hp'S
      refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, (⟨y.1, by simpa using hp'S⟩,
        ⟨y.2, by linarith [hy.2.1], by linarith [hy.2.2]⟩), ?_⟩))
      rfl
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
    obtain ⟨b, q, ⟨hq, -⟩, rfl⟩ := Set.mem_iUnion.mp hk
    exact absurd rfl (hneck k b hq)

theorem solidTorusSet_eq_modelUnion (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) :
    solidTorusSet.{u} = modelUnion.{u} hlen hε hε' := by
  apply Subset.antisymm _ (modelUnion_subset hlen hε hε')
  set W : Set solidTorusSet.{u} := {p | (p : SphereCarrier.{u}) ∈ modelUnion.{u} hlen hε hε'}
  have hWc : IsClosed W := (isClosed_modelUnion hlen hε hε').preimage continuous_subtype_val
  have hWo : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    obtain ⟨O, hO, hpO, hOU⟩ := exists_open_subset_modelUnion hlen hε hε' hp
    exact ⟨Subtype.val ⁻¹' O, fun p' hp' => hOU ⟨hp', p'.2⟩, hO.preimage continuous_subtype_val,
      hpO⟩
  have hne : W.Nonempty := by
    let k : Fin len := ⟨0, hlen⟩
    let x0 : ClosedCell 3 := ⟨0, by simp⟩
    exact ⟨⟨modelBall.{u} len ε k x0, modelBall_mem_solidTorusSet hε hε' k x0⟩,
      Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, x0, rfl⟩))⟩
  have hWu := IsClopen.eq_univ ⟨hWc, hWo⟩ hne
  intro p hp
  have : (⟨p, hp⟩ : solidTorusSet.{u}) ∈ W := by rw [hWu]; trivial
  exact this

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

section
open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped ContDiff Topology Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance ballChartsN : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance diskChartsN : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

variable {len : ℕ} {ε : ℝ}

def modelCycleNormalForm (hlen : 0 < len) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) :
    ModelCycleNormalForm.{u} len ε where
  ε_pos := hε
  ε_le := hε'
  neck := modelNeck.{u} hlen hε hε'
  neck_source := modelNeck_source hlen hε hε'
  neck_disjoint := modelNeck_disjoint hlen hε hε'
  ball := modelBall.{u} len ε
  ball_smooth := modelBall_smooth hlen hε hε'
  ball_mfderiv := modelBall_mfderiv hlen hε hε'
  ball_injective := modelBall_injective hlen hε hε'
  handle := modelHandle.{u} len ε
  handle_smooth := modelHandle_smooth hlen hε hε'
  handle_mfderiv := modelHandle_mfderiv hlen hε hε'
  handle_injective := modelHandle_injective hlen hε hε'
  ball_cap := modelBall_cap hlen hε hε'
  handle_end := fun k b q _ => modelHandle_end hlen hε hε' k b q
  neck_ball := fun k b _ hq => modelNeck_mem_range_ball_iff hlen hε hε' k b hq
  neck_handle := fun k b _ hq => modelNeck_mem_range_handle_iff hlen hε hε' k b hq
  neck_union := fun k b _ hq => modelNeck_mem_solidTorusSet_iff hlen hε hε' k b hq
  neck_pieces := modelNeck_pieces hlen hε hε'
  ball_disjoint := modelBall_disjoint hlen hε hε'
  handle_disjoint := modelHandle_disjoint hlen hε hε'
  handle_ball_inter := modelHandle_ball_inter hlen hε hε'
  union_eq := solidTorusSet_eq_modelUnion hlen hε hε'
  ballChart := modelBallChart.{u} hlen hε hε'
  ballChart_source := fun k => by
    rw [modelBallChart_source]
    exact closedBall_subset_ball (by norm_num)
  ballChart_eq := fun k x => (modelBallChart_apply hlen hε hε' k x).symm
  handleChart := modelHandleChart.{u} hlen hε hε'
  handleChart_source := fun k q hq => by
    rw [modelHandleChart_source]
    exact ⟨by linarith [hq.1], by linarith [hq.2.1], by linarith [hq.2.2]⟩
  handleChart_eq := fun k q => (modelHandleChart_apply hlen hε hε' k _).symm

theorem exists_modelCycleNormalForm (len : ℕ) (hlen : 0 < len) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 8) : Nonempty (ModelCycleNormalForm.{u} len ε) :=
  ⟨modelCycleNormalForm hlen hε hε'⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end
