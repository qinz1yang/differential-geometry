import Mathlib
import DifferentialGeometry.Geometry.Thurston.NonnegativeClassificationImport
import DifferentialGeometry.Geometry.Connection.ConnectionForm.FiniteRegularity
import DifferentialGeometry.Geometry.Metric.Pullback.FiniteRegularity
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckIsometryGlobal
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckProductAction
import DifferentialGeometry.Geometry.Thurston.NonnegativeClassification
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FiniteKurosh
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.KuroshFreeFactors
import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Product
import DifferentialGeometry.Topology.Manifold.SpherePolarCoordinates
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BallHandleCycle
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CyclePartitionGraph
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleUnionRounding
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NeckBox
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1StandardFacts
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormSplitSphereApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormSplitVertex
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecCapInterval
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecCapProjectiveShell
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CarrierSurgeryCutSpace
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalPrimeManifold
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FillingEquivalenceSign
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeCutCapPresentationDefs
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeTerminalBlocksKept
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSplitting
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.NoCuts
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BallHandleCycleOfBallAndHandle
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CyclePartitionApplications
import DifferentialGeometry.Topology.Manifold.ChartPush

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance sphereDim : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩

abbrev radialPushProfile (η r : ℝ) : ℝ :=
  DifferentialGeometry.Topology.Manifold.radialPushProfile η r

theorem contDiff_radialPushProfile (η : ℝ) : ContDiff ℝ ∞ (radialPushProfile η) :=
  DifferentialGeometry.Topology.Manifold.contDiff_radialPushProfile η

theorem radialPushProfile_of_le_one (η : ℝ) {r : ℝ} (hr : r ≤ 1) :
    radialPushProfile η r = r + η :=
  DifferentialGeometry.Topology.Manifold.radialPushProfile_of_le_one η hr

theorem radialPushProfile_of_ge (η : ℝ) {r : ℝ} (hr : 3 / 2 ≤ r) : radialPushProfile η r = r :=
  DifferentialGeometry.Topology.Manifold.radialPushProfile_of_ge η hr

theorem hasDerivAt_radialPushProfile (η r : ℝ) :
    HasDerivAt (radialPushProfile η)
      (1 - η * (deriv Real.smoothTransition (2 * (r - 1)) * 2)) r :=
  DifferentialGeometry.Topology.Manifold.hasDerivAt_radialPushProfile η r

theorem half_le_deriv_radialPushProfile {B η : ℝ} (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B)
    (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) (r : ℝ) :
    1 / 2 ≤ 1 - η * (deriv Real.smoothTransition (2 * (r - 1)) * 2) :=
  DifferentialGeometry.Topology.Manifold.half_le_deriv_radialPushProfile hB hη hηB r

theorem strictMono_radialPushProfile {B η : ℝ}
    (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) :
    StrictMono (radialPushProfile η) :=
  DifferentialGeometry.Topology.Manifold.strictMono_radialPushProfile hB hη hηB

theorem isLocalDiffeomorphAt_radialPushProfile {B η : ℝ}
    (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) (r : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (radialPushProfile η) r :=
  DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_radialPushProfile hB hη hηB r

abbrev radialPush (η : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  DifferentialGeometry.Topology.Manifold.radialPush (n := 2) η v

theorem radialPush_of_ge (η : ℝ) {v : EuclideanSpace ℝ (Fin 3)} (hv : 3 / 2 ≤ ‖v‖) :
    radialPush η v = v :=
  DifferentialGeometry.Topology.Manifold.radialPush_of_ge (n := 2) η hv

theorem radialPush_eq_polar (η : ℝ) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    radialPush η v =
      radialPushProfile η ‖v‖ • (DifferentialGeometry.Topology.Manifold.sphereDirection z v :
        EuclideanSpace ℝ (Fin 3)) :=
  DifferentialGeometry.Topology.Manifold.radialPush_eq_polar (n := 2) η z hv

theorem le_radialPushProfile {η : ℝ} (hη : 0 ≤ η) (r : ℝ) : r ≤ radialPushProfile η r :=
  DifferentialGeometry.Topology.Manifold.le_radialPushProfile hη r

theorem norm_radialPush {η : ℝ} (hη : 0 ≤ η) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ‖radialPush η v‖ = radialPushProfile η ‖v‖ :=
  DifferentialGeometry.Topology.Manifold.norm_radialPush (n := 2) hη hv

theorem injOn_radialPush {B η : ℝ} (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B)
    (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) : InjOn (radialPush η) {0}ᶜ :=
  DifferentialGeometry.Topology.Manifold.injOn_radialPush (n := 2) hB hη hηB

theorem isLocalDiffeomorphAt_radialPush {B η : ℝ} (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B)
    (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (radialPush η) v :=
  DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_radialPush (n := 2) hB hη hηB hv

theorem radialPushProfile_three_halves (η : ℝ) : radialPushProfile η (3 / 2) = 3 / 2 :=
  DifferentialGeometry.Topology.Manifold.radialPushProfile_three_halves η

theorem norm_radialPush_lt_two {B η : ℝ} (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B)
    (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) {v : EuclideanSpace ℝ (Fin 3)} (hv0 : v ≠ 0)
    (hv : ‖v‖ < 2) : ‖radialPush η v‖ < 2 :=
  DifferentialGeometry.Topology.Manifold.norm_radialPush_lt_two (n := 2) hB hη hηB hv0 hv

theorem radialPush_of_norm_eq_one (η : ℝ) {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    radialPush η v = (1 + η) • v :=
  DifferentialGeometry.Topology.Manifold.radialPush_of_norm_eq_one (n := 2) η hv

section ChartPush

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  (c : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) Y ∞)

open Classical in
abbrev chartPush (η : ℝ) (y : Y) : Y :=
  DifferentialGeometry.Topology.Manifold.chartPush (n := 2) c η y

variable {c}

theorem chartPush_chart (hc : Metric.closedBall 0 2 ⊆ c.source) (η : ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ < 2) : chartPush c η (c v) = c (radialPush η v) :=
  DifferentialGeometry.Topology.Manifold.chartPush_chart (n := 2) hc η hv

theorem chartPush_of_not_mem (η : ℝ) {y : Y} (hy : y ∉ c '' Metric.ball 0 2) :
    chartPush c η y = y :=
  DifferentialGeometry.Topology.Manifold.chartPush_of_not_mem (n := 2) η hy

theorem chartPush_eq_self (η : ℝ) {y : Y} (hy : y ∉ c '' Metric.closedBall 0 (3 / 2)) :
    chartPush c η y = y :=
  DifferentialGeometry.Topology.Manifold.chartPush_eq_self (n := 2) η hy

theorem isOpen_chart_image_ball (hc : Metric.closedBall 0 2 ⊆ c.source) :
    IsOpen (c '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2) :=
  DifferentialGeometry.Topology.Manifold.isOpen_chart_image_ball (n := 2) hc

theorem isClosed_chart_image_closedBall [T2Space Y] (hc : Metric.closedBall 0 2 ⊆ c.source)
    {r : ℝ} (hr : r ≤ 2) : IsClosed (c '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r) :=
  DifferentialGeometry.Topology.Manifold.isClosed_chart_image_closedBall (n := 2) hc hr

theorem isLocalDiffeomorphAt_chartPush [T2Space Y]
    (hc : Metric.closedBall 0 2 ⊆ c.source) {B η : ℝ}
    (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) {y : Y}
    (hy : y ∉ c '' Metric.closedBall 0 (1 / 2)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (chartPush c η) y :=
  DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_chartPush (n := 2) hc hB hη hηB hy

theorem mem_chart_image_ball_chartPush (hc : Metric.closedBall 0 2 ⊆ c.source) {B η : ℝ}
    (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4)
    {v : EuclideanSpace ℝ (Fin 3)} (hv0 : v ≠ 0) (hv : ‖v‖ < 2) :
    chartPush c η (c v) ∈ c '' Metric.ball 0 2 :=
  DifferentialGeometry.Topology.Manifold.mem_chart_image_ball_chartPush (n := 2) hc hB hη hηB hv0 hv

theorem injOn_chartPush (hc : Metric.closedBall 0 2 ⊆ c.source) {B η : ℝ}
    (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) :
    InjOn (chartPush c η) (c '' Metric.closedBall 0 (1 / 2))ᶜ :=
  DifferentialGeometry.Topology.Manifold.injOn_chartPush (n := 2) hc hB hη hηB

theorem chartPush_not_mem (hc : Metric.closedBall 0 2 ⊆ c.source) {B η : ℝ}
    (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4)
    (hη2 : η < 1 / 2) {y : Y} (hy : y ∉ c '' Metric.ball 0 1) :
    chartPush c η y ∉ c '' Metric.ball 0 (1 + η) :=
  DifferentialGeometry.Topology.Manifold.chartPush_not_mem (n := 2) hc hB hη hηB hη2 hy

theorem exists_chartPush_eq (hc : Metric.closedBall 0 2 ⊆ c.source) {η : ℝ} (hη : 0 ≤ η)
    {y : Y} (hy : y ∉ c '' Metric.ball 0 (1 + η)) :
    ∃ y', y' ∉ c '' Metric.ball 0 1 ∧ chartPush c η y' = y :=
  DifferentialGeometry.Topology.Manifold.exists_chartPush_eq (n := 2) hc hη hy

end ChartPush

def pushAffine (a b : ℝ) (hb : b ≠ 0) : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toFun t := a + b * t
  invFun t := (t - a) / b
  left_inv t := by
    change (a + b * t - a) / b = t
    field_simp
    ring
  right_inv t := by
    change a + b * ((t - a) / b) = t
    field_simp
    ring
  contMDiff_toFun := (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  contMDiff_invFun := ((contDiff_id.sub contDiff_const).div_const b).contMDiff

def pushShellRadial (η : ℝ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 + η * (p.2 : ℝ)) • (p.1 : EuclideanSpace ℝ (Fin 3))

theorem norm_pushShellRadial {η : ℝ} (hη : 0 ≤ η)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1) :
    ‖pushShellRadial η p‖ = 1 + η * (p.2 : ℝ) := by
  have h0 : 0 ≤ η * (p.2 : ℝ) := mul_nonneg hη p.2.2.1
  rw [pushShellRadial, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
    norm_eq_of_mem_sphere, mul_one]

theorem pushShellRadial_injective {η : ℝ} (hη : 0 < η) : Injective (pushShellRadial η) := by
  intro p q h
  have hn := congrArg norm h
  rw [norm_pushShellRadial hη.le, norm_pushShellRadial hη.le] at hn
  have ht : (p.2 : ℝ) = q.2 := by
    have : η * (p.2 : ℝ) = η * q.2 := by linarith
    exact mul_left_cancel₀ hη.ne' this
  have hpos : (1 + η * (p.2 : ℝ)) ≠ 0 := by nlinarith [p.2.2.1]
  have hz : (p.1 : EuclideanSpace ℝ (Fin 3)) = q.1 := by
    have h' : (1 + η * (p.2 : ℝ)) • (p.1 : EuclideanSpace ℝ (Fin 3)) =
        (1 + η * (p.2 : ℝ)) • (q.1 : EuclideanSpace ℝ (Fin 3)) := by
      have h1 : pushShellRadial η p = pushShellRadial η q := h
      unfold pushShellRadial at h1
      rw [h1, ht]
    exact smul_right_injective _ hpos h'
  exact Prod.ext (Subtype.ext hz) (Subtype.ext ht)

theorem contMDiff_pushShellRadial (η : ℝ) :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ∞ (pushShellRadial η) := by
  have ht : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1 =>
        1 + η * (p.2 : ℝ)) := by
    have hs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) :=
      contMDiff_subtypeVal_Icc
    have ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 1 + η * t) :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
    exact ha.comp (hs.comp contMDiff_snd)
  exact ht.smul (contMDiff_coe_sphere.comp contMDiff_fst)

theorem mfderiv_pushShellRadial_bijective {η : ℝ} (hη : 0 < η)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) (pushShellRadial η) p) := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ := Prod.map id Subtype.val
  have hs : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) :=
    isSmoothEmbedding_subtypeVal_Icc
  have he : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e :=
    contMDiff_id.prodMap hs.contMDiff
  have hBe : Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e p) := by
    have hBs : Bijective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) p.2) :=
      bijective_mfderiv_of_isImmersionAt (𝓡∂ 1) 𝓘(ℝ, ℝ) _ p.2
        (hs.isImmersion.isImmersionAt p.2) (by simp)
    rw [mfderiv_prodMap mdifferentiableAt_id (hs.contMDiff.mdifferentiable (by simp) _), mfderiv_id]
    exact Function.bijective_id.prodMap hBs
  let R : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) ∞ :=
    (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).prodCongr
      (pushAffine 1 η hη.ne')
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => (R q).2 • ((R q).1 : EuclideanSpace ℝ (Fin 3))
  have hpos : 0 < (R (e p)).2 := by
    change 0 < 1 + η * (p.2 : ℝ)
    nlinarith [p.2.2.1]
  have hg : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ g (e p) :=
    (R.isLocalDiffeomorph (e p)).comp (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_sphere_smul (R (e p)) hpos)
  have hBg : Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) g (e p)) :=
    (hg.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hcomp : pushShellRadial η = g ∘ e := rfl
  rw [hcomp, mfderiv_comp p (hg.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))]
  exact hBg.comp hBe

def pushCollarRadial (η : ℝ) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 + η + η / 4 * q.2) • (q.1 : EuclideanSpace ℝ (Fin 3))

theorem norm_pushCollarRadial {η : ℝ}
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) (hq : 0 ≤ 1 + η + η / 4 * q.2) :
    ‖pushCollarRadial η q‖ = 1 + η + η / 4 * q.2 := by
  rw [pushCollarRadial, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq, norm_eq_of_mem_sphere,
    mul_one]

theorem isLocalDiffeomorphAt_pushCollarRadial {η : ℝ} (hη : 0 < η)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) (hq : 0 < 1 + η + η / 4 * q.2) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (pushCollarRadial η) q := by
  let R : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) ∞ :=
    (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).prodCongr
      (pushAffine (1 + η) (η / 4) (by positivity))
  have hpos : 0 < (R q).2 := hq
  exact (R.isLocalDiffeomorph q).comp (𝓡 3) (EuclideanSpace ℝ (Fin 3))
    (DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_sphere_smul (R q) hpos)

section ChartRadius

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  (c : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) Y ∞)

open Classical in
def chartRadius (y : Y) : ℝ :=
  if y ∈ c '' Metric.ball 0 2 then min ‖c.symm y‖ (3 / 2) else 3 / 2

variable {c}

theorem chartRadius_chart (hc : Metric.closedBall 0 2 ⊆ c.source)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ < 2) : chartRadius c (c v) = min ‖v‖ (3 / 2) := by
  have hvs : v ∈ c.source := hc (mem_closedBall_zero_iff.mpr hv.le)
  have hl : c.symm (c v) = v := c.toPartialEquiv.left_inv hvs
  unfold chartRadius
  rw [ite_eq_left ⟨v, mem_ball_zero_iff.mpr hv, rfl⟩, hl]

theorem chartRadius_le (y : Y) : chartRadius c y ≤ 3 / 2 := by
  unfold chartRadius
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

theorem exists_chart_of_chartRadius_lt (hc : Metric.closedBall 0 2 ⊆ c.source) {y : Y}
    (hy : chartRadius c y < 3 / 2) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ < 3 / 2 ∧ c v = y ∧ chartRadius c y = ‖v‖ := by
  by_cases hin : y ∈ c '' Metric.ball 0 2
  · obtain ⟨v, hv, rfl⟩ := hin
    have hv2 := mem_ball_zero_iff.mp hv
    rw [chartRadius_chart hc hv2] at hy ⊢
    have hv32 : ‖v‖ < 3 / 2 := by
      by_contra h
      rw [min_eq_right (not_lt.mp h)] at hy
      exact lt_irrefl _ hy
    exact ⟨v, hv32, rfl, min_eq_left hv32.le⟩
  · unfold chartRadius at hy
    rw [ite_eq_right hin] at hy
    exact (lt_irrefl _ hy).elim

theorem continuous_chartRadius [T2Space Y] (hc : Metric.closedBall 0 2 ⊆ c.source) :
    Continuous (chartRadius c) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hin : y ∈ c '' Metric.ball 0 2
  · have hU := isOpen_chart_image_ball hc
    have hev : chartRadius c =ᶠ[𝓝 y] fun y' => min ‖c.symm y'‖ (3 / 2) := by
      filter_upwards [hU.mem_nhds hin] with y' hy'
      unfold chartRadius
      rw [ite_eq_left hy']
    have hyt : y ∈ c.target := by
      obtain ⟨v, hv, rfl⟩ := hin
      exact c.map_source (hc (Metric.ball_subset_closedBall hv))
    have hcs : ContinuousAt c.symm y :=
      c.symm.contMDiffOn.continuousOn.continuousAt (c.open_target.mem_nhds hyt)
    have hc' : ContinuousAt (fun y' => min ‖c.symm y'‖ (3 / 2 : ℝ)) y :=
      hcs.norm.min continuousAt_const
    exact hc'.congr_of_eventuallyEq hev
  · have hy32 : y ∉ c '' Metric.closedBall 0 (3 / 2) := fun h =>
      hin (image_mono (Metric.closedBall_subset_ball (by norm_num)) h)
    have hev : chartRadius c =ᶠ[𝓝 y] fun _ => 3 / 2 := by
      filter_upwards [(isClosed_chart_image_closedBall hc (by norm_num)).isOpen_compl.mem_nhds hy32]
        with y' hy'
      by_cases hin' : y' ∈ c '' Metric.ball 0 2
      · obtain ⟨v, hv, rfl⟩ := hin'
        rw [chartRadius_chart hc (mem_ball_zero_iff.mp hv)]
        refine min_eq_right (not_lt.mp fun hlt => hy' ⟨v, ?_, rfl⟩)
        exact mem_closedBall_zero_iff.mpr hlt.le
      · unfold chartRadius
        rw [ite_eq_right hin']
    exact continuousAt_const.congr_of_eventuallyEq hev

end ChartRadius

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
