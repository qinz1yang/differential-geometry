module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryClassify
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryComplete
public import DifferentialGeometry.Geometry.Thurston.Models
public import DifferentialGeometry.Geometry.Thurston.Models.CoordinateMetrics
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldDescentBound
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.MinMax
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryMoves

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert





open ConeShape

section Closed

variable {σ : ConeShape}

theorem isClosed_triangle (hθ : 0 < σ.θ₂) : IsClosed σ.triangle := by
  have h : σ.triangle = {z : ℂ | min (Real.sin σ.θ₁) (Real.sin σ.θ₂) / 4 ≤ z.im} ∩
      ⋂ i, {z | 0 ≤ σ.wallSide i z} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · intro hz
      exact ⟨im_ge_of_mem_triangle hz, hz.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨lt_of_lt_of_le (low_pos hθ) h1, h2⟩
  rw [h]
  exact (isClosed_le continuous_const continuous_im).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (σ.continuous_wallSide i))

theorem isClosed_domain (hθ : 0 < σ.θ₂) : IsClosed σ.domain := by
  have h : σ.domain = σ.triangle ∪ σ.refl 0 ⁻¹' σ.triangle := by
    ext z
    exact σ.mem_domain_iff
  rw [h]
  exact (isClosed_triangle hθ).union ((isClosed_triangle hθ).preimage (show Continuous (σ.refl 0) from Complex.continuous_conj.neg))

theorem abs_re_le_of_mem_domain {z : ℂ} (hz : z ∈ σ.domain) : |z.re| ≤ σ.width := by
  rcases σ.mem_domain_iff.1 hz with h | h
  · have h0 : 0 ≤ z.re := h.2 0
    have h1 : 0 ≤ σ.width - z.re := h.2 1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h0 : 0 ≤ (σ.refl 0 z).re := h.2 0
    have h1 : 0 ≤ σ.width - (σ.refl 0 z).re := h.2 1
    rw [ConeShape.re_refl_zero] at h0 h1
    exact abs_le.2 ⟨by linarith, by linarith⟩

def midSet (σ : ConeShape) (Y : ℝ) : Set ModelCoordinates :=
  zOf ⁻¹' σ.domain ∩ {p | p 1 ≤ Y} ∩ {p | 0 ≤ p 2} ∩ {p | p 2 ≤ 1}

theorem isCompact_midSet (hθ : 0 < σ.θ₂) (Y : ℝ) : IsCompact (midSet σ Y) := by
  have hc (i : Fin 3) : Continuous fun p : ModelCoordinates => p i := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : ModelCoordinates →L[ℝ] ℝ).continuous
  have hclosed : IsClosed (midSet σ Y) :=
    ((((isClosed_domain hθ).preimage contDiff_zOf.continuous).inter
      (isClosed_le (hc 1) continuous_const)).inter (isClosed_le continuous_const (hc 2))).inter
      (isClosed_le (hc 2) continuous_const)
  set L := min (Real.sin σ.θ₁) (Real.sin σ.θ₂) / 4
  have hL : 0 < L := low_pos hθ
  have hbdd : Bornology.IsBounded (midSet σ Y) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨σ.width + |Real.log L| + |Y| + 1, fun p hp => ?_⟩
    obtain ⟨⟨⟨hD, hY⟩, h0⟩, h1⟩ := hp
    replace hD : zOf p ∈ σ.domain := hD
    replace hY : p 1 ≤ Y := hY
    replace h0 : 0 ≤ p 2 := h0
    replace h1 : p 2 ≤ 1 := h1
    have e0 : |p 0| ≤ σ.width := by
      have := abs_re_le_of_mem_domain hD
      rwa [re_zOf] at this
    have hlow : Real.log L ≤ p 1 := by
      have him := im_ge_of_mem_domain hD
      rw [im_zOf] at him
      rw [← Real.log_exp (p 1)]
      exact Real.log_le_log hL him
    have e1 : |p 1| ≤ |Real.log L| + |Y| :=
      abs_le.2 ⟨by linarith [neg_abs_le (Real.log L), abs_nonneg Y],
        by linarith [le_abs_self Y, abs_nonneg (Real.log L)]⟩
    have e2 : |p 2| ≤ 1 := abs_le.2 ⟨by linarith, h1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_modelCoordinates_le_sum_abs_coordinates p]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

end Closed

section Bound

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (m₁ m₂ : Fin d.fillingCount) (hk : d.k = 3)
  (hj : ∀ m : Fin d.fillingCount, (C.port (.inr m)).val ≠ 0)
  (hp : ∀ m : Fin d.fillingCount, 0 < (d.fillingSlope m).1)
  {σ : ConeShape} (D : σ.FoldData)
  (hθ₁ : σ.θ₁ * (FilledPantsGeometryFold.chartNumbers C m₁ m₂).p₁ = Real.pi)
  (hθ₂ : σ.θ₂ * (FilledPantsGeometryFold.chartNumbers C m₁ m₂).p₂ = Real.pi)
  (hc₁ : C.tubeCentre m₁ = ((3 / 2 : ℝ) : ℂ)) (hc₂ : C.tubeCentre m₂ = ((-(3 / 2) : ℝ) : ℂ))

theorem midSet_subset_foldDomain (Y : ℝ) : midSet σ Y ⊆ FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂ :=
  fun _ hq => domain_subset_baseDomain C m₁ m₂ D hθ₁ hθ₂ hq.1.1.1

include hj hp hc₁ hc₂ in
theorem exists_foldRel_unit {y : ModelCoordinates} (hy : y ∈ FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂) :
    ∃ y₀, zOf y₀ ∈ σ.domain ∧ 0 ≤ y₀ 2 ∧ y₀ 2 < 1 ∧
      FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
        (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) y y₀ := by
  obtain ⟨y₁, hy₁, hrel⟩ := exists_foldRel_domain C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hy
  have hrel' := FilledPantsGeometryGenerators.foldRel_moveTrans C m₁ m₂ hk D hθ₁ hθ₂ hrel.mem (-⌊y₁ 2⌋)
  refine ⟨moveTrans ((-⌊y₁ 2⌋ : ℤ) : ℝ) y₁, by rw [zOf_moveTrans]; exact hy₁, ?_, ?_,
    hrel.trans hrel'⟩
  · rw [moveTrans_two]
    push_cast
    linarith [Int.floor_le (y₁ 2)]
  · rw [moveTrans_two]
    push_cast
    linarith [Int.lt_floor_add_one (y₁ 2)]

theorem exhaustFn_comp_eventuallyEq {y y' : ModelCoordinates}
    (h : FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
      (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) y y') :
    ∃ γ : ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (coordinateModelMetric .hyperbolicProduct) γ =
        coordinateModelMetric .hyperbolicProduct ∧ γ y = y' ∧
      (exhaustFn C m₁ m₂ hk D hθ₁ hθ₂ ∘ γ) =ᶠ[𝓝 y] exhaustFn C m₁ m₂ hk D hθ₁ hθ₂ := by
  obtain ⟨γ, hγ, hy, U, hyU, -, -, hid⟩ := h
  refine ⟨γ, hγ, hy, eventually_of_mem (U.isOpen.mem_nhds hyU) fun z hz => ?_⟩
  simp only [Function.comp_apply, exhaustFn]
  rw [hid z hz]

include hj hp hc₁ hc₂ in
theorem exists_bound_fderiv_exhaustFn :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p ∈ FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂, ∀ v : ModelCoordinates,
      |fderiv ℝ (exhaustFn C m₁ m₂ hk D hθ₁ hθ₂) p v| ≤
        K * Real.sqrt (coordinateInner .hyperbolicProduct p v v) := by
  set N := FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂
  set Yt := D.topHeight
  have hYt : 0 < Yt := lt_trans one_pos (one_lt_topHeight D)
  have hθ : 0 < σ.θ₂ := σ.θ₂_pos_of_mul_eq_pi hθ₂
  have hKc := isCompact_midSet hθ (Real.log Yt)
  have hKsub := midSet_subset_foldDomain C m₁ m₂ D hθ₁ hθ₂ (Real.log Yt)
  have hsmooth := contDiffOn_exhaustFn C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂
  have hcont := hsmooth.continuousOn_fderiv_of_isOpen N.isOpen (by simp)
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hcont.mono hKsub)
  set K := max 1 (|B| * (Yt + 1))
  refine ⟨K, le_max_left _ _, fun p hpN v => ?_⟩
  have hdiff : ∀ q ∈ N, DifferentiableAt ℝ (exhaustFn C m₁ m₂ hk D hθ₁ hθ₂) q := fun q hq =>
    (hsmooth.contDiffAt (N.isOpen.mem_nhds hq)).differentiableAt (by simp)
  have hQ : ∀ q w : ModelCoordinates, 0 ≤ Real.sqrt (coordinateInner .hyperbolicProduct q w w) :=
    fun _ _ => Real.sqrt_nonneg _
  have key : ∀ p₀ : ModelCoordinates, zOf p₀ ∈ σ.domain → 0 ≤ p₀ 2 → p₀ 2 ≤ 1 →
      ∀ w : ModelCoordinates, |fderiv ℝ (exhaustFn C m₁ m₂ hk D hθ₁ hθ₂) p₀ w| ≤
        K * Real.sqrt (coordinateInner .hyperbolicProduct p₀ w w) := by
    intro p₀ hD h0 h1 w
    by_cases ha : Yt < Real.exp (p₀ 1)
    · have hev := exhaustFn_eq_cuspInf C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hD ha
      rw [hev.fderiv_eq]
      change |fderiv ℝ (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : ModelCoordinates →L[ℝ] ℝ) p₀ w| ≤ _
      rw [(PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : ModelCoordinates →L[ℝ] ℝ).fderiv]
      exact (abs_one_le_sqrt_coordinateInner p₀ w).trans (le_mul_of_one_le_left (hQ _ _)
        (le_max_left _ _))
    · push Not at ha
      have hmem : p₀ ∈ midSet σ (Real.log Yt) := by
        refine ⟨⟨⟨hD, ?_⟩, h0⟩, h1⟩
        change p₀ 1 ≤ Real.log Yt
        rw [← Real.log_exp (p₀ 1)]
        exact Real.log_le_log (Real.exp_pos _) ha
      have h1' : ‖fderiv ℝ (exhaustFn C m₁ m₂ hk D hθ₁ hθ₂) p₀‖ ≤ |B| :=
        (hB p₀ hmem).trans (le_abs_self _)
      have h2 : |fderiv ℝ (exhaustFn C m₁ m₂ hk D hθ₁ hθ₂) p₀ w| ≤ |B| * ‖w‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ (exhaustFn C m₁ m₂ hk D hθ₁ hθ₂) p₀).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right h1' (norm_nonneg _))
      have h3 := norm_le_mul_sqrt_coordinateInner_of_exp_le hYt.le ha w
      calc |fderiv ℝ (exhaustFn C m₁ m₂ hk D hθ₁ hθ₂) p₀ w| ≤ |B| * ‖w‖ := h2
        _ ≤ |B| * ((Yt + 1) * Real.sqrt (coordinateInner .hyperbolicProduct p₀ w w)) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = (|B| * (Yt + 1)) * Real.sqrt (coordinateInner .hyperbolicProduct p₀ w w) := by ring
        _ ≤ K * Real.sqrt (coordinateInner .hyperbolicProduct p₀ w w) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (hQ _ _)
  obtain ⟨p₀, hD, h0, h1, hrel⟩ := exists_foldRel_unit C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hpN
  have hp₀ : p₀ ∈ N := hrel.mem
  obtain ⟨γ, hγ, hγp, hev⟩ := exhaustFn_comp_eventuallyEq C m₁ m₂ hk D hθ₁ hθ₂ hrel
  have hdγ : DifferentiableAt ℝ γ p :=
    (contMDiff_iff_contDiff.1 γ.contMDiff).differentiable (by simp) p
  have hchain : fderiv ℝ (exhaustFn C m₁ m₂ hk D hθ₁ hθ₂) p v =
      fderiv ℝ (exhaustFn C m₁ m₂ hk D hθ₁ hθ₂) p₀ (fderiv ℝ γ p v) := by
    rw [← hev.fderiv_eq, fderiv_comp p (by rw [hγp]; exact hdiff p₀ hp₀) hdγ, hγp]
    rfl
  have hiso := coordinateInner_fderiv_of_pullbackMetric_eq hγ p v
  rw [hγp] at hiso
  rw [hchain, ← hiso]
  exact key p₀ hD h0 h1.le _

end Bound

section Interior

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (m₁ m₂ : Fin d.fillingCount) (hk : d.k = 3)
  (hj : ∀ m : Fin d.fillingCount, (C.port (.inr m)).val ≠ 0)
  (hp : ∀ m : Fin d.fillingCount, 0 < (d.fillingSlope m).1)
  {σ : ConeShape} (D : σ.FoldData)
  (hθ₁ : σ.θ₁ * (FilledPantsGeometryFold.chartNumbers C m₁ m₂).p₁ = Real.pi)
  (hθ₂ : σ.θ₂ * (FilledPantsGeometryFold.chartNumbers C m₁ m₂).p₂ = Real.pi)
  (hc₁ : C.tubeCentre m₁ = ((3 / 2 : ℝ) : ℂ)) (hc₂ : C.tubeCentre m₂ = ((-(3 / 2) : ℝ) : ℂ))
  (hall : ∀ m, m = m₁ ∨ m = m₂)

include hj hp hθ₁ hθ₂ hc₁ hc₂ hall in
theorem contMDiff_twoConeExhaust :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (twoConeExhaust C hk D) := by
  let _ := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  intro x
  obtain ⟨y, hy, rfl⟩ := FilledPantsGeometryFold.surjective_foldMap C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hall x
  apply (FilledPantsGeometryFold.isLocalDiffeomorphAt_foldMap C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hy).contMDiffAt_of_comp
  exact ((contDiffOn_exhaustFn C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂).contDiffAt
    ((FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂).isOpen.mem_nhds hy)).contMDiffAt

include hj hp hθ₁ hθ₂ hc₁ hc₂ hall in
theorem continuous_twoConeExhaust : Continuous (twoConeExhaust C hk D) := by
  let _ := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  exact (contMDiff_twoConeExhaust C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hall).continuous

include hj hp hc₁ hc₂ in
theorem continuousOn_foldMap :
    ContinuousOn (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂) := by
  let _ := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  intro y hy
  exact (FilledPantsGeometryFold.isLocalDiffeomorphAt_foldMap C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂
    hy).contMDiffAt.continuousAt.continuousWithinAt

include hj hp hθ₁ hθ₂ hc₁ hc₂ hall in
theorem isProperMap_twoConeExhaust : IsProperMap (twoConeExhaust C hk D) := by
  have hcont := continuous_twoConeExhaust C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hall
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hcont, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.bddAbove
  set Y := max R (Real.log D.topHeight)
  have hθ : 0 < σ.θ₂ := σ.θ₂_pos_of_mul_eq_pi hθ₂
  have himg : IsCompact (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ '' midSet σ Y) :=
    (isCompact_midSet hθ Y).image_of_continuousOn
      ((continuousOn_foldMap C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂).mono
        (midSet_subset_foldDomain C m₁ m₂ D hθ₁ hθ₂ Y))
  refine himg.of_isClosed_subset (hK.isClosed.preimage hcont) fun x hx => ?_
  have hxR : twoConeExhaust C hk D x ≤ R := hR hx
  obtain ⟨y, hy, rfl⟩ := FilledPantsGeometryFold.surjective_foldMap C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hall x
  obtain ⟨y₀, hD, h0, h1, hrel⟩ := exists_foldRel_unit C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hy
  refine ⟨y₀, ⟨⟨⟨hD, ?_⟩, h0⟩, h1.le⟩, hrel.map_eq⟩
  change y₀ 1 ≤ Y
  have hval : exhaustFn C m₁ m₂ hk D hθ₁ hθ₂ y₀ ≤ R := by
    unfold exhaustFn
    rw [hrel.map_eq]
    exact hxR
  by_cases ha : D.topHeight < Real.exp (y₀ 1)
  · have hev := (exhaustFn_eq_cuspInf C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hD ha).eq_of_nhds
    rw [hev] at hval
    exact le_max_of_le_left hval
  · push Not at ha
    refine le_max_of_le_right ?_
    rw [← Real.log_exp (y₀ 1)]
    exact Real.log_le_log (Real.exp_pos _) ha

end Interior





end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
