module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksProfiles
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksCharts
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksBallChartApplications
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksOrientation
public import DifferentialGeometry.Topology.Manifold.OrientationDifferentials
public import DifferentialGeometry.Analysis.LinearAlgebra.Determinant.Prod
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NeckQuotient
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleBallVertex
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1EndCoord
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimRimChartBinding
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Analysis.Calculus.SmoothMonotoneInterpolation
public import DifferentialGeometry.Analysis.Calculus.RadialProfileDeriv
public import DifferentialGeometry.Topology.UniformSpace.Tube
public import DifferentialGeometry.Analysis.Normed.LinearMap
public import DifferentialGeometry.Analysis.LinearAlgebra.Basic
public import DifferentialGeometry.Analysis.Calculus.Derivative.Elementary
public import DifferentialGeometry.Analysis.Calculus.Derivative.Bounds
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalDiffeomorph
public import DifferentialGeometry.Analysis.Calculus.NormalDerivative
public import DifferentialGeometry.Topology.Manifold.ChartPartialDiffeomorph
public import DifferentialGeometry.Topology.Separation.FiniteCompact
public import DifferentialGeometry.Analysis.LinearAlgebra.Orientation
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

open DifferentialGeometry.Topology.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance] DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ballCharts
attribute [local instance] DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ballSmooth
attribute [local instance] DifferentialGeometry.Topology.ThreeManifold.GraphManifold.diskCharts
attribute [local instance] DifferentialGeometry.Topology.ThreeManifold.GraphManifold.diskSmooth

local instance : ChartedSpace (EuclideanHalfSpace (1 + 1)) (ClosedCell (1 + 1)) :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2))

local instance : IsManifold (𝓡∂ (1 + 1)) ∞ (ClosedCell (1 + 1)) :=
  inferInstanceAs (IsManifold (𝓡∂ 2) ∞ (ClosedCell 2))

local instance iccCharts : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Icc (0 : ℝ) 1) :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1))

def handleDiskMap (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (P : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  A (P (‖z‖ ^ 2) • z)

section HandleDisk

variable (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) {P : ℝ → ℝ}
  (hP : ContDiff ℝ ∞ P) (hP1 : P 1 = 1) (hPpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P s)
  (hPmono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P (r ^ 2)) r)

include hP in
private theorem contDiff_handleDiskMap : ContDiff ℝ ∞ (handleDiskMap A P) :=
  A.toContinuousLinearEquiv.contDiff.comp (contDiff_radialMap hP)

include hP hPmono in
private theorem strictMonoOn_handleRadius :
    StrictMonoOn (fun r : ℝ => r * P (r ^ 2)) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    ((continuous_id.mul (hP.continuous.comp (continuous_pow 2))).continuousOn)
  intro r hr
  rw [interior_Icc] at hr
  exact hPmono r hr.1.le hr.2.le

include hPpos in
private theorem norm_handleDiskMap {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ≤ 1) :
    ‖handleDiskMap A P z‖ = ‖z‖ * P (‖z‖ ^ 2) := by
  have hpos : 0 < P (‖z‖ ^ 2) := hPpos _ (by positivity) (by nlinarith [norm_nonneg z])
  rw [handleDiskMap, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg hpos.le,
    mul_comm]

include hP hP1 hPpos hPmono in
private theorem norm_handleDiskMap_lt_one {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ < 1) :
    ‖handleDiskMap A P z‖ < 1 := by
  rw [norm_handleDiskMap A hPpos hz.le]
  have := strictMonoOn_handleRadius hP hPmono ⟨norm_nonneg z, hz.le⟩ ⟨zero_le_one, le_rfl⟩ hz
  simp only [one_pow, hP1, mul_one] at this
  exact this

include hP hP1 hPpos hPmono in
private theorem norm_handleDiskMap_le_one {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ≤ 1) :
    ‖handleDiskMap A P z‖ ≤ 1 := by
  rcases eq_or_lt_of_le hz with h | h
  · rw [norm_handleDiskMap A hPpos hz, h, one_pow, hP1, mul_one]
  · exact (norm_handleDiskMap_lt_one A hP hP1 hPpos hPmono h).le

include hP hPpos hPmono in
private theorem handleDiskMap_injOn : InjOn (handleDiskMap A P) (Metric.closedBall 0 1) := by
  intro z hz z' hz' h
  apply radialMap_injOn (φ := P) (R := 1)
    (fun r hr0 hr1 => hPpos _ (by positivity) (by nlinarith))
    (strictMonoOn_handleRadius hP hPmono) hz hz'
  exact A.injective h

include hP hPpos hPmono in
private theorem bijective_fderiv_handleDiskMap {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ≤ 1) :
    Bijective (fderiv ℝ (handleDiskMap A P) z) := by
  have hrad := bijective_fderiv_radialMap hP (z := z)
    (hPpos _ (by positivity) (by nlinarith [norm_nonneg z])).ne'
    (by
      have := hPmono ‖z‖ (norm_nonneg z) hz
      rw [DifferentialGeometry.Analysis.deriv_mul_comp_sq hP] at this
      exact this.ne')
  have hcomp : handleDiskMap A P = A.toContinuousLinearEquiv ∘ radialMap P := rfl
  rw [hcomp, fderiv_comp z A.toContinuousLinearEquiv.differentiableAt
    ((contDiff_radialMap hP).differentiable (by simp) z), ContinuousLinearEquiv.fderiv]
  exact A.toContinuousLinearEquiv.bijective.comp hrad

private theorem handleDiskMap_eq_of_mul {ρ : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0)
    (h : ‖z‖ * P (‖z‖ ^ 2) = ρ (8 * (‖z‖ - 1))) :
    handleDiskMap A P z = (ρ (8 * (‖z‖ - 1)) / ‖z‖) • A z := by
  rw [handleDiskMap, map_smul, ← h]
  congr 1
  field_simp [norm_ne_zero_iff.mpr hz]

end HandleDisk

private theorem neckRounding_compress_nonpos_iff {f g : ℝ → ℝ} (hf : StrictMono f)
    (hg : StrictMono g)
    (hf0 : ∀ x ∈ Icc (0 : ℝ) (3 / 4), f x = x) (hg0 : ∀ y ∈ Icc (0 : ℝ) (3 / 4), g y = y)
    {q : EuclideanSpace ℝ (Fin 2) × ℝ} :
    standardRimRounding (f (8 * (‖q.1‖ - 1)), g (8 * q.2)) ≤ 0 ↔
      neckRounding (1 / 8) q ≤ 0 := by
  rw [standardRimRounding_comp_nonpos_iff hf hg hf0 hg0, neckRounding]
  have h1 : (‖q.1‖ - 1) / (1 / 8 : ℝ) = 8 * (‖q.1‖ - 1) := by ring
  have h2 : q.2 / (1 / 8 : ℝ) = 8 * q.2 := by ring
  rw [h1, h2]

def collarDomain (η : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {q | ‖q.1‖ < 15 / 16 ∧ |q.2| < η}

theorem mem_collarDomain {η : ℝ} {q : EuclideanSpace ℝ (Fin 2) × ℝ} :
    q ∈ collarDomain η ↔ ‖q.1‖ < 15 / 16 ∧ |q.2| < η :=
  Iff.rfl

private theorem diskClamp_coe (w : ClosedCell 2) : diskClamp (w : EuclideanSpace ℝ (Fin 2)) = w :=
  Subtype.ext (diskClamp_val w.2)

private theorem contMDiffAt_diskClamp {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ < 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ diskClamp w := by
  have hev : (fun v => (diskClamp v : EuclideanSpace ℝ (Fin 2))) =ᶠ[𝓝 w] id := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with v hv
    exact diskClamp_val (le_of_lt hv)
  have hi := (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion
    1).isImmersion.isImmersionAt (diskClamp w)
  refine (ContMDiffAt.iff_comp_isImmersionAt hi).mpr ⟨?_, ?_⟩
  · exact Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
      (continuousAt_id.congr hev.symm)
  · exact contMDiffAt_id.congr_of_eventuallyEq hev

section Collar

variable {W : CompactCarrier.{u}}

private theorem EdgeHandle.exists_endExtension (H : EdgeHandle W) (b : Bool)
    (Bh : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞)
    (hdisk : H.endDisk b ⊆ Bh.target) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Gt : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ Gt ∧
      (∀ (w : ClosedCell 2) (t : Icc (0 : ℝ) 1), ‖(w : EuclideanSpace ℝ (Fin 2))‖ ≤ R →
        |(t : ℝ) - (iccEnd b : ℝ)| < δ →
        H.map (w, t) ∈ Bh.target ∧
          Gt ((w : EuclideanSpace ℝ (Fin 2)), (t : ℝ)) = Bh.symm (H.map (w, t))) ∧
      ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ R →
        Bijective (fderiv ℝ Gt (w, (iccEnd b : ℝ))) := by
  set r₁ : ℝ := (2 * R + 1) / 3 with hr₁def
  set r₂ : ℝ := (R + 2) / 3 with hr₂def
  have hr₁ : R < r₁ := by rw [hr₁def]; linarith
  have hr₁₂ : r₁ < r₂ := by rw [hr₁def, hr₂def]; linarith
  have hr₂ : r₂ < 1 := by rw [hr₂def]; linarith
  have hr₁0 : 0 < r₁ := by rw [hr₁def]; linarith
  let Φ : EuclideanSpace ℝ (Fin 2) × Icc (0 : ℝ) 1 → W.Carrier := fun p => H.map (diskClamp p.1, p.2)
  have hΦc : ContinuousOn Φ {p | ‖p.1‖ < 1} := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    exact H.smooth.continuous.continuousAt.comp
      ((((contMDiffAt_diskClamp hp).continuousAt).comp continuousAt_fst).prodMk continuousAt_snd)
  let O : Set (EuclideanSpace ℝ (Fin 2) × Icc (0 : ℝ) 1) := {p | ‖p.1‖ < 1} ∩ Φ ⁻¹' Bh.target
  have hO : IsOpen O := hΦc.isOpen_inter_preimage
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const) Bh.open_target
  let K : Set (EuclideanSpace ℝ (Fin 2) × Icc (0 : ℝ) 1) := Metric.closedBall 0 r₂ ×ˢ {iccEnd b}
  have hK : IsCompact K := (isCompact_closedBall 0 r₂).prod isCompact_singleton
  have hKO : K ⊆ O := by
    rintro ⟨w, t⟩ ⟨hw, ht⟩
    rw [mem_singleton_iff] at ht
    subst ht
    exact ⟨lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) hr₂, hdisk ⟨diskClamp w, rfl⟩⟩
  obtain ⟨ε, hε, hεO⟩ := hK.exists_cthickening_subset_open hO hKO
  have hnear : ∀ (w : EuclideanSpace ℝ (Fin 2)) (t : Icc (0 : ℝ) 1), ‖w‖ ≤ r₂ →
      |(t : ℝ) - (iccEnd b : ℝ)| ≤ ε → (w, t) ∈ O := by
    intro w t hw ht
    apply hεO
    apply Metric.mem_cthickening_of_dist_le (w, t) (w, iccEnd b) ε K
      ⟨mem_closedBall_zero_iff.mpr hw, rfl⟩
    rw [Prod.dist_eq, dist_self, Subtype.dist_eq, Real.dist_eq]
    exact max_le hε.le ht
  let μ₁ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨r₁, r₂, hr₁0, hr₁₂⟩
  let μ₂ : ContDiffBump ((iccEnd b : ℝ)) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let g : EuclideanSpace ℝ (Fin 2) × Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun p => (μ₁ p.1 * μ₂ (p.2 : ℝ)) • Bh.symm (Φ p)
  have hgsupp : tsupport g ⊆ {p | ‖p.1‖ ≤ r₂ ∧ |(p.2 : ℝ) - (iccEnd b : ℝ)| ≤ ε} := by
    apply closure_minimal
    · intro p hp
      have hp' : μ₁ p.1 * μ₂ (p.2 : ℝ) ≠ 0 := left_ne_zero_of_smul hp
      have h1 : p.1 ∈ Function.support μ₁ := left_ne_zero_of_mul hp'
      have h2 : (p.2 : ℝ) ∈ Function.support μ₂ := right_ne_zero_of_mul hp'
      rw [μ₁.support_eq, mem_ball_zero_iff] at h1
      rw [μ₂.support_eq, Metric.mem_ball, Real.dist_eq] at h2
      exact ⟨h1.le, h2.le⟩
    · exact (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
        (isClosed_le (continuous_abs.comp ((continuous_subtype_val.comp continuous_snd).sub
          continuous_const)) continuous_const)
  have hg : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) (𝓡 3) ∞ g := by
    apply contMDiff_of_tsupport
    intro p hp
    obtain ⟨hp1, hp2⟩ := hgsupp hp
    have hpO : p ∈ O := hnear p.1 p.2 hp1 hp2
    have hcl : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × Icc (0 : ℝ) 1 => μ₁ p.1 * μ₂ (p.2 : ℝ)) p :=
      ((μ₁.contDiff.contMDiff.comp contMDiff_fst).mul
        (μ₂.contDiff.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_snd))).contMDiffAt
    have hΦ : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) W.model ∞ Φ p :=
      H.smooth.contMDiffAt.comp p
        (((contMDiffAt_diskClamp hpO.1).comp p contMDiffAt_fst).prodMk contMDiffAt_snd)
    have hB : ContMDiffAt W.model (𝓡 3) ∞ Bh.symm (Φ p) :=
      Bh.symm.contMDiffOn.contMDiffAt (Bh.open_target.mem_nhds hpO.2)
    exact hcl.smul (hB.comp p hΦ)
  have hf : IsSmoothEmbedding (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
      (Prod.map (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact IsSmoothEmbedding.id.prodMap isSmoothEmbedding_subtypeVal_Icc
  have himg : IsClosed ((Prod.map (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) '' univ) := by
    rw [image_univ, range_prodMap, range_id, Subtype.range_coe]
    exact isClosed_univ.prod isClosed_Icc
  obtain ⟨Gt, hGt, hGtf⟩ :=
    hf.exists_contDiff_extension_prod_halfspace_of_isClosed_image (d := 0) hg himg
  have hval : ∀ (w : EuclideanSpace ℝ (Fin 2)) (t : Icc (0 : ℝ) 1), ‖w‖ ≤ r₁ →
      |(t : ℝ) - (iccEnd b : ℝ)| ≤ ε / 2 → Gt (w, (t : ℝ)) = Bh.symm (Φ (w, t)) := by
    intro w t hw ht
    have h1 : Gt (w, (t : ℝ)) = g (w, t) := hGtf (mem_univ (w, t))
    have hμ1 : μ₁ w = 1 := μ₁.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hw)
    have hμ2 : μ₂ (t : ℝ) = 1 :=
      μ₂.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact ht)
    rw [h1]
    change (μ₁ w * μ₂ (t : ℝ)) • Bh.symm (Φ (w, t)) = Bh.symm (Φ (w, t))
    rw [hμ1, hμ2, mul_one, one_smul]
  refine ⟨ε / 2, half_pos hε, Gt, hGt, ?_, ?_⟩
  · intro w t hw ht
    have hΦw : Φ ((w : EuclideanSpace ℝ (Fin 2)), t) = H.map (w, t) := by
      change H.map (diskClamp (w : EuclideanSpace ℝ (Fin 2)), t) = H.map (w, t)
      rw [diskClamp_coe]
    have hwO := hnear w t (hw.trans (hr₁.le.trans hr₁₂.le))
      (ht.le.trans (half_le_self hε.le))
    refine ⟨hΦw ▸ hwO.2, ?_⟩
    rw [hval w t (hw.trans hr₁.le) ht.le, hΦw]
  · intro w hw
    have hwc : ‖w‖ ≤ 1 := by linarith
    let x₀ : ClosedCell 2 × Icc (0 : ℝ) 1 := (diskClamp w, iccEnd b)
    let ι : ClosedCell 2 × Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) × ℝ :=
      Prod.map Subtype.val Subtype.val
    have hι : IsSmoothEmbedding ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ ι := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion
        1).prodMap (isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1))
    have hιb : Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ι x₀) :=
      DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt _ _ ι x₀
        (hι.isImmersion.isImmersionAt x₀) (by simp)
    have hι0 : ι x₀ = (w, (iccEnd b : ℝ)) := by
      change ((diskClamp w : EuclideanSpace ℝ (Fin 2)), (iccEnd b : ℝ)) = (w, (iccEnd b : ℝ))
      rw [diskClamp_val hwc]
    have hev : (Gt ∘ ι) =ᶠ[𝓝 x₀] (Bh.symm ∘ H.map) := by
      have hc : ContinuousAt (fun x : ClosedCell 2 × Icc (0 : ℝ) 1 =>
          (‖(x.1 : EuclideanSpace ℝ (Fin 2))‖, |(x.2 : ℝ) - (iccEnd b : ℝ)|)) x₀ := by
        fun_prop
      have hlt : (‖(x₀.1 : EuclideanSpace ℝ (Fin 2))‖, |(x₀.2 : ℝ) - (iccEnd b : ℝ)|) ∈
          Iio r₁ ×ˢ Iio (ε / 2) := by
        refine ⟨?_, ?_⟩
        · change ‖((diskClamp w : ClosedCell 2) : EuclideanSpace ℝ (Fin 2))‖ < r₁
          rw [diskClamp_val hwc]
          exact lt_of_le_of_lt hw hr₁
        · change |(iccEnd b : ℝ) - (iccEnd b : ℝ)| < ε / 2
          rw [sub_self, abs_zero]
          exact half_pos hε
      filter_upwards [hc.preimage_mem_nhds ((isOpen_Iio.prod isOpen_Iio).mem_nhds hlt)] with x hx
      have h := hval (x.1 : EuclideanSpace ℝ (Fin 2)) x.2 hx.1.le hx.2.le
      change Gt ((x.1 : EuclideanSpace ℝ (Fin 2)), (x.2 : ℝ)) = Bh.symm (H.map x)
      rw [h]
      change Bh.symm (H.map (diskClamp (x.1 : EuclideanSpace ℝ (Fin 2)), x.2)) = Bh.symm (H.map x)
      rw [diskClamp_coe]
    have hx0 : H.map x₀ ∈ Bh.target := hdisk ⟨diskClamp w, rfl⟩
    have hBd : MDifferentiableAt W.model (𝓡 3) Bh.symm (H.map x₀) :=
      Bh.symm.mdifferentiableAt (by simp) hx0
    have hHd : MDifferentiableAt ((𝓡∂ 2).prod (𝓡∂ 1)) W.model H.map x₀ :=
      H.smooth.mdifferentiableAt (by simp)
    have hBb : Bijective (mfderiv W.model (𝓡 3) Bh.symm (H.map x₀)) :=
      ((Bh.symm.isLocalDiffeomorphAt W.model (𝓡 3) ∞ hx0).mfderivToContinuousLinearEquiv (by simp)).bijective
    have hGd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 3) Gt (ι x₀) :=
      (hGt.differentiable (by simp) (ι x₀)).mdifferentiableAt
    have hιd : MDifferentiableAt ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ι x₀ :=
      hι.isImmersion.contMDiff.mdifferentiableAt (by simp)
    have hall : Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) (Gt ∘ ι) x₀) := by
      rw [hev.mfderiv_eq, mfderiv_comp x₀ hBd hHd]
      exact hBb.comp (H.mfderiv_bijective x₀)
    rw [mfderiv_comp x₀ hGd hιd, mfderiv_eq_fderiv] at hall
    rw [← hι0]
    exact (Function.Bijective.of_comp_iff _ hιb).mp hall

private theorem endCoord_mem_Ioo_of_mem (b : Bool) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    endCoord b x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hx
  cases b
  · simp only [endCoord, Bool.false_eq_true, ite_false]
    exact ⟨h0, h1⟩
  · simp only [endCoord, ite_true]
    constructor <;> linarith

private theorem strictMonoOn_Ico_master {σ : ℝ → ℝ} {a : ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσd : ∀ y ∈ Ico 0 a, 0 < deriv σ y) : StrictMonoOn σ (Ico 0 a) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 a) hσ.continuous.continuousOn
    (fun x hx => hσd x (interior_subset hx))

private def collarWeight (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition ((‖z‖ ^ 2 - (235 / 256) ^ 2) / ((59 / 64) ^ 2 - (235 / 256) ^ 2))

private theorem contDiff_collarWeight : ContDiff ℝ ∞ collarWeight :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

private theorem collarWeight_eq_zero {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ≤ 235 / 256) :
    collarWeight z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  have := norm_nonneg z
  nlinarith

private theorem collarWeight_eq_one {z : EuclideanSpace ℝ (Fin 2)} (hz : 59 / 64 ≤ ‖z‖) :
    collarWeight z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

private def collarBlend (Γ Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Γ q + collarWeight q.1 • (Ψ q - Γ q)

private theorem collarBlend_of_eq {Γ Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 2) × ℝ} (h : Ψ q = Γ q) : collarBlend Γ Ψ q = Γ q := by
  rw [collarBlend, h, sub_self, smul_zero, add_zero]

private theorem collarBlend_of_le {Γ Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 2) × ℝ} (h : ‖q.1‖ ≤ 235 / 256) : collarBlend Γ Ψ q = Γ q := by
  rw [collarBlend, collarWeight_eq_zero h, zero_smul, add_zero]

private theorem collarBlend_of_ge {Γ Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 2) × ℝ} (h : 59 / 64 ≤ ‖q.1‖) : collarBlend Γ Ψ q = Ψ q := by
  rw [collarBlend, collarWeight_eq_one h, one_smul, add_sub_cancel]

private theorem handleDiskMap_eq_rim (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {P ρ : ℝ → ℝ} (hPρ : ∀ r, 1 - 11 / 128 ≤ r → r ≤ 1 → r * P (r ^ 2) = ρ (8 * (r - 1)))
    {z : EuclideanSpace ℝ (Fin 2)} (hz1 : 1 - 11 / 128 ≤ ‖z‖) (hz2 : ‖z‖ ≤ 1) :
    handleDiskMap A P z = ρ (8 * (‖z‖ - 1)) • A (planeOfCircle (planeUnit z)) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz1
    norm_num at hz1
  rw [handleDiskMap_eq_of_mul A hz0 (hPρ _ hz1 hz2), planeOfCircle_planeUnit hz0, map_smul,
    smul_smul, div_eq_mul_inv]

theorem exists_ballSideCollar (H : EdgeHandle W) (b : Bool)
    (χ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model (Circle × (ℝ × ℝ)) W.Carrier ∞)
    (hχsrc : ∀ {p : Circle × (ℝ × ℝ)}, p ∈ χ.source ↔ p.2 ∈ rimBox 2)
    (Bh : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞)
    (hBhsrc : Metric.closedBall 0 1 ⊆ Bh.source)
    (hsphere : ∀ {y}, y ∈ Bh.source → Bh y ∈ H.endDisk b → ‖y‖ = 1)
    (hdisk : H.endDisk b ⊆ Bh '' Metric.closedBall 0 1)
    (hHB : ∀ (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      H.map (w, t) ∈ Bh '' Metric.closedBall 0 1 → (t : ℝ) = 0 ∨ (t : ℝ) = 1)
    {a : ℝ} (ha : 3 / 4 < a) (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {ρ σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ0 : σ 0 = 0) (hσd : ∀ y ∈ Ico 0 a, 0 < deriv σ y)
    (heq : ∀ (θ : Circle) (x y : ℝ) (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      -a < x → x ≤ 0 → 0 ≤ y → y < a →
      (w : EuclideanSpace ℝ (Fin 2)) = ρ x • A (planeOfCircle θ) →
      (t : ℝ) = endCoord b (σ y) → χ (θ, (x, y)) = H.map (w, t))
    {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hP1 : P 1 = 1) (hPpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P s)
    (hPmono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P (r ^ 2)) r)
    (hPρ : ∀ r, 1 - 11 / 128 ≤ r → r ≤ 1 → r * P (r ^ 2) = ρ (8 * (r - 1))) :
    ∃ η : ℝ, 0 < η ∧ ∃ G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ ∞ G (collarDomain η) ∧
      (∀ q ∈ collarDomain η, G q ∈ Bh.source) ∧
      (∀ q ∈ collarDomain η, Bijective (fderiv ℝ G q)) ∧
      (∀ q ∈ collarDomain η, 0 ≤ q.2 → ∀ (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
        (w : EuclideanSpace ℝ (Fin 2)) = handleDiskMap A P q.1 →
        (t : ℝ) = endCoord b (σ q.2) → Bh (G q) = H.map (w, t)) ∧
      (∀ q ∈ collarDomain η, 59 / 64 ≤ ‖q.1‖ →
        Bh (G q) = χ (planeUnit q.1, (8 * (‖q.1‖ - 1), q.2))) ∧
      (∀ q ∈ collarDomain η, q.2 < 0 → ‖G q‖ < 1) := by
  have hBt : H.endDisk b ⊆ Bh.target := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hdisk hy
    exact Bh.map_source (hBhsrc hx)
  have hmono := strictMonoOn_handleRadius hP hPmono
  have hRh1 : 61 / 64 * P ((61 / 64) ^ 2) < 1 := by
    have := hmono ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (show (61 / 64 : ℝ) < 1 by
      norm_num)
    simpa [hP1] using this
  have hRh0 : 0 ≤ 61 / 64 * P ((61 / 64) ^ 2) :=
    mul_nonneg (by norm_num) (hPpos _ (by positivity) (by norm_num)).le
  have hDMR : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ 61 / 64 →
      ‖handleDiskMap A P z‖ ≤ 61 / 64 * P ((61 / 64) ^ 2) := by
    intro z hz
    rw [norm_handleDiskMap A hPpos (hz.trans (by norm_num))]
    exact hmono.monotoneOn ⟨norm_nonneg z, hz.trans (by norm_num)⟩ ⟨by norm_num, by norm_num⟩ hz
  have hDM1 : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ 61 / 64 → ‖handleDiskMap A P z‖ ≤ 1 :=
    fun z hz => (hDMR z hz).trans hRh1.le
  obtain ⟨δ, hδ, Gt, hGt, hGtv, hGtb⟩ := H.exists_endExtension b Bh hBt hRh0 hRh1
  have hσmono : StrictMonoOn σ (Ico 0 a) := strictMonoOn_Ico_master hσ hσd
  obtain ⟨η₀, hη₀, hη₀σ⟩ := Metric.continuousAt_iff.mp (hσ.continuous.continuousAt (x := 0))
    (min δ (1 / 2)) (lt_min hδ (by norm_num))
  set η₁ : ℝ := min η₀ (3 / 4) with hη₁def
  have hη₁ : 0 < η₁ := lt_min hη₀ (by norm_num)
  have hη₁a : η₁ < a := lt_of_le_of_lt (min_le_right _ _) ha
  have hσsmall : ∀ s, 0 ≤ s → s < η₁ → 0 ≤ σ s ∧ σ s < δ ∧ σ s < 1 / 2 := by
    intro s hs0 hs1
    have h1 : dist (σ s) (σ 0) < min δ (1 / 2) := by
      apply hη₀σ
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]
      exact lt_of_lt_of_le hs1 (min_le_left _ _)
    rw [hσ0, Real.dist_eq, sub_zero] at h1
    have h0 : 0 ≤ σ s := by
      rcases eq_or_lt_of_le hs0 with h | h
      · rw [← h, hσ0]
      · have := hσmono ⟨le_rfl, by linarith only [ha]⟩ ⟨hs0, hs1.trans hη₁a⟩ h
        rw [hσ0] at this
        exact this.le
    rw [abs_of_nonneg h0] at h1
    exact ⟨h0, lt_of_lt_of_le h1 (min_le_left _ _), lt_of_lt_of_le h1 (min_le_right _ _)⟩
  have hσpos : ∀ s, 0 < s → s < η₁ → 0 < σ s := by
    intro s hs0 hs1
    have := hσmono ⟨le_rfl, by linarith only [ha]⟩ ⟨hs0.le, hs1.trans hη₁a⟩ hs0
    rwa [hσ0] at this
  let T : ℝ → Icc (0 : ℝ) 1 := fun s => Set.projIcc 0 1 zero_le_one (endCoord b (σ s))
  have hT : ∀ s, 0 ≤ s → s < η₁ → (T s : ℝ) = endCoord b (σ s) := by
    intro s hs0 hs1
    have hmem : endCoord b (σ s) ∈ Icc (0 : ℝ) 1 :=
      Decomposition.endCoord_mem_Icc b ⟨(hσsmall s hs0 hs1).1, by linarith only [(hσsmall s hs0 hs1).2.2]⟩
    change ((Set.projIcc 0 1 zero_le_one (endCoord b (σ s)) : Icc (0 : ℝ) 1) : ℝ) = _
    rw [Set.projIcc_of_mem _ hmem]
  have hT0 : T 0 = iccEnd b := by
    apply Subtype.ext
    rw [hT 0 le_rfl hη₁, hσ0, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.endCoord_zero]
  let Γ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => Gt (handleDiskMap A P q.1, endCoord b (σ q.2))
  have hΓ : ContDiff ℝ ∞ Γ :=
    hGt.comp (((contDiff_handleDiskMap A hP).comp contDiff_fst).prodMk
      ((Decomposition.contDiff_endCoord_comp hσ b).comp contDiff_snd))
  have hΓv : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, ‖q.1‖ ≤ 61 / 64 → 0 ≤ q.2 → q.2 < η₁ →
      H.map (diskClamp (handleDiskMap A P q.1), T q.2) ∈ Bh.target ∧
      Γ q = Bh.symm (H.map (diskClamp (handleDiskMap A P q.1), T q.2)) := by
    intro q hq hs0 hs1
    have h := hGtv (diskClamp (handleDiskMap A P q.1)) (T q.2)
      (by rw [diskClamp_val (hDM1 q.1 hq)]; exact hDMR q.1 hq)
      (by
        rw [hT q.2 hs0 hs1, ← Decomposition.endCoord_zero, Decomposition.endCoord_sub_zero,
          abs_of_nonneg (hσsmall q.2 hs0 hs1).1]
        exact (hσsmall q.2 hs0 hs1).2.1)
    rw [diskClamp_val (hDM1 q.1 hq), hT q.2 hs0 hs1] at h
    exact h
  let κ : EuclideanSpace ℝ (Fin 2) × ℝ → Circle × (ℝ × ℝ) :=
    fun q => (planeUnit q.1, (8 * (‖q.1‖ - 1), q.2))
  let Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => Bh.symm (χ (κ q))
  have hrim : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, 1 - 11 / 128 ≤ ‖q.1‖ → ‖q.1‖ ≤ 61 / 64 →
      0 ≤ q.2 → q.2 < η₁ → χ (κ q) = H.map (diskClamp (handleDiskMap A P q.1), T q.2) := by
    intro q h1 h2 hs0 hs1
    exact heq (planeUnit q.1) (8 * (‖q.1‖ - 1)) q.2 _ _ (by linarith only [ha, h1]) (by linarith only [h2]) hs0
      (hs1.trans hη₁a)
      (by rw [diskClamp_val (hDM1 q.1 h2), handleDiskMap_eq_rim A hPρ h1 (h2.trans (by norm_num))])
      (hT q.2 hs0 hs1)
  have hΓΨ : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, 1 - 11 / 128 ≤ ‖q.1‖ → ‖q.1‖ ≤ 61 / 64 →
      0 ≤ q.2 → q.2 < η₁ → Ψ q = Γ q := by
    intro q h1 h2 hs0 hs1
    change Bh.symm (χ (κ q)) = Γ q
    rw [hrim q h1 h2 hs0 hs1, (hΓv q h2 hs0 hs1).2]
  let A₀ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {q | 233 / 256 < ‖q.1‖ ∧ ‖q.1‖ < 1 ∧ |q.2| < 1}
  have hA₀ : IsOpen A₀ :=
    (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
  have hκ : ∀ q ∈ A₀, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) ∞
      κ q ∧ κ q ∈ χ.source := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := hq
    have hz : q.1 ≠ 0 := norm_pos_iff.mp (by linarith only [h1])
    refine ⟨?_, hχsrc.mpr ⟨?_, ?_⟩⟩
    · exact ((contMDiffOn_planeUnit.contMDiffAt (isOpen_ne.mem_nhds hz)).comp q
        contDiff_fst.contMDiff.contMDiffAt).prodMk ((contDiffAt_const.mul (((contDiffAt_norm ℝ hz).comp q
          contDiffAt_fst).sub contDiffAt_const)).prodMk contDiffAt_snd).contMDiffAt
    · change |8 * (‖q.1‖ - 1)| < 2
      rw [abs_lt]
      constructor <;> linarith only [h1, h2]
    · change |q.2| < 2
      linarith only [h3]
  let UΨ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := A₀ ∩ (fun q => χ (κ q)) ⁻¹' Bh.target
  have hUΨ : IsOpen UΨ := by
    apply ContinuousOn.isOpen_inter_preimage _ hA₀ Bh.open_target
    intro q hq
    exact ((χ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds (hκ q hq).2)).comp q
      (hκ q hq).1).continuousAt.continuousWithinAt
  have hΨ : ∀ q ∈ UΨ, ContDiffAt ℝ ∞ Ψ q := by
    intro q hq
    exact contMDiffAt_iff_contDiffAt.mp
      ((Bh.symm.contMDiffOn.contMDiffAt (Bh.open_target.mem_nhds hq.2)).comp q
        ((χ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds (hκ q hq.1).2)).comp q
          (hκ q hq.1).1))
  let KΨ : Set (EuclideanSpace ℝ (Fin 2)) := {z | 1 - 11 / 128 ≤ ‖z‖ ∧ ‖z‖ ≤ 61 / 64}
  have hKΨ : IsCompact KΨ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (61 / 64)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  have hKΨU : ∀ z ∈ KΨ, (z, (0 : ℝ)) ∈ UΨ := by
    intro z hz
    refine ⟨⟨by linarith only [hz.1], by linarith only [hz.2], by simp⟩, ?_⟩
    change χ (κ (z, 0)) ∈ Bh.target
    rw [hrim (z, 0) hz.1 hz.2 le_rfl hη₁, hT0]
    exact hBt ⟨_, rfl⟩
  obtain ⟨ηΨ, hηΨ, hηΨU⟩ := IsCompact.exists_slab_subset hKΨ hUΨ hKΨU
  set η₃ : ℝ := min η₁ ηΨ with hη₃def
  have hη₃ : 0 < η₃ := lt_min hη₁ hηΨ
  let G := collarBlend Γ Ψ
  let D : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {q | ‖q.1‖ < 61 / 64 ∧ |q.2| < η₃}
  have hD : IsOpen D :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hDη₁ : ∀ q ∈ D, |q.2| < η₁ := fun q hq => lt_of_lt_of_le hq.2 (min_le_left _ _)
  have hDΨ : ∀ q ∈ D, 1 - 11 / 128 ≤ ‖q.1‖ → q ∈ UΨ := by
    intro q hq h1
    exact hηΨU q.1 ⟨h1, hq.1.le⟩ q.2 (lt_of_lt_of_le hq.2 (min_le_right _ _))
  have hGs : ContDiffOn ℝ ∞ G D := by
    intro q hq
    apply ContDiffAt.contDiffWithinAt
    by_cases hq0 : ‖q.1‖ < 235 / 256
    · have hev : G =ᶠ[𝓝 q] Γ := by
        filter_upwards [(isOpen_lt (continuous_norm.comp continuous_fst)
          continuous_const).mem_nhds hq0] with q' hq'
        exact collarBlend_of_le (le_of_lt hq')
      exact hΓ.contDiffAt.congr_of_eventuallyEq hev
    · have hU := hDΨ q hq (by linarith only [hq0])
      exact hΓ.contDiffAt.add ((contDiff_collarWeight.contDiffAt.comp q contDiffAt_fst).smul
        ((hΨ q hU).sub hΓ.contDiffAt))
  have hGΓ : ∀ q ∈ D, 0 ≤ q.2 → G q = Γ q := by
    intro q hq hs0
    have hs1 : q.2 < η₁ := lt_of_le_of_lt (le_abs_self q.2) (hDη₁ q hq)
    by_cases h : ‖q.1‖ ≤ 235 / 256
    · exact collarBlend_of_le h
    · exact collarBlend_of_eq (hΓΨ q (by linarith only [h]) hq.1.le hs0 hs1)
  have hΓb : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ 61 / 64 → Bijective (fderiv ℝ Γ (z, 0)) := by
    intro z hz
    have hφ : HasDerivAt (endCoord b ∘ σ) (if b then -deriv σ 0 else deriv σ 0) 0 :=
      Decomposition.hasDerivAt_endCoord_comp ((hσ.differentiable (by simp)) 0).hasDerivAt b
    have hk : HasFDerivAt (Prod.map (handleDiskMap A P) (endCoord b ∘ σ))
        ((fderiv ℝ (handleDiskMap A P) z).prodMap
          ((1 : ℝ →L[ℝ] ℝ).smulRight (if b then -deriv σ 0 else deriv σ 0))) (z, 0) :=
      HasFDerivAt.prodMap (z, 0)
        (((contDiff_handleDiskMap A hP).differentiable (by simp)) z).hasFDerivAt
        hφ.hasFDerivAt
    have hk0 : Prod.map (handleDiskMap A P) (endCoord b ∘ σ) (z, 0) =
        (handleDiskMap A P z, (iccEnd b : ℝ)) := by
      change (handleDiskMap A P z, endCoord b (σ 0)) = _
      rw [hσ0, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.endCoord_zero]
    have hGtd : HasFDerivAt Gt (fderiv ℝ Gt (handleDiskMap A P z, (iccEnd b : ℝ)))
        (Prod.map (handleDiskMap A P) (endCoord b ∘ σ) (z, 0)) := by
      rw [hk0]
      exact ((hGt.differentiable (by simp)) _).hasFDerivAt
    have hΓd := hGtd.comp (z, 0) hk
    have hΓeq : fderiv ℝ Γ (z, 0) = _ := hΓd.fderiv
    rw [hΓeq]
    have hc : (if b then -deriv σ 0 else deriv σ 0) ≠ 0 := by
      have h := (hσd 0 ⟨le_rfl, by linarith only [ha]⟩).ne'
      cases b <;> simpa using h
    exact (hGtb _ (hDMR z hz)).comp ((Prod.map_bijective).mpr
      ⟨bijective_fderiv_handleDiskMap A hP hPpos hPmono (hz.trans (by norm_num)),
        ContinuousLinearMap.bijective_smulRight_one hc⟩)
  have hGd0 : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ < 61 / 64 →
      fderiv ℝ G (z, 0) = fderiv ℝ Γ (z, 0) := by
    intro z hz
    have hzD : (z, (0 : ℝ)) ∈ D := ⟨hz, by simpa using hη₃⟩
    have hcl : (z, (0 : ℝ)) ∈ closure (interior {q | q ∈ D ∧ 0 ≤ q.2}) := by
      have hsub : D ∩ {q | 0 < q.2} ⊆ interior {q | q ∈ D ∧ 0 ≤ q.2} :=
        interior_maximal (fun q hq => ⟨hq.1, hq.2.le⟩)
          (hD.inter (isOpen_lt continuous_const continuous_snd))
      apply closure_mono hsub
      have h0 : (0 : ℝ) ∈ closure (Ioo 0 η₃) := by
        rw [closure_Ioo hη₃.ne]
        exact ⟨le_rfl, hη₃.le⟩
      apply map_mem_closure (Continuous.prodMk_right z) h0
      intro s hs
      refine ⟨⟨hz, ?_⟩, hs.1⟩
      rw [abs_of_pos hs.1]
      exact hs.2
    exact Set.EqOn.fderiv_eq_of_mem_closure_interior (fun q hq => by exact hGΓ q hq.1 hq.2) hcl
      ((hGs.contDiffAt (hD.mem_nhds hzD)).of_le (by simp)) (hΓ.contDiffAt.of_le (by simp))
  have hGb0 : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ < 61 / 64 → Bijective (fderiv ℝ G (z, 0)) :=
    fun z hz => (hGd0 z hz).symm ▸ hΓb z hz.le
  have hsph : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ < 61 / 64 → ‖G (z, 0)‖ = 1 := by
    intro z hz
    have hzD : (z, (0 : ℝ)) ∈ D := ⟨hz, by simpa using hη₃⟩
    obtain ⟨hy, hΓy⟩ := hΓv (z, 0) hz.le le_rfl hη₁
    rw [hGΓ _ hzD le_rfl, hΓy]
    apply hsphere (Bh.map_target hy)
    rw [Bh.right_inv hy]
    change H.map (diskClamp (handleDiskMap A P z), T 0) ∈ H.endDisk b
    rw [hT0]
    exact ⟨_, rfl⟩
  have hout : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ < 61 / 64 → ∀ s ∈ Ioo 0 η₃,
      1 < ‖G (z, s)‖ := by
    intro z hz s hs
    have hs1 : s < η₁ := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have hzD : (z, s) ∈ D := ⟨hz, by rw [abs_of_pos hs.1]; exact hs.2⟩
    obtain ⟨hy, hΓy⟩ := hΓv (z, s) hz.le hs.1.le hs1
    rw [hGΓ _ hzD hs.1.le, hΓy]
    by_contra hcon
    push Not at hcon
    have hmem : H.map (diskClamp (handleDiskMap A P z), T s) ∈ Bh '' Metric.closedBall 0 1 :=
      ⟨_, mem_closedBall_zero_iff.mpr hcon, Bh.right_inv hy⟩
    have hTs : (T s : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      rw [hT s hs.1.le hs1]
      exact endCoord_mem_Ioo_of_mem b ⟨hσpos s hs.1 hs1, by linarith only [(hσsmall s hs.1.le hs1).2.2]⟩
    rcases hHB _ _ hmem with h | h
    · rw [h] at hTs
      exact lt_irrefl _ hTs.1
    · rw [h] at hTs
      exact lt_irrefl _ hTs.2
  have hinner0 : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ < 61 / 64 →
      0 < inner ℝ (G (z, 0)) (fderiv ℝ G (z, 0) (0, 1)) := by
    intro z hz
    have hzD : (z, (0 : ℝ)) ∈ D := ⟨hz, by simpa using hη₃⟩
    apply DifferentialGeometry.Analysis.inner_fderiv_pos_of_sphere
      ((hGs.contDiffAt (hD.mem_nhds hzD)).differentiableAt (by simp))
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with z' hz'
      exact hsph z' hz'
    · filter_upwards [Ioo_mem_nhdsGT hη₃] with s hs
      exact hout z hz s hs
    · exact (hGb0 z hz).2
  let V : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {q | q ∈ D ∧
    fderiv ℝ G q ∈ range ((↑) : ((EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∧
        0 < inner ℝ (G q) (fderiv ℝ G q (0, 1))}
  have hV : IsOpen V := DifferentialGeometry.Analysis.isOpen_setOf_bijective_fderiv_inner_pos hD hGs
  have hKV : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (15 / 16), (z, (0 : ℝ)) ∈ V := by
    intro z hz
    have hz' : ‖z‖ < 61 / 64 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by norm_num)
    exact ⟨⟨hz', by simpa using hη₃⟩, DifferentialGeometry.Analysis.mem_range_coe_of_bijective (hGb0 z hz'), hinner0 z hz'⟩
  obtain ⟨η, hη, hηV⟩ := IsCompact.exists_slab_subset (isCompact_closedBall _ _) hV hKV
  have hCV : ∀ q ∈ collarDomain η, q ∈ V := by
    intro q hq
    exact hηV q.1 (mem_closedBall_zero_iff.mpr hq.1.le) q.2 hq.2
  have hneg : ∀ q ∈ collarDomain η, q.2 < 0 → ‖G q‖ < 1 := by
    intro q hq hs
    have hz : ‖q.1‖ < 61 / 64 := lt_of_lt_of_le hq.1 (by norm_num)
    have hmem : ∀ s ∈ Ioo (-η) η, (q.1, s) ∈ V := fun s hs' =>
      hηV q.1 (mem_closedBall_zero_iff.mpr hq.1.le) s (abs_lt.mpr hs')
    exact DifferentialGeometry.Analysis.norm_lt_one_of_inner_fderiv_pos
      (fun s hs' => (hGs.contDiffAt (hD.mem_nhds (hmem s hs').1)).differentiableAt (by simp))
      (fun s hs' => (hmem s hs').2.2) (hsph q.1 hz) ⟨(abs_lt.mp hq.2).1, hs⟩
  refine ⟨η, hη, G, hGs.mono (fun q hq => (hCV q hq).1), ?_,
    fun q hq => ContinuousLinearMap.IsInvertible.bijective (hCV q hq).2.1, ?_, ?_, hneg⟩
  · intro q hq
    rcases le_or_gt 0 q.2 with hs | hs
    · have hqD := (hCV q hq).1
      obtain ⟨hy, hΓy⟩ := hΓv q hqD.1.le hs (lt_of_le_of_lt (le_abs_self q.2) (hDη₁ q hqD))
      rw [hGΓ q hqD hs, hΓy]
      exact Bh.map_target hy
    · exact hBhsrc (mem_closedBall_zero_iff.mpr (hneg q hq hs).le)
  · intro q hq hs w t hw ht
    have hqD := (hCV q hq).1
    have hs1 : q.2 < η₁ := lt_of_le_of_lt (le_abs_self q.2) (hDη₁ q hqD)
    obtain ⟨hy, hΓy⟩ := hΓv q hqD.1.le hs hs1
    have hw' : w = diskClamp (handleDiskMap A P q.1) :=
      Subtype.ext (hw.trans (diskClamp_val (hDM1 q.1 hqD.1.le)).symm)
    have ht' : t = T q.2 := Subtype.ext (ht.trans (hT q.2 hs hs1).symm)
    rw [hGΓ q hqD hs, hΓy, hw', ht']
    exact Bh.right_inv hy
  · intro q hq h59
    have hqD := (hCV q hq).1
    have hU := hDΨ q hqD (by linarith only [h59])
    have hGq : G q = Ψ q := collarBlend_of_ge h59
    rw [hGq]
    exact Bh.right_inv hU.2

end Collar

private def handleRead_master (p : EuclideanSpace ℝ (Fin 2) × ℝ) : ClosedCell 2 × Icc (0 : ℝ) 1 :=
  (diskClamp p.1, projIcc (0 : ℝ) 1 zero_le_one p.2)

private theorem contMDiffAt_handleRead_master {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp1 : ‖p.1‖ < 1)
    (hp2 : p.2 ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ((𝓡∂ 2).prod (𝓡∂ 1)) ∞ handleRead_master p :=
  ((contMDiffAt_diskClamp hp1).comp p contDiff_fst.contMDiff.contMDiffAt).prodMk
    ((contMDiffOn_projIcc.contMDiffAt (Icc_mem_nhds hp2.1 hp2.2)).comp p
      contDiff_snd.contMDiff.contMDiffAt)

private theorem handleRead_master_eventuallyEq {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp1 : ‖p.1‖ < 1)
    (hp2 : p.2 ∈ Ioo (0 : ℝ) 1) :
    (Prod.map Subtype.val Subtype.val ∘ handleRead_master :
      EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) =ᶠ[𝓝 p] id := by
  have hU : IsOpen {p : EuclideanSpace ℝ (Fin 2) × ℝ | ‖p.1‖ < 1 ∧ 0 < p.2 ∧ p.2 < 1} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  filter_upwards [hU.mem_nhds ⟨hp1, hp2.1, hp2.2⟩] with x hx
  refine Prod.ext ?_ ?_
  · exact diskClamp_val hx.1.le
  · exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hx.2.1.le, hx.2.2.le⟩)

private theorem bijective_mfderiv_handleRead_master {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp1 : ‖p.1‖ < 1) (hp2 : p.2 ∈ Ioo (0 : ℝ) 1) :
    Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ((𝓡∂ 2).prod (𝓡∂ 1))
      handleRead_master p) := by
  let ι : ClosedCell 2 × Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) × ℝ :=
    Prod.map Subtype.val Subtype.val
  have hι : IsSmoothEmbedding ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ ι := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion 1).prodMap
      (isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1))
  have hιb : Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ι
      (handleRead_master p)) :=
    DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt _ _ ι _
      (hι.isImmersion.isImmersionAt _) (by simp)
  have hchain := mfderiv_comp p (hι.contMDiff.mdifferentiableAt (by simp))
    ((contMDiffAt_handleRead_master hp1 hp2).mdifferentiableAt (by simp))
  rw [(handleRead_master_eventuallyEq hp1 hp2).mfderiv_eq, mfderiv_id] at hchain
  set L := mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ι
    (handleRead_master p) with hL
  set D := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ((𝓡∂ 2).prod (𝓡∂ 1))
    handleRead_master p with hD
  have hLD : ∀ v, L (D v) = v := fun v => by
    have := congrArg (fun T => T v) hchain
    exact this.symm
  refine ⟨fun v v' h => ?_, fun y => ⟨L y, hιb.1 (hLD (L y))⟩⟩
  rw [← hLD v, ← hLD v', h]

private theorem EdgeHandle.isLocalDiffeomorphAt_handleRead_master {W : CompactCarrier.{u}}
    (H : EdgeHandle W) {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp1 : ‖p.1‖ < 1)
    (hp2 : p.2 ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model ∞
      (H.map ∘ handleRead_master) p := by
  have hU : IsOpen {p : EuclideanSpace ℝ (Fin 2) × ℝ | ‖p.1‖ < 1 ∧ 0 < p.2 ∧ p.2 < 1} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  refine isLocalDiffeomorphAt_of_bijective_of_isInteriorPoint hU ⟨hp1, hp2.1, hp2.2⟩ ?_ ?_ ?_
  · intro x hx
    exact (H.smooth.contMDiffAt.comp x
      (contMDiffAt_handleRead_master hx.1 ⟨hx.2.1, hx.2.2⟩)).contMDiffWithinAt
  · rw [mfderiv_comp p (H.smooth.mdifferentiableAt (by simp))
      ((contMDiffAt_handleRead_master hp1 hp2).mdifferentiableAt (by simp))]
    exact (H.mfderiv_bijective _).comp (bijective_mfderiv_handleRead_master hp1 hp2)
  · exact H.interior ⟨_, rfl⟩

private theorem isLocalDiffeomorphAt_handleProfile_master
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) {P σ : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hPpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P s)
    (hPmono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P (r ^ 2)) r)
    (hσ : ContDiff ℝ ∞ σ) (b : Bool) {q : EuclideanSpace ℝ (Fin 2) × ℝ} (hq : ‖q.1‖ ≤ 1)
    (hσq : deriv σ q.2 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
      (Prod.map (handleDiskMap A P) (fun s => endCoord b (σ s))) q := by
  have hc : ContDiff ℝ ∞ (Prod.map (handleDiskMap A P) (fun s => endCoord b (σ s))) :=
    (contDiff_handleDiskMap A hP).prodMap (Decomposition.contDiff_endCoord_comp hσ b)
  apply isLocalDiffeomorphAt_of_contDiffOn_of_bijective isOpen_univ (mem_univ q) hc.contDiffOn
  obtain ⟨c, hc0, hcd⟩ : ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt (fun s => endCoord b (σ s)) c q.2 :=
    ⟨_, by cases b <;> simpa using hσq,
      Decomposition.hasDerivAt_endCoord_comp ((hσ.differentiable (by simp)) q.2).hasDerivAt b⟩
  have h1 : HasFDerivAt (handleDiskMap A P) (fderiv ℝ (handleDiskMap A P) q.1) q.1 :=
    ((contDiff_handleDiskMap A hP).differentiable (by simp) q.1).hasFDerivAt
  have hD := h1.prodMap q hcd.hasFDerivAt
  rw [hD.fderiv]
  exact (Prod.map_bijective (f := ⇑(fderiv ℝ (handleDiskMap A P) q.1))
    (g := ⇑((1 : ℝ →L[ℝ] ℝ).smulRight c))).mpr
      ⟨bijective_fderiv_handleDiskMap A hP hPpos hPmono hq, ContinuousLinearMap.bijective_smulRight_one hc0⟩

private theorem isLocalDiffeomorphAt_rimForm_master {W : CompactCarrier.{u}}
    (χ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model (Circle × (ℝ × ℝ)) W.Carrier ∞)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∀ x, 0 < deriv f x)
    {q : EuclideanSpace ℝ (Fin 2) × ℝ} (hq : q.1 ≠ 0)
    (hχ : (planeUnit q.1, (f (8 * (‖q.1‖ - 1)), q.2)) ∈ χ.source) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model ∞
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => χ (planeUnit q.1, (f (8 * (‖q.1‖ - 1)), q.2)))
      q :=
  ((planePolar.isLocalDiffeomorphAt _ _ _ hq).comp
    _ _ (isLocalDiffeomorphAt_rimCoord hf hfd _)).comp _ _ (χ.isLocalDiffeomorphAt _ _ _ hχ)

private theorem isLocalDiffeomorphAt_ballForm_master {W : CompactCarrier.{u}}
    (Bh : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞) {η : ℝ}
    {G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiffOn ℝ ∞ G (collarDomain η)) (hGsrc : ∀ q ∈ collarDomain η, G q ∈ Bh.source)
    (hGd : ∀ q ∈ collarDomain η, Bijective (fderiv ℝ G q)) {q : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hq : q ∈ collarDomain η) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model ∞ (Bh ∘ G) q :=
  (isLocalDiffeomorphAt_of_contDiffOn_of_bijective ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)) hq hG
    (hGd q hq)).comp _ _ (Bh.isLocalDiffeomorphAt _ _ _ (hGsrc q hq))

private theorem endCoord_injective_master (b : Bool) : Injective (endCoord b) := by
  intro x y h
  cases b
  · exact h
  · have h' : 1 - x = 1 - y := h
    linarith

def masterMap {W : CompactCarrier.{u}}
    (χ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model (Circle × (ℝ × ℝ)) W.Carrier ∞)
    (H : EdgeHandle W) (b : Bool)
    (Bh : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞)
    (G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3))
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (P σ f : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) : W.Carrier :=
  if 59 / 64 < ‖q.1‖ then χ (planeUnit q.1, (f (8 * (‖q.1‖ - 1)), q.2))
  else if 0 < q.2 then
    H.map (diskClamp (handleDiskMap A P q.1), Set.projIcc 0 1 zero_le_one (endCoord b (σ q.2)))
  else Bh (G q)

def masterDomain (η Y : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {q | ‖q.1‖ < 1 + 9 / 32 ∧ -η < q.2 ∧ q.2 < Y}

section MasterMap

variable {W : CompactCarrier.{u}}
  (χ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model (Circle × (ℝ × ℝ)) W.Carrier ∞)
  (H : EdgeHandle W) (b : Bool)
  (Bh : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞)
  (G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3))
  (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (P σ f : ℝ → ℝ)
  {q : EuclideanSpace ℝ (Fin 2) × ℝ}

private theorem masterMap_of_lt (hq : 59 / 64 < ‖q.1‖) :
    masterMap χ H b Bh G A P σ f q = χ (planeUnit q.1, (f (8 * (‖q.1‖ - 1)), q.2)) := by
  rw [masterMap, ite_eq_left hq]

private theorem masterMap_of_pos (hq : ‖q.1‖ ≤ 59 / 64) (hs : 0 < q.2) :
    masterMap χ H b Bh G A P σ f q = H.map (diskClamp (handleDiskMap A P q.1),
      Set.projIcc 0 1 zero_le_one (endCoord b (σ q.2))) := by
  rw [masterMap, ite_eq_right (not_lt.mpr hq), ite_eq_left hs]

private theorem masterMap_of_nonpos (hq : ‖q.1‖ ≤ 59 / 64) (hs : q.2 ≤ 0) :
    masterMap χ H b Bh G A P σ f q = Bh (G q) := by
  rw [masterMap, ite_eq_right (not_lt.mpr hq), ite_eq_right (not_lt.mpr hs)]

end MasterMap

private theorem BallHandleCycle.rimForm_eq_handle_master {W : CompactCarrier.{u}}
    (C : BallHandleCycle W)
    (k : Fin C.len) (b : Bool) {a : ℝ} (ha : 3 / 4 < a)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) {ρ σ : ℝ → ℝ}
    (heq : ∀ (θ : Circle) (x y : ℝ) (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      -a < x → x ≤ 0 → 0 ≤ y → y < a →
      (w : EuclideanSpace ℝ (Fin 2)) = ρ x • A (planeOfCircle θ) →
      (t : ℝ) = endCoord b (σ y) → C.rimChart k b (θ, (x, y)) = (C.handle k).map (w, t))
    {P : ℝ → ℝ} (hPρ : ∀ r, 1 - 11 / 128 ≤ r → r ≤ 1 → r * P (r ^ 2) = ρ (8 * (r - 1)))
    {z : EuclideanSpace ℝ (Fin 2)} (hz1 : 1 - 11 / 128 ≤ ‖z‖) (hz2 : ‖z‖ ≤ 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hsa : s < a) (w : ClosedCell 2) (t : Icc (0 : ℝ) 1)
    (hw : (w : EuclideanSpace ℝ (Fin 2)) = handleDiskMap A P z)
    (ht : (t : ℝ) = endCoord b (σ s)) :
    C.rimChart k b (planeUnit z, (8 * (‖z‖ - 1), s)) = (C.handle k).map (w, t) := by
  apply heq (planeUnit z) (8 * (‖z‖ - 1)) s w t (by linarith) (by linarith) hs0 hsa _ ht
  rw [hw, handleDiskMap_eq_rim A hPρ hz1 hz2]

private theorem BallHandleCycle.masterMap_eq_handle {W : CompactCarrier.{u}} (C : BallHandleCycle W)
    (k : Fin C.len) (b : Bool) {a : ℝ} (ha : 3 / 4 < a)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {ρ σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ0 : σ 0 = 0) (hσd : ∀ y ∈ Ico 0 a, 0 < deriv σ y)
    (hσ1 : ∀ y ∈ Ico 0 a, σ y < 1)
    (heq : ∀ (θ : Circle) (x y : ℝ) (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      -a < x → x ≤ 0 → 0 ≤ y → y < a →
      (w : EuclideanSpace ℝ (Fin 2)) = ρ x • A (planeOfCircle θ) →
      (t : ℝ) = endCoord b (σ y) → C.rimChart k b (θ, (x, y)) = (C.handle k).map (w, t))
    {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hP1 : P 1 = 1) (hPpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P s)
    (hPmono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P (r ^ 2)) r)
    (hPρ : ∀ r, 1 - 11 / 128 ≤ r → r ≤ 1 → r * P (r ^ 2) = ρ (8 * (r - 1)))
    {f : ℝ → ℝ} (hfid : ∀ x ∈ Icc (-3 / 4 : ℝ) (3 / 4), f x = x)
    (Bh : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞)
    {η : ℝ} (hη : 0 < η) (G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3))
    (hGH : ∀ q ∈ collarDomain η, 0 ≤ q.2 → ∀ (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      (w : EuclideanSpace ℝ (Fin 2)) = handleDiskMap A P q.1 →
      (t : ℝ) = endCoord b (σ q.2) → Bh (G q) = (C.handle k).map (w, t))
    {q : EuclideanSpace ℝ (Fin 2) × ℝ} (hq0 : 0 ≤ q.2) (hqa : q.2 < a) (hq1 : ‖q.1‖ ≤ 1)
    (w : ClosedCell 2) (t : Icc (0 : ℝ) 1)
    (hw : (w : EuclideanSpace ℝ (Fin 2)) = handleDiskMap A P q.1)
    (ht : (t : ℝ) = endCoord b (σ q.2)) :
    masterMap (C.rimChart k b) (C.handle k) b Bh G A P σ f q = (C.handle k).map (w, t) := by
  by_cases hz : 59 / 64 < ‖q.1‖
  · rw [masterMap_of_lt _ _ _ _ _ _ _ _ _ hz, hfid _ ⟨by linarith, by linarith⟩]
    exact C.rimForm_eq_handle_master k b ha A heq hPρ (by linarith) hq1 hq0 hqa w t hw ht
  · have hz' : ‖q.1‖ ≤ 59 / 64 := not_lt.mp hz
    rcases lt_or_eq_of_le hq0 with hs | hs
    · rw [masterMap_of_pos _ _ _ _ _ _ _ _ _ hz' hs]
      have hσs : σ q.2 ∈ Ico (0 : ℝ) 1 :=
        ⟨DifferentialGeometry.Analysis.nonneg_of_deriv_pos_Ico hσ hσ0 hσd ⟨hq0, hqa⟩, hσ1 q.2 ⟨hq0, hqa⟩⟩
      congr 1
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · rw [diskClamp_val (norm_handleDiskMap_le_one A hP hP1 hPpos hPmono hq1), hw]
      · exact (congrArg Subtype.val (projIcc_of_mem zero_le_one
          (endCoord_mem_Icc b hσs.1 hσs.2.le))).trans ht.symm
    · rw [masterMap_of_nonpos _ _ _ _ _ _ _ _ _ hz' hs.symm.le]
      refine hGH q ⟨by linarith, ?_⟩ hq0 w t hw ht
      rw [← hs, abs_zero]
      exact hη

private theorem BallHandleCycle.masterMap_eq_ballForm {W : CompactCarrier.{u}}
    (C : BallHandleCycle W)
    (k : Fin C.len) (b : Bool) {a : ℝ}
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ0 : σ 0 = 0) (hσd : ∀ y ∈ Ico 0 a, 0 < deriv σ y)
    (hσ1 : ∀ y ∈ Ico 0 a, σ y < 1)
    {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hP1 : P 1 = 1) (hPpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P s)
    (hPmono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P (r ^ 2)) r)
    {f : ℝ → ℝ} (hfid : ∀ x ∈ Icc (-3 / 4 : ℝ) (3 / 4), f x = x)
    (Bh : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞)
    {η : ℝ} (G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3))
    (hGH : ∀ q ∈ collarDomain η, 0 ≤ q.2 → ∀ (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      (w : EuclideanSpace ℝ (Fin 2)) = handleDiskMap A P q.1 →
      (t : ℝ) = endCoord b (σ q.2) → Bh (G q) = (C.handle k).map (w, t))
    (hGχ : ∀ q ∈ collarDomain η, 59 / 64 ≤ ‖q.1‖ →
      Bh (G q) = C.rimChart k b (planeUnit q.1, (8 * (‖q.1‖ - 1), q.2)))
    {q : EuclideanSpace ℝ (Fin 2) × ℝ} (hq : q ∈ collarDomain η) (hqa : q.2 < a) :
    masterMap (C.rimChart k b) (C.handle k) b Bh G A P σ f q = Bh (G q) := by
  have hq1 : ‖q.1‖ < 15 / 16 := hq.1
  by_cases hz : 59 / 64 < ‖q.1‖
  · rw [masterMap_of_lt _ _ _ _ _ _ _ _ _ hz, hfid _ ⟨by linarith, by linarith⟩]
    exact (hGχ q hq hz.le).symm
  · have hz' : ‖q.1‖ ≤ 59 / 64 := not_lt.mp hz
    by_cases hs : 0 < q.2
    · rw [masterMap_of_pos _ _ _ _ _ _ _ _ _ hz' hs]
      have hσs : σ q.2 ∈ Ico (0 : ℝ) 1 :=
        ⟨DifferentialGeometry.Analysis.nonneg_of_deriv_pos_Ico hσ hσ0 hσd ⟨hs.le, hqa⟩, hσ1 q.2 ⟨hs.le, hqa⟩⟩
      refine (hGH q hq hs.le _ _ ?_ ?_).symm
      · exact diskClamp_val (norm_handleDiskMap_le_one A hP hP1 hPpos hPmono (by linarith))
      · exact congrArg Subtype.val (projIcc_of_mem zero_le_one
          (endCoord_mem_Icc b hσs.1 hσs.2.le))
    · rw [masterMap_of_nonpos _ _ _ _ _ _ _ _ _ hz' (not_lt.mp hs)]

private theorem BallHandleCycle.isLocalDiffeomorphAt_masterMap {W : CompactCarrier.{u}}
    (C : BallHandleCycle W) (k : Fin C.len) (b : Bool) {a : ℝ} (ha : 3 / 4 < a) (ha' : a ≤ 2)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {ρ σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ0 : σ 0 = 0) (hσd : ∀ y ∈ Ico 0 a, 0 < deriv σ y)
    (hσ1 : ∀ y ∈ Ico 0 a, σ y < 1)
    (heq : ∀ (θ : Circle) (x y : ℝ) (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      -a < x → x ≤ 0 → 0 ≤ y → y < a →
      (w : EuclideanSpace ℝ (Fin 2)) = ρ x • A (planeOfCircle θ) →
      (t : ℝ) = endCoord b (σ y) → C.rimChart k b (θ, (x, y)) = (C.handle k).map (w, t))
    {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hP1 : P 1 = 1) (hPpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P s)
    (hPmono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P (r ^ 2)) r)
    (hPρ : ∀ r, 1 - 11 / 128 ≤ r → r ≤ 1 → r * P (r ^ 2) = ρ (8 * (r - 1)))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∀ x, 0 < deriv f x)
    (hfid : ∀ x ∈ Icc (-3 / 4 : ℝ) (3 / 4), f x = x) (hfb : ∀ x, -1 < f x ∧ f x < 1)
    (Bh : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞)
    {η : ℝ} (hη : 0 < η) (G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3))
    (hG : ContDiffOn ℝ ∞ G (collarDomain η))
    (hGsrc : ∀ q ∈ collarDomain η, G q ∈ Bh.source)
    (hGd : ∀ q ∈ collarDomain η, Bijective (fderiv ℝ G q))
    (hGH : ∀ q ∈ collarDomain η, 0 ≤ q.2 → ∀ (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      (w : EuclideanSpace ℝ (Fin 2)) = handleDiskMap A P q.1 →
      (t : ℝ) = endCoord b (σ q.2) → Bh (G q) = (C.handle k).map (w, t))
    (hGχ : ∀ q ∈ collarDomain η, 59 / 64 ≤ ‖q.1‖ →
      Bh (G q) = C.rimChart k b (planeUnit q.1, (8 * (‖q.1‖ - 1), q.2)))
    {q : EuclideanSpace ℝ (Fin 2) × ℝ} (hqη : -η < q.2) (hq2 : -2 < q.2) (hqa : q.2 < a) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model ∞
      (masterMap (C.rimChart k b) (C.handle k) b Bh G A P σ f) q := by
  by_cases hz : 59 / 64 < ‖q.1‖
  · have hq0 : q.1 ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      norm_num at hz
    have hsrc : (planeUnit q.1, (f (8 * (‖q.1‖ - 1)), q.2)) ∈ (C.rimChart k b).source := by
      apply (C.rim_source k b).mpr
      obtain ⟨h1, h2⟩ := hfb (8 * (‖q.1‖ - 1))
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨hq2, by linarith⟩⟩
    refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_
      (isLocalDiffeomorphAt_rimForm_master (C.rimChart k b) hf hfd hq0 hsrc)
    filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds hz]
      with q' hq'
    exact masterMap_of_lt _ _ _ _ _ _ _ _ _ hq'
  · have hz' : ‖q.1‖ ≤ 59 / 64 := not_lt.mp hz
    by_cases hs : 0 < q.2
    · have hσs : σ q.2 ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨?_, hσ1 q.2 ⟨hs.le, hqa⟩⟩
        have := strictMonoOn_Ico_master hσ hσd (⟨le_rfl, by linarith⟩ : (0 : ℝ) ∈ Ico 0 a)
          ⟨hs.le, hqa⟩ hs
        rwa [hσ0] at this
      have hΦ := isLocalDiffeomorphAt_handleProfile_master A hP hPpos hPmono hσ b (q := q)
        (by linarith) (hσd q.2 ⟨hs.le, hqa⟩).ne'
      have hR := (C.handle k).isLocalDiffeomorphAt_handleRead_master
        (p := Prod.map (handleDiskMap A P) (fun s => endCoord b (σ s)) q)
        (norm_handleDiskMap_lt_one A hP hP1 hPpos hPmono (by linarith))
        (endCoord_mem_Ioo_of_mem b hσs)
      refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_ (hΦ.comp _ _ hR)
      have hU : IsOpen {q : EuclideanSpace ℝ (Fin 2) × ℝ | ‖q.1‖ < 1 ∧ 0 < q.2 ∧ q.2 < a} :=
        (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
          ((isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const))
      filter_upwards [hU.mem_nhds ⟨by linarith, hs, hqa⟩] with q' hq'
      have hσs' : σ q'.2 ∈ Ico (0 : ℝ) 1 :=
        ⟨DifferentialGeometry.Analysis.nonneg_of_deriv_pos_Ico hσ hσ0 hσd ⟨hq'.2.1.le, hq'.2.2⟩, hσ1 q'.2 ⟨hq'.2.1.le, hq'.2.2⟩⟩
      refine C.masterMap_eq_handle k b ha A hσ hσ0 hσd hσ1 heq hP hP1 hPpos hPmono hPρ hfid Bh hη
        G hGH hq'.2.1.le hq'.2.2 hq'.1.le _ _ ?_ ?_
      · exact diskClamp_val (norm_handleDiskMap_le_one A hP hP1 hPpos hPmono hq'.1.le)
      · exact congrArg Subtype.val (projIcc_of_mem zero_le_one
          (endCoord_mem_Icc b hσs'.1 hσs'.2.le))
    · have hq : q ∈ collarDomain η :=
        ⟨by linarith, abs_lt.mpr ⟨hqη, by linarith [not_lt.mp hs]⟩⟩
      refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_
        (isLocalDiffeomorphAt_ballForm_master Bh hG hGsrc hGd hq)
      filter_upwards [(((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)).inter
        (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨hq, hqa⟩] with q' hq'
      exact C.masterMap_eq_ballForm k b A hσ hσ0 hσd hσ1 hP hP1 hPpos hPmono hfid Bh G hGH hGχ
        hq'.1 hq'.2

private theorem rimForm_injective_master {W : CompactCarrier.{u}}
    (χ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model (Circle × (ℝ × ℝ)) W.Carrier ∞)
    {f : ℝ → ℝ} (hf : StrictMono f) {q q' : EuclideanSpace ℝ (Fin 2) × ℝ} (hq : q.1 ≠ 0)
    (hq' : q'.1 ≠ 0) (hs : (planeUnit q.1, (f (8 * (‖q.1‖ - 1)), q.2)) ∈ χ.source)
    (hs' : (planeUnit q'.1, (f (8 * (‖q'.1‖ - 1)), q'.2)) ∈ χ.source)
    (h : χ (planeUnit q.1, (f (8 * (‖q.1‖ - 1)), q.2)) =
      χ (planeUnit q'.1, (f (8 * (‖q'.1‖ - 1)), q'.2))) : q = q' := by
  have h1 := χ.toPartialEquiv.injOn hs hs' h
  simp only [Prod.mk.injEq] at h1
  obtain ⟨hθ, hx, hy⟩ := h1
  have hn : ‖q.1‖ = ‖q'.1‖ := by
    have := hf.injective hx
    linarith
  refine Prod.ext ?_ hy
  rw [← norm_smul_planeOfCircle_planeUnit hq, ← norm_smul_planeOfCircle_planeUnit hq', hn, hθ]

private theorem handleForm_injective_master {W : CompactCarrier.{u}} (H : EdgeHandle W)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) {P σ : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hPpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P s)
    (hPmono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P (r ^ 2)) r)
    (hσ : ContDiff ℝ ∞ σ) {a : ℝ} (hσd : ∀ y ∈ Ico 0 a, 0 < deriv σ y) (b : Bool)
    {q q' : EuclideanSpace ℝ (Fin 2) × ℝ} (hq1 : ‖q.1‖ ≤ 1) (hq1' : ‖q'.1‖ ≤ 1)
    (hq2 : q.2 ∈ Ico 0 a) (hq2' : q'.2 ∈ Ico 0 a) (w w' : ClosedCell 2) (t t' : Icc (0 : ℝ) 1)
    (hw : (w : EuclideanSpace ℝ (Fin 2)) = handleDiskMap A P q.1)
    (ht : (t : ℝ) = endCoord b (σ q.2))
    (hw' : (w' : EuclideanSpace ℝ (Fin 2)) = handleDiskMap A P q'.1)
    (ht' : (t' : ℝ) = endCoord b (σ q'.2)) (h : H.map (w, t) = H.map (w', t')) : q = q' := by
  have h1 := H.injective h
  simp only [Prod.mk.injEq] at h1
  obtain ⟨hww, htt⟩ := h1
  refine Prod.ext ?_ ?_
  · apply handleDiskMap_injOn A hP hPpos hPmono (mem_closedBall_zero_iff.mpr hq1)
      (mem_closedBall_zero_iff.mpr hq1')
    rw [← hw, ← hw', hww]
  · apply (strictMonoOn_Ico_master hσ hσd).injOn hq2 hq2'
    apply endCoord_injective_master b
    rw [← ht, ← ht', htt]

private theorem BallHandleCycle.handle_not_mem_ball_master {W : CompactCarrier.{u}}
    (C : BallHandleCycle W) (k j : Fin C.len) (w : ClosedCell 2) {t : Icc (0 : ℝ) 1}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    (C.handle k).map (w, t) ∉ range (C.ball j).map := by
  intro hmem
  have hend : ∀ b', (C.handle k).map (w, t) ∈ (C.handle k).endDisk b' → False := by
    rintro b' ⟨x, hx⟩
    have h1 := congrArg (fun p : ClosedCell 2 × Icc (0 : ℝ) 1 => (p.2 : ℝ))
      ((C.handle k).injective hx)
    simp only at h1
    rw [← Decomposition.endCoord_zero] at h1
    cases b'
    · exact absurd h1 (ne_of_lt ht0)
    · have h2 : endCoord true (0 : ℝ) = 1 := by simp [endCoord]
      rw [h2] at h1
      exact absurd h1 (ne_of_gt ht1)
  have hx : (C.handle k).map (w, t) ∈ range (C.handle k).map ∩ range (C.ball j).map :=
    ⟨⟨_, rfl⟩, hmem⟩
  rw [C.handle_ball_inter k j] at hx
  rcases hx with hx | hx
  · split_ifs at hx
    · exact hend false hx
    · exact hx
  · split_ifs at hx
    · exact hend true hx
    · exact hx

private theorem BallHandleCycle.endDisk_subset_range_rimBall_master {W : CompactCarrier.{u}}
    (C : BallHandleCycle W) (k : Fin C.len) (b : Bool) :
    (C.handle k).endDisk b ⊆ range (C.ball (rimBall C.len k b)).map := by
  cases b
  · exact (C.start_face k).trans (image_subset_range _ _)
  · exact (C.end_face k).trans (image_subset_range _ _)

private theorem ballChart_not_mem_boundary_master {W : CompactCarrier.{u}} (B : PieceEmbedding W)
    (e : B.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
    (Bh : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞)
    (hBhsrc : Metric.closedBall 0 1 ⊆ Bh.source)
    (hBhball : ∀ x : ClosedCell 3, Bh x.val = B.map (e.symm x)) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : ‖y‖ < 1) : Bh y ∉ B.map '' (𝓡∂ 3).boundary B.Piece := by
  rw [image_boundary_eq_range_of_ball B e]
  rintro ⟨z, hz⟩
  have hz1 : ‖(z : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hz' : Bh (z : EuclideanSpace ℝ (Fin 3)) = Bh y := (hBhball ⟨z.1, hz1.le⟩).trans hz
  have h := Bh.toPartialEquiv.injOn (hBhsrc (mem_closedBall_zero_iff.mpr hz1.le))
    (hBhsrc (mem_closedBall_zero_iff.mpr hy.le)) hz'
  rw [← h] at hy
  linarith

private theorem ballChart_mem_range_master {W : CompactCarrier.{u}} (B : PieceEmbedding W)
    (e : B.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
    (Bh : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞)
    (hBhball : ∀ x : ClosedCell 3, Bh x.val = B.map (e.symm x)) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : ‖y‖ ≤ 1) : Bh y ∈ range B.map :=
  ⟨e.symm ⟨y, hy⟩, (hBhball ⟨y, hy⟩).symm⟩

theorem BallHandleCycle.exists_masterDomain {W : CompactCarrier.{u}} (C : BallHandleCycle W)
    (k : Fin C.len) (b : Bool) {a : ℝ} (ha : 3 / 4 < a) (ha' : a ≤ 2)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {ρ σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ0 : σ 0 = 0) (hσd : ∀ y ∈ Ico 0 a, 0 < deriv σ y)
    (hσ1 : ∀ y ∈ Ico 0 a, σ y < 1)
    (heq : ∀ (θ : Circle) (x y : ℝ) (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      -a < x → x ≤ 0 → 0 ≤ y → y < a →
      (w : EuclideanSpace ℝ (Fin 2)) = ρ x • A (planeOfCircle θ) →
      (t : ℝ) = endCoord b (σ y) → C.rimChart k b (θ, (x, y)) = (C.handle k).map (w, t))
    {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hP1 : P 1 = 1) (hPpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P s)
    (hPmono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P (r ^ 2)) r)
    (hPρ : ∀ r, 1 - 11 / 128 ≤ r → r ≤ 1 → r * P (r ^ 2) = ρ (8 * (r - 1)))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∀ x, 0 < deriv f x)
    (hfid : ∀ x ∈ Icc (-3 / 4 : ℝ) (3 / 4), f x = x) (hfb : ∀ x, -1 < f x ∧ f x < 1)
    (Bh : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞)
    (hBhsrc : Metric.closedBall 0 1 ⊆ Bh.source)
    (hBhball : ∀ x : ClosedCell 3, Bh x.val =
      (C.ball (rimBall C.len k b)).map ((C.ballModel _).symm x))
    {η : ℝ} (hη : 0 < η) (G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3))
    (hG : ContDiffOn ℝ ∞ G (collarDomain η))
    (hGsrc : ∀ q ∈ collarDomain η, G q ∈ Bh.source)
    (hGd : ∀ q ∈ collarDomain η, Bijective (fderiv ℝ G q))
    (hGH : ∀ q ∈ collarDomain η, 0 ≤ q.2 → ∀ (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      (w : EuclideanSpace ℝ (Fin 2)) = handleDiskMap A P q.1 →
      (t : ℝ) = endCoord b (σ q.2) → Bh (G q) = (C.handle k).map (w, t))
    (hGχ : ∀ q ∈ collarDomain η, 59 / 64 ≤ ‖q.1‖ →
      Bh (G q) = C.rimChart k b (planeUnit q.1, (8 * (‖q.1‖ - 1), q.2)))
    (hGball : ∀ q ∈ collarDomain η, q.2 < 0 → ‖G q‖ < 1)
    {O : Set W.Carrier} (hO : IsOpen O) (hslice : C.rimSlice k b ⊆ O) {Y : ℝ} (hY : 3 / 4 < Y)
    (hYa : Y < a) :
    ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧
      let M := masterMap (C.rimChart k b) (C.handle k) b Bh G A P σ f
      IsLocalDiffeomorphOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model ∞ M (masterDomain η' Y) ∧
      InjOn M (masterDomain η' Y) ∧
      (∀ q ∈ masterDomain η' Y, (M q ∈ range (C.ball (rimBall C.len k b)).map ↔ q.2 ≤ 0)) ∧
      (∀ q ∈ masterDomain η' Y, (M q ∈ range (C.handle k).map ↔ (0 ≤ q.2 ∧ ‖q.1‖ ≤ 1))) ∧
      (∀ q ∈ masterDomain η' Y, q.2 ≤ 0 → M q ∈ O) ∧
      (∀ q ∈ masterDomain η' Y, 0 < q.2 → M q ∉ ⋃ j, range (C.ball j).map) ∧
      (∀ q ∈ masterDomain η' Y, 0 < q.2 → 1 < ‖q.1‖ → M q ∈ (C.rimChart k b).target ∧
        M q ∉ (⋃ j, range (C.ball j).map) ∪ ⋃ j, range (C.handle j).map) ∧
      (∀ q ∈ masterDomain η' Y, 0 ≤ q.2 → ‖q.1‖ ≤ 1 → ∀ (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
        (w : EuclideanSpace ℝ (Fin 2)) = handleDiskMap A P q.1 →
        (t : ℝ) = endCoord b (σ q.2) → M q = (C.handle k).map (w, t)) := by
  have ha0 : 0 < a := by linarith only [ha]
  have hfmono : StrictMono f := strictMono_of_deriv_pos hfd
  have hf0 : f 0 = 0 := hfid 0 ⟨by norm_num, by norm_num⟩
  have hfpos : ∀ x, 0 < x → 0 < f x := fun x hx => hf0 ▸ hfmono hx
  set η₀ : ℝ := min η 1
  have hη₀ : 0 < η₀ := lt_min hη one_pos
  have hη₀η : η₀ ≤ η := min_le_left η 1
  have hη₀1 : η₀ ≤ 1 := min_le_right η 1
  set M := masterMap (C.rimChart k b) (C.handle k) b Bh G A P σ f
  have hMχ : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, 59 / 64 < ‖q.1‖ →
      M q = C.rimChart k b (planeUnit q.1, (f (8 * (‖q.1‖ - 1)), q.2)) :=
    fun q hz => masterMap_of_lt _ _ _ _ _ _ _ _ _ hz
  have hMpos : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, ‖q.1‖ ≤ 59 / 64 → 0 < q.2 →
      M q = (C.handle k).map (diskClamp (handleDiskMap A P q.1),
        Set.projIcc 0 1 zero_le_one (endCoord b (σ q.2))) :=
    fun q hz hs => masterMap_of_pos _ _ _ _ _ _ _ _ _ hz hs
  have hMnonpos : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, ‖q.1‖ ≤ 59 / 64 → q.2 ≤ 0 →
      M q = Bh (G q) :=
    fun q hz hs => masterMap_of_nonpos _ _ _ _ _ _ _ _ _ hz hs
  have hMH : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, 0 ≤ q.2 → q.2 < a → ‖q.1‖ ≤ 1 →
      ∀ (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
        (w : EuclideanSpace ℝ (Fin 2)) = handleDiskMap A P q.1 →
        (t : ℝ) = endCoord b (σ q.2) → M q = (C.handle k).map (w, t) :=
    fun q h0 hqa h1 w t hw ht => C.masterMap_eq_handle k b ha A hσ hσ0 hσd hσ1 heq hP hP1 hPpos
      hPmono hPρ hfid Bh hη G hGH h0 hqa h1 w t hw ht
  have hMH' : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, 0 ≤ q.2 → q.2 < a → ‖q.1‖ ≤ 1 →
      ∃ (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
        (w : EuclideanSpace ℝ (Fin 2)) = handleDiskMap A P q.1 ∧
        (t : ℝ) = endCoord b (σ q.2) ∧ M q = (C.handle k).map (w, t) := by
    intro q h0 hqa h1
    have hσs : σ q.2 ∈ Ico (0 : ℝ) 1 :=
      ⟨DifferentialGeometry.Analysis.nonneg_of_deriv_pos_Ico hσ hσ0 hσd ⟨h0, hqa⟩, hσ1 q.2 ⟨h0, hqa⟩⟩
    let w : ClosedCell 2 :=
      ⟨handleDiskMap A P q.1, norm_handleDiskMap_le_one A hP hP1 hPpos hPmono h1⟩
    let t : Icc (0 : ℝ) 1 := ⟨endCoord b (σ q.2), endCoord_mem_Icc b hσs.1 hσs.2.le⟩
    exact ⟨w, t, rfl, rfl, hMH q h0 hqa h1 w t rfl rfl⟩
  have hMend : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, q.2 = 0 → ‖q.1‖ ≤ 1 →
      M q ∈ (C.handle k).endDisk b := by
    intro q h0 h1
    let w : ClosedCell 2 :=
      ⟨handleDiskMap A P q.1, norm_handleDiskMap_le_one A hP hP1 hPpos hPmono h1⟩
    refine ⟨w, (hMH q h0.ge (by rw [h0]; exact ha0) h1 w (iccEnd b) rfl ?_).symm⟩
    rw [← Decomposition.endCoord_zero, h0, hσ0]
  have hnz : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, 59 / 64 < ‖q.1‖ → q.1 ≠ 0 := by
    intro q hz h
    rw [h, norm_zero] at hz
    norm_num at hz
  have hsrc : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, -2 < q.2 → q.2 < 2 →
      (planeUnit q.1, (f (8 * (‖q.1‖ - 1)), q.2)) ∈ (C.rimChart k b).source := by
    intro q h1 h2
    apply (C.rim_source k b).mpr
    obtain ⟨h3, h4⟩ := hfb (8 * (‖q.1‖ - 1))
    exact ⟨abs_lt.mpr ⟨by linarith only [h3], by linarith only [h4]⟩,
      abs_lt.mpr ⟨h1, h2⟩⟩
  have hLD : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, -η₀ < q.2 → q.2 < Y →
      IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model ∞ M q :=
    fun q h1 h2 => C.isLocalDiffeomorphAt_masterMap k b ha ha' A hσ hσ0 hσd hσ1 heq hP hP1 hPpos
      hPmono hPρ hf hfd hfid hfb Bh hη G hG hGsrc hGd hGH hGχ
      (lt_of_le_of_lt (neg_le_neg hη₀η) h1) (by linarith only [hη₀1, h1]) (h2.trans hYa)
  have hball_nonpos : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, -η₀ < q.2 → q.2 ≤ 0 →
      M q ∈ range (C.ball (rimBall C.len k b)).map := by
    intro q h1 h2
    by_cases hz : 59 / 64 < ‖q.1‖
    · rw [hMχ q hz]
      exact (C.rim_ball k b (hsrc q (by linarith only [hη₀1, h1])
        (by linarith only [h2]))).mpr h2
    · rcases lt_or_eq_of_le h2 with hs | hs
      · rw [hMnonpos q (not_lt.mp hz) h2]
        exact ballChart_mem_range_master _ _ Bh hBhball
          (hGball q ⟨by linarith only [not_lt.mp hz],
            abs_lt.mpr ⟨lt_of_le_of_lt (neg_le_neg hη₀η) h1, h2.trans_lt hη⟩⟩ hs).le
      · exact C.endDisk_subset_range_rimBall_master k b
          (hMend q hs (by linarith only [not_lt.mp hz]))
  have hball_pos : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, 0 < q.2 → q.2 < a →
      M q ∉ ⋃ j, range (C.ball j).map := by
    intro q h1 h2 hmem
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    by_cases hz : 59 / 64 < ‖q.1‖
    · rw [hMχ q hz] at hj
      have hs := hsrc q (by linarith only [h1]) (h2.trans_le ha')
      by_cases hjj : j = rimBall C.len k b
      · subst hjj
        exact absurd ((C.rim_ball k b hs).mp hj) (not_le.mpr h1)
      · exact Set.disjoint_left.mp (C.disjoint_ball_target k b j hjj) hj
          (C.mem_target_of_mem_source hs)
    · rw [hMpos q (not_lt.mp hz) h1] at hj
      have hσs : σ q.2 ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨?_, hσ1 q.2 ⟨h1.le, h2⟩⟩
        have := strictMonoOn_Ico_master hσ hσd (⟨le_rfl, ha0⟩ : (0 : ℝ) ∈ Ico 0 a) ⟨h1.le, h2⟩ h1
        rwa [hσ0] at this
      have hmem' := endCoord_mem_Ioo_of_mem b hσs
      have hval : ((Set.projIcc 0 1 zero_le_one (endCoord b (σ q.2)) : Icc (0 : ℝ) 1) : ℝ) =
          endCoord b (σ q.2) :=
        congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hmem'.1.le, hmem'.2.le⟩)
      have ht0 : 0 < ((Set.projIcc 0 1 zero_le_one (endCoord b (σ q.2)) : Icc (0 : ℝ) 1) : ℝ) := by
        rw [hval]
        exact hmem'.1
      have ht1 : ((Set.projIcc 0 1 zero_le_one (endCoord b (σ q.2)) : Icc (0 : ℝ) 1) : ℝ) < 1 := by
        rw [hval]
        exact hmem'.2
      exact C.handle_not_mem_ball_master k j _ ht0 ht1 hj
  have hhandle : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, -η₀ < q.2 → q.2 < Y →
      (M q ∈ range (C.handle k).map ↔ (0 ≤ q.2 ∧ ‖q.1‖ ≤ 1)) := by
    intro q h1 h2
    constructor
    · intro hmem
      by_contra hcon
      rcases lt_or_ge q.2 0 with hs | hs
      · by_cases hz : 59 / 64 < ‖q.1‖
        · rw [hMχ q hz] at hmem
          exact absurd ((C.rim_handle k b (hsrc q (by linarith only [hη₀1, h1])
            (by linarith only [hs]))).mp hmem).1
            (not_le.mpr hs)
        · have hqc : q ∈ collarDomain η :=
            ⟨by linarith only [not_lt.mp hz],
              abs_lt.mpr ⟨lt_of_le_of_lt (neg_le_neg hη₀η) h1, hs.trans hη⟩⟩
          have hbd := C.handle_inter_ball_subset k (rimBall C.len k b)
            ⟨hmem, hball_nonpos q h1 hs.le⟩
          rw [hMnonpos q (not_lt.mp hz) hs.le] at hbd
          exact ballChart_not_mem_boundary_master _ _ Bh hBhsrc hBhball (hGball q hqc hs) hbd
      · have hz1 : 1 < ‖q.1‖ := by
          by_contra h
          exact hcon ⟨hs, not_lt.mp h⟩
        rw [hMχ q (by linarith only [hz1])] at hmem
        have h3 := ((C.rim_handle k b (hsrc q (by linarith only [hs])
          ((h2.trans hYa).trans_le ha'))).mp hmem).2
        exact (not_le_of_gt (hfpos (8 * (‖q.1‖ - 1)) (by linarith only [hz1]))) h3
    · rintro ⟨h0, h1'⟩
      obtain ⟨w, t, -, -, hMq⟩ := hMH' q h0 (h2.trans hYa) h1'
      exact ⟨_, hMq.symm⟩
  have hquad : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, 0 < q.2 → q.2 < Y → 1 < ‖q.1‖ →
      M q ∈ (C.rimChart k b).target ∧
        M q ∉ (⋃ j, range (C.ball j).map) ∪ ⋃ j, range (C.handle j).map := by
    intro q h1 h2 h3
    rw [hMχ q (by linarith only [h3])]
    have hs := hsrc q (by linarith only [h1]) ((h2.trans hYa).trans_le ha')
    exact ⟨C.mem_target_of_mem_source hs,
      C.rim_quadrant k b _ hs (hfpos _ (by linarith only [h3])) h1⟩
  have hinj_nonneg : ∀ q q' : EuclideanSpace ℝ (Fin 2) × ℝ, 0 ≤ q.2 → q.2 < Y → 0 ≤ q'.2 →
      q'.2 < Y → M q = M q' → q = q' := by
    intro q q' h0 h1 h0' h1' hMqq
    have hV : -η₀ < q.2 := (neg_lt_zero.mpr hη₀).trans_le h0
    have hV' : -η₀ < q'.2 := (neg_lt_zero.mpr hη₀).trans_le h0'
    by_cases hz : ‖q.1‖ ≤ 1 <;> by_cases hz' : ‖q'.1‖ ≤ 1
    · obtain ⟨w, t, hw, ht, hMq⟩ := hMH' q h0 (h1.trans hYa) hz
      obtain ⟨w', t', hw', ht', hMq'⟩ := hMH' q' h0' (h1'.trans hYa) hz'
      rw [hMq, hMq'] at hMqq
      exact handleForm_injective_master (C.handle k) A hP hPpos hPmono hσ hσd b hz hz'
        ⟨h0, h1.trans hYa⟩ ⟨h0', h1'.trans hYa⟩ w w' t t' hw ht hw' ht' hMqq
    · exact absurd ((hhandle q' hV' h1').mp (hMqq ▸ (hhandle q hV h1).mpr ⟨h0, hz⟩)).2 hz'
    · exact absurd ((hhandle q hV h1).mp (hMqq.symm ▸ (hhandle q' hV' h1').mpr ⟨h0', hz'⟩)).2 hz
    · have hz1 : 59 / 64 < ‖q.1‖ := by linarith only [not_le.mp hz]
      have hz1' : 59 / 64 < ‖q'.1‖ := by linarith only [not_le.mp hz']
      rw [hMχ q hz1, hMχ q' hz1'] at hMqq
      exact rimForm_injective_master (C.rimChart k b) hfmono (hnz q hz1) (hnz q' hz1')
        (hsrc q (by linarith only [h0]) ((h1.trans hYa).trans_le ha'))
        (hsrc q' (by linarith only [h0']) ((h1'.trans hYa).trans_le ha')) hMqq
  set R : ℝ := 1 + 9 / 32
  set K₀ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ ({0} : Set ℝ)
  have hK₀c : IsCompact K₀ := (isCompact_closedBall _ _).prod isCompact_singleton
  have hK₀mem : ∀ q ∈ K₀, ‖q.1‖ ≤ R ∧ q.2 = 0 := fun q hq =>
    ⟨mem_closedBall_zero_iff.mp hq.1, hq.2⟩
  have hY0 : 0 < Y := by linarith only [hY]
  have hK₀V : ∀ q ∈ K₀, -η₀ < q.2 ∧ q.2 < Y := fun q hq => by
    rw [(hK₀mem q hq).2]
    exact ⟨neg_lt_zero.mpr hη₀, hY0⟩
  have hK₀inj : InjOn M K₀ := fun q hq q' hq' h =>
    hinj_nonneg q q' (hK₀mem q hq).2.ge (hK₀V q hq).2 (hK₀mem q' hq').2.ge (hK₀V q' hq').2 h
  have hK₀O : ∀ q ∈ K₀, M q ∈ O := by
    intro q hq
    obtain ⟨-, hq2⟩ := hK₀mem q hq
    apply hslice
    by_cases hz : ‖q.1‖ ≤ 1
    · exact Or.inl (hMend q hq2 hz)
    · right
      have hz1 : 1 < ‖q.1‖ := not_le.mp hz
      rw [hMχ q (by linarith only [hz1])]
      exact ⟨(planeUnit q.1, (f (8 * (‖q.1‖ - 1)), q.2)),
        ⟨mem_univ _, ⟨(hfpos _ (by linarith only [hz1])).le, (hfb _).2.le⟩,
          show q.2 ∈ ({0} : Set ℝ) from hq2⟩, rfl⟩
  set V : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {q | -η₀ < q.2 ∧ q.2 < Y}
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  have hcontOn : ContinuousOn M V := fun q hq =>
    (hLD q hq.1 hq.2).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨T, hTo, hK₀T, hTinj⟩ := hK₀inj.exists_isOpen_superset hK₀c
    (fun q hq => (hLD q (hK₀V q hq).1 (hK₀V q hq).2).contMDiffAt.continuousAt)
    (fun q hq => by
      obtain ⟨Φ, hxΦ, hEq⟩ := hLD q (hK₀V q hq).1 (hK₀V q hq).2
      refine ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, fun x hx y hy hxy =>
        Φ.toPartialEquiv.injOn hx hy ?_⟩
      rw [← hEq hx, ← hEq hy]
      exact hxy)
  have hO'o : IsOpen (V ∩ M ⁻¹' O) := hcontOn.isOpen_inter_preimage hVo hO
  have hK₀N : K₀ ⊆ T ∩ (V ∩ M ⁻¹' O) := fun q hq => ⟨hK₀T hq, hK₀V q hq, hK₀O q hq⟩
  obtain ⟨δ, hδ, hthick⟩ := hK₀c.exists_thickening_subset_open (hTo.inter hO'o) hK₀N
  have hslab : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, ‖q.1‖ ≤ R → |q.2| < δ →
      q ∈ T ∩ (V ∩ M ⁻¹' O) := by
    intro q hq1 hq2
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨(q.1, 0), ⟨mem_closedBall_zero_iff.mpr hq1, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    exact max_lt hδ hq2
  have hdom : ∀ q ∈ masterDomain (min η₀ δ) Y,
      -η₀ < q.2 ∧ q.2 < Y ∧ ‖q.1‖ < R ∧ (q.2 ≤ 0 → |q.2| < δ) := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := hq
    have hm1 : min η₀ δ ≤ η₀ := min_le_left _ _
    have hm2 : min η₀ δ ≤ δ := min_le_right _ _
    exact ⟨lt_of_le_of_lt (neg_le_neg hm1) h2, h3, h1,
      fun hs => abs_lt.mpr ⟨lt_of_le_of_lt (neg_le_neg hm2) h2, hs.trans_lt hδ⟩⟩
  refine ⟨min η₀ δ, lt_min hη₀ hδ, (min_le_left _ _).trans hη₀η, ?_⟩
  intro M'
  refine ⟨fun x => hLD x.1 (hdom x.1 x.2).1 (hdom x.1 x.2).2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq q' hq' hMqq'
    have hMqq : M q = M q' := hMqq'
    obtain ⟨h1, h2, h3, h4⟩ := hdom q hq
    obtain ⟨h1', h2', h3', h4'⟩ := hdom q' hq'
    rcases le_or_gt q.2 0 with hs | hs <;> rcases le_or_gt q'.2 0 with hs' | hs'
    · exact hTinj (hslab q h3.le (h4 hs)).1 (hslab q' h3'.le (h4' hs')).1 hMqq
    · exact absurd (mem_iUnion.mpr ⟨_, hMqq ▸ hball_nonpos q h1 hs⟩)
        (hball_pos q' hs' (h2'.trans hYa))
    · exact absurd (mem_iUnion.mpr ⟨_, hMqq.symm ▸ hball_nonpos q' h1' hs'⟩)
        (hball_pos q hs (h2.trans hYa))
    · exact hinj_nonneg q q' hs.le h2 hs'.le h2' hMqq
  · intro q hq
    obtain ⟨h1, h2, -, -⟩ := hdom q hq
    refine ⟨fun h => ?_, hball_nonpos q h1⟩
    by_contra hs
    exact hball_pos q (not_le.mp hs) (h2.trans hYa) (mem_iUnion.mpr ⟨_, h⟩)
  · intro q hq
    obtain ⟨h1, h2, -, -⟩ := hdom q hq
    exact hhandle q h1 h2
  · intro q hq hs
    obtain ⟨-, -, h3, h4⟩ := hdom q hq
    exact (hslab q h3.le (h4 hs)).2.2
  · intro q hq hs
    obtain ⟨-, h2, -, -⟩ := hdom q hq
    exact hball_pos q hs (h2.trans hYa)
  · intro q hq hs hz
    obtain ⟨-, h2, -, -⟩ := hdom q hq
    exact hquad q hs h2 hz
  · intro q hq hs hz w t hw ht
    obtain ⟨-, h2, -, -⟩ := hdom q hq
    exact hMH q hs (h2.trans hYa) hz w t hw ht

private theorem BallHandleCycle.norm_eq_one_of_mem_endDisk {W : CompactCarrier.{u}}
    (C : BallHandleCycle W) (k : Fin C.len) (b : Bool)
    (Bh : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞)
    (hBhsrc : Metric.closedBall 0 1 ⊆ Bh.source)
    (hBhball : ∀ x : ClosedCell 3, Bh x.val =
      (C.ball (rimBall C.len k b)).map ((C.ballModel _).symm x))
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ Bh.source) (hyd : Bh y ∈ (C.handle k).endDisk b) :
    ‖y‖ = 1 := by
  have hb : Bh y ∈ (C.ball (rimBall C.len k b)).map ''
      (𝓡∂ 3).boundary (C.ball (rimBall C.len k b)).Piece := by
    cases b
    · exact C.start_face k hyd
    · exact C.end_face k hyd
  rw [image_boundary_eq_range_of_ball _ (C.ballModel _)] at hb
  obtain ⟨z, hz⟩ := hb
  have hz1 : ‖(z : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hz' : Bh (z : EuclideanSpace ℝ (Fin 3)) = Bh y := (hBhball ⟨z.1, hz1.le⟩).trans hz
  have h := Bh.toPartialEquiv.injOn (hBhsrc (mem_closedBall_zero_iff.mpr hz1.le)) hy hz'
  rw [← h]
  exact hz1

private theorem BallHandleCycle.endDisk_subset_ballChart_image {W : CompactCarrier.{u}}
    (C : BallHandleCycle W) (k : Fin C.len) (b : Bool)
    (Bh : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞)
    (hBhball : ∀ x : ClosedCell 3, Bh x.val =
      (C.ball (rimBall C.len k b)).map ((C.ballModel _).symm x)) :
    (C.handle k).endDisk b ⊆ Bh '' Metric.closedBall 0 1 := by
  intro z hz
  obtain ⟨p, rfl⟩ := C.endDisk_subset_range_rimBall_master k b hz
  refine ⟨((C.ballModel _) p : EuclideanSpace ℝ (Fin 3)),
    mem_closedBall_zero_iff.mpr ((C.ballModel _) p).2, ?_⟩
  rw [hBhball, Diffeomorph.symm_apply_apply]

private theorem BallHandleCycle.eq_zero_or_eq_one_of_mem_ballChart_image {W : CompactCarrier.{u}}
    (C : BallHandleCycle W) (k : Fin C.len) (b : Bool)
    (Bh : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞)
    (hBhball : ∀ x : ClosedCell 3, Bh x.val =
      (C.ball (rimBall C.len k b)).map ((C.ballModel _).symm x))
    (w : ClosedCell 2) (t : Icc (0 : ℝ) 1)
    (h : (C.handle k).map (w, t) ∈ Bh '' Metric.closedBall 0 1) :
    (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  obtain ⟨y, hy, hyt⟩ := h
  have hmem : (C.handle k).map (w, t) ∈ range (C.ball (rimBall C.len k b)).map := by
    rw [← hyt]
    exact ballChart_mem_range_master _ (C.ballModel _) Bh hBhball (mem_closedBall_zero_iff.mp hy)
  by_contra hcon
  push Not at hcon
  exact C.handle_not_mem_ball_master k _ w (lt_of_le_of_ne t.2.1 (Ne.symm hcon.1))
    (lt_of_le_of_ne t.2.2 hcon.2) hmem

private theorem BallHandleCycle.exists_rimNeck {W : CompactCarrier.{u}} (C : BallHandleCycle W)
    (hint : ∀ k, range (C.ball k).map ⊆ (W.interior : Set W.Carrier)) (k : Fin C.len) (b : Bool)
    {a : ℝ} (ha : 3 / 4 < a) (ha' : a ≤ 2)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {ρ σ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hσ : ContDiff ℝ ∞ σ) (hρ0 : ρ 0 = 1) (hσ0 : σ 0 = 0)
    (hρd : ∀ x ∈ Ioc (-a) 0, 0 < ρ x ∧ 0 < deriv ρ x) (hσd : ∀ y ∈ Ico 0 a, 0 < deriv σ y)
    (hσ1 : ∀ y ∈ Ico 0 a, σ y < 1)
    (heq : ∀ (θ : Circle) (x y : ℝ) (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      -a < x → x ≤ 0 → 0 ≤ y → y < a →
      (w : EuclideanSpace ℝ (Fin 2)) = ρ x • A (planeOfCircle θ) →
      (t : ℝ) = endCoord b (σ y) → C.rimChart k b (θ, (x, y)) = (C.handle k).map (w, t))
    {O : Set W.Carrier} (hO : IsOpen O) (hslice : C.rimSlice k b ⊆ O) :
    ∃ ε' : ℝ, 1 / 8 < ε' ∧
    ∃ N : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model
        (EuclideanSpace ℝ (Fin 2) × ℝ) W.Carrier ∞,
      N.source = neckDomain ε' ∧
      (∀ {q}, q ∈ N.source → (N q ∈ range (C.ball (rimBall C.len k b)).map ↔ q.2 ≤ 0)) ∧
      (∀ {q}, q ∈ N.source → (N q ∈ range (C.handle k).map ↔ (0 ≤ q.2 ∧ ‖q.1‖ ≤ 1))) ∧
      (∀ {q}, q ∈ N.source → q.2 ≤ 0 → N q ∈ O) ∧
      (∀ {q}, q ∈ N.source → 0 < q.2 → N q ∉ ⋃ j, range (C.ball j).map) ∧
      (∀ {q}, q ∈ N.source → 0 < q.2 → 1 < ‖q.1‖ → N q ∈ (C.rimChart k b).target ∧
        N q ∉ (⋃ j, range (C.ball j).map) ∪ ⋃ j, range (C.handle j).map) ∧
      (∀ {q}, q ∈ N.source → 0 ≤ q.2 → ‖q.1‖ ≤ 1 →
        ∃ (w : ClosedCell 2) (t : Icc (0 : ℝ) 1), (t : ℝ) ∈ endCoord b '' (σ '' Ico 0 a) ∧
          N q = (C.handle k).map (w, t)) ∧
      (∀ {q}, q ∈ neckDomain (1 / 8) →
        (N q ∈ range C.union.map ↔ neckRounding (1 / 8) q ≤ 0)) ∧
      C.fillet k b ⊆ N '' {q | q ∈ neckDomain (1 / 8) ∧ neckRounding (1 / 8) q ≤ 0} ∧
      ∃ P T : ℝ → ℝ, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ T ∧ P 1 = 1 ∧
        (∀ s, 0 ≤ s → s ≤ 1 → 0 < P s) ∧
        (∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P (r ^ 2)) r) ∧ T 0 = 0 ∧
        (∀ s, 0 ≤ s → s ≤ 2 * (1 / 8) → 0 < deriv T s) ∧ T (2 * (1 / 8)) ∈ σ '' Ico 0 a ∧
        ∀ (z : ClosedCell 2) (τ : ℝ) (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
          0 ≤ τ → τ < 2 * (1 / 8) →
          (w : EuclideanSpace ℝ (Fin 2)) = A (P (‖(z : EuclideanSpace ℝ (Fin 2))‖ ^ 2) • z) →
          (t : ℝ) = endCoord b (T τ) →
          N ((z : EuclideanSpace ℝ (Fin 2)), τ) = (C.handle k).map (w, t) := by
  obtain ⟨φ, hφ⟩ := C.exists_ballCharts hint
  obtain ⟨hBhsrc, hBhball, -⟩ := hφ (rimBall C.len k b)
  obtain ⟨P, hP, hP1, hPpos, hPmono, hPρ⟩ := exists_handleRadialProfile ha hρ hρ0 hρd
  obtain ⟨η, hη, G, hG, hGsrc, hGd, hGH, hGχ, hGball⟩ :=
    exists_ballSideCollar (C.handle k) b (C.rimChart k b) (C.rim_source k b)
      (φ (rimBall C.len k b)) hBhsrc
      (fun hy hyd => C.norm_eq_one_of_mem_endDisk k b _ hBhsrc hBhball hy hyd)
      (C.endDisk_subset_ballChart_image k b _ hBhball)
      (C.eq_zero_or_eq_one_of_mem_ballChart_image k b _ hBhball) ha A hσ hσ0 hσd heq hP hP1
      hPpos hPmono hPρ
  obtain ⟨f, hf, hfmono, hfd, hfid, hfb⟩ := DifferentialGeometry.Analysis.exists_rimCompression
  have hY : 3 / 4 < (3 / 4 + a) / 2 := by linarith
  have hYa : (3 / 4 + a) / 2 < a := by linarith
  obtain ⟨η', hη', -, hLD, hinj, hball, hhandle, hOm, hnotball, hquad, hprodM⟩ :=
    C.exists_masterDomain k b ha ha' A hσ hσ0 hσd hσ1 heq hP hP1 hPpos hPmono hPρ hf hfd hfid
      hfb (φ (rimBall C.len k b)) hBhsrc hBhball hη G hG hGsrc hGd hGH hGχ hGball hO hslice hY
      hYa
  obtain ⟨g, hg, hgmono, hgd, hgid, hgb⟩ := DifferentialGeometry.Analysis.exists_heightCompression hη' hY
  have hg0 : g 0 = 0 := hgid 0 ⟨le_rfl, by norm_num⟩
  have hgle : ∀ y, g y ≤ 0 ↔ y ≤ 0 := fun y => by
    have h := hgmono.le_iff_le (a := y) (b := 0)
    rwa [hg0] at h
  have hglt : ∀ y, 0 < g y ↔ 0 < y := fun y => by
    have h := hgmono.lt_iff_lt (a := 0) (b := y)
    rwa [hg0] at h
  have hgnn : ∀ y, 0 ≤ y → 0 ≤ g y := fun y hy => by
    rw [← hg0]
    exact hgmono.monotone hy
  let M := masterMap (C.rimChart k b) (C.handle k) b (φ (rimBall C.len k b)) G A P σ f
  let κ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    Prod.map id (fun τ : ℝ => g (8 * τ))
  have hκmem : ∀ q ∈ neckDomain (9 / 64), κ q ∈ masterDomain η' ((3 / 4 + a) / 2) := by
    intro q hq
    refine ⟨?_, (hgb _).1, (hgb _).2⟩
    change ‖q.1‖ < 1 + 9 / 32
    have := hq.1
    linarith
  have hLDn : IsLocalDiffeomorphOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model ∞ (M ∘ κ)
      (neckDomain (9 / 64)) := by
    intro q
    exact (DifferentialGeometry.Analysis.isLocalDiffeomorphAt_prodMap_snd_comp hg hgd q).comp W.model W.Carrier
      (hLD ⟨κ q, hκmem q q.2⟩)
  have hinjn : InjOn (M ∘ κ) (neckDomain (9 / 64)) := by
    intro q hq q' hq' h
    have h1 := hinj (hκmem q hq) (hκmem q' hq') h
    have h2 : (κ q).1 = (κ q').1 := congrArg Prod.fst h1
    have h3 : (κ q).2 = (κ q').2 := congrArg Prod.snd h1
    change g (8 * q.2) = g (8 * q'.2) at h3
    have h4 : q.2 = q'.2 := by
      have := hgmono.injective h3
      linarith
    exact Prod.ext h2 h4
  obtain ⟨N, hsrc, -, hfun⟩ := hLDn.exists_partialDiffeomorph_of_injOn (isOpen_neckDomain _)
    ⟨0, by
      refine ⟨?_, ?_⟩ <;> norm_num⟩ hinjn
  have hN : ∀ q, N q = M (q.1, g (8 * q.2)) := fun q => congrFun hfun q
  have hmem : ∀ {q}, q ∈ N.source → (q.1, g (8 * q.2)) ∈ masterDomain η' ((3 / 4 + a) / 2) :=
    fun hq => hκmem _ (hsrc ▸ hq)
  have hσmono := strictMonoOn_Ico_master hσ hσd
  have h0a : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl, by linarith⟩
  have hgIco : ∀ y, 0 ≤ y → g y ∈ Ico 0 a := fun y hy =>
    ⟨hgnn y hy, lt_trans (hgb y).2 hYa⟩
  have hσnn : ∀ y, 0 ≤ y → 0 ≤ σ (g y) := by
    intro y hy
    rw [← hσ0]
    exact hσmono.monotoneOn h0a (hgIco y hy) (hgnn y hy)
  have hfid' : ∀ x ∈ Icc (0 : ℝ) (3 / 4), f x = x := fun x hx =>
    hfid x ⟨by linarith [hx.1], hx.2⟩
  refine ⟨9 / 64, by norm_num, N, hsrc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [hN, hball _ (hmem hq)]
    exact hgle _ |>.trans (by constructor <;> intro h <;> linarith)
  · intro q hq
    rw [hN, hhandle _ (hmem hq)]
    change (0 ≤ g (8 * q.2) ∧ ‖q.1‖ ≤ 1) ↔ (0 ≤ q.2 ∧ ‖q.1‖ ≤ 1)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hneg
      push Not at hneg
      have := (hglt (8 * q.2)).not.mpr (by linarith)
      have h3 : g (8 * q.2) < 0 := by
        rcases lt_or_eq_of_le ((hgle (8 * q.2)).mpr (by linarith)) with h | h
        · exact h
        · exact absurd (hgmono.injective (h.trans hg0.symm)) (by linarith)
      linarith
    · rintro ⟨h1, h2⟩
      exact ⟨hgnn _ (by linarith), h2⟩
  · intro q hq h0
    rw [hN]
    exact hOm _ (hmem hq) ((hgle _).mpr (by linarith))
  · intro q hq h0
    rw [hN]
    exact hnotball _ (hmem hq) ((hglt _).mpr (by linarith))
  · intro q hq h0 h1
    rw [hN]
    exact hquad _ (hmem hq) ((hglt _).mpr (by linarith)) h1
  · intro q hq h0 h1
    have hs := hgIco (8 * q.2) (by linarith)
    have hσs : σ (g (8 * q.2)) ∈ Icc (0 : ℝ) 1 :=
      ⟨hσnn _ (by linarith), (hσ1 _ hs).le⟩
    refine ⟨diskClamp (handleDiskMap A P q.1),
      ⟨endCoord b (σ (g (8 * q.2))), Decomposition.endCoord_mem_Icc b hσs⟩,
      ⟨_, ⟨_, hs, rfl⟩, rfl⟩, ?_⟩
    rw [hN]
    exact hprodM _ (hmem hq) (hgnn _ (by linarith)) h1 _ _
      (diskClamp_val (norm_handleDiskMap_le_one A hP hP1 hPpos hPmono h1)) rfl
  · intro q hq
    have hq' : q ∈ N.source := by
      rw [hsrc]
      exact ⟨by have := hq.1; linarith, by have := hq.2; linarith⟩
    have hround : neckRounding (1 / 8) q = standardRimRounding ((‖q.1‖ - 1) / (1 / 8),
        q.2 / (1 / 8)) := rfl
    by_cases h0 : q.2 ≤ 0
    · have hB := (hball _ (hmem hq')).mpr ((hgle _).mpr (by linarith))
      rw [hN]
      refine ⟨fun _ => ?_, fun _ => C.ball_subset_union _ hB⟩
      rw [hround]
      apply standardRimRounding_nonpos_of
      left
      change q.2 / (1 / 8) ≤ 0
      exact div_nonpos_of_nonpos_of_nonneg h0 (by norm_num)
    push Not at h0
    by_cases h1 : ‖q.1‖ ≤ 1
    · have hH := (hhandle _ (hmem hq')).mpr ⟨hgnn _ (by linarith), h1⟩
      rw [hN]
      refine ⟨fun _ => ?_, fun _ => C.handle_subset_union _ hH⟩
      rw [hround]
      apply standardRimRounding_nonpos_of
      right
      change (‖q.1‖ - 1) / (1 / 8) ≤ 0
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
    · push Not at h1
      have hMχ : M (q.1, g (8 * q.2)) = C.rimChart k b
          (planeUnit q.1, (f (8 * (‖q.1‖ - 1)), g (8 * q.2))) :=
        masterMap_of_lt _ _ _ _ _ _ _ _ _ (show 59 / 64 < ‖q.1‖ by linarith)
      have hsrcχ : (planeUnit q.1, (f (8 * (‖q.1‖ - 1)), g (8 * q.2))) ∈
          (C.rimChart k b).source := by
        rw [C.rim_source]
        refine ⟨?_, ?_⟩
        · change |f (8 * (‖q.1‖ - 1))| < 2
          rw [abs_lt]
          constructor <;> linarith [(hfb (8 * (‖q.1‖ - 1))).1, (hfb (8 * (‖q.1‖ - 1))).2]
        · change |g (8 * q.2)| < 2
          rw [abs_lt]
          constructor <;> linarith [(hglt (8 * q.2)).mpr (by linarith), (hgb (8 * q.2)).2]
      rw [hN, hMχ, C.union_rim k b hsrcχ]
      exact neckRounding_compress_nonpos_iff hfmono hgmono hfid' hgid
  · rintro z ⟨p, ⟨hx, hy, -, hψ⟩, rfl⟩
    have hband := band_of_standardRimRounding_nonpos p.2 hx hy hψ
    have hnorm : ‖(1 + p.2.1 / 8) • planeOfCircle p.1‖ = 1 + p.2.1 / 8 := by
      rw [norm_smul, norm_planeOfCircle_eq_one, mul_one, Real.norm_of_nonneg (by linarith)]
    refine ⟨((1 + p.2.1 / 8) • planeOfCircle p.1, p.2.2 / 8), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · change ‖(1 + p.2.1 / 8) • planeOfCircle p.1‖ < 1 + 2 * (1 / 8)
      rw [hnorm]
      linarith
    · change |p.2.2 / 8| < 2 * (1 / 8)
      rw [abs_lt]
      constructor <;> linarith
    · change standardRimRounding ((‖(1 + p.2.1 / 8) • planeOfCircle p.1‖ - 1) / (1 / 8),
        p.2.2 / 8 / (1 / 8)) ≤ 0
      rw [hnorm]
      have h1 : (1 + p.2.1 / 8 - 1) / (1 / 8 : ℝ) = p.2.1 := by ring
      have h2 : p.2.2 / 8 / (1 / 8 : ℝ) = p.2.2 := by ring
      rw [h1, h2]
      exact hψ
    · rw [hN]
      have hgy : g (8 * (p.2.2 / 8)) = p.2.2 := by
        rw [show 8 * (p.2.2 / 8) = p.2.2 by ring]
        exact hgid _ ⟨hy.le, by linarith⟩
      have h59 : 59 / 64 < ‖((1 + p.2.1 / 8) • planeOfCircle p.1, p.2.2 / 8).1‖ := by
        change 59 / 64 < ‖(1 + p.2.1 / 8) • planeOfCircle p.1‖
        rw [hnorm]
        linarith
      have hMeq : M ((1 + p.2.1 / 8) • planeOfCircle p.1, p.2.2) = C.rimChart k b
          (planeUnit ((1 + p.2.1 / 8) • planeOfCircle p.1),
            (f (8 * (‖(1 + p.2.1 / 8) • planeOfCircle p.1‖ - 1)), p.2.2)) :=
        masterMap_of_lt _ _ _ _ _ _ _ _ _ h59
      change M ((1 + p.2.1 / 8) • planeOfCircle p.1, g (8 * (p.2.2 / 8))) = _
      rw [hgy, hMeq]
      rw [hnorm, planeUnit_smul_planeOfCircle (by linarith),
        show 8 * (1 + p.2.1 / 8 - 1) = p.2.1 by ring, hfid' _ ⟨hx.le, by linarith⟩]
  · have hT : ContDiff ℝ ∞ (fun τ : ℝ => σ (g (8 * τ))) :=
      hσ.comp (hg.comp (contDiff_const.mul contDiff_id))
    refine ⟨P, fun τ => σ (g (8 * τ)), hP, hT, hP1, hPpos, hPmono, ?_, ?_,
      ⟨g (8 * (2 * (1 / 8))), hgIco _ (by norm_num), rfl⟩, ?_⟩
    · change σ (g (8 * 0)) = 0
      rw [mul_zero, hg0, hσ0]
    · intro s hs0 hs1
      have hd : HasDerivAt (fun τ : ℝ => σ (g (8 * τ)))
          (deriv σ (g (8 * s)) * (deriv g (8 * s) * 8)) s := by
        have hσD : HasDerivAt σ (deriv σ (g (8 * s))) (g (8 * s)) :=
          ((hσ.differentiable (by simp)) _).hasDerivAt
        have hgD : HasDerivAt g (deriv g (8 * s)) (8 * s) :=
          ((hg.differentiable (by simp)) _).hasDerivAt
        have hlin : HasDerivAt (fun τ : ℝ => 8 * τ) 8 s := by
          simpa using (hasDerivAt_id s).const_mul 8
        exact hσD.comp s (hgD.comp s hlin)
      rw [hd.deriv]
      have h1 := hσd _ (hgIco (8 * s) (by linarith))
      have h2 := hgd (8 * s)
      positivity
    · intro z τ w t hτ0 hτ1 hw ht
      have hz1 : ‖(z : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := z.2
      have hzτ : ((z : EuclideanSpace ℝ (Fin 2)), τ) ∈ neckDomain (9 / 64) := by
        refine ⟨?_, ?_⟩
        · change ‖(z : EuclideanSpace ℝ (Fin 2))‖ < 1 + 2 * (9 / 64)
          linarith
        · change |τ| < 2 * (9 / 64)
          rw [abs_lt]
          constructor <;> linarith
      have hqm : ((z : EuclideanSpace ℝ (Fin 2)), g (8 * τ)) ∈
          masterDomain η' ((3 / 4 + a) / 2) := hκmem ((z : EuclideanSpace ℝ (Fin 2)), τ) hzτ
      have hw' : (w : EuclideanSpace ℝ (Fin 2)) =
          handleDiskMap A P ((z : EuclideanSpace ℝ (Fin 2)), g (8 * τ)).1 := hw
      have ht' : (t : ℝ) = endCoord b (σ ((z : EuclideanSpace ℝ (Fin 2)), g (8 * τ)).2) := ht
      have h := hprodM ((z : EuclideanSpace ℝ (Fin 2)), g (8 * τ)) hqm (hgnn _ (by linarith))
        hz1 w t hw' ht'
      rw [hN]
      exact h

theorem BallHandleCycle.exists_necks_of_rimProduct {W : CompactCarrier.{u}} (C : BallHandleCycle W)
    (hprod : C.RimProduct) (hint : ∀ k, range (C.ball k).map ⊆ (W.interior : Set W.Carrier)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧
    ∃ N : Fin C.len → Bool → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model
        (EuclideanSpace ℝ (Fin 2) × ℝ) W.Carrier ∞,
      (∀ k b, closedNeckDomain ε ⊆ (N k b).source) ∧
      (∀ k b k' b', (k, b) ≠ (k', b') → Disjoint (N k b).target (N k' b').target) ∧
      (∀ k b {q}, q ∈ (N k b).source →
        (N k b q ∈ range (C.ball (rimBall C.len k b)).map ↔ q.2 ≤ 0)) ∧
      (∀ k b {q}, q ∈ (N k b).source →
        (N k b q ∈ range (C.handle k).map ↔ (0 ≤ q.2 ∧ ‖q.1‖ ≤ 1))) ∧
      (∀ k b {q}, q ∈ neckDomain ε → (N k b q ∈ range C.union.map ↔ neckRounding ε q ≤ 0)) ∧
      (∀ k b, (N k b).target ∩ ((⋃ j, range (C.ball j).map) ∪ ⋃ j, range (C.handle j).map) ⊆
        range (C.ball (rimBall C.len k b)).map ∪ range (C.handle k).map) ∧
      (∀ k b, C.fillet k b ⊆ N k b '' {q | q ∈ neckDomain ε ∧ neckRounding ε q ≤ 0}) ∧
      (∀ k, ∃ A : Bool → EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        LinearMap.det (A false).toLinearMap = LinearMap.det (A true).toLinearMap ∧
        ∃ P T : Bool → ℝ → ℝ, (∀ b, ContDiff ℝ ∞ (P b)) ∧ (∀ b, ContDiff ℝ ∞ (T b)) ∧
          (∀ b, P b 1 = 1) ∧ (∀ b s, 0 ≤ s → s ≤ 1 → 0 < P b s) ∧
          (∀ b r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P b (r ^ 2)) r) ∧
          (∀ b, T b 0 = 0) ∧ (∀ b s, 0 ≤ s → s ≤ 2 * ε → 0 < deriv (T b) s) ∧
          T false (2 * ε) < 1 - T true (2 * ε) ∧
          ∀ b (z : ClosedCell 2) (τ : ℝ) (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
            0 ≤ τ → τ < 2 * ε →
            (w : EuclideanSpace ℝ (Fin 2)) =
              A b (P b (‖(z : EuclideanSpace ℝ (Fin 2))‖ ^ 2) • z) →
            (t : ℝ) = endCoord b (T b τ) →
            N k b ((z : EuclideanSpace ℝ (Fin 2)), τ) = (C.handle k).map (w, t)) ∧
      (∀ k x₀ x₁, (C.ball (finRotate C.len k)).map ((C.ballModel _).symm x₀) =
          N (finRotate C.len k) false 0 →
        (C.ball (finRotate C.len k)).map ((C.ballModel _).symm x₁) = N k true 0 →
        ballNeckDetAmb (C.ball (finRotate C.len k)) (C.ballModel _) x₀
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model (N (finRotate C.len k) false) 0) *
        ballNeckDetAmb (C.ball (finRotate C.len k)) (C.ballModel _) x₁
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model (N k true) 0) < 0) := by
  have hprod' : ∀ k b, RimProductAt (C.rimChart k b) (C.handle k) b := hprod
  choose a ha ha' A ρ σ hρ hσ hρ0 hσ0 hρd hσd heq using hprod'
  obtain ⟨O, hO, hKO, hOd⟩ := C.exists_rimSlice_nhds
  have hsep : ∀ k, ∀ y ∈ Ico 0 (a k false), ∀ y' ∈ Ico 0 (a k true),
      σ k false y < 1 - σ k true y' := fun k y hy y' hy' =>
    C.rimHeight_lt k (ha k false) (ha' k false) (ha k true) (ha' k true) (A k false) (A k true)
      (hσ k false) (hσ k true) (hρ0 k false) (hρ0 k true) (hσ0 k false) (hσ0 k true)
      (hσd k false) (hσd k true) (heq k false) (heq k true) hy hy'
  have h0mem : ∀ k b, (0 : ℝ) ∈ Ico 0 (a k b) := fun k b => ⟨le_rfl, by linarith [ha k b]⟩
  have hσlt : ∀ k b, ∀ y ∈ Ico 0 (a k b), σ k b y < 1 := by
    intro k b y hy
    cases b
    · have h := hsep k y hy 0 (h0mem k true)
      rw [hσ0 k true] at h
      linarith
    · have h := hsep k 0 (h0mem k false) y hy
      rw [hσ0 k false] at h
      linarith
  have hE2 := fun k b => C.exists_rimNeck hint k b (ha k b) (ha' k b) (A k b) (hρ k b) (hσ k b)
    (hρ0 k b) (hσ0 k b) (hρd k b) (hσd k b) (hσlt k b) (heq k b) (hO (k, b)) (hKO (k, b))
  choose ε' hε' N₀ hsrc hball hhandle hNO hnotball hquad hheight hunion hfillet P T hP hT hP1
    hPpos hPmono hT0 hTd hTσ hprodN using hE2
  have hT1 : ∀ k b, T k b (2 * (1 / 8)) < 1 := by
    intro k b
    obtain ⟨y, hy, hyT⟩ := hTσ k b
    rw [← hyT]
    exact hσlt k b y hy
  have hε'pos : ∀ k b, 0 < ε' k b := fun k b => by linarith [hε' k b]
  choose F hF using fun k b =>
    exists_flipNeck_neckPreservesAt_iff (N₀ k b) (hε'pos k b) (hsrc k b) (b = false)
  let N : Fin C.len → Bool → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model
      (EuclideanSpace ℝ (Fin 2) × ℝ) W.Carrier ∞ := fun k b => flipNeck (N₀ k b) (F k b)
  have hNsrc : ∀ k b, (N k b).source = neckDomain (ε' k b) := fun k b =>
    flipNeck_source _ _ (hsrc k b)
  have hNtgt : ∀ k b, (N k b).target = (N₀ k b).target := fun k b =>
    flipNeck_target _ _
  have hNapp : ∀ k b q, N k b q = N₀ k b ((F k b) q.1, q.2) := fun k b q =>
    flipNeck_apply _ _ q
  have hor : ∀ k b, NeckPreservesAt (N k b) 0 ↔ b = false := hF
  have hsrc_iff : ∀ k b (q : EuclideanSpace ℝ (Fin 2) × ℝ), q ∈ (N k b).source →
      ((F k b) q.1, q.2) ∈ (N₀ k b).source := by
    intro k b q hq
    rw [hsrc, mem_neckDomain_flip_iff (F k b)]
    rwa [hNsrc] at hq
  have hpre : ∀ k b {z : W.Carrier}, z ∈ (N₀ k b).target →
      ∃ q, q ∈ (N₀ k b).source ∧ N₀ k b q = z := fun k b z hz =>
    ⟨(N₀ k b).symm z, (N₀ k b).map_target hz, (N₀ k b).right_inv hz⟩
  have hprodF : ∀ k b (z : ClosedCell 2) (τ : ℝ) (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      0 ≤ τ → τ < 2 * (1 / 8) →
      (w : EuclideanSpace ℝ (Fin 2)) =
        ((F k b).trans (A k b)) (P k b (‖(z : EuclideanSpace ℝ (Fin 2))‖ ^ 2) • z) →
      (t : ℝ) = endCoord b (T k b τ) →
      N k b ((z : EuclideanSpace ℝ (Fin 2)), τ) = (C.handle k).map (w, t) := by
    intro k b z τ w t hτ hτ' hw ht
    rw [hNapp]
    let z' : ClosedCell 2 := ⟨F k b z, by rw [LinearIsometryEquiv.norm_map]; exact z.2⟩
    have := hprodN k b z' τ w t hτ hτ' ?_ ht
    · exact this
    · rw [hw]
      simp only [z', LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.norm_map, map_smul]
  have hballcase : ∀ k b k' b' (q q' : EuclideanSpace ℝ (Fin 2) × ℝ), (k, b) ≠ (k', b') →
      q ∈ (N₀ k b).source → q' ∈ (N₀ k' b').source → N₀ k' b' q' = N₀ k b q → q.2 ≤ 0 →
      False := by
    intro k b k' b' q q' hne hq hq' hqq' h0
    have hzO := hNO k b hq h0
    have hzB := (hball k b hq).mpr h0
    by_cases h0' : q'.2 ≤ 0
    · have hzO' := hNO k' b' hq' h0'
      rw [hqq'] at hzO'
      exact Set.disjoint_left.mp (hOd hne) hzO hzO'
    · apply hnotball k' b' hq' (not_le.mp h0')
      rw [hqq']
      exact mem_iUnion.mpr ⟨_, hzB⟩
  refine ⟨1 / 8, by norm_num, le_rfl, N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k b q hq
    rw [hNsrc]
    have := hε' k b
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  · intro k b k' b' hne
    rw [Set.disjoint_left, hNtgt, hNtgt]
    intro z hz hz'
    obtain ⟨q, hq, rfl⟩ := hpre k b hz
    obtain ⟨q', hq', hqq'⟩ := hpre k' b' hz'
    by_cases h0 : q.2 ≤ 0
    · exact hballcase k b k' b' q q' hne hq hq' hqq' h0
    by_cases h0' : q'.2 ≤ 0
    · exact hballcase k' b' k b q' q (Ne.symm hne) hq' hq hqq'.symm h0'
    have hp : 0 < q.2 := not_le.mp h0
    have hp' : 0 < q'.2 := not_le.mp h0'
    by_cases h1 : ‖q.1‖ ≤ 1
    · have hzH := (hhandle k b hq).mpr ⟨hp.le, h1⟩
      by_cases h1' : ‖q'.1‖ ≤ 1
      · have hzH' := (hhandle k' b' hq').mpr ⟨hp'.le, h1'⟩
        rw [hqq'] at hzH'
        have hkk : k = k' := by
          by_contra hkk
          exact Set.disjoint_left.mp (C.handle_disjoint hkk) hzH hzH'
        subst hkk
        have hbb : b ≠ b' := fun hbb => hne (by rw [hbb])
        obtain ⟨w, t, ⟨s, ⟨y, hy, rfl⟩, hst⟩, hwt⟩ := hheight k b hq hp.le h1
        obtain ⟨w', t', ⟨s', ⟨y', hy', rfl⟩, hst'⟩, hwt'⟩ := hheight k b' hq' hp'.le h1'
        rw [hqq', hwt] at hwt'
        have htt0 := congrArg (fun r : ClosedCell 2 × Icc (0 : ℝ) 1 => (r.2 : ℝ))
          ((C.handle k).injective hwt')
        simp only at htt0
        have htt : endCoord b (σ k b y) = endCoord b' (σ k b' y') := by rw [hst, hst', htt0]
        cases b <;> cases b'
        · exact hbb rfl
        · have := hsep k y hy y' hy'
          simp only [endCoord, Bool.false_eq_true, ite_false, ite_true] at htt
          linarith
        · have := hsep k y' hy' y hy
          simp only [endCoord, Bool.false_eq_true, ite_false, ite_true] at htt
          linarith
        · exact hbb rfl
      · have hq'' := hquad k' b' hq' hp' (not_le.mp h1')
        rw [hqq'] at hq''
        exact hq''.2 (Or.inr (mem_iUnion.mpr ⟨k, hzH⟩))
    · have hq'' := hquad k b hq hp (not_le.mp h1)
      by_cases h1' : ‖q'.1‖ ≤ 1
      · have hzH' := (hhandle k' b' hq').mpr ⟨hp'.le, h1'⟩
        rw [hqq'] at hzH'
        exact hq''.2 (Or.inr (mem_iUnion.mpr ⟨k', hzH'⟩))
      · have hq''' := hquad k' b' hq' hp' (not_le.mp h1')
        rw [hqq'] at hq'''
        exact Set.disjoint_left.mp (C.rim_disjoint k b k' b' hne) hq''.1 hq'''.1
  · intro k b q hq
    rw [hNapp]
    exact hball k b (hsrc_iff k b q hq)
  · intro k b q hq
    rw [hNapp]
    have h := hhandle k b (hsrc_iff k b q hq)
    simp only [LinearIsometryEquiv.norm_map] at h
    exact h
  · intro k b q hq
    rw [hNapp, ← neckRounding_flip (F k b) (1 / 8) q]
    exact hunion k b ((mem_neckDomain_flip_iff (F k b)).mpr hq)
  · rintro k b z ⟨hz, hzp⟩
    rw [hNtgt] at hz
    obtain ⟨q, hq, rfl⟩ := hpre k b hz
    by_cases h0 : q.2 ≤ 0
    · exact Or.inl ((hball k b hq).mpr h0)
    · by_cases h1 : ‖q.1‖ ≤ 1
      · exact Or.inr ((hhandle k b hq).mpr ⟨(not_le.mp h0).le, h1⟩)
      · exact ((hquad k b hq (not_le.mp h0) (not_le.mp h1)).2 hzp).elim
  · intro k b p hp
    obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hfillet k b hp
    refine ⟨((F k b).symm q.1, q.2), ⟨?_, ?_⟩, ?_⟩
    · rw [← mem_neckDomain_flip_iff (F k b)]
      simpa only [LinearIsometryEquiv.apply_symm_apply] using hq1
    · rw [← neckRounding_flip (F k b) (1 / 8)]
      simpa only [LinearIsometryEquiv.apply_symm_apply] using hq2
    · rw [hNapp]
      simp only [LinearIsometryEquiv.apply_symm_apply]
  · intro k
    refine ⟨fun b => (F k b).trans (A k b), ?_, P k, T k, fun b => hP k b, fun b => hT k b,
      fun b => hP1 k b, fun b => hPpos k b, fun b => hPmono k b, fun b => hT0 k b,
      fun b => hTd k b, ?_, fun b => hprodF k b⟩
    · have hE4 := neckPreservesAt_iff_det_mul_neg (C.handle k) (N k false) (N k true)
        (δ := 2 * (1 / 8)) (by norm_num) (by linarith [hε' k false]) (by linarith [hε' k true])
        (hNsrc k false) (hNsrc k true) ((F k false).trans (A k false))
        ((F k true).trans (A k true)) (P k false) (P k true) (T k false) (T k true)
        (hP k false) (hP k true) (hT k false) (hT k true)
        (hPpos k false) (hPpos k true) (hT0 k false)
        (hT0 k true) (hTd k false) (hTd k true) (hT1 k false) (hT1 k true) (hprodF k false)
        (hprodF k true)
      have hL : ¬ (NeckPreservesAt (N k false) 0 ↔ NeckPreservesAt (N k true) 0) := by
        rw [hor, hor]
        simp
      have hnn := not_lt.mp (fun h => hL (hE4.mpr h))
      rcases LinearEquiv.det_linearIsometryEquiv_eq_one_or_neg_one ((F k false).trans (A k false)) with
        h1 | h1 <;>
      rcases LinearEquiv.det_linearIsometryEquiv_eq_one_or_neg_one ((F k true).trans (A k true)) with
        h2 | h2 <;>
      simp only [h1, h2] at hnn ⊢ <;> norm_num at hnn
    · obtain ⟨y, hy, hyT⟩ := hTσ k false
      obtain ⟨y', hy', hyT'⟩ := hTσ k true
      rw [← hyT, ← hyT']
      exact hsep k y hy y' hy'
  · intro k x₀ x₁ hx₀ hx₁
    have h0 : ∀ k b, (0 : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ (N k b).source := by
      intro k b
      rw [hNsrc]
      have := hε'pos k b
      refine ⟨?_, ?_⟩ <;> simp <;> linarith
    have hE5 := PieceEmbedding.neckPreservesAt_iff_ballNeckDetAmb (C.ball (finRotate C.len k))
      (C.ballModel _) (h0 _ false) (h0 k true) x₀ x₁ hx₀ hx₁
    have hL : ¬ (NeckPreservesAt (N (finRotate C.len k) false) 0 ↔
        NeckPreservesAt (N k true) 0) := by
      rw [hor, hor]
      simp
    have hle := not_lt.mp (fun h => hL (hE5.mpr h))
    have hne := mul_ne_zero
      (ballNeckDetAmb_ne_zero (C.ball (finRotate C.len k)) (C.ballModel _) x₀ _
        (h0 (finRotate C.len k) false))
      (ballNeckDetAmb_ne_zero (C.ball (finRotate C.len k)) (C.ballModel _) x₁ _ (h0 k true))
    exact lt_of_le_of_ne hle hne

theorem BallHandleCycle.exists_necks_centre_mem {W : CompactCarrier.{u}} (C : BallHandleCycle W)
    (hprod : C.RimProduct) (hint : ∀ k, range (C.ball k).map ⊆ (W.interior : Set W.Carrier)) :
    ∃ ε : ℝ, 0 < ε ∧
    ∃ N : Fin C.len → Bool → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model
        (EuclideanSpace ℝ (Fin 2) × ℝ) W.Carrier ∞,
      (∀ k b, N k b 0 ∈ range (C.ball (rimBall C.len k b)).map ∩ range (C.handle k).map) ∧
      ∀ k b k' b', (k, b) ≠ (k', b') →
        Disjoint (N k b '' closedNeckDomain ε) (N k' b' '' closedNeckDomain ε) := by
  obtain ⟨ε, hε, -, N, hsrc, hdisj, hball, hhandle, -⟩ := C.exists_necks_of_rimProduct hprod hint
  have htwo : (0 : ℝ) ≤ 2 * ε := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hε.le
  have hbox : (0 : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ closedNeckDomain ε := by
    constructor
    · change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 + 2 * ε
      rw [norm_zero]
      exact add_nonneg zero_le_one htwo
    · change |(0 : ℝ)| ≤ 2 * ε
      rw [abs_zero]
      exact htwo
  have himg : ∀ k b, N k b '' closedNeckDomain ε ⊆ (N k b).target := fun k b =>
    image_subset_iff.mpr fun q hq => (N k b).map_source (hsrc k b hq)
  refine ⟨ε, hε, N, ?_, ?_⟩
  · intro k b
    refine ⟨(hball k b (hsrc k b hbox)).mpr le_rfl,
      (hhandle k b (hsrc k b hbox)).mpr ⟨le_rfl, ?_⟩⟩
    change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1
    rw [norm_zero]
    exact zero_le_one
  · intro k b k' b' hne
    exact (hdisj k b k' b' hne).mono (himg k b) (himg k' b')

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
