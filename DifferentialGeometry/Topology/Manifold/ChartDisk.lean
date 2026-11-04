module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import DifferentialGeometry.Topology.ClosedBall.UnitDisk
public import DifferentialGeometry.Topology.Morse.Defs
public import DifferentialGeometry.Analysis.Calculus.BumpFunction.TwoCenter

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

def isChartDisk (e : Disk n → M) : Prop :=
  ∃ (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
    φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M ∧ 0 < r ∧ closedBall c r ⊆ φ.target ∧
      ∀ x : Disk n, e x = φ.symm (c + r • (x : EuclideanSpace ℝ (Fin n)))

private theorem add_smul_mem_closedBall {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) (x : Disk n) :
    c + r • (x : EuclideanSpace ℝ (Fin n)) ∈ closedBall c r := by
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr]
  calc r * ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ r * 1 := by
        gcongr
        exact mem_closedBall_zero_iff.1 x.2
    _ = r := mul_one r

private theorem inv_smul_mem_closedBall_iff {v : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) :
    r⁻¹ • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↔ ‖v‖ ≤ r := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
    inv_mul_le_iff₀ hr, mul_one]

private theorem inv_smul_mem_ball_iff {v : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) :
    r⁻¹ • v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ↔ ‖v‖ < r := by
  rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
    inv_mul_lt_iff₀ hr, mul_one]

private theorem inv_smul_mem_sphere_iff {v : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) :
    r⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↔ ‖v‖ = r := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · intro h
    have := congrArg (r * ·) h
    simpa [mul_inv_cancel_left₀ hr.ne'] using this
  · intro h
    rw [h, inv_mul_cancel₀ hr.ne']

section NoChartedSpace

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

private theorem mem_image_chartDisk_iff
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall c r ⊆ φ.target)
    {e : Disk n → M}
    (he : ∀ x : Disk n, e x = φ.symm (c + r • (x : EuclideanSpace ℝ (Fin n))))
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT : T ⊆ closedBall 0 1) {z : M} :
    z ∈ e '' (Subtype.val ⁻¹' T) ↔ z ∈ φ.source ∧ r⁻¹ • (φ z - c) ∈ T := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmem : c + r • (x : EuclideanSpace ℝ (Fin n)) ∈ φ.target :=
      hsub (add_smul_mem_closedBall hr x)
    rw [he x]
    refine ⟨φ.map_target hmem, ?_⟩
    rw [φ.right_inv hmem, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul]
    exact hx
  · rintro ⟨hz, hT'⟩
    refine ⟨⟨r⁻¹ • (φ z - c), hT hT'⟩, hT', ?_⟩
    rw [he]
    simp only
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel, φ.left_inv hz]

private theorem mem_range_chartDisk_iff
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall c r ⊆ φ.target)
    {e : Disk n → M}
    (he : ∀ x : Disk n, e x = φ.symm (c + r • (x : EuclideanSpace ℝ (Fin n))))
    {z : M} : z ∈ range e ↔ z ∈ φ.source ∧ ‖φ z - c‖ ≤ r := by
  rw [← image_univ, ← Subtype.coe_preimage_self (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
    mem_image_chartDisk_iff hr hsub he subset_rfl, inv_smul_mem_closedBall_iff hr]

private theorem mem_image_diskInterior_iff
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall c r ⊆ φ.target)
    {e : Disk n → M}
    (he : ∀ x : Disk n, e x = φ.symm (c + r • (x : EuclideanSpace ℝ (Fin n))))
    {z : M} : z ∈ e '' diskInterior n ↔ z ∈ φ.source ∧ ‖φ z - c‖ < r := by
  rw [diskInterior, mem_image_chartDisk_iff hr hsub he ball_subset_closedBall,
    inv_smul_mem_ball_iff hr]

private theorem mem_image_diskSphere_iff
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall c r ⊆ φ.target)
    {e : Disk n → M}
    (he : ∀ x : Disk n, e x = φ.symm (c + r • (x : EuclideanSpace ℝ (Fin n))))
    {z : M} : z ∈ e '' diskSphere n ↔ z ∈ φ.source ∧ ‖φ z - c‖ = r := by
  rw [diskSphere, mem_image_chartDisk_iff hr hsub he sphere_subset_closedBall,
    inv_smul_mem_sphere_iff hr]

end NoChartedSpace

section NoChartedSpace

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

private noncomputable def chartTwoCenterBump
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : M → ℝ :=
  φ.source.indicator (g ∘ φ)

private theorem chartTwoCenterBump_apply_of_mem
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x : M} (hx : x ∈ φ.source) :
    chartTwoCenterBump φ g x = g (φ x) :=
  Set.indicator_of_mem hx _

private theorem chartTwoCenterBump_apply_of_notMem
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x : M} (hx : x ∉ φ.source) :
    chartTwoCenterBump φ g x = 0 :=
  Set.indicator_of_notMem hx _

private theorem chartTwoCenterBump_symm_apply
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ φ.target) :
    chartTwoCenterBump φ g (φ.symm y) = g y := by
  rw [chartTwoCenterBump_apply_of_mem (φ.map_target hy), φ.right_inv hy]

private theorem chartTwoCenterBump_pred_iff
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {P : ℝ → Prop} (hP : ¬ P 0) (x : M) :
    P (chartTwoCenterBump φ g x) ↔ x ∈ φ.source ∧ P (g (φ x)) := by
  by_cases hx : x ∈ φ.source
  · rw [chartTwoCenterBump_apply_of_mem hx]
    exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  · rw [chartTwoCenterBump_apply_of_notMem hx]
    exact ⟨fun h => absurd h hP, fun h => absurd h.1 hx⟩

private theorem chartTwoCenterBump_support_subset
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hzero : ∀ y, y ∉ K → g y = 0) :
    Function.support (chartTwoCenterBump φ g) ⊆ φ.symm '' K := by
  intro x hx
  rw [Function.mem_support] at hx
  by_cases hxs : x ∈ φ.source
  · rw [chartTwoCenterBump_apply_of_mem hxs] at hx
    by_contra hK
    exact hx (hzero _ fun hmem => hK ⟨φ x, hmem, φ.left_inv hxs⟩)
  · exact absurd (chartTwoCenterBump_apply_of_notMem hxs) hx

end NoChartedSpace

private theorem chartTwoCenterBump_contMDiff [T2Space M] [IsManifold (𝓡 n) ∞ M]
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    (hKsub : K ⊆ φ.target)
    (hzero : ∀ y, y ∉ K → g y = 0) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (chartTwoCenterBump φ g) := by
  have hsupp : Function.support (chartTwoCenterBump φ g) ⊆ φ.symm '' K :=
    chartTwoCenterBump_support_subset hzero
  have hKc' : IsCompact (φ.symm '' K) := hKc.image_of_continuousOn
    (φ.continuousOn_symm.mono hKsub)
  have hts : tsupport (chartTwoCenterBump φ g) ⊆ φ.source :=
    (closure_minimal hsupp hKc'.isClosed).trans (by
      rintro _ ⟨y, hy, rfl⟩
      exact φ.map_target (hKsub hy))
  refine contMDiff_of_tsupport fun x hx => ?_
  have hxs : x ∈ φ.source := hts hx
  have hev : chartTwoCenterBump φ g =ᶠ[𝓝 x] g ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hxs] with z hz
    exact chartTwoCenterBump_apply_of_mem hz
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  exact (hg.contMDiff.contMDiffAt.comp x
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ)).contMDiffAt
      (φ.open_source.mem_nhds hxs)))

private theorem not_isCriticalPointAt_of_chart [IsManifold (𝓡 n) ∞ M]
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfg : ∀ y ∈ φ.target, f (φ.symm y) = g y) {x : M} (hx : x ∈ φ.source)
    (hg : ¬ HasFDerivAt g (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (φ x)) :
    ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt (𝓡 n) f x := by
  intro h
  unfold DifferentialGeometry.Topology.Morse.IsCriticalPointAt at h
  have hf' : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) f x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x) :=
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [h] at hf'
  have hx' : φ.symm (φ x) = x := φ.left_inv hx
  have hf'' : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) f (φ.symm (φ x)) 0 := by
    rw [hx']
    exact hf'
  have hsymm : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) φ.symm (φ x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) φ.symm (φ x)) :=
    (mdifferentiableAt_atlas_symm hφ (φ.map_source hx)).hasMFDerivAt
  have hcomp := hf''.comp (φ x) hsymm
  rw [ContinuousLinearMap.zero_comp] at hcomp
  have hF : HasFDerivAt (f ∘ φ.symm) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (φ x) :=
    hasMFDerivAt_iff_hasFDerivAt.1 hcomp
  apply hg
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with y hy
  exact (hfg y hy).symm

theorem exists_chartDisks_and_separating_function (hn : 1 ≤ n) {U : Set M}
    [T2Space M] [IsManifold (𝓡 n) ∞ M]
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ e₀ e₁ : Disk n → M, ∃ f : M → ℝ,
      isChartDisk e₀ ∧ isChartDisk e₁ ∧ Disjoint (range e₀) (range e₁) ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ x, f x ∈ Icc (-1) 1) ∧
      f ⁻¹' Iic (-1/2) = range e₀ ∧ f ⁻¹' Ici (1/2) = range e₁ ∧
      f ⁻¹' Iio (-1/2) = e₀ '' diskInterior n ∧
      f ⁻¹' Ioi (1/2) = e₁ '' diskInterior n ∧
      f ⁻¹' {-1/2} = e₀ '' diskSphere n ∧
      f ⁻¹' {1/2} = e₁ '' diskSphere n ∧
      (∀ x, f x = -1/2 ∨ f x = 1/2 →
        mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0) := by
  obtain ⟨p, hpU⟩ := hne
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) p with hφ_def
  have hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ p
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.mem_nhds_iff.1 ((φ.isOpen_inter_preimage_symm hU).mem_nhds
      ⟨mem_chart_target (EuclideanSpace ℝ (Fin n)) p,
        by
          change φ.symm (φ p) ∈ U
          rw [φ.left_inv (mem_chart_source _ p)]
          exact hpU⟩)
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 :=
    ⟨EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ), by simp⟩
  set R : ℝ := ρ / 8 with hR_def
  have hR : 0 < R := by positivity
  set c₀ : EuclideanSpace ℝ (Fin n) := φ p + (4 * R) • v with hc₀_def
  set c₁ : EuclideanSpace ℝ (Fin n) := φ p - (4 * R) • v with hc₁_def
  have hsep : ‖c₀ - c₁‖ = 8 * R := by
    have : c₀ - c₁ = (8 * R) • v := by
      rw [hc₀_def, hc₁_def]
      rw [show (8 * R) • v = (4 * R) • v + (4 * R) • v by rw [← add_smul]; ring_nf]
      abel
    rw [this, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hsep' : 3 * R ≤ ‖c₀ - c₁‖ := by rw [hsep]; linarith
  have hc₀p : ‖c₀ - φ p‖ = 4 * R := by
    rw [hc₀_def, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hc₁p : ‖c₁ - φ p‖ = 4 * R := by
    rw [hc₁_def, sub_sub_cancel_left, norm_neg, norm_smul, hv, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlocal : closedBall c₀ (3 / 2 * R) ∪ closedBall c₁ (3 / 2 * R) ⊆
      φ.target ∩ φ.symm ⁻¹' U := by
    intro y hy
    apply hball
    rw [mem_ball_iff_norm]
    rcases hy with hy | hy
    · rw [mem_closedBall_iff_norm] at hy
      have := norm_sub_le_norm_sub_add_norm_sub y c₀ (φ p)
      linarith
    · rw [mem_closedBall_iff_norm] at hy
      have := norm_sub_le_norm_sub_add_norm_sub y c₁ (φ p)
      linarith
  have hsub : closedBall c₀ (3 / 2 * R) ∪ closedBall c₁ (3 / 2 * R) ⊆
      φ.target := hlocal.trans inter_subset_left
  have hsub₀ : closedBall c₀ R ⊆ φ.target :=
    (closedBall_subset_closedBall (by linarith)).trans (subset_union_left.trans hsub)
  have hsub₁ : closedBall c₁ R ⊆ φ.target :=
    (closedBall_subset_closedBall (by linarith)).trans (subset_union_right.trans hsub)
  set e₀ : Disk n → M := fun x => φ.symm (c₀ + R • (x : EuclideanSpace ℝ (Fin n)))
    with he₀_def
  set e₁ : Disk n → M := fun x => φ.symm (c₁ + R • (x : EuclideanSpace ℝ (Fin n)))
    with he₁_def
  have he₀ : ∀ x : Disk n,
      e₀ x = φ.symm (c₀ + R • (x : EuclideanSpace ℝ (Fin n))) := fun _ => rfl
  have he₁ : ∀ x : Disk n,
      e₁ x = φ.symm (c₁ + R • (x : EuclideanSpace ℝ (Fin n))) := fun _ => rfl
  obtain ⟨g, hg_smooth, hg_bounds, hg_le, hg_ge, hg_eqneg, hg_eqpos,
    hg_halfneg, hg_halfpos, hg_derivneg, hg_derivpos, hg_zero⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_twoCenterBump
      (E := EuclideanSpace ℝ (Fin n)) (c₀ := c₀) (c₁ := c₁) (R := R) hR hsep'
  have hzero : ∀ y, y ∉ closedBall c₀ (3 / 2 * R) ∪ closedBall c₁ (3 / 2 * R) →
      g y = 0 := by
    intro y hy
    simp only [mem_union, mem_closedBall_iff_norm, not_or, not_le] at hy
    exact hg_zero y hy.1.le hy.2.le
  set f : M → ℝ := chartTwoCenterBump φ g with hf_def
  have hsmooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f :=
    chartTwoCenterBump_contMDiff hφ hg_smooth
      ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)) hsub hzero
  have hKc : IsCompact (φ.symm '' (closedBall c₀ (3 / 2 * R) ∪
      closedBall c₁ (3 / 2 * R))) :=
    ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).image_of_continuousOn
      (φ.continuousOn_symm.mono hsub)
  have hsupp : Function.support f ⊆ φ.symm '' (closedBall c₀ (3 / 2 * R) ∪
      closedBall c₁ (3 / 2 * R)) := chartTwoCenterBump_support_subset hzero
  have hcompact : HasCompactSupport f :=
    hKc.of_isClosed_subset (isClosed_tsupport f) (closure_minimal hsupp hKc.isClosed)
  have htsU : tsupport f ⊆ U :=
    (closure_minimal hsupp hKc.isClosed).trans (by
      rintro _ ⟨y, hy, rfl⟩
      exact (hlocal hy).2)
  have hgle (y : EuclideanSpace ℝ (Fin n)) : g y ≤ -1/2 ↔ ‖y - c₀‖ ≤ R := by
    simpa only [mem_closedBall, dist_eq_norm] using hg_le y
  have hgge (y : EuclideanSpace ℝ (Fin n)) : 1/2 ≤ g y ↔ ‖y - c₁‖ ≤ R := by
    simpa only [mem_closedBall, dist_eq_norm] using hg_ge y
  have hgeg (y : EuclideanSpace ℝ (Fin n)) : g y = -1/2 ↔ ‖y - c₀‖ = R := hg_eqneg y
  have hgep (y : EuclideanSpace ℝ (Fin n)) : g y = 1/2 ↔ ‖y - c₁‖ = R := hg_eqpos y
  have hglt (y : EuclideanSpace ℝ (Fin n)) : g y < -1/2 ↔ ‖y - c₀‖ < R := by
    constructor
    · intro h
      have h1 : ‖y - c₀‖ ≤ R := (hgle y).mp h.le
      have h2 : ‖y - c₀‖ ≠ R := by
        intro hEq
        have h3 : g y = -1/2 := (hgeg y).mpr hEq
        linarith
      exact lt_of_le_of_ne h1 h2
    · intro h
      have h1 : g y ≤ -1/2 := (hgle y).mpr h.le
      have h2 : g y ≠ -1/2 := by
        intro hEq
        have h3 : ‖y - c₀‖ = R := (hgeg y).mp hEq
        linarith
      exact lt_of_le_of_ne h1 h2
  have hggt (y : EuclideanSpace ℝ (Fin n)) : 1/2 < g y ↔ ‖y - c₁‖ < R := by
    constructor
    · intro h
      have h1 : ‖y - c₁‖ ≤ R := (hgge y).mp h.le
      have h2 : ‖y - c₁‖ ≠ R := by
        intro hEq
        have h3 : g y = 1/2 := (hgep y).mpr hEq
        linarith
      exact lt_of_le_of_ne h1 h2
    · intro h
      have h1 : 1/2 ≤ g y := (hgge y).mpr h.le
      have h2 : g y ≠ 1/2 := by
        intro hEq
        have h3 : ‖y - c₁‖ = R := (hgep y).mp hEq
        linarith
      exact lt_of_le_of_ne h1 (Ne.symm h2)
  refine ⟨e₀, e₁, f, ⟨φ, c₀, R, hφ, hR, hsub₀, he₀⟩,
    ⟨φ, c₁, R, hφ, hR, hsub₁, he₁⟩, ?_, hsmooth, hcompact, htsU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx₀ hx₁
    rw [mem_range_chartDisk_iff hR hsub₀ he₀] at hx₀
    rw [mem_range_chartDisk_iff hR hsub₁ he₁] at hx₁
    have := norm_sub_le_norm_sub_add_norm_sub c₀ (φ x) c₁
    rw [norm_sub_rev c₀ (φ x), hsep] at this
    linarith [hx₀.2, hx₁.2]
  · intro x
    by_cases hx : x ∈ φ.source
    · rw [hf_def, chartTwoCenterBump_apply_of_mem hx]
      exact hg_bounds (φ x)
    · rw [hf_def, chartTwoCenterBump_apply_of_notMem hx]
      norm_num
  · ext x
    rw [mem_preimage, mem_Iic, hf_def,
      chartTwoCenterBump_pred_iff (P := fun t => t ≤ -1/2) (by norm_num),
      mem_range_chartDisk_iff hR hsub₀ he₀]
    constructor
    · rintro ⟨hx, hxle⟩
      exact ⟨hx, (hgle (φ x)).mp hxle⟩
    · rintro ⟨hx, hxle⟩
      exact ⟨hx, (hgle (φ x)).mpr hxle⟩
  · ext x
    rw [mem_preimage, mem_Ici, hf_def,
      chartTwoCenterBump_pred_iff (P := fun t => 1/2 ≤ t) (by norm_num),
      mem_range_chartDisk_iff hR hsub₁ he₁]
    constructor
    · rintro ⟨hx, hxge⟩
      exact ⟨hx, (hgge (φ x)).mp hxge⟩
    · rintro ⟨hx, hxge⟩
      exact ⟨hx, (hgge (φ x)).mpr hxge⟩
  · ext x
    rw [mem_preimage, mem_Iio, hf_def,
      chartTwoCenterBump_pred_iff (P := fun t => t < -1/2) (by norm_num),
      mem_image_diskInterior_iff hR hsub₀ he₀]
    constructor
    · rintro ⟨hx, hxlt⟩
      exact ⟨hx, (hglt (φ x)).mp hxlt⟩
    · rintro ⟨hx, hxlt⟩
      exact ⟨hx, (hglt (φ x)).mpr hxlt⟩
  · ext x
    rw [mem_preimage, mem_Ioi, hf_def,
      chartTwoCenterBump_pred_iff (P := fun t => 1/2 < t) (by norm_num),
      mem_image_diskInterior_iff hR hsub₁ he₁]
    constructor
    · rintro ⟨hx, hxgt⟩
      exact ⟨hx, (hggt (φ x)).mp hxgt⟩
    · rintro ⟨hx, hxgt⟩
      exact ⟨hx, (hggt (φ x)).mpr hxgt⟩
  · ext x
    rw [mem_preimage, mem_singleton_iff, hf_def,
      chartTwoCenterBump_pred_iff (P := fun t => t = -1/2) (by norm_num),
      mem_image_diskSphere_iff hR hsub₀ he₀]
    constructor
    · rintro ⟨hx, hxeq⟩
      exact ⟨hx, (hgeg (φ x)).mp hxeq⟩
    · rintro ⟨hx, hxeq⟩
      exact ⟨hx, (hgeg (φ x)).mpr hxeq⟩
  · ext x
    rw [mem_preimage, mem_singleton_iff, hf_def,
      chartTwoCenterBump_pred_iff (P := fun t => t = 1/2) (by norm_num),
      mem_image_diskSphere_iff hR hsub₁ he₁]
    constructor
    · rintro ⟨hx, hxeq⟩
      exact ⟨hx, (hgep (φ x)).mp hxeq⟩
    · rintro ⟨hx, hxeq⟩
      exact ⟨hx, (hgep (φ x)).mpr hxeq⟩
  · intro x hx
    have hfg : ∀ y ∈ φ.target, f (φ.symm y) = g y := fun y hy =>
      chartTwoCenterBump_symm_apply hy
    rcases hx with hx | hx
    · have hx' : x ∈ e₀ '' diskSphere n := by
        rw [← show f ⁻¹' {-1/2} = e₀ '' diskSphere n from by
          ext z
          rw [mem_preimage, mem_singleton_iff, hf_def,
            chartTwoCenterBump_pred_iff (P := fun t => t = -1/2) (by norm_num),
            mem_image_diskSphere_iff hR hsub₀ he₀]
          constructor
          · rintro ⟨hz, hzeq⟩
            exact ⟨hz, (hgeg (φ z)).mp hzeq⟩
          · rintro ⟨hz, hzeq⟩
            exact ⟨hz, (hgeg (φ z)).mpr hzeq⟩]
        exact hx
      rw [mem_image_diskSphere_iff hR hsub₀ he₀] at hx'
      exact not_isCriticalPointAt_of_chart hφ hsmooth hfg hx'.1
        (hg_derivneg (φ x) hx'.2)
    · have hx' : x ∈ e₁ '' diskSphere n := by
        rw [← show f ⁻¹' {1/2} = e₁ '' diskSphere n from by
          ext z
          rw [mem_preimage, mem_singleton_iff, hf_def,
            chartTwoCenterBump_pred_iff (P := fun t => t = 1/2) (by norm_num),
            mem_image_diskSphere_iff hR hsub₁ he₁]
          constructor
          · rintro ⟨hz, hzeq⟩
            exact ⟨hz, (hgep (φ z)).mp hzeq⟩
          · rintro ⟨hz, hzeq⟩
            exact ⟨hz, (hgep (φ z)).mpr hzeq⟩]
        exact hx
      rw [mem_image_diskSphere_iff hR hsub₁ he₁] at hx'
      exact not_isCriticalPointAt_of_chart hφ hsmooth hfg hx'.1
        (hg_derivpos (φ x) hx'.2)

end DifferentialGeometry.Topology
