module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Clamp.Smooth
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpaceExtension

public section

open Filter Set
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_contDiff_compactSupport_extension_on_isCompact
    {n : ℕ∞} {f : E → F} {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ n f U) :
    ∃ g : E → F, ContDiff ℝ n g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝ˢ K] f := by
  obtain ⟨χ, hχsmooth, hχcompact, hχone, hχsupport, _⟩ :=
    exists_mfd_bump (I := 𝓘(ℝ, E)) hK hU hKU
  let g : E → F := fun x => χ x • f x
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) n g := by
    apply contMDiff_of_tsupport
    intro x hx
    have hxχ : x ∈ tsupport χ := (tsupport_smul_subset_left χ f) hx
    have hfx : ContDiffAt ℝ n f x := (hf x (hχsupport hxχ)).contDiffAt
      (hU.mem_nhds (hχsupport hxχ))
    exact (hχsmooth.of_le (by exact_mod_cast le_top)).contMDiffAt.smul hfx.contMDiffAt
  refine ⟨g, contMDiff_iff_contDiff.mp hg, ?_, ?_⟩
  · exact hχcompact.smul_right
  · filter_upwards [hχone] with x hx
    simp only [g, hx, Pi.one_apply, one_smul]

theorem exists_contDiff_eqOn_cthickening
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {φ : E → ℝ} (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ Ω) :
    ∃ δ, 0 < δ ∧ ∃ φExt : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φExt ∧
      Metric.cthickening δ K ⊆ Ω ∧ EqOn φExt φ (Metric.cthickening δ K) := by
  obtain ⟨g, hg_smooth, _hg_compact, hg_eq⟩ :=
    exists_contDiff_compactSupport_extension_on_isCompact hK hΩ hKΩ hφ
  obtain ⟨W, hW_open, hKW, hW_eq⟩ := eventually_nhdsSet_iff_exists.mp hg_eq
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open (hΩ.inter hW_open)
    (fun x hx => ⟨hKΩ hx, hKW hx⟩)
  exact ⟨δ, hδ, g, hg_smooth, fun x hx => (hδU hx).1, fun x hx => hW_eq x (hδU hx).2⟩

end DifferentialGeometry.Analysis

section Local

namespace DifferentialGeometry
namespace Analysis

open Filter Set
open scoped ContDiff

noncomputable section

theorem exists_contDiff_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞) (f : E → F) (c : E)
    (hf : ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ n f (Metric.ball c r)) :
    ∃ g : E → F, ContDiff ℝ n g ∧ g =ᶠ[nhds c] f := by
  rcases hf with ⟨r, hr, hfOn⟩
  have hK : IsCompact (Metric.closedBall c (r / 2)) := isCompact_closedBall c (r / 2)
  have hKU : Metric.closedBall c (r / 2) ⊆ Metric.ball c r :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨g, hg, -, hgeq⟩ :=
    exists_contDiff_compactSupport_extension_on_isCompact hK Metric.isOpen_ball hKU hfOn
  have hc : c ∈ Metric.closedBall c (r / 2) := by
    rw [Metric.mem_closedBall, dist_self]
    linarith
  exact ⟨g, hg, hgeq.filter_mono (nhds_le_nhdsSet hc)⟩

end

end Analysis
end DifferentialGeometry
end Local

section Ball

noncomputable section

open Set
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_contDiff_compactSupport_eq_near_closedBall
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball (0 : E) R)) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∀ z ∈ Metric.closedBall (0 : E) r, F =ᶠ[𝓝 z] f := by
  have hr' : max r 0 = r := max_eq_left hr
  obtain ⟨F, hF, hFc, hFeq⟩ :=
    exists_contDiff_compactSupport_extension_on_isCompact
      (isCompact_closedBall (0 : E) (max r 0)) Metric.isOpen_ball
      (by rw [hr']; exact Metric.closedBall_subset_ball hrR) hf
  rw [hr'] at hFeq
  exact ⟨F, hF, hFc, fun z hz => hFeq.filter_mono (nhds_le_nhdsSet hz)⟩

theorem exists_contDiff_nonneg_compactSupport_eq_near_closedBall
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball (0 : E) R))
    (hn : ∀ z ∈ Metric.ball (0 : E) R, 0 ≤ f z) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀ z, 0 ≤ F z) ∧
      ∀ z ∈ Metric.closedBall (0 : E) r, F =ᶠ[𝓝 z] f := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  obtain ⟨t, hrt, hts⟩ := exists_between hrs
  obtain ⟨G, hG, _, heq⟩ :=
    exists_contDiff_compactSupport_eq_near_closedBall (hr.trans hrs.le) hsR hf
  let b : ContDiffBump (0 : E) := ⟨t, s, hr.trans_lt hrt, hts⟩
  refine ⟨fun z => b z * G z, b.contDiff.mul hG, b.hasCompactSupport.mul_right, ?_, ?_⟩
  · intro z
    change 0 ≤ b z * G z
    by_cases hz : z ∈ Metric.closedBall (0 : E) s
    · rw [(heq z hz).eq_of_nhds]
      exact mul_nonneg b.nonneg (hn z (Metric.closedBall_subset_ball hsR hz))
    · have hz' : z ∉ tsupport b := by simpa only [b.tsupport_eq] using hz
      rw [image_eq_zero_of_notMem_tsupport hz', zero_mul]
  · intro z hz
    have hzt : z ∈ Metric.ball (0 : E) t := Metric.closedBall_subset_ball hrt hz
    filter_upwards [b.eventuallyEq_one_of_mem_ball hzt,
      heq z (Metric.closedBall_subset_closedBall hrs.le hz)] with q hbq hGq
    simp only [hbq, hGq, Pi.one_apply, one_mul]

end DifferentialGeometry.Analysis
end
end Ball

section ConvexOpen

open scoped ContDiff

namespace DifferentialGeometry.Analysis

open Set

theorem exists_contDiff_range_subset_eqOn_eqOn_compl
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K U : Set V} (hK : IsCompact K) (hU : IsOpen U) (hconv : Convex ℝ U)
    (hKU : K ⊆ U) {z : V} (hz : z ∈ U) :
    ∃ r : V → V, ContDiff ℝ ∞ r ∧ range r ⊆ U ∧ EqOn r id K ∧
      EqOn r (fun _ => z) Uᶜ := by
  obtain ⟨χ, hχ, -, hχone, hχsupp, hχrange⟩ := exists_bump_compact hK hU hKU
  refine ⟨fun x => χ x • x + (1 - χ x) • z,
    (hχ.smul contDiff_id).add ((contDiff_const.sub hχ).smul contDiff_const), ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    by_cases hx : χ x = 0
    · simpa only [hx, zero_smul, sub_zero, one_smul, zero_add] using hz
    · have hχx : χ x ∈ Icc (0 : ℝ) 1 := hχrange ⟨x, rfl⟩
      exact hconv (hχsupp (subset_tsupport χ hx)) hz hχx.1
        (sub_nonneg.mpr hχx.2) (by ring)
  · intro x hx
    simp only [hχone.self_of_nhdsSet hx, Pi.one_apply, one_smul, sub_self,
      zero_smul, add_zero, id_eq]
  · intro x hx
    have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hχsupp h))
    simp only [hχx, zero_smul, sub_zero, one_smul, zero_add]

theorem exists_contDiff_range_subset_eqOn
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K U : Set V} (hK : IsCompact K) (hU : IsOpen U) (hconv : Convex ℝ U)
    (hKU : K ⊆ U) (hne : U.Nonempty) :
    ∃ r : V → V, ContDiff ℝ ∞ r ∧ range r ⊆ U ∧ EqOn r id K := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hrU, hrK, -⟩ :=
    exists_contDiff_range_subset_eqOn_eqOn_compl hK hU hconv hKU hz
  exact ⟨r, hr, hrU, hrK⟩

theorem exists_contDiff_range_subset_eqOn_nhds_Ioo
    {a b c : ℝ} (hac : a < c) (hcb : c < b) :
    ∃ ψ : ℝ → ℝ, ∃ ε > 0, ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Ioo a b ∧
      Ioo (c - ε) (c + ε) ⊆ Ioo a b ∧
      EqOn ψ id (Ioo (c - ε) (c + ε)) ∧ EqOn ψ (fun _ => c) (Ioo a b)ᶜ := by
  let ε := min (c - a) (b - c) / 2
  have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr hac) (sub_pos.mpr hcb))
  have hsub : Icc (c - ε) (c + ε) ⊆ Ioo a b := by
    intro t ht
    dsimp [ε] at *
    constructor <;> linarith [ht.1, ht.2, min_le_left (c - a) (b - c), min_le_right (c - a) (b - c)]
  obtain ⟨ψ, hψ, hψrange, hψid, hψout⟩ :=
    exists_contDiff_range_subset_eqOn_eqOn_compl isCompact_Icc isOpen_Ioo
      (convex_Ioo a b) hsub ⟨hac, hcb⟩
  have hεsub : Ioo (c - ε) (c + ε) ⊆ Icc (c - ε) (c + ε) := Ioo_subset_Icc_self
  exact ⟨ψ, ε, hε, hψ, hψrange, hεsub.trans hsub, hψid.mono hεsub, hψout⟩

end DifferentialGeometry.Analysis
end ConvexOpen

section BoundedDerivative

section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_contDiff_extension_fderiv_bound
    {K U : Set F} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (r : F → F) (hr : ContDiffOn ℝ ∞ r U) :
    ∃ R : F → F, ContDiff ℝ ∞ R ∧ HasCompactSupport R ∧ R =ᶠ[𝓝ˢ K] r ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ R y‖ ≤ C := by
  obtain ⟨R, hR, hRc, hReq⟩ := exists_contDiff_compactSupport_extension_on_isCompact hK hU hKU hr
  obtain ⟨C, hC⟩ := (hR.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hRc.fderiv (𝕜 := ℝ))
  exact ⟨R, hR, hRc, hReq, max C 0, le_max_right _ _, fun y =>
    (hC y).trans (le_max_left _ _)⟩

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_contDiff_retraction_extension_fderiv_bound
    {K U : Set F} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (r : F → F) (hr : ContDiffOn ℝ ∞ r U)
    (hmap : MapsTo r U K) (hfix : ∀ y ∈ K, r y = y) :
    ∃ (V : Set F) (R : F → F) (C : ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ EqOn R r V ∧
      ContDiff ℝ ∞ R ∧ HasCompactSupport R ∧
      0 ≤ C ∧ (∀ y, ‖fderiv ℝ R y‖ ≤ C) ∧
      MapsTo R V K ∧ (∀ y ∈ K, R y = y) := by
  obtain ⟨R, hR, hRc, hReq, C, hC, hCb⟩ :=
    exists_contDiff_extension_fderiv_bound hK hU hKU r hr
  have hnear : ∀ᶠ y in 𝓝ˢ K, R y = r y ∧ y ∈ U :=
    hReq.and (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨V, hV, hKV, hVU⟩ := eventually_nhdsSet_iff_exists.mp hnear
  refine ⟨V, R, C, hV, hKV, (fun y hy => (hVU y hy).2),
    (fun y hy => (hVU y hy).1), hR, hRc, hC, hCb, ?_, ?_⟩
  · intro y hy
    rw [(hVU y hy).1]
    exact hmap (hVU y hy).2
  · intro y hy
    exact ((hVU y (hKV hy)).1).trans (hfix y hy)

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis.Calculus.SmoothExtension

local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {ι : Type*} [Fintype ι]
local notation "F" => EuclideanSpace ℝ ι

theorem exists_contDiff_extension_eq_fixed_on_compact
    {K U : Set F} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (r : F → F) (hr : ContDiffOn ℝ ∞ r U) (hfix : ∀ y ∈ K, r y = y) :
    ∃ R : F → F, ContDiff ℝ ∞ R ∧ HasCompactSupport R ∧
      (∀ y ∈ K, R y = y) ∧
      (∀ y ∈ K, fderiv ℝ R y = fderiv ℝ r y) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ R y‖ ≤ C := by
  obtain ⟨R, hR, hRc, hReq, C, hC, hCb⟩ :=
    Analysis.exists_contDiff_extension_fderiv_bound hK hU hKU r hr
  refine ⟨R, hR, hRc, ?_, ?_, C, hC, hCb⟩
  · intro y hy
    exact ((hReq.filter_mono (nhds_le_nhdsSet hy)).eq_of_nhds).trans (hfix y hy)
  · intro y hy
    exact (hReq.filter_mono (nhds_le_nhdsSet hy)).fderiv_eq

end DifferentialGeometry.Analysis.Calculus.SmoothExtension

end

end

section

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_contDiff_extension_compact_image_fderiv_bound
    {K U : Set F} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (r : F → F) (hr : ContDiffOn ℝ ∞ r U) (hfix : ∀ y ∈ K, r y = y) :
    ∃ (V K' : Set F) (T : F → F) (C : ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ EqOn T r V ∧
      ContDiff ℝ ∞ T ∧ HasCompactSupport T ∧
      0 ≤ C ∧ (∀ y, ‖fderiv ℝ T y‖ ≤ C) ∧
      IsCompact K' ∧ K' ⊆ U ∧ K' ⊆ r '' U ∧
      MapsTo T V K' ∧ (∀ y ∈ K, T y = y) := by
  obtain ⟨T, hT, hTs, heq, C, hC, hCb⟩ :=
    exists_contDiff_extension_fderiv_bound hK hU hKU r hr
  have hTf (y : F) (hy : y ∈ K) : T y = y :=
    ((heq.filter_mono (nhds_le_nhdsSet hy)).eq_of_nhds).trans (hfix y hy)
  have hnear : ∀ᶠ y in 𝓝ˢ K, T y = r y ∧ y ∈ U :=
    heq.and (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨W, hW, hKW, hWprop⟩ := eventually_nhdsSet_iff_exists.mp hnear
  let O := W ∩ T ⁻¹' U
  have hO : IsOpen O := hW.inter (hU.preimage hT.continuous)
  have hKO : K ⊆ O := by
    intro y hy
    refine ⟨hKW hy, ?_⟩
    change T y ∈ U
    rw [hTf y hy]
    exact hKU hy
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO hKO
  let A := cthickening δ K
  let V := thickening δ K
  let K' := T '' A
  have hVA : V ⊆ A := thickening_subset_cthickening δ K
  have hVU : V ⊆ U := fun y hy => (hWprop y (hδO (hVA hy)).1).2
  refine ⟨V, K', T, C, isOpen_thickening, self_subset_thickening hδ K,
    hVU, (fun y hy => (hWprop y (hδO (hVA hy)).1).1), hT, hTs, hC, hCb,
    hK.cthickening.image hT.continuous, ?_, ?_, ?_, hTf⟩
  · rintro y ⟨x, hx, rfl⟩
    exact (hδO hx).2
  · rintro y ⟨x, hx, rfl⟩
    have hxW := hWprop x (hδO hx).1
    exact ⟨x, hxW.2, hxW.1.symm⟩
  · intro y hy
    exact mem_image_of_mem T (hVA hy)

end DifferentialGeometry.Analysis

end

end
end BoundedDerivative

section Curve

open Filter Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem ContMDiffOn.exists_extension_uIcc {n : ℕ∞} {γ : ℝ → M} {U : Set ℝ} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I n γ U) (hU : IsOpen U) (hseg : uIcc a b ⊆ U) :
    ∃ Γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n Γ ∧
      ∀ t ∈ uIcc a b, Γ =ᶠ[𝓝 t] γ := by
  obtain ⟨margin, hmargin, hbuffer⟩ :=
    isCompact_uIcc.exists_cthickening_subset_open hU hseg
  let lo := min a b - margin / 2
  let hi := max a b + margin / 2
  let eps := margin / 4
  have hlo : lo < min a b := by dsimp [lo]; linarith
  have hhi : max a b < hi := by dsimp [hi]; linarith
  have horder : min a b ≤ max a b := min_le_max
  obtain ⟨ρ, hρ, hρ_id, _, hρ_range⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp lo hi eps
      (hlo.trans (horder.trans_lt hhi)) (by dsimp [eps]; linarith)
  have hρU : ∀ s : ℝ, ρ s ∈ U := by
    intro s
    apply hbuffer
    by_cases hsa : ρ s ≤ min a b
    · refine Metric.mem_cthickening_of_dist_le (ρ s) (min a b) margin (uIcc a b)
        ⟨le_rfl, horder⟩ ?_
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsa)]
      have hlo' := (hρ_range s).1
      dsimp [lo, eps] at hlo'
      linarith
    · by_cases hsb : ρ s ≤ max a b
      · exact Metric.mem_cthickening_of_dist_le (ρ s) (ρ s) margin (uIcc a b)
          ⟨(not_le.mp hsa).le, hsb⟩ (by simpa only [dist_self] using hmargin.le)
      · refine Metric.mem_cthickening_of_dist_le (ρ s) (max a b) margin (uIcc a b)
          ⟨horder, le_rfl⟩ ?_
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (not_le.mp hsb).le)]
        have hhi' := (hρ_range s).2
        dsimp [hi, eps] at hhi'
        linarith
  have hρn : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n ρ := by
    rw [contMDiff_iff_contDiff]
    exact hρ.of_le (by exact_mod_cast (le_top : n ≤ ⊤))
  refine ⟨γ ∘ ρ, hγ.comp_contMDiff hρn hρU, ?_⟩
  intro t ht
  have hN : Ioo lo hi ∈ 𝓝 t :=
    Ioo_mem_nhds (hlo.trans_le ht.1) (ht.2.trans_lt hhi)
  filter_upwards [hN] with s hs
  change γ (ρ s) = γ s
  rw [hρ_id s ⟨hs.1.le, hs.2.le⟩]
end Curve

section HalfSpaceReflection

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace DifferentialGeometry.Analysis

theorem exists_contDiffOn_extension_across_negative_halfSpace_boundary
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E × ℝ → F} {U : Set (E × ℝ)} {p : E}
    (hU : IsOpen U) (hp : (p, (0 : ℝ)) ∈ U)
    (hf : ContDiffOn ℝ ∞ f (U ∩ (univ ×ˢ Iic (0 : ℝ)))) :
    ∃ V : Set (E × ℝ), IsOpen V ∧ (p, (0 : ℝ)) ∈ V ∧ V ⊆ U ∧
      ∃ g : E × ℝ → F, ContDiffOn ℝ ∞ g V ∧
        EqOn g f (V ∩ (univ ×ˢ Iic (0 : ℝ))) := by
  let r : E × ℝ → E × ℝ := fun q => (q.1, -q.2)
  have hr : ContDiff ℝ ∞ r := contDiff_fst.prodMk contDiff_snd.neg
  let U' := r ⁻¹' U
  have hU' : IsOpen U' := hU.preimage hr.continuous
  have hp' : (p, (0 : ℝ)) ∈ U' := by simpa only [U', r, mem_preimage, neg_zero] using hp
  have hf' : ContDiffOn ℝ ∞ (fun q => f (r q)) (U' ∩ (univ ×ˢ Ici (0 : ℝ))) := by
    apply hf.comp hr.contDiffOn
    intro q hq
    exact ⟨hq.1, mem_univ _, (show -q.2 ≤ 0 from neg_nonpos.mpr hq.2.2)⟩
  obtain ⟨V, hV, hpV, hVU, G, hG, hEq⟩ :=
    exists_contDiffOn_extension_across_halfSpace_boundary hU' hp' hf'
  refine ⟨r ⁻¹' V, hV.preimage hr.continuous,
    (by simpa only [r, mem_preimage, neg_zero] using hpV), ?_, fun q => G (r q), ?_, ?_⟩
  · intro q hq
    have hh := hVU hq
    simpa only [U', r, mem_preimage, neg_neg] using hh
  · exact hG.comp hr.contDiffOn (fun q hq => hq)
  · intro q hq
    have hh := hEq ⟨hq.1, mem_univ _, (show 0 ≤ -q.2 from neg_nonneg.mpr hq.2.2)⟩
    simpa only [r, neg_neg] using hh

end DifferentialGeometry.Analysis
end
end HalfSpaceReflection
