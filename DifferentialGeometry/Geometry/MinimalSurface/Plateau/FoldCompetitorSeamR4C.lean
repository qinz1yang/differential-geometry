import DifferentialGeometry.Geometry.MinimalSurface.Plateau.FoldCompetitorR4B
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SourceChartReplacement

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.Within
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.HalfDisk
open scoped Topology Manifold ContDiff NNReal ENNReal ComplexConjugate

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M] in
private theorem fold_mfderivWithin_congr_R4C {F G : ℂ → M} {H : Set ℂ}
    (heq : EqOn F G H) {z : ℂ} (hz : z ∈ H) :
    (show ℂ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F H z) =
      (show ℂ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) G H z) := by
  have hd := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E)) heq hz
  ext w
  simpa only [ContinuousLinearMap.comp_apply] using!
    congrArg (fun D : ℂ →L[ℝ] E => D w) hd

omit [FiniteDimensional ℝ E] [T3Space M] in
private theorem fold_conormal_congr_R4C
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {F G : ℂ → M} {H : Set ℂ}
    (heq : EqOn F G H) {z : ℂ} (hz : z ∈ H) :
    (inwardConormalWithin g F H z : E) = (inwardConormalWithin g G H z : E) := by
  let Q : M → (ℂ →L[ℝ] E) → E := fun q D =>
    (Real.sqrt (g.inner q (D 1) (D 1)) *
      tangentTwoJacobian g (x := q) (D 1) (D Complex.I))⁻¹ •
      (g.inner q (D 1) (D 1) • D Complex.I - g.inner q (D 1) (D Complex.I) • D 1)
  have h := congrArg₂ Q (heq hz) (fold_mfderivWithin_congr_R4C heq hz)
  simpa only [Q, inwardConormalWithin, gramWithin, densityWithin, partialWithin] using! h

theorem exists_better_competitor_of_fold_seam_R4C
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M)) {L : ℝ≥0}
    (huLip : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w)
    {W : Set M} (huW : Set.range u ⊆ W)
    (χ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞)
    (hsrc : Metric.closedBall (0 : ℂ) 1 ⊆ χ.source)
    (hinside : χ '' Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) 1)
    (U₀ : ℂ → M) (ψ₁ ψ₂ : ℂ → ℂ)
    (hU₀ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U₀ (Metric.ball (0 : ℂ) 1))
    (hconf₀ : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U₀ z)
    (htension₀ : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g U₀ z = 0)
    {p R : ℝ} (hR : 0 < R) (hpR : ‖(p : ℂ)‖ + R < 1)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension u ∘ χ) (closedHalfDisk p R))
    (hUr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension u ∘ χ ∘ conj) (closedHalfDisk p R))
    (hi : ∀ z ∈ closedHalfDisk p R, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ χ) (closedHalfDisk p R) z))
    (hir : ∀ z ∈ closedHalfDisk p R, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ χ ∘ conj) (closedHalfDisk p R) z))
    (hψ₁ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₁ (openHalfDisk p R))
    (hψ₂ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₂ (openHalfDisk p R))
    (hmaps₁ : MapsTo ψ₁ (openHalfDisk p R) (Metric.ball (0 : ℂ) 1))
    (hmaps₂ : MapsTo ψ₂ (openHalfDisk p R) (Metric.ball (0 : ℂ) 1))
    (hbij₁ : ∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₁ z))
    (hbij₂ : ∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₂ z))
    (heq₁ : EqOn (diskExtension u ∘ χ) (U₀ ∘ ψ₁) (openHalfDisk p R))
    (heq₂ : EqOn (diskExtension u ∘ χ ∘ conj) (U₀ ∘ ψ₂) (openHalfDisk p R))
    (hpW : diskExtension u (χ (p : ℂ)) ∈ interior W)
    (hfold : inwardConormalWithin g (diskExtension u ∘ χ) (closedHalfDisk p R) (p : ℂ) +
      tangentSpaceCast 𝓘(ℝ, E) ((diskExtension u ∘ χ ∘ conj) (p : ℂ))
        ((diskExtension u ∘ χ) (p : ℂ))
        (inwardConormalWithin g (diskExtension u ∘ χ ∘ conj) (closedHalfDisk p R) (p : ℂ)) ≠ 0) :
    ∃ (v : C(closedDisk, M)) (K : ℝ≥0) (S : Set ℂ),
      IsCompact S ∧ S ⊆ Metric.ball (0 : ℂ) 1 ∧
      (∃ r : ℝ, 0 < r ∧ r ≤ R ∧ S = χ '' Metric.closedBall (p : ℂ) r) ∧
      (∀ z : closedDisk, (z : ℂ) ∉ S → v z = u z) ∧
      (∀ z : closedDisk, ‖(z : ℂ)‖ = 1 → v z = u z) ∧
      (∀ z w, riemannianEDistOf g (v z) (v w) ≤ (K : ℝ≥0∞) * edist z w) ∧
      diskTrace v = diskTrace u ∧ Set.range v ⊆ W ∧
      riemannianDiskArea g v < riemannianDiskArea g u := by
  let d : C(closedDisk, M) := diskThroughSourceChart u χ hsrc
  obtain ⟨C, hdLip⟩ := diskThroughSourceChart_lipschitz g u huLip χ (by simp) hsrc
  have hdW : Set.range d ⊆ W := diskThroughSourceChart_range u χ hsrc huW
  have hHB : ∀ z ∈ Metric.closedBall (p : ℂ) R, z ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hn : ‖z‖ ≤ dist z (p : ℂ) + ‖(p : ℂ)‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (z - (p : ℂ)) (p : ℂ)
    have hd := Metric.mem_closedBall.mp hz
    exact hn.trans ((_root_.add_le_add hd (le_refl ‖(p : ℂ)‖)).trans
      (by simpa only [add_comm] using hpR.le))
  have hconjB : ∀ z ∈ Metric.closedBall (p : ℂ) R, conj z ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    apply hHB
    rw [Metric.mem_closedBall, Complex.dist_conj_comm, Complex.conj_ofReal]
    exact Metric.mem_closedBall.mp hz
  have hdeq₁ : EqOn (diskExtension d) (diskExtension u ∘ χ) (closedHalfDisk p R) :=
    fun z hz => diskExtension_coe d ⟨z, hHB z hz.2⟩
  have hdeq₂ : EqOn (diskExtension d ∘ conj) (diskExtension u ∘ χ ∘ conj) (closedHalfDisk p R) :=
    fun z hz => diskExtension_coe d ⟨conj z, hconjB z hz.2⟩
  have hpmem : (p : ℂ) ∈ closedHalfDisk p R :=
    ⟨(show 0 ≤ ((p : ℝ) : ℂ).im by simp), Metric.mem_closedBall_self hR.le⟩
  have hopenClosed : (openHalfDisk p R : Set ℂ) ⊆ closedHalfDisk p R :=
    fun z hz => ⟨(show 0 < z.im from hz.1).le, Metric.ball_subset_closedBall hz.2⟩
  have hU_d : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension d) (closedHalfDisk p R) :=
    hU.congr fun z hz => hdeq₁ hz
  have hUr_d : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension d ∘ conj) (closedHalfDisk p R) :=
    hUr.congr fun z hz => hdeq₂ hz
  have hi_d : ∀ z ∈ closedHalfDisk p R, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension d) (closedHalfDisk p R) z) := by
    intro z hz
    exact (congrArg (fun D : ℂ →L[ℝ] E => Function.Injective D)
      (fold_mfderivWithin_congr_R4C (E := E) hdeq₁ hz)).mpr (hi z hz)
  have hir_d : ∀ z ∈ closedHalfDisk p R, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension d ∘ conj) (closedHalfDisk p R) z) := by
    intro z hz
    exact (congrArg (fun D : ℂ →L[ℝ] E => Function.Injective D)
      (fold_mfderivWithin_congr_R4C (E := E) hdeq₂ hz)).mpr (hir z hz)
  have heq₁_d : EqOn (diskExtension d) (U₀ ∘ ψ₁) (openHalfDisk p R) :=
    fun z hz => (hdeq₁ (hopenClosed hz)).trans (heq₁ hz)
  have heq₂_d : EqOn (diskExtension d ∘ conj) (U₀ ∘ ψ₂) (openHalfDisk p R) :=
    fun z hz => (hdeq₂ (hopenClosed hz)).trans (heq₂ hz)
  have hpW_d : diskExtension d (p : ℂ) ∈ interior W := by
    rw [hdeq₁ hpmem]
    exact hpW
  have hfold_d : inwardConormalWithin g (diskExtension d) (closedHalfDisk p R) (p : ℂ) +
      tangentSpaceCast 𝓘(ℝ, E) ((diskExtension d ∘ conj) (p : ℂ)) (diskExtension d (p : ℂ))
        (inwardConormalWithin g (diskExtension d ∘ conj) (closedHalfDisk p R) (p : ℂ)) ≠ 0 := by
    change (fun a b : E => a + b)
      (inwardConormalWithin g (diskExtension d) (closedHalfDisk p R) (p : ℂ))
      (inwardConormalWithin g (diskExtension d ∘ conj) (closedHalfDisk p R) (p : ℂ)) ≠ 0
    exact fun hzero => hfold ((congrArg₂ (fun a b : E => a + b)
      (fold_conormal_congr_R4C g hdeq₁ hpmem)
      (fold_conormal_congr_R4C g hdeq₂ hpmem)).symm.trans hzero)
  obtain ⟨r, Y, Φ, hr0, hrR, hY, -, -, hΦ, hΦzero, hvelocity, hfix, hΦW, hneg⟩ :=
    exists_supported_flow_of_reparametrized_nonzero_fold g d U₀ ψ₁ ψ₂ hU₀ hconf₀ htension₀ hR
      hU_d hUr_d hi_d hir_d hψ₁ hψ₂ hmaps₁ hmaps₂ hbij₁ hbij₂ heq₁_d heq₂_d hpW_d hfold_d
  have hUi : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension d) (openHalfDisk p R) :=
    (hU₀.comp hψ₁ hmaps₁).congr fun z hz => heq₁_d hz
  have hUri : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension d ∘ conj) (openHalfDisk p R) :=
    (hU₀.comp hψ₂ hmaps₂).congr fun z hz => heq₂_d hz
  have hopen : Metric.ball (p : ℂ) r ∩ {z : ℂ | 0 < z.im} ⊆ (openHalfDisk p R : Set ℂ) :=
    fun z hz => ⟨hz.2, (Metric.mem_ball.mp hz.1).trans_le hrR⟩
  have hnhds (z : ℂ) (hz : z ∈ Metric.ball (p : ℂ) r ∩ {z : ℂ | 0 < z.im}) :
      closedHalfDisk p R ∈ 𝓝 z :=
    Filter.mem_of_superset ((openHalfDisk p R).isOpen.mem_nhds (hopen hz)) hopenClosed
  have hi' : ∀ z ∈ Metric.ball (p : ℂ) r ∩ {z : ℂ | 0 < z.im},
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension d) z) := by
    intro z hz
    rw [← mfderivWithin_of_mem_nhds (hnhds z hz)]
    exact hi_d z (mem_of_mem_nhds (hnhds z hz))
  have hir' : ∀ z ∈ Metric.ball (p : ℂ) r ∩ {z : ℂ | 0 < z.im},
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension d ∘ conj) z) := by
    intro z hz
    rw [← mfderivWithin_of_mem_nhds (hnhds z hz)]
    exact hir_d z (mem_of_mem_nhds (hnhds z hz))
  have hpr : ‖(p : ℂ)‖ + r < 1 :=
    (_root_.add_le_add (le_refl ‖(p : ℂ)‖) hrR).trans_lt hpR
  obtain ⟨d', K', hd'Lip, hd'trace, hd'W, hd'out, hd'area⟩ :=
    exists_disk_area_lt_of_fold_divergence_neg_local_R4B g d hdLip Φ hΦ hΦzero Y hY hvelocity
      p r hpr hfix hdW hΦW (hUi.mono hopen) (hUri.mono hopen) hi' hir' hneg
  have hrB : Metric.closedBall (p : ℂ) r ⊆ Metric.closedBall (0 : ℂ) 1 :=
    fun z hz => hHB z (Metric.closedBall_subset_closedBall hrR hz)
  have hboundary : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      diskExtension d' z = diskExtension u (χ z) := by
    intro z hz
    let q : closedDisk := ⟨z, Metric.sphere_subset_closedBall hz⟩
    have hz1 : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    have hdist : r ≤ dist (q : ℂ) (p : ℂ) := by
      have h1 : ‖z‖ - ‖(p : ℂ)‖ ≤ ‖z - (p : ℂ)‖ := norm_sub_norm_le z (p : ℂ)
      change r ≤ dist z (p : ℂ)
      rw [dist_eq_norm]
      apply le_trans ?_ h1
      rw [hz1]
      exact (le_sub_iff_add_le).2 (by simpa only [add_comm] using hpr.le)
    exact (diskExtension_coe d' q).trans (hd'out q hdist)
  obtain ⟨v, A, hvLip, hvtrace, hvW, hvinner, hvouter, hvarea⟩ :=
    exists_sourceChart_disk_replacement g u d' huLip hd'Lip χ (by simp) hsrc hinside hboundary
      huW hd'W
  have hdarea := riemannianDiskArea_diskThroughSourceChart g u huLip χ (by simp) hsrc
  have hSc : IsCompact (χ '' Metric.closedBall (p : ℂ) r) :=
    (isCompact_closedBall (p : ℂ) r).image_of_continuousOn
      (χ.contMDiffOn_toFun.continuousOn.mono fun z hz => hsrc (hrB hz))
  have hSD : χ '' Metric.closedBall (p : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    fun x ⟨w, hw, hx⟩ => hinside ⟨w, hrB hw, hx⟩
  have hoff : ∀ z : closedDisk, (z : ℂ) ∉ χ '' Metric.closedBall (p : ℂ) r → v z = u z := by
    intro z hz
    by_cases hzK : (z : ℂ) ∈ χ '' Metric.closedBall (0 : ℂ) 1
    · rw [hvinner z hzK]
      obtain ⟨w, hw, hwz⟩ := hzK
      have hsymm : χ.symm (z : ℂ) = w := by
        rw [← hwz]
        exact χ.toPartialEquiv.left_inv (hsrc hw)
      have hwr : r ≤ dist w (p : ℂ) := by
        by_contra hlt
        exact hz ⟨w, Metric.mem_closedBall.mpr (not_le.mp hlt).le, hwz⟩
      rw [hsymm]
      calc diskExtension d' w = d' ⟨w, hw⟩ := diskExtension_coe d' ⟨w, hw⟩
        _ = d ⟨w, hw⟩ := hd'out ⟨w, hw⟩ hwr
        _ = diskExtension u (χ w) := rfl
        _ = u z := by rw [hwz]; exact diskExtension_coe u z
    · exact hvouter z fun hi => hzK (interior_subset hi)
  refine ⟨v, A, χ '' Metric.closedBall (p : ℂ) r, hSc, hSD, ⟨r, hr0, hrR, rfl⟩, hoff,
    fun z hz => hoff z fun hzS => ?_, hvLip, hvtrace, hvW, ?_⟩
  · have hlt := Metric.mem_ball.mp (hSD hzS)
    rw [dist_zero_right] at hlt
    exact absurd hz hlt.ne
  · rw [hvarea]
    linarith only [hd'area, hdarea]

theorem fold_seam_conormal_sum_eq_zero_of_minimal_R4C
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M)) {L : ℝ≥0}
    (huLip : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w)
    {W : Set M} (huW : Set.range u ⊆ W)
    (hmin : ∀ v : C(closedDisk, M), diskTrace v = diskTrace u → Set.range v ⊆ W →
      (∃ K : ℝ≥0, ∀ z w, riemannianEDistOf g (v z) (v w) ≤ (K : ℝ≥0∞) * edist z w) →
        riemannianDiskArea g u ≤ riemannianDiskArea g v)
    (χ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞)
    (hsrc : Metric.closedBall (0 : ℂ) 1 ⊆ χ.source)
    (hinside : χ '' Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) 1)
    (U₀ : ℂ → M) (ψ₁ ψ₂ : ℂ → ℂ)
    (hU₀ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U₀ (Metric.ball (0 : ℂ) 1))
    (hconf₀ : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U₀ z)
    (htension₀ : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g U₀ z = 0)
    {p R : ℝ} (hR : 0 < R) (hpR : ‖(p : ℂ)‖ + R < 1)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension u ∘ χ) (closedHalfDisk p R))
    (hUr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension u ∘ χ ∘ conj) (closedHalfDisk p R))
    (hi : ∀ z ∈ closedHalfDisk p R, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ χ) (closedHalfDisk p R) z))
    (hir : ∀ z ∈ closedHalfDisk p R, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ χ ∘ conj) (closedHalfDisk p R) z))
    (hψ₁ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₁ (openHalfDisk p R))
    (hψ₂ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₂ (openHalfDisk p R))
    (hmaps₁ : MapsTo ψ₁ (openHalfDisk p R) (Metric.ball (0 : ℂ) 1))
    (hmaps₂ : MapsTo ψ₂ (openHalfDisk p R) (Metric.ball (0 : ℂ) 1))
    (hbij₁ : ∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₁ z))
    (hbij₂ : ∀ z ∈ (openHalfDisk p R : Set ℂ), Function.Bijective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₂ z))
    (heq₁ : EqOn (diskExtension u ∘ χ) (U₀ ∘ ψ₁) (openHalfDisk p R))
    (heq₂ : EqOn (diskExtension u ∘ χ ∘ conj) (U₀ ∘ ψ₂) (openHalfDisk p R))
    (hpW : diskExtension u (χ (p : ℂ)) ∈ interior W) :
    inwardConormalWithin g (diskExtension u ∘ χ) (closedHalfDisk p R) (p : ℂ) +
      tangentSpaceCast 𝓘(ℝ, E) ((diskExtension u ∘ χ ∘ conj) (p : ℂ))
        ((diskExtension u ∘ χ) (p : ℂ))
        (inwardConormalWithin g (diskExtension u ∘ χ ∘ conj) (closedHalfDisk p R) (p : ℂ)) = 0 := by
  by_contra hfold
  obtain ⟨v, K, -, -, -, -, -, -, hvLip, hvtrace, hvW, hvarea⟩ :=
    exists_better_competitor_of_fold_seam_R4C g u huLip huW χ hsrc hinside U₀ ψ₁ ψ₂ hU₀ hconf₀
      htension₀ hR hpR hU hUr hi hir hψ₁ hψ₂ hmaps₁ hmaps₂ hbij₁ hbij₂ heq₁ heq₂ hpW hfold
  exact absurd (hmin v hvtrace hvW ⟨K, hvLip⟩) (not_le.mpr hvarea)

end DifferentialGeometry.Geometry
