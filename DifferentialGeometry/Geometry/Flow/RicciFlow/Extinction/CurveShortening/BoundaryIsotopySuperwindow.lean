module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.VelocityExtensionManifoldFrontier
public import DifferentialGeometry.Geometry.VectorField.VelocityExtension
public import DifferentialGeometry.Analysis.Calculus.LoopExtension
public import DifferentialGeometry.Topology.Diffeomorph.CompactIsotopy

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {a b : ℝ}

def smoothTimeWedge (u : ℝ) : ℝ := u + (1 - u) * Real.smoothTransition u

theorem contDiff_smoothTimeWedge : ContDiff ℝ ∞ smoothTimeWedge :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul Real.smoothTransition.contDiff)

theorem smoothTimeWedge_eq_self_of_nonpos {u : ℝ} (hu : u ≤ 0) : smoothTimeWedge u = u := by
  rw [smoothTimeWedge, Real.smoothTransition.zero_of_nonpos hu]
  simp only [mul_zero, add_zero]

theorem smoothTimeWedge_eq_one_of_one_le {u : ℝ} (hu : 1 ≤ u) : smoothTimeWedge u = 1 := by
  rw [smoothTimeWedge, Real.smoothTransition.one_of_one_le hu]
  ring

def loopTimeFold (a b α β : ℝ) (t : ℝ) : ℝ :=
  t - (t - α) * Real.smoothTransition ((a - t) / (a - α))
    + (β - t) * Real.smoothTransition ((t - b) / (β - b))

theorem contDiff_loopTimeFold (a b α β : ℝ) : ContDiff ℝ ∞ (loopTimeFold a b α β) := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (a - t) / (a - α)) :=
    (contDiff_const.sub contDiff_id).div_const (a - α)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition ((a - t) / (a - α))) :=
    Real.smoothTransition.contDiff.comp h1
  have h3 : ContDiff ℝ ∞ (fun t : ℝ => (t - b) / (β - b)) :=
    (contDiff_id.sub contDiff_const).div_const (β - b)
  have h4 : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition ((t - b) / (β - b))) :=
    Real.smoothTransition.contDiff.comp h3
  have h5 : ContDiff ℝ ∞
      (fun t : ℝ => t - (t - α) * Real.smoothTransition ((a - t) / (a - α))) :=
    contDiff_id.sub ((contDiff_id.sub contDiff_const).mul h2)
  have h6 : ContDiff ℝ ∞
      (fun t : ℝ => (β - t) * Real.smoothTransition ((t - b) / (β - b))) :=
    (contDiff_const.sub contDiff_id).mul h4
  unfold loopTimeFold
  exact h5.add h6

theorem loopTimeFold_eq_self {a b α β t : ℝ} (hα : α < a) (hβ : b < β)
    (ht : t ∈ Icc a b) : loopTimeFold a b α β t = t := by
  have h1 : (a - t) / (a - α) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) (sub_nonneg.mpr hα.le)
  have h2 : (t - b) / (β - b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) (sub_nonneg.mpr hβ.le)
  rw [loopTimeFold, Real.smoothTransition.zero_of_nonpos h1,
    Real.smoothTransition.zero_of_nonpos h2]
  simp only [mul_zero, add_zero, sub_zero]

theorem loopTimeFold_mem_Icc {a b α β t : ℝ} (hα : α < a) (hab : a ≤ b) (hβ : b < β) :
    loopTimeFold a b α β t ∈ Icc α β := by
  have ha : 0 < a - α := sub_pos.mpr hα
  have hb : 0 < β - b := sub_pos.mpr hβ
  have hT1nn := Real.smoothTransition.nonneg ((a - t) / (a - α))
  have hT1le := Real.smoothTransition.le_one ((a - t) / (a - α))
  have hT2nn := Real.smoothTransition.nonneg ((t - b) / (β - b))
  have hT2le := Real.smoothTransition.le_one ((t - b) / (β - b))
  rcases le_total t α with ht | ht
  · have h2 : (t - b) / (β - b) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht.trans (hα.le.trans hab))) hb.le
    have h1 : 1 ≤ (a - t) / (a - α) :=
      (le_div_iff₀ ha).mpr (by simpa only [one_mul] using sub_le_sub_left ht a)
    rw [loopTimeFold, Real.smoothTransition.zero_of_nonpos h2,
      Real.smoothTransition.one_of_one_le h1]
    simp only [mul_one, mul_zero, add_zero, sub_sub_cancel]
    exact ⟨le_rfl, (hα.le.trans hab).trans hβ.le⟩
  · rcases le_total t a with hta | hta
    · have h2 : (t - b) / (β - b) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hta.trans hab)) hb.le
      rw [loopTimeFold, Real.smoothTransition.zero_of_nonpos h2]
      simp only [mul_zero, add_zero]
      have h1 : (t - α) * Real.smoothTransition ((a - t) / (a - α)) ≤ t - α :=
        mul_le_of_le_one_right (sub_nonneg.mpr ht) hT1le
      have h1' : 0 ≤ (t - α) * Real.smoothTransition ((a - t) / (a - α)) :=
        mul_nonneg (sub_nonneg.mpr ht) hT1nn
      exact ⟨(sub_sub_cancel t α).symm.trans_le (sub_le_sub_left h1 t),
        (sub_le_self t h1').trans ((hta.trans hab).trans hβ.le)⟩
    · rcases le_total t b with htb | htb
      · have h1 : (a - t) / (a - α) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hta) ha.le
        have h2 : (t - b) / (β - b) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htb) hb.le
        rw [loopTimeFold, Real.smoothTransition.zero_of_nonpos h1,
          Real.smoothTransition.zero_of_nonpos h2]
        simp only [mul_zero, add_zero, sub_zero]
        exact ⟨hα.le.trans hta, htb.trans hβ.le⟩
      · have h1 : (a - t) / (a - α) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hta) ha.le
        rw [loopTimeFold, Real.smoothTransition.zero_of_nonpos h1]
        simp only [mul_zero, sub_zero]
        rcases le_total β t with hbt | hbt
        · have h2 : 1 ≤ (t - b) / (β - b) :=
            (le_div_iff₀ hb).mpr (by simpa only [one_mul] using sub_le_sub_right hbt b)
          rw [Real.smoothTransition.one_of_one_le h2]
          simp only [mul_one]
          rw [add_sub_cancel]
          exact ⟨(hα.le.trans hab).trans hβ.le, le_rfl⟩
        · have h2 : (β - t) * Real.smoothTransition ((t - b) / (β - b)) ≤ β - t :=
            mul_le_of_le_one_right (sub_nonneg.mpr hbt) hT2le
          have h2' : 0 ≤ (β - t) * Real.smoothTransition ((t - b) / (β - b)) :=
            mul_nonneg (sub_nonneg.mpr hbt) hT2nn
          exact ⟨((hα.le.trans hab).trans htb).trans (le_add_of_nonneg_right h2'),
            (add_le_add_right h2 t).trans (le_of_eq (add_sub_cancel t β))⟩

omit [FiniteDimensional ℝ E] in
theorem loopFamilyGlobalSmoothExtension_of_smoothOn_superwindow {α β : ℝ}
    (hα : α < a) (hab : a ≤ b) (hβ : b < β) {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle))
      (Icc α β ×ˢ univ))
    (hemb : ∀ t ∈ Icc α β, Function.Injective (fun z : Surgery.Topology.Circle => γ t z))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := 𝓘(ℝ, E)) (Icc α β)) :
    LoopFamilyGlobalSmoothExtension a b γ := by
  have hi' : ∀ (x t : ℝ), t ∈ Icc α β →
      deriv (fun y : ℝ => γ t (y : Surgery.Topology.Circle)) x ≠ 0 := by
    intro x t ht hzero
    refine hi x t ht ?_
    simp only [CurveMap.X, CurveMap.lift, curveOfLoopFamily, mfderiv_eq_fderiv]
    exact hzero
  obtain ⟨γtilde, hagree, hγtilde, hembtilde, hitilde⟩ :=
    DifferentialGeometry.Analysis.exists_globalSmoothExtension_of_smoothOn_superwindow
      hα hab hβ hγ hemb hi'
  refine ⟨γtilde, hagree, hγtilde, hembtilde, ?_⟩
  rintro ⟨t, x⟩
  exact DifferentialGeometry.Geometry.VectorField.injective_fderiv_graphLift_of_slice_deriv_ne hγtilde (hitilde x t)

theorem loopFamilyVelocityExtension_modelSpace_of_smoothOn_superwindow {α β : ℝ}
    (hα : α < a) (hab : a ≤ b) (hβ : b < β) {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle))
      (Icc α β ×ˢ univ))
    (hemb : ∀ t ∈ Icc α β, Function.Injective (fun z : Surgery.Topology.Circle => γ t z))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := 𝓘(ℝ, E)) (Icc α β)) :
    LoopFamilyVelocityExtension (I := 𝓘(ℝ, E)) a b γ :=
  loopFamilyVelocityExtension_modelSpace_of_globalSmoothExtension
    (loopFamilyGlobalSmoothExtension_of_smoothOn_superwindow hα hab hβ hγ hemb hi)

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_loopFamily_swap {γ : ℝ → ContinuousFreeLoop E} {J : Set ℝ}
    (h : (curveOfLoopFamily γ).SmoothOn (I := 𝓘(ℝ, E)) J) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle))
      (J ×ˢ univ) := by
  have hbase : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => γ p.2 (p.1 : Surgery.Topology.Circle))
      (univ ×ˢ J) := by
    simpa only [CurveMap.SmoothOn, CurveMap.lift, curveOfLoopFamily] using h.contDiffOn
  have hswap : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.2, q.1)) := by fun_prop
  have hmaps : MapsTo (fun q : ℝ × ℝ => (q.2, q.1)) (J ×ˢ univ) (univ ×ˢ J) :=
    fun q hq => ⟨trivial, hq.1⟩
  have hcomp := hbase.comp hswap.contDiffOn hmaps
  simpa only [Function.comp_def] using hcomp

section ModelSpaceHeadline

variable [CompactSpace E] [Nonempty E] [SigmaCompactSpace E]

omit [Nonempty E] in
theorem rfs_csf_boundary_isotopy_modelSpace_of_smoothOn_superwindow {α β : ℝ}
    (hα : α < a) (hab : a ≤ b) (hβ : b < β) {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : Surgery.Topology.Circle))
      (Icc α β ×ˢ univ))
    (hemb : ∀ t ∈ Icc α β, Function.Injective (fun z : Surgery.Topology.Circle => γ t z))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := 𝓘(ℝ, E)) (Icc α β))
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) :
    ∃ ε > 0, ∃ Φ : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
        (fun p : E × ℝ => Φ p.2 p.1)
        (univ ×ˢ (Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ p, Φ t₀ p = p) ∧
      ∀ t ∈ Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε), ∀ z, Φ t (γ t₀ z) = γ t z := by
  obtain ⟨X, hX, hvelIci, hvelIic⟩ :=
    loopFamilyVelocityExtension_modelSpace_of_smoothOn_superwindow hα hab hβ hγ hemb hi
  exact Diffeomorph.exists_isotopy_of_velocityExtension (I := 𝓘(ℝ, E)) (M := E)
    a b γ t₀ ht₀ X hX hvelIci hvelIic

end ModelSpaceHeadline

section Manifold

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  [hNonempty : Nonempty M] [SigmaCompactSpace M]

omit hNonempty in
theorem boundary_isotopy_of_velocityExtension_on_superwindow {α β : ℝ}
    (hα : α ≤ a) (hβ : b ≤ β)
    (h : ∀ γ : ℝ → ContinuousFreeLoop M,
      (curveOfLoopFamily γ).SmoothOn (I := I) (Icc α β) →
      (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc α β) →
      (∀ t ∈ Icc α β, Topology.IsEmbedding (γ t)) →
      LoopFamilyVelocityExtension (I := I) α β γ)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t))
    (hγ' : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc α β))
    (hi' : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc α β))
    (hemb' : ∀ t ∈ Icc α β, Topology.IsEmbedding (γ t))
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) :
    ∃ ε > 0, ∃ Φ : ℝ → Diffeomorph I I M M ∞,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => Φ p.2 p.1)
        (univ ×ˢ (Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ p, Φ t₀ p = p) ∧
      ∀ t ∈ Icc a b ∩ Ioo (t₀ - ε) (t₀ + ε), ∀ z, Φ t (γ t₀ z) = γ t z := by
  let _ := hγ
  let _ := hi
  let _ := hemb
  obtain ⟨X, hX, hvelIci, hvelIic⟩ :=
    loopFamilyVelocityExtension_of_subset hα hβ (h γ hγ' hi' hemb')
  exact Diffeomorph.exists_isotopy_of_velocityExtension (I := I) (M := M)
    a b γ t₀ ht₀ X hX hvelIci hvelIic

end Manifold

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
