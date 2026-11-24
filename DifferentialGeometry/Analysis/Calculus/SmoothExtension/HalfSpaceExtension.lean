module

public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BorelHalfLine.Parametric
public import DifferentialGeometry.Topology.Manifold.CompactModel

@[expose] public section

noncomputable section

open Set Filter
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem exists_contDiffOn_extension_across_halfSpace_boundary
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E × ℝ → F} {U : Set (E × ℝ)} {p : E}
    (hU : IsOpen U) (hp : (p, (0 : ℝ)) ∈ U)
    (hf : ContDiffOn ℝ ∞ f (U ∩ (univ ×ˢ Ici (0 : ℝ)))) :
    ∃ V : Set (E × ℝ), IsOpen V ∧ (p, (0 : ℝ)) ∈ V ∧ V ⊆ U ∧
      ∃ g : E × ℝ → F, ContDiffOn ℝ ∞ g V ∧
        EqOn g f (V ∩ (univ ×ˢ Ici (0 : ℝ))) := by
  obtain ⟨A, J, hA, hpA, hJ, h0J, hAJ⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hp)
  obtain ⟨r, hr, hrJ⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds h0J)
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hstrip : A ×ˢ Icc (0 : ℝ) ρ ⊆ U ∩ (univ ×ˢ Ici (0 : ℝ)) := by
    intro z hz
    refine ⟨hAJ ⟨hz.1, hrJ ?_⟩, mem_univ _, hz.2.1⟩
    change dist z.2 0 < r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hz.2.1]
    exact lt_of_le_of_lt hz.2.2 (half_lt_self hr)
  obtain ⟨gext, W₀, hW₀, hgext, hext⟩ :=
    DifferentialGeometry.Analysis.borel_interval_extend_param
      (fun t x ↦ f (x, t)) ρ hρ A p (by rwa [hA.interior_eq])
      ((hf.mono hstrip).comp (contDiffOn_snd.prodMk contDiffOn_fst)
        (fun z hz ↦ ⟨hz.2, hz.1⟩))
  obtain ⟨W, hWW₀, hW, hpW⟩ := mem_nhds_iff.mp hW₀
  let V := (W ×ˢ Ioo (-ρ) ρ) ∩ U
  let g : E × ℝ → F := fun z ↦ gext z.2 z.1
  have hV : IsOpen V := (hW.prod isOpen_Ioo).inter hU
  have hpV : (p, (0 : ℝ)) ∈ V :=
    ⟨⟨hpW, neg_neg_of_pos hρ, hρ⟩, hp⟩
  refine ⟨V, hV, hpV, inter_subset_right, g, ?_, ?_⟩
  · exact hgext.comp (contDiffOn_snd.prodMk contDiffOn_fst)
      (fun z hz ↦ ⟨mem_univ _, hWW₀ hz.1.1⟩)
  · intro z hz
    exact hext z.2 ⟨hz.2.2, hz.1.1.2.2.le⟩ z.1 (hWW₀ hz.1.1.1)

theorem contDiff_euclideanSpace_apply (i : Fin 2) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) => y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

def halfPlaneFlip (p : EuclideanSpace ℝ (Fin 2) × ℝ) : (ℝ × ℝ) × ℝ := ((p.1 1, p.2), p.1 0)

def halfPlaneUnflip (q : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (q.2 • EuclideanSpace.single 0 1 + q.1.1 • EuclideanSpace.single 1 1, q.1.2)

theorem contDiff_halfPlaneFlip : ContDiff ℝ ∞ halfPlaneFlip :=
  (((DifferentialGeometry.Analysis.contDiff_euclideanSpace_apply 1).comp contDiff_fst).prodMk contDiff_snd).prodMk
    ((DifferentialGeometry.Analysis.contDiff_euclideanSpace_apply 0).comp contDiff_fst)

theorem halfPlaneUnflip_flip (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    halfPlaneUnflip (halfPlaneFlip p) = p := by
  refine Prod.ext ?_ rfl
  ext i
  fin_cases i <;> simp [halfPlaneUnflip, halfPlaneFlip]

theorem halfPlaneUnflip_fst_zero (q : (ℝ × ℝ) × ℝ) : (halfPlaneUnflip q).1 0 = q.2 := by
  simp [halfPlaneUnflip]

theorem exists_extension_halfPlane {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {N : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hN : IsOpen N) {p₀ : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp₀ : p₀ ∈ N) (hp₀r : 0 ≤ p₀.1 0) (hf : ContDiffOn ℝ ∞ f (N ∩ {p | 0 ≤ p.1 0})) :
    ∃ N' : Set (EuclideanSpace ℝ (Fin 2) × ℝ), IsOpen N' ∧ p₀ ∈ N' ∧ N' ⊆ N ∧
      ∃ g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ, ContDiffOn ℝ ∞ g N' ∧
        EqOn g f (N' ∩ {p | 0 ≤ p.1 0}) := by
  have hcont0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 0 :=
    (DifferentialGeometry.Analysis.contDiff_euclideanSpace_apply 0).continuous.comp continuous_fst
  rcases eq_or_lt_of_le hp₀r with h0 | hpos
  · let U' := halfPlaneUnflip ⁻¹' N
    have hU' : IsOpen U' := hN.preimage (((contDiff_snd.smul contDiff_const).add
        ((contDiff_fst.comp contDiff_fst).smul contDiff_const)).prodMk
        (contDiff_snd.comp contDiff_fst) : ContDiff ℝ ∞ halfPlaneUnflip).continuous
    have hq : ((p₀.1 1, p₀.2), (0 : ℝ)) ∈ U' := by
      change halfPlaneUnflip ((p₀.1 1, p₀.2), 0) ∈ N
      have h := halfPlaneUnflip_flip p₀
      rw [halfPlaneFlip, ← h0] at h
      rw [h]
      exact hp₀
    have hf' : ContDiffOn ℝ ∞ (f ∘ halfPlaneUnflip) (U' ∩ (univ ×ˢ Ici (0 : ℝ))) := by
      refine hf.comp (((contDiff_snd.smul contDiff_const).add
          ((contDiff_fst.comp contDiff_fst).smul contDiff_const)).prodMk
          (contDiff_snd.comp contDiff_fst) : ContDiff ℝ ∞ halfPlaneUnflip).contDiffOn
        fun q hq => ⟨hq.1, ?_⟩
      change 0 ≤ (halfPlaneUnflip q).1 0
      rw [halfPlaneUnflip_fst_zero]
      exact hq.2.2
    obtain ⟨V', hV', hqV', hV'U', g', hg', heq'⟩ :=
      DifferentialGeometry.Analysis.exists_contDiffOn_extension_across_halfSpace_boundary hU' hq hf'
    refine ⟨halfPlaneFlip ⁻¹' V', hV'.preimage contDiff_halfPlaneFlip.continuous, ?_, ?_,
      g' ∘ halfPlaneFlip, hg'.comp contDiff_halfPlaneFlip.contDiffOn fun p hp => hp, ?_⟩
    · change halfPlaneFlip p₀ ∈ V'
      rw [halfPlaneFlip, ← h0]
      exact hqV'
    · intro p hp
      have h := hV'U' hp
      change halfPlaneUnflip (halfPlaneFlip p) ∈ N at h
      rwa [halfPlaneUnflip_flip] at h
    · intro p hp
      have h := heq' ⟨hp.1, mem_univ _, (show 0 ≤ (halfPlaneFlip p).2 from hp.2)⟩
      simp only [Function.comp_apply] at h ⊢
      rw [h, halfPlaneUnflip_flip]
  · refine ⟨N ∩ {p | 0 < p.1 0}, hN.inter (isOpen_lt continuous_const hcont0), ⟨hp₀, hpos⟩,
      inter_subset_left, f,
      hf.mono fun p hp => ⟨hp.1, show 0 ≤ p.1 0 from (show 0 < p.1 0 from hp.2).le⟩,
      fun p _ => rfl⟩

theorem exists_contDiffOn_extension_across_modelBoundary (k : ModelBoundaryKind) {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {N : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hN : IsOpen N) {p₀ : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp₀ : p₀ ∈ N) (hp₀r : p₀.1 ∈ range (ModelBoundaryKind.model k 2))
    (hf : ContDiffOn ℝ ∞ f (N ∩ (range (ModelBoundaryKind.model k 2) ×ˢ univ))) :
    ∃ N' : Set (EuclideanSpace ℝ (Fin 2) × ℝ), IsOpen N' ∧ p₀ ∈ N' ∧ N' ⊆ N ∧
      ∃ g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ, ContDiffOn ℝ ∞ g N' ∧
        EqOn g f (N' ∩ (range (ModelBoundaryKind.model k 2) ×ˢ univ)) := by
  cases k with
  | closed =>
    have hr : range (ModelBoundaryKind.model ModelBoundaryKind.closed 2) = univ :=
      eq_univ_of_forall fun y => ⟨y, rfl⟩
    rw [hr] at hf ⊢
    exact ⟨N, hN, hp₀, subset_rfl, f, hf.mono fun q hq => ⟨hq, mem_univ _, mem_univ _⟩,
      fun _ _ => rfl⟩
  | withBoundary =>
    have hr : range (ModelBoundaryKind.model ModelBoundaryKind.withBoundary 2) ×ˢ (univ : Set ℝ) =
        {p : EuclideanSpace ℝ (Fin 2) × ℝ | 0 ≤ p.1 0} := by
      ext q
      change q.1 ∈ range (𝓡∂ 2) ∧ q.2 ∈ univ ↔ _
      rw [range_modelWithCornersEuclideanHalfSpace]
      simp
    have hp₀' : 0 ≤ p₀.1 0 := by
      have h : (p₀.1, (0 : ℝ)) ∈ range (ModelBoundaryKind.model ModelBoundaryKind.withBoundary 2) ×ˢ
          (univ : Set ℝ) := ⟨hp₀r, mem_univ _⟩
      rw [hr] at h
      exact h
    rw [hr] at hf ⊢
    exact exists_extension_halfPlane hN hp₀ hp₀' hf

end DifferentialGeometry.Analysis
