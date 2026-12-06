module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Collision.PreparedSheetComplexOutput
public import DifferentialGeometry.Topology.MetricSpace.UniformSeparation
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalBiLipschitz

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Geometry

universe u

section Collar

variable {M : Type u}

theorem collisionSet_subset_closedBall {f : closedDisk → M} {F : ℂ → M}
    (hF : ∀ z : closedDisk, F z = f z) {μ : ℝ}
    (hμ : ∀ z w : closedDisk, μ < ‖(z : ℂ)‖ → f z = f w → z = w) :
    collisionSet F ⊆ Metric.closedBall (0 : ℂ) μ := by
  rintro z ⟨hz, w, hw, hwz, hFwz⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  have heq := hμ ⟨z, hz⟩ ⟨w, hw⟩ (not_le.1 hlt) (by rw [← hF, ← hF]; exact hFwz.symm)
  exact hwz (congrArg Subtype.val heq).symm

end Collar

section Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

theorem collision_set_compact {f : C(closedDisk, M)} {F : ℂ → M}
    (hext : SmoothDiskExtension (E := E) f F)
    (hcollar : ∃ μ : ℝ, μ < 1 ∧ ∀ z w : closedDisk, μ < ‖(z : ℂ)‖ → f z = f w → z = w) :
    ∃ μ : ℝ, μ < 1 ∧ IsCompact (closure (collisionSet F)) ∧
      closure (collisionSet F) ⊆ Metric.closedBall (0 : ℂ) μ ∧
      closure (collisionSet F) ⊆ Metric.ball (0 : ℂ) 1 := by
  obtain ⟨μ, hμ1, hμ⟩ := hcollar
  have hsub : closure (collisionSet F) ⊆ Metric.closedBall (0 : ℂ) μ :=
    closure_minimal (collisionSet_subset_closedBall (f := ⇑f) hext.1 hμ)
      Metric.isClosed_closedBall
  exact ⟨μ, hμ1, (isCompact_closedBall 0 μ).of_isClosed_subset isClosed_closure hsub, hsub,
    hsub.trans (Metric.closedBall_subset_ball hμ1)⟩

theorem collisionSet_subset_ball {f : C(closedDisk, M)} {F : ℂ → M}
    (hext : SmoothDiskExtension (E := E) f F)
    (hcollar : ∃ μ : ℝ, μ < 1 ∧ ∀ z w : closedDisk, μ < ‖(z : ℂ)‖ → f z = f w → z = w) :
    collisionSet F ⊆ Metric.ball (0 : ℂ) 1 := by
  obtain ⟨_, _, _, _, hball⟩ := collision_set_compact hext hcollar
  exact subset_closure.trans hball

end Ext

section Separation

def collisionPairs {M : Type u} (F : ℂ → M) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ Metric.closedBall (0 : ℂ) 1 ∧ p.2 ∈ Metric.closedBall (0 : ℂ) 1 ∧ p.1 ≠ p.2 ∧
    F p.1 = F p.2}

variable {M : Type u} [TopologicalSpace M]

omit [TopologicalSpace M] in
theorem uniform_sep_of_locallyInjOn {F : ℂ → M} {K : Set ℂ} (hK : IsCompact K)
    (hloc : ∀ z ∈ K, ∃ U ∈ 𝓝 z, InjOn F U) :
    ∃ δ > 0, ∀ z ∈ K, ∀ w ∈ K, dist z w < δ → F z = F w → z = w :=
  DifferentialGeometry.Topology.exists_uniform_separation_of_locallyInjOn hK hloc

omit [TopologicalSpace M] in
theorem fst_image_collisionPairs {F : ℂ → M} :
    Prod.fst '' collisionPairs F = collisionSet F := by
  ext z
  constructor
  · rintro ⟨⟨z', w⟩, ⟨hz, hw, hzw, hF⟩, rfl⟩
    exact ⟨hz, w, hw, Ne.symm hzw, hF.symm⟩
  · rintro ⟨hz, w, hw, hwz, hF⟩
    exact ⟨(z, w), ⟨hz, hw, Ne.symm hwz, hF.symm⟩, rfl⟩

omit [TopologicalSpace M] in
theorem snd_image_collisionPairs {F : ℂ → M} :
    Prod.snd '' collisionPairs F = collisionSet F := by
  ext w
  constructor
  · rintro ⟨⟨z, w'⟩, ⟨hz, hw, hzw, hF⟩, rfl⟩
    exact ⟨hw, z, hz, hzw, hF⟩
  · rintro ⟨hw, z, hz, hzw, hF⟩
    exact ⟨(z, w), ⟨hz, hw, hzw, hF⟩, rfl⟩

theorem isCompact_collisionPairs [T2Space M] {F : ℂ → M}
    (hFc : ContinuousOn F (Metric.closedBall (0 : ℂ) 1)) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      dist z w < δ → F z = F w → z = w) :
    IsCompact (collisionPairs F) := by
  set D := Metric.closedBall (0 : ℂ) 1 with hD
  have hcont : ContinuousOn (fun p : ℂ × ℂ => (F p.1, F p.2))
      (D ×ˢ D ∩ {p | δ ≤ dist p.1 p.2}) :=
    ((hFc.comp continuousOn_fst fun p hp => by exact hp.1.1).prodMk
      (hFc.comp continuousOn_snd fun p hp => hp.1.2))
  have hclosed : IsClosed ((D ×ˢ D ∩ {p | δ ≤ dist p.1 p.2}) ∩
      (fun p : ℂ × ℂ => (F p.1, F p.2)) ⁻¹' {q : M × M | q.1 = q.2}) :=
    hcont.preimage_isClosed_of_isClosed
      ((Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).inter
        (isClosed_le continuous_const continuous_dist))
      isClosed_diagonal
  have heq : collisionPairs F = (D ×ˢ D ∩ {p | δ ≤ dist p.1 p.2}) ∩
      (fun p : ℂ × ℂ => (F p.1, F p.2)) ⁻¹' {q : M × M | q.1 = q.2} := by
    ext ⟨z, w⟩
    constructor
    · rintro ⟨hz, hw, hzw, hF⟩
      refine ⟨⟨⟨hz, hw⟩, ?_⟩, hF⟩
      change δ ≤ dist z w
      by_contra hlt
      exact hzw (hsep z hz w hw (not_le.1 hlt) hF)
    · rintro ⟨⟨⟨hz, hw⟩, hdist⟩, hF⟩
      refine ⟨hz, hw, fun hzw => ?_, hF⟩
      have hd : δ ≤ dist z w := hdist
      have hzw' : z = w := hzw
      rw [hzw', dist_self] at hd
      exact absurd hd (not_le.2 hδ)
  rw [heq]
  exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
    hclosed fun p hp => hp.1.1

theorem isClosed_collisionSet [T2Space M] {F : ℂ → M}
    (hFc : ContinuousOn F (Metric.closedBall (0 : ℂ) 1)) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      dist z w < δ → F z = F w → z = w) :
    IsClosed (collisionSet F) := by
  rw [← fst_image_collisionPairs]
  exact ((isCompact_collisionPairs hFc hδ hsep).image continuous_fst).isClosed

theorem isCompact_collisionSet [T2Space M] {F : ℂ → M}
    (hFc : ContinuousOn F (Metric.closedBall (0 : ℂ) 1)) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      dist z w < δ → F z = F w → z = w) :
    IsCompact (collisionSet F) :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_collisionSet hFc hδ hsep)
    fun _ hz => hz.1

omit [TopologicalSpace M] in
theorem fiber_finite {F : ℂ → M} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      dist z w < δ → F z = F w → z = w) (z : ℂ) :
    {w | w ∈ Metric.closedBall (0 : ℂ) 1 ∧ F w = F z}.Finite := by
  obtain ⟨t, -, ht, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) 1) (half_pos hδ)
  have hc : ∀ w ∈ {w | w ∈ Metric.closedBall (0 : ℂ) 1 ∧ F w = F z},
      ∃ c ∈ t, w ∈ Metric.ball c (δ / 2) := fun w hw => by
    simpa only [mem_iUnion₂, exists_prop] using hcover hw.1
  choose! c hct hwc using hc
  refine Set.Finite.of_finite_image (f := c) (ht.subset ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact hct w hw
  · intro w hw w' hw' hcc
    refine hsep w hw.1 w' hw'.1 ?_ (hw.2.trans hw'.2.symm)
    have h1 := hwc w hw
    have h2 := hwc w' hw'
    rw [Metric.mem_ball] at h1 h2
    rw [hcc] at h1
    calc dist w w' ≤ dist w (c w') + dist w' (c w') := dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ

end Separation

section Immersion

theorem locallyInjOn_of_hasStrictFDerivAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g : ℂ → V} {L : ℂ →L[ℝ] V} {z : ℂ}
    (hg : HasStrictFDerivAt g L z) (hL : Function.Injective L) : ∃ U ∈ 𝓝 z, InjOn g U :=
  DifferentialGeometry.Analysis.HasStrictFDerivAt.locallyInjOn hg hL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

theorem locallyInjOn_of_closedDisk_immersion {f : C(closedDisk, M)} {F : ℂ → M}
    (hext : SmoothDiskExtension (E := E) f F)
    (hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F z)) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∃ U ∈ 𝓝 z, InjOn F U := by
  intro z hz
  obtain ⟨-, N, hN, hDN, hF⟩ := hext
  have hFz : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ F z := hF.contMDiffAt (hN.mem_nhds (hDN hz))
  set g : ℂ → E := extChartAt 𝓘(ℝ, E) (F z) ∘ F with hg
  have hgd : ContDiffAt ℝ ∞ g z := by
    have h1 := (contMDiffAt_iff.1 hFz).2
    rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h1
    rw [hg]
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.id_comp, Function.comp_id, id_eq] using h1
  have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F z = fderiv ℝ g z := by
    rw [(hFz.mdifferentiableAt (by simp)).mfderiv_abuse]
    simp only [writtenInExtChartAt, mfld_simps, hg, modelWithCornersSelf_coe, Set.range_id,
      fderivWithin_univ, PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id]
    rfl
  have hinjL : Function.Injective (fderiv ℝ g z) := by
    rw [← hmf]
    exact hrank z hz
  obtain ⟨U, hU, hinj⟩ := DifferentialGeometry.Analysis.HasStrictFDerivAt.locallyInjOn
    (hgd.hasStrictFDerivAt_fderiv (by simp)) hinjL
  exact ⟨U, hU, fun a ha b hb hab => hinj ha hb (by simp only [hg, Function.comp, hab])⟩

end Immersion

section Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

theorem exists_finite_nodal_cover {F : ℂ → M} {K : Set ℂ} (hK : IsCompact K)
    (hKC : K ⊆ collisionSet F) (hCb : collisionSet F ⊆ Metric.ball (0 : ℂ) 1)
    (hnodal : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, z ≠ w → F z = F w →
      IsCollisionNodalHalfOpen (E := E) F z w) :
    ∃ (t : Finset (ℂ × ℂ)) (ρ : ℂ × ℂ → ℝ),
      (∀ p ∈ t, p.1 ∈ K ∧ p.2 ∈ collisionSet F ∧ p.1 ≠ p.2 ∧ F p.1 = F p.2 ∧
        IsCollisionNodalAt (E := E) F p.1 p.2 (ρ p)) ∧
      K ⊆ ⋃ p ∈ t, Metric.ball p.1 (ρ p) := by
  have key : ∀ z ∈ K, ∃ w : ℂ, ∃ r : ℝ, w ∈ collisionSet F ∧ z ≠ w ∧ F z = F w ∧
      IsCollisionNodalAt (E := E) F z w r := by
    intro z hzK
    obtain ⟨hz, w, hw, hwz, hFwz⟩ := hKC hzK
    have hwC : w ∈ collisionSet F := mem_collisionSet_symm hz hw hwz hFwz
    obtain ⟨r, hr⟩ := isCollisionNodal_iff_exists_radius.1
      (hnodal z (hCb (hKC hzK)) w (hCb hwC) hwz.symm hFwz.symm)
    exact ⟨w, r, hwC, hwz.symm, hFwz.symm, hr⟩
  choose! wf rf hwf using key
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun z => Metric.ball z (rf z))
    fun z hz => Metric.ball_mem_nhds z (hwf z hz).2.2.2.pos
  refine ⟨t.image fun z => (z, wf z), fun p => rf p.1, ?_, ?_⟩
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨htK z hz, hwf z (htK z hz)⟩
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcover hx)
    exact mem_iUnion₂.2 ⟨(z, wf z), Finset.mem_image_of_mem _ hz, hxz⟩

end Cover

section Consumer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

theorem collisionPairs_compact_of_locallyInjOn [T2Space M] {f : C(closedDisk, M)} {F : ℂ → M}
    (hext : SmoothDiskExtension (E := E) f F)
    (hcollar : ∃ μ : ℝ, μ < 1 ∧ ∀ z w : closedDisk, μ < ‖(z : ℂ)‖ → f z = f w → z = w)
    (hloc : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∃ U ∈ 𝓝 z, InjOn F U) :
    IsCompact (collisionPairs F) ∧
      (∃ δ > 0, ∀ p ∈ collisionPairs F, δ ≤ dist p.1 p.2) ∧
      ∃ μ : ℝ, μ < 1 ∧ Prod.fst '' collisionPairs F ⊆ Metric.closedBall (0 : ℂ) μ ∧
        Prod.snd '' collisionPairs F ⊆ Metric.closedBall (0 : ℂ) μ := by
  obtain ⟨δ, hδ, hsep⟩ :=
    DifferentialGeometry.Topology.exists_uniform_separation_of_locallyInjOn
      (isCompact_closedBall (0 : ℂ) 1) hloc
  obtain ⟨μ, hμ1, hμ⟩ := hcollar
  have hsub := collisionSet_subset_closedBall (f := ⇑f) hext.1 hμ
  obtain ⟨-, Nn, -, hDN, hsmooth⟩ := hext
  have hFc : ContinuousOn F (Metric.closedBall (0 : ℂ) 1) := hsmooth.continuousOn.mono hDN
  refine ⟨isCompact_collisionPairs hFc hδ hsep, ⟨δ, hδ, fun p hp => ?_⟩, μ, hμ1, ?_, ?_⟩
  · by_contra hlt
    exact hp.2.2.1 (hsep p.1 hp.1 p.2 hp.2.1 (not_le.1 hlt) hp.2.2.2)
  · rw [fst_image_collisionPairs]
    exact hsub
  · rw [snd_image_collisionPairs]
    exact hsub

theorem collisionPairs_compact [T2Space M] {f : C(closedDisk, M)} {F : ℂ → M}
    (hext : SmoothDiskExtension (E := E) f F)
    (hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F z))
    (hcollar : ∃ μ : ℝ, μ < 1 ∧ ∀ z w : closedDisk, μ < ‖(z : ℂ)‖ → f z = f w → z = w) :
    IsCompact (collisionPairs F) ∧
      (∃ δ > 0, ∀ p ∈ collisionPairs F, δ ≤ dist p.1 p.2) ∧
      ∃ μ : ℝ, μ < 1 ∧ Prod.fst '' collisionPairs F ⊆ Metric.closedBall (0 : ℂ) μ ∧
        Prod.snd '' collisionPairs F ⊆ Metric.closedBall (0 : ℂ) μ :=
  collisionPairs_compact_of_locallyInjOn hext hcollar
    (locallyInjOn_of_closedDisk_immersion hext hrank)

theorem IsCollaredPreparedSheetComplex.collisionSet_nodal_cover [T2Space M]
    {f : C(closedDisk, M)} {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ}
    {N : ℕ} {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsCollaredPreparedSheetComplex (E := E) f F T α N A φ h) :
    IsCompact (collisionSet F) ∧ collisionSet F ⊆ Metric.ball (0 : ℂ) 1 ∧
      ∃ (t : Finset (ℂ × ℂ)) (ρ : ℂ × ℂ → ℝ),
        (∀ p ∈ t, p.1 ∈ collisionSet F ∧ p.2 ∈ collisionSet F ∧ p.1 ≠ p.2 ∧
          F p.1 = F p.2 ∧ IsCollisionNodalAt (E := E) F p.1 p.2 (ρ p)) ∧
        collisionSet F ⊆ ⋃ p ∈ t, Metric.ball p.1 (ρ p) := by
  obtain ⟨hcpt, -, -⟩ := collisionPairs_compact hprep.ext hprep.rank hprep.collar
  have hcptC : IsCompact (collisionSet F) := by
    rw [← fst_image_collisionPairs]
    exact hcpt.image continuous_fst
  have hCb := collisionSet_subset_ball hprep.ext hprep.collar
  exact ⟨hcptC, hCb, exists_finite_nodal_cover hcptC subset_rfl hCb hprep.nodal⟩

end Consumer

end DifferentialGeometry.Geometry
