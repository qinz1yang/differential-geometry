module

public import DifferentialGeometry.Topology.Ehresmann.SurfaceIntervalProduct.Defs
public import DifferentialGeometry.Topology.Manifold.OneManifold.SmoothCompactOneDomain
public import DifferentialGeometry.Topology.Ehresmann.ArcEndChart

public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Ehresmann

open DifferentialGeometry.Topology

section ArcEndChart

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : Type*} {Bs : Set H}

end ArcEndChart

section Regular

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

private theorem surjective_mfderiv_scalar_comp {g : M → ℝ} {φ : ℝ → ℝ} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) (hsg : Surjective (mfderiv I 𝓘(ℝ, ℝ) g x))
    (hφ : DifferentiableAt ℝ φ (g x)) (hd : deriv φ (g x) ≠ 0) :
    Surjective (mfderiv I 𝓘(ℝ, ℝ) (fun y => φ (g y)) x) := by
  have h2 := mfderiv_comp (I := I) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) x
    (hφ.mdifferentiableAt) hg
  have hEe : Surjective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (g x)) := by
    rw [mfderiv_eq_fderiv]
    intro w
    let w' : ℝ := w
    refine ⟨w' / deriv φ (g x), ?_⟩
    change (fderiv ℝ φ (g x)) (w' / deriv φ (g x)) = w'
    rw [fderiv_eq_smul_deriv, smul_eq_mul]
    field_simp
  change Surjective (mfderiv I 𝓘(ℝ, ℝ) (φ ∘ g) x)
  rw [h2]
  exact hEe.comp hsg

theorem mem_closure_pos_of_mfderiv_ne_zero [I.Boundaryless] {h : M → ℝ} {x : M}
    (hh : mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0) : x ∈ closure {y | h x < h y} :=
  DifferentialGeometry.Topology.mem_closure_pos_of_nonzero_mfderiv hh

end Regular

section DefiningFunction

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : Type*} {Bs : Set H}

theorem exists_end_defining_function_factorization
    (P : ProperSmoothSurfaceSubmersion I M ι Bs) {γ : ℝ → H}
    (hγc : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    {T : Set H} (hT : γ '' Icc 0 1 ⊆ T) (hTB : T ⊆ Bs)
    (hiso : ∃ N : Set H, IsOpen N ∧ γ 0 ∈ N ∧ T ∩ N ⊆ γ '' Icc 0 1)
    {E' : Set H} (hE' : IsClosed E') (hyE : γ 0 ∉ E') :
    ∃ (U : Set M) (h : M → ℝ) (a : H → ℝ), IsOpen U ∧ P.toFun ⁻¹' {γ 0} ⊆ U ∧
      U ⊆ P.toFun ⁻¹' Bs ∧
      Disjoint U (P.toFun ⁻¹' E') ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U ∧
      (∀ x ∈ U, Surjective (mfderiv I 𝓘(ℝ, ℝ) h x)) ∧
      {x | x ∈ U ∧ h x = 0} = P.toFun ⁻¹' {γ 0} ∧
      U ∩ P.toFun ⁻¹' T = {x | x ∈ U ∧ h x ≤ 0} ∧
      ContDiff ℝ ∞ a ∧ ∀ x, h x = a (P.toFun x) := by
  obtain ⟨i, σ, ε, V, hσ, hε, hIcc, hV, hVB, hVR, hVE, hyV, hside⟩ :=
    exists_arc_end_chart P.atlas P.region P.isOpen_region P.region_cover P.region_piece
      hγc hinj hT hTB hiso hE' hyE
  set κ := P.atlas.coord i with hκ
  set a₀ : ℝ := κ (γ 0) with ha₀
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hfc := P.smooth.continuous
  have hUo : IsOpen (P.toFun ⁻¹' V ∩ P.toFun ⁻¹' Bs) :=
    (hV.preimage hfc).inter P.isOpen_source
  have hUB : ∀ x, x ∈ P.toFun ⁻¹' V ∩ P.toFun ⁻¹' Bs →
      ∃ b ∈ Ioo (a₀ - ε) (a₀ + ε), P.toFun x = P.atlas.param i b := by
    intro x hx
    have : P.toFun x ∈ V ∩ Bs := hx
    rw [hVB] at this
    obtain ⟨b, hb, hxb⟩ := this
    exact ⟨b, hb, hxb.symm⟩
  have hκparam : ∀ b ∈ Ioo (a₀ - ε) (a₀ + ε), κ (P.atlas.param i b) = b := fun b hb =>
    P.atlas.coord_param i b (Ioo_subset_Icc_self.trans hIcc hb)
  have hy0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hyB : γ 0 ∈ Bs := hTB (hT ⟨0, hy0, rfl⟩)
  have hpa : P.atlas.param i a₀ = γ 0 := by
    have : γ 0 ∈ V ∩ Bs := ⟨hyV, hyB⟩
    rw [hVB] at this
    obtain ⟨b, hb, hbγ⟩ := this
    have hb' : κ (γ 0) = b := by rw [← hbγ]; exact hκparam b hb
    have : a₀ = b := hb'
    rw [this, hbγ]
  have hga : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => κ (P.toFun x)) :=
    κ.contDiff.comp_contMDiff P.smooth
  have hφ : ContDiff ℝ ∞ (fun s : ℝ => σ * (a₀ - s)) :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  have hacd : ContDiff ℝ ∞ (fun s : H => σ * (a₀ - κ s)) :=
    contDiff_const.mul (contDiff_const.sub κ.contDiff)
  refine ⟨P.toFun ⁻¹' V ∩ P.toFun ⁻¹' Bs, fun x => σ * (a₀ - κ (P.toFun x)),
    fun s : H => σ * (a₀ - κ s), hUo, ?_,
    inter_subset_right, ?_, (hφ.comp_contMDiff hga).contMDiffOn, ?_, ?_, ?_, hacd,
    fun x => rfl⟩
  · intro x hx
    have hx' : P.toFun x = γ 0 := hx
    exact ⟨show P.toFun x ∈ V by rw [hx']; exact hyV, show P.toFun x ∈ Bs by rw [hx']; exact hyB⟩
  · refine disjoint_left.mpr fun x hx hxE => ?_
    have : P.toFun x ∈ V ∩ E' := ⟨hx.1, hxE⟩
    rw [hVE] at this
    exact this
  · intro x hx
    have hxR : P.toFun x ∈ P.region i ∩ Bs := ⟨hVR ⟨hx.1, hx.2⟩, hx.2⟩
    have hsub := P.submersion i x hxR
    have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => κ (P.toFun y)) x :=
      (hga x).mdifferentiableAt (by decide)
    have hdφ : deriv (fun s : ℝ => σ * (a₀ - s)) (κ (P.toFun x)) ≠ 0 := by
      have : deriv (fun s : ℝ => σ * (a₀ - s)) (κ (P.toFun x)) = -σ := by simp
      rw [this]
      exact neg_ne_zero.mpr hσ0
    exact surjective_mfderiv_scalar_comp (φ := fun s : ℝ => σ * (a₀ - s)) hmd hsub
      (hφ.differentiable (by decide) _) hdφ
  · ext x
    constructor
    · rintro ⟨hx, hx0⟩
      obtain ⟨b, hb, hxb⟩ := hUB x hx
      have hκx : κ (P.toFun x) = b := by rw [hxb]; exact hκparam b hb
      have hba : b = a₀ := by
        have : σ * (a₀ - κ (P.toFun x)) = 0 := hx0
        have h2 := (mul_eq_zero.mp this).resolve_left hσ0
        linarith
      change P.toFun x = γ 0
      rw [hxb, hba, hpa]
    · intro hx
      have hx' : P.toFun x = γ 0 := hx
      refine ⟨⟨show P.toFun x ∈ V by rw [hx']; exact hyV,
        show P.toFun x ∈ Bs by rw [hx']; exact hyB⟩, ?_⟩
      change σ * (a₀ - κ (P.toFun x)) = 0
      rw [hx']
      simp [ha₀]
  · ext x
    constructor
    · rintro ⟨hx, hxT⟩
      refine ⟨hx, ?_⟩
      obtain ⟨b, hb, hxb⟩ := hUB x hx
      have hκx : κ (P.toFun x) = b := by rw [hxb]; exact hκparam b hb
      have h1 : 0 ≤ σ * (b - a₀) := (hside b hb).mp (hxb ▸ hxT)
      change σ * (a₀ - κ (P.toFun x)) ≤ 0
      rw [hκx]
      nlinarith
    · rintro ⟨hx, hxh⟩
      refine ⟨hx, ?_⟩
      obtain ⟨b, hb, hxb⟩ := hUB x hx
      have hκx : κ (P.toFun x) = b := by rw [hxb]; exact hκparam b hb
      have hxh' : σ * (a₀ - b) ≤ 0 := by
        have : σ * (a₀ - κ (P.toFun x)) ≤ 0 := hxh
        rwa [hκx] at this
      change P.toFun x ∈ T
      rw [hxb]
      exact (hside b hb).mpr (by nlinarith)

private theorem exists_end_defining_function
    (P : ProperSmoothSurfaceSubmersion I M ι Bs) {γ : ℝ → H}
    (hγc : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    {T : Set H} (hT : γ '' Icc 0 1 ⊆ T) (hTB : T ⊆ Bs)
    (hiso : ∃ N : Set H, IsOpen N ∧ γ 0 ∈ N ∧ T ∩ N ⊆ γ '' Icc 0 1)
    {E' : Set H} (hE' : IsClosed E') (hyE : γ 0 ∉ E') :
    ∃ (U : Set M) (h : M → ℝ), IsOpen U ∧ P.toFun ⁻¹' {γ 0} ⊆ U ∧ U ⊆ P.toFun ⁻¹' Bs ∧
      Disjoint U (P.toFun ⁻¹' E') ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U ∧
      (∀ x ∈ U, Surjective (mfderiv I 𝓘(ℝ, ℝ) h x)) ∧
      {x | x ∈ U ∧ h x = 0} = P.toFun ⁻¹' {γ 0} ∧
      U ∩ P.toFun ⁻¹' T = {x | x ∈ U ∧ h x ≤ 0} := by
  obtain ⟨U, h, a, hUo, hfU, hUB, hUE, hh, hsurj, hlev, hside, ha, hha⟩ :=
    exists_end_defining_function_factorization P hγc hinj hT hTB hiso hE' hyE
  exact ⟨U, h, hUo, hfU, hUB, hUE, hh, hsurj, hlev, hside⟩

end DefiningFunction

section ArcEnds

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : Type*} {Bs : Set H}

theorem isClosed_otherEnds (D : SmoothCompactOneDomain Bs) (y : H) :
    IsClosed ((⋃ k : Fin D.m, ({D.arc k 0, D.arc k 1} : Set H)) \ {y}) := by
  refine Set.Finite.isClosed (Set.Finite.sdiff ?_)
  exact Set.finite_iUnion fun k => (Set.finite_singleton _).insert _

theorem arc_isolated (D : SmoothCompactOneDomain Bs) (k : Fin D.m) {y : H}
    (hy : y ∈ D.arc k '' Icc 0 1) :
    ∃ N : Set H, IsOpen N ∧ y ∈ N ∧ D.carrier ∩ N ⊆ D.arc k '' Icc 0 1 := by
  have hcmp : IsCompact ((⋃ k' : {k' : Fin D.m // k' ≠ k}, D.arc k'.1 '' Icc 0 1) ∪
      ⋃ j : Fin D.l, range (D.loop j)) := by
    refine (isCompact_iUnion fun k' : {k' : Fin D.m // k' ≠ k} =>
      isCompact_Icc.image_of_continuousOn (D.arc_smooth k'.1).continuousOn).union
      (isCompact_iUnion fun j => ?_)
    rw [← (D.loop_periodic j).image_Icc one_pos 0]
    exact isCompact_Icc.image (D.loop_smooth j).continuous
  refine ⟨((⋃ k' : {k' : Fin D.m // k' ≠ k}, D.arc k'.1 '' Icc 0 1) ∪
      ⋃ j : Fin D.l, range (D.loop j))ᶜ, hcmp.isClosed.isOpen_compl, ?_, ?_⟩
  · rintro (hk' | hl)
    · obtain ⟨⟨k', hne⟩, hk'⟩ := mem_iUnion.mp hk'
      exact disjoint_left.mp (D.arc_disjoint hne) hk' hy
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hl
      exact disjoint_left.mp (D.arc_loop_disjoint k j) hy hj
  · intro z ⟨hz, hzN⟩
    rw [D.carrier_eq] at hz
    rcases hz with hz | hz
    · obtain ⟨k', hk'⟩ := mem_iUnion.mp hz
      by_cases hkk : k' = k
      · subst hkk
        exact hk'
      · exact absurd (Or.inl (mem_iUnion.mpr ⟨⟨k', hkk⟩, hk'⟩)) hzN
    · exact absurd (Or.inr hz) hzN

theorem exists_arc_end_tube
    (P : ProperSmoothSurfaceSubmersion I M ι Bs) (D : SmoothCompactOneDomain Bs)
    {y : H} (hy : ∃ k : Fin D.m, y = D.arc k 0 ∨ y = D.arc k 1) {G : Set H} (hG : IsOpen G)
    (hyG : y ∈ G) :
    ∃ (U : Set M) (h : M → ℝ), IsOpen U ∧ P.toFun ⁻¹' {y} ⊆ U ∧ U ⊆ P.toFun ⁻¹' (G ∩ Bs) ∧
      Disjoint U (P.toFun ⁻¹' ((⋃ k : Fin D.m, ({D.arc k 0, D.arc k 1} : Set H)) \ {y})) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U ∧ (∀ x ∈ U, Surjective (mfderiv I 𝓘(ℝ, ℝ) h x)) ∧
      {x | x ∈ U ∧ h x = 0} = P.toFun ⁻¹' {y} ∧
      U ∩ P.toFun ⁻¹' D.carrier = {x | x ∈ U ∧ h x ≤ 0} := by
  obtain ⟨k, hk⟩ := hy
  have hcarr : ∀ k : Fin D.m, D.arc k '' Icc 0 1 ⊆ D.carrier := fun k z hz => by
    rw [D.carrier_eq]
    exact Or.inl (mem_iUnion.mpr ⟨k, hz⟩)
  have hE : IsClosed (((⋃ k : Fin D.m, ({D.arc k 0, D.arc k 1} : Set H)) \ {y}) ∪ Gᶜ) :=
    (isClosed_otherEnds D y).union hG.isClosed_compl
  have hyE : y ∉ ((⋃ k : Fin D.m, ({D.arc k 0, D.arc k 1} : Set H)) \ {y}) ∪ Gᶜ :=
    fun h => h.elim (fun h => h.2 rfl) (fun h => h hyG)
  have hmain : ∃ (U : Set M) (h : M → ℝ), IsOpen U ∧ P.toFun ⁻¹' {y} ⊆ U ∧
      U ⊆ P.toFun ⁻¹' Bs ∧
      Disjoint U (P.toFun ⁻¹' (((⋃ k : Fin D.m, ({D.arc k 0, D.arc k 1} : Set H)) \ {y}) ∪ Gᶜ)) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U ∧ (∀ x ∈ U, Surjective (mfderiv I 𝓘(ℝ, ℝ) h x)) ∧
      {x | x ∈ U ∧ h x = 0} = P.toFun ⁻¹' {y} ∧
      U ∩ P.toFun ⁻¹' D.carrier = {x | x ∈ U ∧ h x ≤ 0} := by
    rcases hk with hk | hk
    · subst hk
      have hy0 : D.arc k 0 ∈ D.arc k '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      exact exists_end_defining_function P (D.arc_smooth k).continuousOn (D.arc_injOn k)
        (hcarr k) D.subset_base (arc_isolated D k hy0) hE hyE
    · subst hk
      have hy1 : D.arc k 1 ∈ D.arc k '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      have hrev : (fun s : ℝ => D.arc k (1 - s)) '' Icc 0 1 = D.arc k '' Icc 0 1 := by
        ext z
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩
      have hiso : ∃ N : Set H, IsOpen N ∧ (fun s : ℝ => D.arc k (1 - s)) 0 ∈ N ∧
          D.carrier ∩ N ⊆ (fun s : ℝ => D.arc k (1 - s)) '' Icc 0 1 := by
        obtain ⟨N, hN, hyN, hNs⟩ := arc_isolated D k hy1
        exact ⟨N, hN, by simpa using hyN, by rw [hrev]; exact hNs⟩
      have hcont : ContinuousOn (fun s : ℝ => D.arc k (1 - s)) (Icc 0 1) :=
        (D.arc_smooth k).continuousOn.comp (by fun_prop) (fun s hs =>
          ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      have hinj : InjOn (fun s : ℝ => D.arc k (1 - s)) (Icc 0 1) := by
        intro s hs t ht hst
        have := D.arc_injOn k ⟨by linarith [hs.2], by linarith [hs.1]⟩
          ⟨by linarith [ht.2], by linarith [ht.1]⟩ hst
        linarith
      have := exists_end_defining_function P hcont hinj
        (T := D.carrier) (by rw [hrev]; exact hcarr k) D.subset_base hiso
        (E' := ((⋃ k : Fin D.m, ({D.arc k 0, D.arc k 1} : Set H)) \ {D.arc k 1}) ∪ Gᶜ) hE
        (by simpa using hyE)
      simpa using this
  obtain ⟨U, h, hUo, hfU, hUB, hUE, hh, hsurj, hlev, hside⟩ := hmain
  refine ⟨U, h, hUo, hfU, ?_, ?_, hh, hsurj, hlev, hside⟩
  · intro x hx
    have hxB := hUB hx
    have hxG : P.toFun x ∈ G := by
      by_contra hxG
      exact disjoint_left.mp hUE hx (Or.inr hxG)
    exact ⟨hxG, hxB⟩
  · refine disjoint_left.mpr fun x hx hxe => ?_
    exact disjoint_left.mp hUE hx (Or.inl hxe)

end ArcEnds

end DifferentialGeometry.Topology.Ehresmann
