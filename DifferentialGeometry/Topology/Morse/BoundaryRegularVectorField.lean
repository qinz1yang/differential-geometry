module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Calculus.SmoothLinearSection
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

@[expose] public section

open scoped ContDiff Topology Manifold

namespace DifferentialGeometry.Topology.Morse

variable {n : ℕ}

private def boundaryInclusion : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi (fun i => Fin.cases 0 (fun j => ContinuousLinearMap.proj j) i)

private theorem boundaryInclusion_apply (x : Fin n → ℝ) :
    boundaryInclusion x = Fin.cons 0 x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem exists_contDiff_boundary_tangent_vector_field
    {F ρ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hregular : ∀ p ∈ tsupport ρ, p.2 0 ≠ 0 →
      fderiv ℝ (fun z => F (p.1, z)) p.2 ≠ 0)
    (hboundary : ∀ p ∈ tsupport ρ, p.2 0 = 0 →
      fderiv ℝ (fun x => F (p.1, Fin.cons 0 x)) (Fin.tail p.2) ≠ 0) :
    ∃ V : ℝ × (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
      ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      (∀ p, p.2 0 = 0 → V p 0 = 0) ∧
      (∀ p, fderiv ℝ (fun z => F (p.1, z)) p.2 (V p) =
        -ρ p * deriv (fun t => F (t, p.2)) p.1) ∧
      (∀ p, ρ p = 0 ∨ deriv (fun t => F (t, p.2)) p.1 = 0 → V p = 0) := by
  classical
  let L : (ℝ × (Fin (n + 1) → ℝ)) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    fun p => fderiv ℝ (fun z : Fin (n + 1) → ℝ => F (p.1, z)) p.2
  let B : (ℝ × (Fin (n + 1) → ℝ)) → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun p => (L p).comp boundaryInclusion
  let dt : (ℝ × (Fin (n + 1) → ℝ)) → ℝ := fun p => deriv (fun t => F (t, p.2)) p.1
  let g : (ℝ × (Fin (n + 1) → ℝ)) → ℝ := fun p => -ρ p * dt p
  have hL : ContDiff ℝ ∞ L :=
    (hF.comp ((contDiff_fst.fst).prodMk contDiff_snd)).fderiv
      (f := fun (p : ℝ × (Fin (n + 1) → ℝ)) z => F (p.1, z)) contDiff_snd (by simp)
  have hdt : ContDiff ℝ ∞ dt := by
    simpa only [fderiv_apply_one_eq_deriv] using
      (hF.comp (contDiff_snd.prodMk contDiff_fst.snd)).fderiv_apply
        (f := fun (p : ℝ × (Fin (n + 1) → ℝ)) t => F (t, p.2)) contDiff_fst
        (contDiff_const (c := (1 : ℝ))) (by simp)
  have hgsm : ContDiff ℝ ∞ g := hρ.neg.mul hdt
  have hgc : HasCompactSupport g := hρc.neg.mul_right (f' := dt)
  have hBsm : ContDiff ℝ ∞ B := by
    simpa only [B] using hL.clm_comp (contDiff_const (c := boundaryInclusion))
  let Ubd : Set (ℝ × (Fin (n + 1) → ℝ)) := {p | B p ≠ 0}
  have hUbd : IsOpen Ubd := (isClosed_eq hBsm.continuous continuous_const).isOpen_compl
  let Kbd : Set (ℝ × (Fin (n + 1) → ℝ)) := tsupport ρ ∩ {p | p.2 0 = 0}
  have hKbd : IsCompact Kbd :=
    hρc.inter_right (isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const)
  have hBpoint : ∀ p ∈ Kbd,
      B p = fderiv ℝ (fun x => F (p.1, Fin.cons 0 x)) (Fin.tail p.2) := by
    rintro p ⟨-, hz⟩
    have hpoint : boundaryInclusion (Fin.tail p.2) = p.2 := by
      rw [boundaryInclusion_apply, ← hz, Fin.cons_self_tail]
    have hf : DifferentiableAt ℝ (fun z => F (p.1, z)) (boundaryInclusion (Fin.tail p.2)) :=
      (hF.differentiable (by simp) _).comp _
        ((differentiableAt_const p.1).prodMk differentiableAt_id)
    have h := (hf.hasFDerivAt.comp (Fin.tail p.2) boundaryInclusion.hasFDerivAt).fderiv
    rw [hpoint] at h
    simpa only [B, Function.comp_def, boundaryInclusion_apply] using h.symm
  have hKU : Kbd ⊆ Ubd := by
    rintro p hp
    change B p ≠ 0
    rw [hBpoint p hp]
    exact hboundary p hp.1 hp.2
  obtain ⟨ψ, hψsm, -, hψ1, hψsupp, -⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact hKbd hUbd hKU
  let e₀ : Fin (n + 1) → ℝ := Pi.single 0 1
  let ℓ : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0
  let A : (ℝ × (Fin (n + 1) → ℝ)) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    fun p => ContinuousLinearMap.id ℝ _ - ψ p • ℓ.smulRight e₀
  have hAsm : ContDiff ℝ ∞ A := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × (Fin (n + 1) → ℝ) => ψ p • ℓ.smulRight e₀) :=
      hψsm.smul contDiff_const
    have h2 : ContDiff ℝ ∞ (fun _ : ℝ × (Fin (n + 1) → ℝ) =>
        ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) := contDiff_const
    simpa only [A] using h2.sub h1
  let M : (ℝ × (Fin (n + 1) → ℝ)) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun p => (L p).comp (A p)
  have hMsm : ContDiff ℝ ∞ M := by
    simpa only [M] using hL.clm_comp hAsm
  have hsupp : tsupport g ⊆ {p | M p ≠ 0} := by
    intro p hp
    have hpρ : p ∈ tsupport ρ := by
      have h1 : p ∈ tsupport (fun p : ℝ × (Fin (n + 1) → ℝ) => -ρ p * dt p) := hp
      have h2 := tsupport_mul_subset_left
        (f := fun p : ℝ × (Fin (n + 1) → ℝ) => -ρ p) (g := dt) h1
      simpa using h2
    by_cases hψp : p ∈ tsupport ψ
    · have hBp : B p ≠ 0 := hψsupp hψp
      obtain ⟨u, hu⟩ : ∃ u : Fin n → ℝ, B p u ≠ 0 := by
        by_contra h
        simp only [not_exists, not_not] at h
        exact hBp (by ext u; simpa using h u)
      intro hzero
      apply hu
      have hℓ : ℓ (boundaryInclusion u) = 0 := by
        simp only [ℓ, ContinuousLinearMap.proj_apply, boundaryInclusion_apply]
        simp
      have hA : A p (boundaryInclusion u) = boundaryInclusion u := by
        simp only [A, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, hℓ, zero_smul, smul_zero, sub_zero]
      have hMv : M p (boundaryInclusion u) = B p u := by
        simp only [M, ContinuousLinearMap.comp_apply, B, hA]
      rw [← hMv, hzero]
      rfl
    · have hψ0 : ψ p = 0 := image_eq_zero_of_notMem_tsupport hψp
      have hAid : A p = ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ) := by
        ext v
        simp [A, hψ0]
      have hLp : L p ≠ 0 := by
        by_cases hz : p.2 0 = 0
        · have hBp : B p ≠ 0 := by
            rw [hBpoint p ⟨hpρ, hz⟩]
            exact hboundary p hpρ hz
          intro hL0
          exact hBp (by simp only [B, hL0, ContinuousLinearMap.zero_comp])
        · exact hregular p hpρ hz
      have hM : M p = L p := by
        simp only [M, hAid, ContinuousLinearMap.comp_id]
      intro hzero
      exact hLp (by rwa [hM] at hzero)
  obtain ⟨W, hWsm, hWeq, hWzero⟩ :=
    DifferentialGeometry.Analysis.exists_contMDiff_section_of_tsupport_subset
      (I := 𝓘(ℝ, ℝ × (Fin (n + 1) → ℝ))) (L := M) (g := g)
      (contMDiff_iff_contDiff.mpr hMsm) (contMDiff_iff_contDiff.mpr hgsm) hsupp
  let V : (ℝ × (Fin (n + 1) → ℝ)) → (Fin (n + 1) → ℝ) := fun p => A p (W p)
  have hVsm : ContMDiff 𝓘(ℝ, ℝ × (Fin (n + 1) → ℝ)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V :=
    (contMDiff_iff_contDiff.mpr hAsm).clm_apply hWsm
  refine ⟨V, contMDiff_iff_contDiff.mp hVsm, ?_, ?_, ?_, ?_⟩
  · apply hgc.mono
    intro p hp
    rw [Function.mem_support] at hp ⊢
    intro hgp
    exact hp (by simp only [V, hWzero p hgp, map_zero])
  · intro p hz
    by_cases hpρ : p ∈ tsupport ρ
    · have hψ1p : ψ p = 1 :=
        ((eventually_nhdsSet_iff_forall.mp hψ1) p ⟨hpρ, hz⟩).self_of_nhds
      have hA0 : (A p (W p)) 0 = (1 - ψ p) * (W p) 0 := by
        simp only [A, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, Pi.sub_apply, Pi.smul_apply, e₀,
          Pi.single_eq_same, ℓ, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_one]
        ring
      change (A p (W p)) 0 = 0
      rw [hA0, hψ1p]
      ring
    · have hgp : g p = 0 := by
        have hρ0 : ρ p = 0 := image_eq_zero_of_notMem_tsupport hpρ
        simp only [g, hρ0, zero_mul, neg_zero]
      change (A p (W p)) 0 = 0
      rw [hWzero p hgp, map_zero]
      exact Pi.zero_apply 0
  · intro p
    have h := hWeq p
    simpa only [M, ContinuousLinearMap.comp_apply, V, g, dt] using h
  · intro p h
    have hgp : g p = 0 := by
      rcases h with h | h
      · simp only [g, h, zero_mul, neg_zero]
      · simp only [g, dt, h, mul_zero]
    simp only [V, hWzero p hgp, map_zero]

theorem exists_contDiff_boundary_tangent_vector_field_near_compact
    {F : ℝ × (Fin (n + 1) → ℝ) → ℝ} {K W : Set (ℝ × (Fin (n + 1) → ℝ))}
    (hF : ContDiff ℝ ∞ F) (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    (hregular : ∀ p ∈ K, p.2 0 ≠ 0 →
      fderiv ℝ (fun z => F (p.1, z)) p.2 ≠ 0)
    (hboundary : ∀ p ∈ K, p.2 0 = 0 →
      fderiv ℝ (fun x => F (p.1, Fin.cons 0 x)) (Fin.tail p.2) ≠ 0) :
    ∃ V : ℝ × (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
      ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ tsupport V ⊆ W ∧
      (∀ p, p.2 0 = 0 → V p 0 = 0) ∧
      (∀ p, deriv (fun t => F (t, p.2)) p.1 = 0 → V p = 0) ∧
      ∃ U, IsOpen U ∧ K ⊆ U ∧ U ⊆ W ∧
        ∀ p ∈ U, fderiv ℝ (fun z => F (p.1, z)) p.2 (V p) =
          -deriv (fun t => F (t, p.2)) p.1 := by
  let L := fun p : ℝ × (Fin (n + 1) → ℝ) => fderiv ℝ (fun z => F (p.1, z)) p.2
  let B := fun p : ℝ × (Fin (n + 1) → ℝ) =>
    fderiv ℝ (fun x => F (p.1, Fin.cons 0 x)) (Fin.tail p.2)
  have hL : ContDiff ℝ ∞ L :=
    (hF.comp (contDiff_fst.fst.prodMk contDiff_snd)).fderiv
      (f := fun (p : ℝ × (Fin (n + 1) → ℝ)) z => F (p.1, z)) contDiff_snd (by simp)
  have htail : ContDiff ℝ ∞ (fun p : ℝ × (Fin (n + 1) → ℝ) => Fin.tail p.2) :=
    contDiff_pi.mpr (fun i => (contDiff_apply ℝ (fun _ => ℝ) i.succ).comp contDiff_snd)
  have hB : ContDiff ℝ ∞ B := by
    have h := (hF.comp (contDiff_fst.fst.prodMk
      (boundaryInclusion.contDiff.comp contDiff_snd))).fderiv
        (f := fun (p : ℝ × (Fin (n + 1) → ℝ)) x => F (p.1, boundaryInclusion x))
        htail (by simp)
    simpa only [boundaryInclusion_apply] using h
  have hboundary_full (p : ℝ × (Fin (n + 1) → ℝ)) (hz : p.2 0 = 0)
      (hb : B p ≠ 0) : L p ≠ 0 := by
    have hpoint : boundaryInclusion (Fin.tail p.2) = p.2 := by
      rw [boundaryInclusion_apply, ← hz, Fin.cons_self_tail]
    have hf : DifferentiableAt ℝ (fun z => F (p.1, z))
        (boundaryInclusion (Fin.tail p.2)) :=
      (hF.differentiable (by simp) _).comp _
        ((differentiableAt_const p.1).prodMk differentiableAt_id)
    have hderiv : B p = (L p).comp boundaryInclusion := by
      have h := (hf.hasFDerivAt.comp (Fin.tail p.2) boundaryInclusion.hasFDerivAt).fderiv
      rw [hpoint] at h
      simpa only [Function.comp_def, boundaryInclusion_apply] using h
    intro hzero
    apply hb
    rw [hderiv, hzero, ContinuousLinearMap.zero_comp]
  let O := {p : ℝ × (Fin (n + 1) → ℝ) | L p ≠ 0 ∧ (p.2 0 ≠ 0 ∨ B p ≠ 0)}
  have hO : IsOpen O :=
    (isClosed_eq hL.continuous continuous_const).isOpen_compl.inter
      (((isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const).isOpen_compl).union
        (isClosed_eq hB.continuous continuous_const).isOpen_compl)
  have hKO : K ⊆ O := by
    intro p hp
    by_cases hz : p.2 0 = 0
    · exact ⟨hboundary_full p hz (hboundary p hp hz), Or.inr (hboundary p hp hz)⟩
    · exact ⟨hregular p hp hz, Or.inl hz⟩
  obtain ⟨C, hC, hKC, hCsubset⟩ := exists_compact_between hK (hW.inter hO)
    (Set.subset_inter hKW hKO)
  obtain ⟨f, hf_support, hf, hf_range⟩ :=
    (isOpen_interior (s := C)).exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hpos (p) (hp : p ∈ K) : 0 < f p := by
    have hnonneg := (hf_range (Set.mem_range_self p)).1
    have hne : f p ≠ 0 := by
      change p ∈ Function.support f
      rw [hf_support]
      exact hKC hp
    exact lt_of_le_of_ne hnonneg hne.symm
  obtain ⟨μ, hμ, hμf⟩ := hK.exists_forall_le' hf.continuous.continuousOn hpos
  let ρ := fun p => Real.smoothTransition (2 * f p / μ)
  have hρ : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hf).div_const μ)
  have hsupp : Function.support ρ ⊆ C := by
    intro p hp
    have hne : f p ≠ 0 := by
      intro hz
      apply hp
      simp [ρ, hz]
    have hmem : p ∈ Function.support f := hne
    rw [hf_support] at hmem
    exact interior_subset hmem
  have htsupp : tsupport ρ ⊆ C := closure_minimal hsupp hC.isClosed
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact hC hsupp
  obtain ⟨V, hV, hVc, hVb, hVe, hVzero⟩ :=
    exists_contDiff_boundary_tangent_vector_field hF hρ hρc
      (fun p hp _ => (hCsubset (htsupp hp)).2.1)
      (fun p hp hz => ((hCsubset (htsupp hp)).2.2).resolve_left (fun h => h hz))
  have hsuppV : Function.support V ⊆ Function.support ρ := by
    intro p hp hz
    exact hp (hVzero p (Or.inl hz))
  have htsuppV : tsupport V ⊆ C := (closure_mono hsuppV).trans htsupp
  let U := {p | μ / 2 < f p}
  have hUone (p) (hp : p ∈ U) : ρ p = 1 := by
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ hμ).mpr
    dsimp [U] at hp
    linarith
  refine ⟨V, hV, hVc, htsuppV.trans (hCsubset.trans Set.inter_subset_left), hVb,
    fun p hp => hVzero p (Or.inr hp), U, isOpen_lt continuous_const hf.continuous, ?_, ?_, ?_⟩
  · intro p hp
    change μ / 2 < f p
    linarith [hμf p hp]
  · intro p hp
    apply (hCsubset (htsupp (subset_tsupport ρ ?_))).1
    change ρ p ≠ 0
    rw [hUone p hp]
    exact one_ne_zero
  · intro p hp
    simpa only [hUone p hp, neg_one_mul] using hVe p

theorem exists_contDiff_boundary_tangent_vector_field_on_halfspace_levels_with_tsupport_subset
    {F : ℝ × (Fin (n + 1) → ℝ) → ℝ} {L : Set ℝ}
    {W : Set (ℝ × (Fin (n + 1) → ℝ))}
    (hF : ContDiff ℝ ∞ F)
    (hsupport : HasCompactSupport (fun p : ℝ × ((Fin n → ℝ) × Set.Ici (0 : ℝ)) =>
      deriv (fun t => F (t, Fin.cons (p.2.2 : ℝ) p.2.1)) p.1))
    (hL : IsClosed L) (hW : IsOpen W)
    (hKW : ((fun p : ℝ × ((Fin n → ℝ) × Set.Ici (0 : ℝ)) =>
        (p.1, (Fin.cons (p.2.2 : ℝ) p.2.1 : Fin (n + 1) → ℝ))) ''
      tsupport (fun p : ℝ × ((Fin n → ℝ) × Set.Ici (0 : ℝ)) =>
        deriv (fun t => F (t, Fin.cons (p.2.2 : ℝ) p.2.1)) p.1)) ∩ F ⁻¹' L ⊆ W)
    (hregular : ∀ p : ℝ × (Fin (n + 1) → ℝ), 0 < p.2 0 → F p ∈ L →
      fderiv ℝ (fun z => F (p.1, z)) p.2 ≠ 0)
    (hboundary : ∀ p : ℝ × (Fin (n + 1) → ℝ), p.2 0 = 0 → F p ∈ L →
      fderiv ℝ (fun x => F (p.1, Fin.cons 0 x)) (Fin.tail p.2) ≠ 0) :
    ∃ V : ℝ × (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
      ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ tsupport V ⊆ W ∧
      (∀ p, p.2 0 = 0 → V p 0 = 0) ∧
      (∀ p, deriv (fun t => F (t, p.2)) p.1 = 0 → V p = 0) ∧
      ∀ p, 0 ≤ p.2 0 → F p ∈ L →
        fderiv ℝ (fun z => F (p.1, z)) p.2 (V p) =
          -deriv (fun t => F (t, p.2)) p.1 := by
  let dt := fun p : ℝ × (Fin (n + 1) → ℝ) => deriv (fun t => F (t, p.2)) p.1
  let Φ : ℝ × ((Fin n → ℝ) × Set.Ici (0 : ℝ)) → ℝ × (Fin (n + 1) → ℝ) :=
    fun p => (p.1, Fin.cons (p.2.2 : ℝ) p.2.1)
  have hΦ : Continuous Φ := by
    apply continuous_fst.prodMk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_subtype_val.comp continuous_snd.snd
    · exact (continuous_apply j).comp continuous_snd.fst
  have hcompact : IsCompact (Φ '' tsupport (dt ∘ Φ)) := hsupport.isCompact.image hΦ
  let K := (Φ '' tsupport (dt ∘ Φ)) ∩ F ⁻¹' L
  have hK : IsCompact K := hcompact.inter_right (hL.preimage hF.continuous)
  have hKhalf (p) (hp : p ∈ K) : 0 ≤ p.2 0 := by
    obtain ⟨q, hq, rfl⟩ := hp.1
    exact q.2.2.property
  obtain ⟨V, hV, hVc, hVs, hVb, hVz, U, hU, hKU, hUW, hVe⟩ :=
    exists_contDiff_boundary_tangent_vector_field_near_compact hF hK
      hW hKW
      (fun p hp hz => hregular p (lt_of_le_of_ne (hKhalf p hp) hz.symm) hp.2)
      (fun p hp hz => hboundary p hz hp.2)
  refine ⟨V, hV, hVc, hVs, hVb, hVz, ?_⟩
  intro p hp hpL
  by_cases hdt : dt p = 0
  · rw [hVz p hdt]
    change (fderiv ℝ (fun z => F (p.1, z)) p.2) 0 = -dt p
    simp [hdt]
  · apply hVe p
    apply hKU
    refine ⟨?_, hpL⟩
    let q : ℝ × ((Fin n → ℝ) × Set.Ici (0 : ℝ)) :=
      (p.1, (Fin.tail p.2, ⟨p.2 0, hp⟩))
    have hq : Φ q = p := by
      change (p.1, Fin.cons (p.2 0) (Fin.tail p.2)) = p
      rw [Fin.cons_self_tail]
    refine ⟨q, subset_tsupport (dt ∘ Φ) ?_, hq⟩
    change dt (Φ q) ≠ 0
    rwa [hq]

theorem exists_contDiff_boundary_tangent_vector_field_on_halfspace_levels
    {F : ℝ × (Fin (n + 1) → ℝ) → ℝ} {L : Set ℝ}
    (hF : ContDiff ℝ ∞ F)
    (hsupport : HasCompactSupport (fun p : ℝ × ((Fin n → ℝ) × Set.Ici (0 : ℝ)) =>
      deriv (fun t => F (t, Fin.cons (p.2.2 : ℝ) p.2.1)) p.1))
    (hL : IsClosed L)
    (hregular : ∀ p : ℝ × (Fin (n + 1) → ℝ), 0 < p.2 0 → F p ∈ L →
      fderiv ℝ (fun z => F (p.1, z)) p.2 ≠ 0)
    (hboundary : ∀ p : ℝ × (Fin (n + 1) → ℝ), p.2 0 = 0 → F p ∈ L →
      fderiv ℝ (fun x => F (p.1, Fin.cons 0 x)) (Fin.tail p.2) ≠ 0) :
    ∃ V : ℝ × (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
      ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      (∀ p, p.2 0 = 0 → V p 0 = 0) ∧
      (∀ p, deriv (fun t => F (t, p.2)) p.1 = 0 → V p = 0) ∧
      ∀ p, 0 ≤ p.2 0 → F p ∈ L →
        fderiv ℝ (fun z => F (p.1, z)) p.2 (V p) =
          -deriv (fun t => F (t, p.2)) p.1 := by
  obtain ⟨V, hV, hVc, hVs, hVb, hVz, hVe⟩ :=
    exists_contDiff_boundary_tangent_vector_field_on_halfspace_levels_with_tsupport_subset
      hF hsupport hL isOpen_univ (Set.subset_univ _) hregular hboundary
  exact ⟨V, hV, hVc, hVb, hVz, hVe⟩

end DifferentialGeometry.Topology.Morse
