module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

public section

set_option autoImplicit false

open Set Filter
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ × M → F} {m n : WithTop ℕ∞}

theorem ContMDiffOn.time_derivWithin {J : Set ℝ} {U : Set M}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) n f (J ×ˢ U))
    (hJ : UniqueDiffOn ℝ J) (hmn : m + 1 ≤ n) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) m
      (fun p : ℝ × M => derivWithin (fun t => f (t, p.2)) J p.1) (J ×ˢ U) := by
  intro p₀ hp₀
  have harg : ContMDiffWithinAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod I) n (fun q : (ℝ × M) × ℝ => (q.2, q.1.2))
      ((J ×ˢ U) ×ˢ J) (p₀, p₀.1) :=
    contMDiffWithinAt_snd.prodMk contMDiffWithinAt_fst.snd
  have hcomp : ContMDiffWithinAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, F) n (fun q : (ℝ × M) × ℝ => f (q.2, q.1.2))
      ((J ×ˢ U) ×ˢ J) (p₀, p₀.1) :=
    (hf p₀ hp₀).comp (f := fun q : (ℝ × M) × ℝ => (q.2, q.1.2))
      (g := f) (p₀, p₀.1) harg (fun q hq => ⟨hq.2, hq.1.2⟩)
  have hd := ContMDiffWithinAt.mfderivWithin_apply
    (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, F))
    (f := fun (p : ℝ × M) (t : ℝ) => f (t, p.2))
    (g := fun p : ℝ × M => p.1) (g₁ := fun p : ℝ × M => p)
    (g₂ := fun _ : ℝ × M => (1 : ℝ)) (x₀ := p₀)
    hcomp contMDiffWithinAt_fst contMDiffWithinAt_id contMDiffWithinAt_const hmn
    (mapsTo_id _) hp₀ (fun _ hp => hp.1) hJ.uniqueMDiffOn
  convert hd using 1
  funext p
  simp only [inTangentCoordinates, mfderivWithin_eq_fderivWithin]
  dsimp only [ContinuousLinearMap.inCoordinates]
  simp only [Prod.mk.eta, TangentBundle.continuousLinearMapAt_model_space,
    TangentBundle.symmL_model_space]
  change derivWithin (fun t => f (t, p.2)) J p.1 =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (p.1, p.2)))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (p.1, p.2))).symm
        (fderivWithin ℝ (fun t => f (t, p.2)) J p.1
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm 1))))
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem ContMDiffOn.time_derivWithin_snd
    {f : M → ℝ → F} {U : Set M} {J : Set ℝ} {m n : WithTop ℕ∞}
    (hf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) n
      (fun p : M × ℝ => f p.1 p.2) (U ×ˢ J))
    (hJ : UniqueDiffOn ℝ J) (hmn : m + 1 ≤ n) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) m
      (fun p : M × ℝ => derivWithin (fun t => f p.1 t) J p.2) (U ×ˢ J) := by
  let σ : M × ℝ → ℝ × M := fun p => (p.2, p.1)
  let τ : ℝ × M → M × ℝ := fun q => (q.2, q.1)
  have hσ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) m σ :=
    contMDiff_snd.prodMk contMDiff_fst
  have hτ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, ℝ)) n τ :=
    contMDiff_snd.prodMk contMDiff_fst
  have hf' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) n
      (fun q : ℝ × M => f q.2 q.1) (J ×ˢ U) := by
    simpa only [Function.comp_def] using
      (ContMDiffOn.comp (f := τ) (g := fun p : M × ℝ => f p.1 p.2)
        hf (hτ.contMDiffOn.mono (subset_univ _))
        (fun q hq => by exact ⟨hq.2, hq.1⟩))
  have hd := ContMDiffOn.time_derivWithin (f := fun q : ℝ × M => f q.2 q.1)
    (m := m) (n := n) (J := J) (U := U) hf' hJ hmn
  simpa only [Function.comp_def] using
    (ContMDiffOn.comp (f := σ)
      (g := fun q : ℝ × M => derivWithin (fun t => f q.2 t) J q.1)
      hd (hσ.contMDiffOn.mono (subset_univ _))
      (fun p hp => by exact ⟨hp.2, hp.1⟩))

theorem ContMDiffOn.iterated_time_derivWithin
    {f : M → ℝ → F} {U : Set M} {T : ℝ} {N j : ℕ}
    (hf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ((N + j : ℕ) : WithTop ℕ∞)
      (fun p : M × ℝ => f p.1 p.2) (U ×ˢ Set.Icc 0 T)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) (N : WithTop ℕ∞)
      (fun p : M × ℝ =>
        iteratedDerivWithin j (fun t => f p.1 t) (Set.Icc 0 T) p.2)
      (U ×ˢ Set.Icc 0 T) := by
  induction j generalizing N f with
  | zero =>
      simpa using hf
  | succ n ih =>
      rcases le_or_gt T 0 with hT0 | hT0
      · have hJsub : (Set.Icc (0 : ℝ) T).Subsingleton :=
          Set.subsingleton_Icc_of_ge hT0
        have hnotacc : ∀ x ∈ Set.Icc (0 : ℝ) T,
            ¬ AccPt x (𝓟 (Set.Icc (0 : ℝ) T)) := by
          intro x hx hacc
          rw [accPt_principal_iff_nhdsWithin] at hacc
          have hempty : Set.Icc (0 : ℝ) T \ {x} = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro y hy
            exact hy.2 (Set.mem_singleton_iff.mpr (hJsub hy.1 hx))
          rw [hempty, nhdsWithin_empty] at hacc
          exact not_neBot.mpr rfl hacc
        have hzero : Set.EqOn
            (fun p : M × ℝ => iteratedDerivWithin (n + 1)
              (fun t => f p.1 t) (Set.Icc (0 : ℝ) T) p.2)
            (fun _ : M × ℝ => (0 : F)) (U ×ˢ Set.Icc (0 : ℝ) T) := by
          intro p hp
          change iteratedDerivWithin (n + 1) (fun t => f p.1 t)
            (Set.Icc (0 : ℝ) T) p.2 = 0
          rw [iteratedDerivWithin_succ]
          exact derivWithin_zero_of_not_accPt (hnotacc p.2 hp.2)
        exact (contMDiffOn_const (c := (0 : F))).congr hzero
      · have hJ : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT0
        have hf1 : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F)
            (((N + n + 1 : ℕ) : WithTop ℕ∞))
            (fun p : M × ℝ => f p.1 p.2) (U ×ˢ Set.Icc (0 : ℝ) T) := by
          have hN : N + (n + 1) = N + n + 1 := by omega
          rw [hN] at hf
          exact hf
        have hmn : ((N + n : ℕ) : WithTop ℕ∞) + 1 ≤
            (((N + n + 1 : ℕ) : WithTop ℕ∞)) := by
          rw [Nat.cast_succ]
        have hderiv := ContMDiffOn.time_derivWithin_snd
          (f := f) (U := U) (J := Set.Icc (0 : ℝ) T)
          (m := ((N + n : ℕ) : WithTop ℕ∞))
          (n := (((N + n + 1 : ℕ) : WithTop ℕ∞)))
          hf1 hJ hmn
        have hih := ih (N := N)
          (f := fun x t => derivWithin (fun s => f x s) (Set.Icc (0 : ℝ) T) t) hderiv
        refine hih.congr ?_
        intro p hp
        rw [iteratedDerivWithin_succ']
