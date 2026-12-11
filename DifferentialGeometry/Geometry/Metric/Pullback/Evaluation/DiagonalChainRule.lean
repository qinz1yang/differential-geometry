module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.Derivative
public import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartMetric

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Pullback.Evaluation



open _root_.Bundle Set
open scoped Manifold _root_.Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

theorem evalForm_diagonal_hasDerivWithinAt_of_jointFDeriv
    (Q : ℝ × ℝ → ℝ) (t : ℝ) (Q' : (ℝ × ℝ) →L[ℝ] ℝ)
    (hQ : HasFDerivWithinAt Q Q' ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t)) :
    HasDerivWithinAt (fun s : ℝ => Q (s, s)) (Q' (1, 0) + Q' (0, 1))
      (Set.Ici (0 : ℝ)) t := by
  have hδ : HasDerivWithinAt (fun s : ℝ => (s, s)) ((1 : ℝ), (1 : ℝ))
      (Set.Ici (0 : ℝ)) t :=
    (hasDerivWithinAt_id t (Set.Ici (0 : ℝ))).prodMk
      (hasDerivWithinAt_id t (Set.Ici (0 : ℝ)))
  have hmaps : Set.MapsTo (fun s : ℝ => (s, s)) (Set.Ici (0 : ℝ))
      ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) := fun s hs => ⟨hs, Set.mem_univ _⟩
  have hcomp : HasDerivWithinAt (Q ∘ fun s : ℝ => (s, s)) (Q' ((1 : ℝ), (1 : ℝ)))
      (Set.Ici (0 : ℝ)) t :=
    HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (f := fun s : ℝ => (s, s)) t hQ hδ
      hmaps (by simp)
  have hval : Q' ((1 : ℝ), (1 : ℝ)) = Q' (1, 0) + Q' (0, 1) := by
    rw [← map_add]; congr 1; ext <;> simp
  rwa [hval] at hcomp

theorem evalForm_jointFDeriv_partial_fst
    (Q : ℝ × ℝ → ℝ) (t : ℝ) (Q' : (ℝ × ℝ) →L[ℝ] ℝ)
    (hQ : HasFDerivWithinAt Q Q' ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t)) :
    HasDerivWithinAt (fun s : ℝ => Q (s, t)) (Q' (1, 0)) (Set.Ici (0 : ℝ)) t := by
  have hε : HasDerivWithinAt (fun s : ℝ => (s, t)) ((1 : ℝ), (0 : ℝ))
      (Set.Ici (0 : ℝ)) t :=
    (hasDerivWithinAt_id t (Set.Ici (0 : ℝ))).prodMk
      (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) t)
  have hmaps : Set.MapsTo (fun s : ℝ => (s, t)) (Set.Ici (0 : ℝ))
      ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) := fun s hs => ⟨hs, Set.mem_univ _⟩
  exact HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (f := fun s : ℝ => (s, t)) t hQ hε
    hmaps (by simp)

theorem evalForm_jointFDeriv_partial_snd
    (Q : ℝ × ℝ → ℝ) (t : ℝ) (ht : (0 : ℝ) ≤ t) (Q' : (ℝ × ℝ) →L[ℝ] ℝ)
    (hQ : HasFDerivWithinAt Q Q' ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t)) :
    HasDerivWithinAt (fun s : ℝ => Q (t, s)) (Q' (0, 1)) (Set.Ici (0 : ℝ)) t := by
  have hε : HasDerivWithinAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ))
      (Set.Ici (0 : ℝ)) t :=
    (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) t).prodMk
      (hasDerivWithinAt_id t (Set.Ici (0 : ℝ)))
  have hmaps : Set.MapsTo (fun s : ℝ => (t, s)) (Set.Ici (0 : ℝ))
      ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) := fun s _ => ⟨ht, Set.mem_univ _⟩
  exact HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (f := fun s : ℝ => (t, s)) t hQ hε
    hmaps (by simp)

theorem hasDerivWithinAt_Ici_unique
    {f : ℝ → ℝ} {t a b : ℝ} (ht : (0 : ℝ) ≤ t)
    (ha : HasDerivWithinAt f a (Set.Ici (0 : ℝ)) t)
    (hb : HasDerivWithinAt f b (Set.Ici (0 : ℝ)) t) : a = b := by
  have hu : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) t := uniqueDiffOn_Ici (0 : ℝ) t ht
  rw [← ha.derivWithin hu, ← hb.derivWithin hu]

def evalFormTwoVar
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (x : M) (v w : TangentSpace I x) : ℝ × ℝ → ℝ :=
  fun p => (g_DT p.1).inner (Φ_fam p.2 x)
    (mfderiv I I (Φ_fam p.2 : M → M) x v)
    (mfderiv I I (Φ_fam p.2 : M → M) x w)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem evalFormTwoVar_diag
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (x : M) (v w : TangentSpace I x) :
    (fun s : ℝ => evalFormTwoVar (I := I) g_DT Φ_fam x v w (s, s))
      = (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w)) := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem evalFormTwoVar_fst
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x) :
    (fun s : ℝ => evalFormTwoVar (I := I) g_DT Φ_fam x v w (s, t))
      = (fun s : ℝ => (g_DT s).inner (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)) := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem evalFormTwoVar_snd
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x) :
    (fun s : ℝ => evalFormTwoVar (I := I) g_DT Φ_fam x v w (t, s))
      = (fun s : ℝ => (g_DT t).inner (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w)) := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem deTurck_evalForm_chain_hasDerivWithinAt
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (ht : (0 : ℝ) ≤ t) (x : M) (v w : TangentSpace I x)
    (G' L' : ℝ)
    (h_metric : HasDerivWithinAt
      (fun s : ℝ => (g_DT s).inner (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v)
        (mfderiv I I (Φ_fam t : M → M) x w)) G' (Set.Ici (0 : ℝ)) t)
    (h_push : HasDerivWithinAt
      (fun s : ℝ => (g_DT t).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w)) L' (Set.Ici (0 : ℝ)) t)
    {Q' : (ℝ × ℝ) →L[ℝ] ℝ}
    (h_joint : HasFDerivWithinAt (evalFormTwoVar (I := I) g_DT Φ_fam x v w) Q'
      ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t)) :
    HasDerivWithinAt
      (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w)) (G' + L') (Set.Ici (0 : ℝ)) t := by
  set Q := evalFormTwoVar (I := I) g_DT Φ_fam x v w with hQ
  have hdiag : HasDerivWithinAt (fun s : ℝ => Q (s, s)) (Q' (1, 0) + Q' (0, 1))
      (Set.Ici (0 : ℝ)) t :=
    evalForm_diagonal_hasDerivWithinAt_of_jointFDeriv Q t Q' h_joint
  have hpart1 : HasDerivWithinAt (fun s : ℝ => Q (s, t)) (Q' (1, 0))
      (Set.Ici (0 : ℝ)) t :=
    evalForm_jointFDeriv_partial_fst Q t Q' h_joint
  have hpart2 : HasDerivWithinAt (fun s : ℝ => Q (t, s)) (Q' (0, 1))
      (Set.Ici (0 : ℝ)) t :=
    evalForm_jointFDeriv_partial_snd Q t ht Q' h_joint
  have hmetric_eq : (fun s : ℝ => Q (s, t))
      = (fun s : ℝ => (g_DT s).inner (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)) := by
    rw [hQ]; exact evalFormTwoVar_fst (I := I) g_DT Φ_fam t x v w
  have hG : Q' (1, 0) = G' :=
    hasDerivWithinAt_Ici_unique ht (hmetric_eq ▸ hpart1) h_metric
  have hpush_eq : (fun s : ℝ => Q (t, s))
      = (fun s : ℝ => (g_DT t).inner (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w)) := by
    rw [hQ]; exact evalFormTwoVar_snd (I := I) g_DT Φ_fam t x v w
  have hL : Q' (0, 1) = L' :=
    hasDerivWithinAt_Ici_unique ht (hpush_eq ▸ hpart2) h_push
  rw [hG, hL] at hdiag
  have hdiag_eq : (fun s : ℝ => Q (s, s))
      = (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w)) := by
    rw [hQ]; exact evalFormTwoVar_diag (I := I) g_DT Φ_fam x v w
  rwa [hdiag_eq] at hdiag

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private theorem spatial_pushforward_chartCoord_contMDiffAt
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T) (x : M) (v : TangentSpace I x) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (5 : ℕ)
      (fun p : ℝ × ℝ =>
        (trivializationAt E (TangentSpace I) ((Φ_fam t : M → M) x)).continuousLinearMapAt ℝ
          ((Φ_fam p.2 : M → M) x) (mfderiv I I (Φ_fam p.2 : M → M) x v)) (t, t) := by
  classical
  have h8le : ((8 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact WithTop.coe_le_coe.mpr (le_top : ((8 : ℕ) : ℕ∞) ≤ ⊤)
  set α : M := (Φ_fam t : M → M) x with hα
  have hflow_at : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I (8 : ℕ)
      (Function.uncurry (fun q : ℝ × ℝ => fun y : M => (Φ_fam q.2 : M → M) y)) ((t, t), x) := by
    have hcompfun : (Function.uncurry (fun q : ℝ × ℝ => fun y : M => (Φ_fam q.2 : M → M) y))
        = (fun r : ((ℝ × ℝ) × M) => (Φ_fam r.1.2 : M → M) r.2) := rfl
    rw [hcompfun]
    have hmaps : (fun r : ((ℝ × ℝ) × M) => (r.1.2, r.2)) ((t, t), x)
        ∈ Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) := ⟨ht, Set.mem_univ _⟩
    have hmem_nhds : Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M)
        ∈ nhds ((fun r : ((ℝ × ℝ) × M) => (r.1.2, r.2)) ((t, t), x)) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds hmaps
    have hjoint_at : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I (8 : ℕ)
        (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
        ((fun r : ((ℝ × ℝ) × M) => (r.1.2, r.2)) ((t, t), x)) :=
      ((hjoint.of_le h8le).contMDiffAt hmem_nhds)
    have hinner : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) (𝓘(ℝ, ℝ).prod I) (8 : ℕ)
        (fun r : ((ℝ × ℝ) × M) => (r.1.2, r.2)) ((t, t), x) :=
      (contMDiffAt_fst.snd).prodMk contMDiffAt_snd
    exact hjoint_at.comp ((t, t), x) hinner
  have h_smooth_mfd := ContMDiffAt.mfderiv_apply
    (I := I) (I' := I)
    (f := fun q : ℝ × ℝ => fun y : M => (Φ_fam q.2 : M → M) y)
    (g := fun _ : ℝ × ℝ => x)
    (g₁ := id) (g₂ := fun _ : ℝ × ℝ => v)
    (x₀ := (t, t)) (n := (8 : ℕ)) (m := (5 : ℕ))
    (by simpa using hflow_at) contMDiffAt_const contMDiffAt_id contMDiffAt_const
    (by exact_mod_cast (by norm_num : (5 : ℕ) + 1 ≤ 8))
  refine h_smooth_mfd.congr_of_eventuallyEq ?_
  have hcontAt : ContinuousAt (fun p : ℝ × ℝ => (Φ_fam p.2 : M → M) x) (t, t) := by
    have hflowAt : ContinuousAt (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (t, x) := by
      have hmem : Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) ∈ nhds (t, x) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ _⟩
      exact (hjoint.continuousOn.continuousAt hmem)
    have hcomp : ContinuousAt (fun p : ℝ × ℝ => ((p.2, x) : ℝ × M)) (t, t) :=
      (continuous_snd.prodMk continuous_const).continuousAt
    exact ContinuousAt.comp (g := fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
      (x := (t, t)) (by simpa using hflowAt) hcomp
  have hαsource : α ∈ (chartAt H α).source := mem_chart_source H α
  have hpre : (fun p : ℝ × ℝ => (Φ_fam p.2 : M → M) x) ⁻¹' (chartAt H α).source ∈ nhds (t, t) :=
    hcontAt.preimage_mem_nhds ((chartAt H α).open_source.mem_nhds (by rw [hα]; exact hαsource))
  filter_upwards [hpre] with p hp
  have hxsrc : (id ((fun _ : ℝ × ℝ => x) p)) ∈
    (chartAt H ((fun _ : ℝ × ℝ => x) (t, t))).source := by
    simp [mem_chart_source]
  have hysrc : ((fun q : ℝ × ℝ => (Φ_fam q.2 : M → M) x) p)
      ∈ (chartAt H ((fun q : ℝ × ℝ => (Φ_fam q.2 : M → M) x) (t, t))).source := by
    simpa [hα] using hp
  symm
  simp only [id_eq]
  rw [inTangentCoordinates_eq (I := I) (I' := I)
        (f := fun _ : ℝ × ℝ => x) (g := fun q : ℝ × ℝ => (Φ_fam q.2 : M → M) x)
        (ϕ := fun q : ℝ × ℝ => mfderiv I I (fun y : M => (Φ_fam q.2 : M → M) y) x) hxsrc hysrc]
  have htarget_eq : (tangentBundleCore I M).coordChange
        (achart H ((fun q : ℝ × ℝ => (Φ_fam q.2 : M → M) x) p))
        (achart H ((fun q : ℝ × ℝ => (Φ_fam q.2 : M → M) x) (t, t)))
        ((fun q : ℝ × ℝ => (Φ_fam q.2 : M → M) x) p)
      = (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
        ((Φ_fam p.2 : M → M) x) := by
    change (tangentBundleCore I M).coordChange (achart H ((Φ_fam p.2 : M → M) x)) (achart H α)
        ((Φ_fam p.2 : M → M) x)
      = (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
    have hsrcα : (Φ_fam p.2 : M → M) x ∈ (chartAt H α).source := hp
    exact (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
      (b₀ := α) (b := (Φ_fam p.2 : M → M) x) hsrcα).symm
  rw [htarget_eq]
  change (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
      ((Φ_fam p.2 : M → M) x)
        (mfderiv I I (Φ_fam p.2 : M → M) x
          ((tangentBundleCore I M).coordChange (achart H x) (achart H x) x v)) =
    (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
      ((Φ_fam p.2 : M → M) x) (mfderiv I I (Φ_fam p.2 : M → M) x v)
  rw [show ((tangentBundleCore I M).coordChange (achart H x) (achart H x) x) v = v from
    (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] in
private theorem flow_chartGram_contMDiffAt
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (hgram_DT : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
        (Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T) (x : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (5 : ℕ)
      (fun p : ℝ × ℝ =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1)
          ((Φ_fam t : M → M) x) ((Φ_fam p.2 : M → M) x) i j) (t, t) := by
  classical
  set α : M := (Φ_fam t : M → M) x with hα
  have h8le : ((8 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact WithTop.coe_le_coe.mpr (le_top : ((8 : ℕ) : ℕ∞) ≤ ⊤)
  have hbase0 : α ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [hα]; exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) (5 : ℕ)
      (fun p : ℝ × ℝ => (p.1, (Φ_fam p.2 : M → M) x)) (t, t) := by
    have hflowAt : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (5 : ℕ)
        (fun p : ℝ × ℝ => (Φ_fam p.2 : M → M) x) (t, t) := by
      have hmem : Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) ∈ nhds (t, x) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ _⟩
      have hflow_tx : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I (5 : ℕ)
          (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (t, x) :=
        (hjoint.of_le h8le).contMDiffAt hmem |>.of_le
          (by exact_mod_cast (by norm_num : (5 : ℕ) ≤ (8 : ℕ)) : (5 : WithTop ℕ∞) ≤ (8 : ℕ))
      have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) (5 : ℕ)
          (fun p : ℝ × ℝ => ((p.2, x) : ℝ × M)) (t, t) :=
        contMDiffAt_snd.prodMk contMDiffAt_const
      exact ContMDiffAt.comp (g := fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
        (x := (t, t)) (by simpa using hflow_tx) hcomp
    exact contMDiffAt_fst.prodMk hflowAt
  have hmem_dom : ((t : ℝ), α) ∈ Set.Ioo (0 : ℝ) T ×ˢ
    (trivializationAt E (TangentSpace I) α).baseSet :=
    ⟨ht, hbase0⟩
  have hdom_nhds : Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet
      ∈ nhds ((t : ℝ), α) :=
    (isOpen_Ioo.prod (trivializationAt E (TangentSpace I) α).open_baseSet).mem_nhds hmem_dom
  have hgramAt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (5 : ℕ)
      (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α p.2 i j) (t, α) :=
    ((hgram_DT α i j).of_le h8le).contMDiffAt hdom_nhds |>.of_le
      (by exact_mod_cast (by norm_num : (5 : ℕ) ≤ (8 : ℕ)) : (5 : WithTop ℕ∞) ≤ (8 : ℕ))
  exact ContMDiffAt.comp (x := (t, t))
    (g := fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α p.2 i j)
    (by simpa [hα] using hgramAt) hpair

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] in
theorem evalFormTwoVar_jointFDeriv
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (hgram_DT : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
        (Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T) (x : M) (v w : TangentSpace I x) :
    ∃ Q' : (ℝ × ℝ) →L[ℝ] ℝ,
      HasFDerivWithinAt (evalFormTwoVar (I := I) g_DT Φ_fam x v w) Q'
        ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t) := by
  classical
  set α : M := (Φ_fam t : M → M) x with hα
  set e := trivializationAt E (TangentSpace I) α with he
  have hsummand : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (5 : ℕ)
        (fun p : ℝ × ℝ =>
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
            (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
              (mfderiv I I (Φ_fam p.2 : M → M) x v))) i *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
            (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
              (mfderiv I I (Φ_fam p.2 : M → M) x w))) j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α ((Φ_fam p.2 : M → M) x) i j)
        (t, t) := by
    intro i j
    have hV := spatial_pushforward_chartCoord_contMDiffAt (I := I) T Φ_fam hjoint t ht x v
    have hW := spatial_pushforward_chartCoord_contMDiffAt (I := I) T Φ_fam hjoint t ht x w
    have hlinCLM : ∀ p : Fin (Module.finrank ℝ E),
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (5 : ℕ)
          (fun y : E => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr y) p) := by
      intro p
      set L : E →ₗ[ℝ] ℝ :=
        (Finsupp.lapply (R := ℝ) (M := ℝ) (α := Fin (Module.finrank ℝ E)) p).comp
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr.toLinearMap with hL
      set Lclm : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap L with hLclm
      have hfun : (fun y : E => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr y) p)
          = fun y : E => Lclm y := by funext y; rfl
      rw [hfun, contMDiff_iff_contDiff]
      exact Lclm.contDiff.of_le le_top
    have hVrepr : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (5 : ℕ)
        (fun p : ℝ × ℝ => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
            (mfderiv I I (Φ_fam p.2 : M → M) x v))) i) (t, t) :=
      (hlinCLM i).contMDiffAt.comp (t, t) hV
    have hWrepr : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (5 : ℕ)
        (fun p : ℝ × ℝ => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
            (mfderiv I I (Φ_fam p.2 : M → M) x w))) j) (t, t) :=
      (hlinCLM j).contMDiffAt.comp (t, t) hW
    have hG := flow_chartGram_contMDiffAt (I := I) g_DT T Φ_fam hjoint hgram_DT t ht x i j
    exact (hVrepr.mul hWrepr).mul (by simpa [hα] using hG)
  have hsum : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (5 : ℕ)
      (fun p : ℝ × ℝ => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
            (mfderiv I I (Φ_fam p.2 : M → M) x v))) i *
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
            (mfderiv I I (Φ_fam p.2 : M → M) x w))) j *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α ((Φ_fam p.2 : M → M) x) i j)
      (t, t) :=
    ContMDiffAt.sum (fun i _ => ContMDiffAt.sum (fun j _ => hsummand i j))
  have hcontAt : ContinuousAt (fun p : ℝ × ℝ => (Φ_fam p.2 : M → M) x) (t, t) := by
    have hflowAt : ContinuousAt (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (t, x) := by
      have hmem : Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) ∈ nhds (t, x) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ _⟩
      exact (hjoint.continuousOn.continuousAt hmem)
    exact ContinuousAt.comp (g := fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
      (x := (t, t)) (by simpa using hflowAt) ((continuous_snd.prodMk continuous_const).continuousAt)
  have hbase0 : α ∈ e.baseSet := by
    rw [he, hα]; exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hsrc0 : α ∈ (extChartAt I α).source := mem_extChartAt_source (I := I) α
  have hpre : (fun p : ℝ × ℝ => (Φ_fam p.2 : M → M) x) ⁻¹' (e.baseSet ∩ (extChartAt I α).source)
      ∈ nhds (t, t) := by
    refine hcontAt.preimage_mem_nhds ((IsOpen.inter e.open_baseSet
      (isOpen_extChartAt_source (I := I) α)).mem_nhds ?_)
    exact ⟨by rw [← hα]; exact hbase0, by rw [← hα]; exact hsrc0⟩
  have heq : (evalFormTwoVar (I := I) g_DT Φ_fam x v w) =ᶠ[nhds (t, t)]
      (fun p : ℝ × ℝ => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
            (mfderiv I I (Φ_fam p.2 : M → M) x v))) i *
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
            (mfderiv I I (Φ_fam p.2 : M → M) x w))) j *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α ((Φ_fam p.2 : M → M) x) i j) := by
    filter_upwards [hpre] with p hp
    obtain ⟨hb, hsr⟩ := hp
    have hbE : (Φ_fam p.2 : M → M) x ∈ e.baseSet := hb
    have hexpand := DifferentialGeometry.Geometry.Connection.g_inner_eq_chart_sum
      (I := I) (g_DT p.1) α (by rw [he] at hbE; exact hbE) hsr
      (mfderiv I I (Φ_fam p.2 : M → M) x v) (mfderiv I I (Φ_fam p.2 : M → M) x w)
    change evalFormTwoVar (I := I) g_DT Φ_fam x v w p = _
    unfold evalFormTwoVar
    rw [hexpand]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hgramEq : DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE
          (I := I) (g_DT p.1) α i j (extChartAt I α ((Φ_fam p.2 : M → M) x))
        = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α ((Φ_fam p.2 : M → M) x) i j := by
      unfold DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE
      rw [(extChartAt I α).left_inv hsr]
    rw [hgramEq]
  have hevalAt : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (5 : ℕ)
      (evalFormTwoVar (I := I) g_DT Φ_fam x v w) (t, t) :=
    hsum.congr_of_eventuallyEq heq
  have hdiff : DifferentiableAt ℝ (evalFormTwoVar (I := I) g_DT Φ_fam x v w) (t, t) := by
    have hcd : ContDiffAt ℝ (5 : ℕ) (evalFormTwoVar (I := I) g_DT Φ_fam x v w) (t, t) := by
      rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hevalAt
    exact hcd.differentiableAt (by norm_num)
  exact ⟨fderiv ℝ (evalFormTwoVar (I := I) g_DT Φ_fam x v w) (t, t),
    hdiff.hasFDerivAt.hasFDerivWithinAt⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem exists_jointFDerivWithinAt_evalFormTwoVar
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (Cmet : (x : M) → (ℝ × ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (hclm : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      HasFDerivWithinAt (fun p : ℝ × ℝ => (g_DT p.1).inner ((Φ_fam p.2 : M → M) x))
        (Cmet x) ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t))
    (Vpush : (x : M) → TangentSpace I x → (ℝ × ℝ) →L[ℝ] E)
    (hpush_v : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      HasFDerivWithinAt (fun p : ℝ × ℝ => (mfderiv I I (Φ_fam p.2 : M → M) x v : E))
        (Vpush x v) ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t))
    (Wpush : (x : M) → TangentSpace I x → (ℝ × ℝ) →L[ℝ] E)
    (hpush_w : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ w : TangentSpace I x,
      HasFDerivWithinAt (fun p : ℝ × ℝ => (mfderiv I I (Φ_fam p.2 : M → M) x w : E))
        (Wpush x w) ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t)) :
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      ∃ Q' : (ℝ × ℝ) →L[ℝ] ℝ,
        HasFDerivWithinAt (evalFormTwoVar (I := I) g_DT Φ_fam x v w) Q'
          ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t) := by
  intro t ht x v w
  exact ⟨_, ((hclm t ht x).clm_apply (hpush_v t ht x v)).clm_apply (hpush_w t ht x w)⟩



end DifferentialGeometry.Geometry.Metric.Pullback.Evaluation
