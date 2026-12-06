module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import DifferentialGeometry.Analysis.Calculus.TimeJet.EvolutionJets
public import DifferentialGeometry.Analysis.Calculus.TimeJet.MixedJets
public import DifferentialGeometry.Analysis.Calculus.TimeJet.SpatialDerivatives

@[expose] public section

noncomputable section

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.Analysis

section Algebra

variable {𝕜 F : Type*} [CommSemiring 𝕜] [AddCommMonoid F] [Module 𝕜 F]

def scalarJetComposition (n : ℕ) :
    ((Fin (n + 1) → 𝕜) × (Fin (n + 1) → F)) → F :=
  fun q => ∑ c : OrderedFinpartition n,
    (∏ j : Fin c.length,
      q.1 ⟨c.partSize j, Nat.lt_succ_of_le (c.partSize_le j)⟩) •
      q.2 ⟨c.length, Nat.lt_succ_of_le c.length_le⟩

@[simp]
theorem scalarJetComposition_zero (a : Fin 1 → 𝕜) (b : Fin 1 → F) :
    scalarJetComposition 0 (a, b) = b 0 := by
  classical
  simp [scalarJetComposition, OrderedFinpartition.atomic]

end Algebra

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem contDiff_scalarJetComposition (n : ℕ) {m : ℕ∞ω} :
    ContDiff 𝕜 m (scalarJetComposition (𝕜 := 𝕜) (F := F) n) := by
  classical
  unfold scalarJetComposition
  apply ContDiff.sum
  intro c _
  apply ContDiff.smul
  · apply contDiff_prod
    intro j _
    exact (contDiff_apply 𝕜 (fun _ => 𝕜)
      (⟨c.partSize j, Nat.lt_succ_of_le (c.partSize_le j)⟩ : Fin (n + 1))).comp
      contDiff_fst
  · exact (contDiff_apply 𝕜 (fun _ => F)
      (⟨c.length, Nat.lt_succ_of_le c.length_le⟩ : Fin (n + 1))).comp
      contDiff_snd

theorem iteratedDeriv_eq_scalarJetComposition {n : ℕ}
    {f : 𝕜 → 𝕜} {g : 𝕜 → F} {x : 𝕜}
    (hf : ContDiffAt 𝕜 n f x) (hg : ContDiffAt 𝕜 n g (f x)) :
    iteratedDeriv n (g ∘ f) x = scalarJetComposition n
      (fun i => iteratedDeriv i.val f x, fun i => iteratedDeriv i.val g (f x)) := by
  exact iteratedDeriv_scomp_eq_sum_orderedFinpartition hg hf le_rfl

theorem continuousOn_iteratedDeriv_scalar_family_comp
    {P : Type*} [TopologicalSpace P] {S : Set P}
    {f : P → 𝕜 → 𝕜} {g : P → 𝕜 → F} {x : P → 𝕜} (n : ℕ)
    (hf : ∀ p ∈ S, ContDiffAt 𝕜 n (f p) (x p))
    (hg : ∀ p ∈ S, ContDiffAt 𝕜 n (g p) (f p (x p)))
    (hinner : ∀ j ≤ n,
      ContinuousOn (fun p => iteratedDeriv j (f p) (x p)) S)
    (houter : ∀ j ≤ n,
      ContinuousOn (fun p => iteratedDeriv j (g p) (f p (x p))) S) :
    ContinuousOn (fun p => iteratedDeriv n (g p ∘ f p) (x p)) S := by
  have hi : ContinuousOn
      (fun p => fun i : Fin (n + 1) => iteratedDeriv i.val (f p) (x p)) S :=
    continuousOn_pi.mpr fun i => hinner i.val (Nat.le_of_lt_succ i.isLt)
  have ho : ContinuousOn
      (fun p => fun i : Fin (n + 1) => iteratedDeriv i.val (g p) (f p (x p))) S :=
    continuousOn_pi.mpr fun i => houter i.val (Nat.le_of_lt_succ i.isLt)
  exact ((contDiff_scalarJetComposition (𝕜 := 𝕜) (F := F) n (m := ∞)).continuous.comp_continuousOn
    (hi.prodMk ho)).congr fun p hp =>
      iteratedDeriv_eq_scalarJetComposition (hf p hp) (hg p hp)

end DifferentialGeometry.Analysis
end

end

noncomputable section

noncomputable section

open Set
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasDerivWithinAt_mixed_derivatives_comp_graph
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hacc : J ⊆ closure (interior J)) {H : ℝ → ℝ → F}
    (hH : ContDiffOn ℝ ∞ (Function.uncurry H) (J ×ˢ univ))
    {γ : ℝ → ℝ} {v t : ℝ} (ht : t ∈ J)
    (hγ : HasDerivWithinAt γ v J t) (k j : ℕ) :
    HasDerivWithinAt
      (fun s => iteratedDerivWithin k (fun r => iteratedDeriv j (H r) (γ s)) J s)
      (iteratedDerivWithin (k + 1) (fun r => iteratedDeriv j (H r) (γ t)) J t +
        v • iteratedDerivWithin k (fun r => iteratedDeriv (j + 1) (H r) (γ t)) J t)
      J t := by
  have hs := contDiffOn_iteratedDerivWithin_iteratedDeriv hJ isOpen_univ hH k j
  have hd := (hs.differentiableOn (by simp) (t, γ t) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  rw [fderivWithin_iteratedDerivWithin_iteratedDeriv hJ hacc isOpen_univ hH k j
    ⟨ht, mem_univ _⟩] at hd
  have hpair : HasDerivWithinAt (fun s : ℝ => (s, γ s)) (1, v) J t :=
    (hasDerivWithinAt_id t J).prodMk hγ
  have hmaps : MapsTo (fun s : ℝ => (s, γ s)) J (J ×ˢ univ) :=
    fun s hs => ⟨hs, mem_univ _⟩
  have hh := hd.comp_hasDerivWithinAt t hpair hmaps
  simpa only [Function.comp_def, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', one_smul] using hh

theorem continuousOn_mixed_derivatives_comp_graph
    {P : Type*} [TopologicalSpace P] {S : Set P} {J V : Set ℝ}
    {H : P → ℝ → ℝ → F} {γ : P → ℝ → ℝ → ℝ}
    (hγ : ContinuousOn (fun q : P × ℝ × ℝ => γ q.1 q.2.1 q.2.2)
      (S ×ˢ J ×ˢ V))
    (hH : ∀ k j : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ =>
        iteratedDerivWithin k (fun t => iteratedDeriv j (H q.1 t) q.2.2) J q.2.1)
      (S ×ˢ J ×ˢ univ)) (k j : ℕ) :
    ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedDerivWithin k
        (fun t => iteratedDeriv j (H q.1 t) (γ q.1 q.2.1 q.2.2)) J q.2.1)
      (S ×ˢ J ×ˢ V) := by
  exact (hH k j).comp
    (continuousOn_fst.prodMk
      (((by fun_prop) : ContinuousOn (fun q : P × ℝ × ℝ => q.2.1)
        (S ×ˢ J ×ˢ V)).prodMk hγ))
    (fun q hq => ⟨hq.1, hq.2.1, mem_univ _⟩)

theorem hasDerivWithinAt_iteratedDeriv_of_evolution
    {G R : ℝ → ℝ → F} {J V : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hacc : J ⊆ closure (interior J))
    (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V))
    (hpde : ∀ t ∈ J, ∀ x ∈ V,
      HasDerivWithinAt (fun s => G s x) (R t x) J t)
    (j : ℕ) {t x : ℝ} (ht : t ∈ J) (hx : x ∈ V) :
    HasDerivWithinAt (fun s => iteratedDeriv j (G s) x)
      (iteratedDeriv j (R t) x) J t := by
  have hswap : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => G q.2 q.1) (V ×ˢ J) :=
    hG.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun q hq => ⟨hq.2, hq.1⟩)
  have hd := hasDerivWithinAt_iteratedDeriv_fst
    (G := fun x t => G t x) hV hJ hacc hswap j hx ht
  have heq : (fun y => derivWithin (fun s => G s y) J t) =ᶠ[𝓝 x] R t := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact (hpde t ht y hy).derivWithin (hJ t ht)
  rw [heq.iteratedDeriv_eq j] at hd
  exact hd

end DifferentialGeometry.Analysis
end

end

noncomputable section

open Set
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

private abbrev ScalarFlowJetState (n : ℕ) :=
  (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin (n + 1) → ℝ)

private def scalarFlowJetProjection (n : ℕ) :
    ScalarFlowJetState (n + 1) →L[ℝ] ScalarFlowJetState n :=
  let p : (Fin ((n + 1) + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.pi fun j =>
      ContinuousLinearMap.proj (Fin.castLE (Nat.le_succ (n + 1)) j)
  let q : (Fin ((n + 1) + 1) → Fin ((n + 1) + 1) → ℝ) →L[ℝ]
      (Fin (n + 1) → Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.pi fun k =>
      p.comp (ContinuousLinearMap.proj (Fin.castLE (Nat.le_succ (n + 1)) k))
  p.prodMap q

private theorem scalarFlowJetProjection_apply (n : ℕ) (v : ScalarFlowJetState (n + 1)) :
    scalarFlowJetProjection n v =
      (fun j => v.1 (Fin.castLE (Nat.le_succ (n + 1)) j),
        fun k j => v.2 (Fin.castLE (Nat.le_succ (n + 1)) k)
          (Fin.castLE (Nat.le_succ (n + 1)) j)) := rfl

private def scalarFlowJetTimeLift (n : ℕ) :
    ScalarFlowJetState (n + 1) → ScalarFlowJetState n :=
  fun v =>
    (fun j => scalarJetComposition (𝕜 := ℝ) (F := ℝ) j.val
      (fun i => v.1 (Fin.castLE (by omega : j.val + 1 ≤ (n + 1) + 1) i),
        fun i => v.2 0 (Fin.castLE (by omega : j.val + 1 ≤ (n + 1) + 1) i)),
      fun k j =>
        v.2 k.succ (Fin.castLE (Nat.le_succ (n + 1)) j) +
          v.2 (Fin.castLE (Nat.le_succ (n + 1)) k) j.succ * v.2 0 0)

private theorem contDiff_scalarFlowJetTimeLift (n : ℕ) :
    ContDiff ℝ ∞ (scalarFlowJetTimeLift n) := by
  unfold scalarFlowJetTimeLift
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro j
    apply (contDiff_scalarJetComposition (𝕜 := ℝ) (F := ℝ) j.val).comp
    apply ContDiff.prodMk
    · apply contDiff_pi.mpr
      intro i
      exact (contDiff_apply ℝ (fun _ => ℝ)
        (Fin.castLE (by omega : j.val + 1 ≤ (n + 1) + 1) i)).comp contDiff_fst
    · apply contDiff_pi.mpr
      intro i
      exact ((contDiff_apply ℝ (fun _ => ℝ)
        (Fin.castLE (by omega : j.val + 1 ≤ (n + 1) + 1) i)).comp
          (contDiff_apply ℝ (fun _ => Fin ((n + 1) + 1) → ℝ) 0)).comp contDiff_snd
  · apply contDiff_pi.mpr
    intro k
    apply contDiff_pi.mpr
    intro j
    have hEval (r s : Fin ((n + 1) + 1)) :
        ContDiff ℝ ∞ (fun v : ScalarFlowJetState (n + 1) => v.2 r s) :=
      ((contDiff_apply ℝ (fun _ => ℝ) s).comp
        (contDiff_apply ℝ (fun _ => Fin ((n + 1) + 1) → ℝ) r)).comp contDiff_snd
    exact (hEval k.succ (Fin.castLE (Nat.le_succ (n + 1)) j)).add
      ((hEval (Fin.castLE (Nat.le_succ (n + 1)) k) j.succ).mul (hEval 0 0))

private def scalarFlowJet (J : Set ℝ) (γ ξ : ℝ → ℝ → ℝ) (n : ℕ)
    (x t : ℝ) : ScalarFlowJetState n :=
  (fun i => iteratedDeriv i.val (γ t) x,
    fun i l => iteratedDerivWithin i.val
      (fun s => iteratedDeriv l.val (ξ s) (γ t x)) J t)

private theorem scalarFlowJetProjection_scalarFlowJet
    (J : Set ℝ) (γ ξ : ℝ → ℝ → ℝ) (n : ℕ) (x t : ℝ) :
    scalarFlowJetProjection n (scalarFlowJet J γ ξ (n + 1) x t) =
      scalarFlowJet J γ ξ n x t := by
  rw [scalarFlowJetProjection_apply]
  rfl

private theorem hasDerivWithinAt_scalarFlowJet
    {J V : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hacc : J ⊆ closure (interior J)) (hV : IsOpen V)
    {γ ξ : ℝ → ℝ → ℝ}
    (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (J ×ˢ V))
    (hξ : ContDiffOn ℝ ∞ (Function.uncurry ξ) (J ×ˢ univ))
    (hode : ∀ t ∈ J, ∀ x ∈ V,
      HasDerivWithinAt (fun s => γ s x) (ξ t (γ t x)) J t)
    (n : ℕ) {t x : ℝ} (ht : t ∈ J) (hx : x ∈ V) :
    HasDerivWithinAt (scalarFlowJet J γ ξ n x)
      (scalarFlowJetTimeLift n (scalarFlowJet J γ ξ (n + 1) x t)) J t := by
  apply HasDerivWithinAt.prodMk
  · apply hasDerivWithinAt_pi.mpr
    intro i
    have hd := hasDerivWithinAt_iteratedDeriv_of_evolution hJ hacc hV
      (hγ) (hode) i.val ht hx
    have hgs : ContDiffOn ℝ ∞ (γ t) V :=
      (hγ).comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun x hx => ⟨ht, hx⟩)
    have hxs : ContDiffOn ℝ ∞ (ξ t) univ :=
      (hξ).comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun x hx => ⟨ht, hx⟩)
    have heq := iteratedDeriv_eq_scalarJetComposition
      (n := i.val)
      ((hgs.contDiffAt (hV.mem_nhds hx)).of_le
        (WithTop.coe_le_coe.mpr le_top : (i.val : ℕ∞ω) ≤ ∞))
      ((hxs.contDiffAt (isOpen_univ.mem_nhds (mem_univ (γ t x)))).of_le
        (WithTop.coe_le_coe.mpr le_top : (i.val : ℕ∞ω) ≤ ∞))
    change iteratedDeriv i.val (fun x => ξ t (γ t x)) x = _ at heq
    rw [heq] at hd
    simpa only [scalarFlowJet, scalarFlowJetTimeLift, Fin.val_zero, iteratedDerivWithin_zero,
      Fin.val_castLE] using hd
  · apply hasDerivWithinAt_pi.mpr
    intro i
    apply hasDerivWithinAt_pi.mpr
    intro l
    have hd := hasDerivWithinAt_mixed_derivatives_comp_graph hJ hacc
      (hξ) ht (hode t ht x hx) i.val l.val
    simpa only [scalarFlowJet, scalarFlowJetTimeLift, Fin.val_castLE, Fin.val_succ,
      Fin.val_zero, iteratedDerivWithin_zero, iteratedDeriv_zero,
      smul_eq_mul, mul_comm] using hd

private theorem continuousOn_scalarFlowJet
    {P : Type*} [TopologicalSpace P] {S : Set P} {J V : Set ℝ}
    {γ ξ : P → ℝ → ℝ → ℝ}
    (hγjets : ∀ j : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedDeriv j (γ q.1 q.2.1) q.2.2)
      (S ×ˢ J ×ˢ V))
    (hξjets : ∀ k j : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ =>
        iteratedDerivWithin k (fun t => iteratedDeriv j (ξ q.1 t) q.2.2) J q.2.1)
      (S ×ˢ J ×ˢ univ)) (n : ℕ) :
    ContinuousOn
      (fun q : P × ℝ × ℝ => scalarFlowJet J (γ q.1) (ξ q.1) n q.2.2 q.2.1)
      (S ×ˢ J ×ˢ V) := by
  have hγcont : ContinuousOn (fun q : P × ℝ × ℝ => γ q.1 q.2.1 q.2.2)
      (S ×ˢ J ×ˢ V) := by
    simpa only [iteratedDeriv_zero] using hγjets 0
  apply ContinuousOn.prodMk
  · exact continuousOn_pi.mpr fun i => hγjets i.val
  · apply continuousOn_pi.mpr
    intro i
    exact continuousOn_pi.mpr fun l =>
      continuousOn_mixed_derivatives_comp_graph hγcont hξjets i.val l.val

theorem continuousOn_iteratedDerivWithin_iteratedDeriv_of_scalar_ode
    {P : Type*} [TopologicalSpace P] {S : Set P} {J V : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hacc : J ⊆ closure (interior J)) (hV : IsOpen V)
    {γ ξ : P → ℝ → ℝ → ℝ}
    (hγ : ∀ p ∈ S, ContDiffOn ℝ ∞ (Function.uncurry (γ p)) (J ×ˢ V))
    (hξ : ∀ p ∈ S, ContDiffOn ℝ ∞ (Function.uncurry (ξ p)) (J ×ˢ univ))
    (hγjets : ∀ j : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedDeriv j (γ q.1 q.2.1) q.2.2)
      (S ×ˢ J ×ˢ V))
    (hξjets : ∀ k j : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ =>
        iteratedDerivWithin k (fun t => iteratedDeriv j (ξ q.1 t) q.2.2) J q.2.1)
      (S ×ˢ J ×ˢ univ))
    (hode : ∀ p ∈ S, ∀ t ∈ J, ∀ x ∈ V,
      HasDerivWithinAt (fun s => γ p s x) (ξ p t (γ p t x)) J t)
    (k j : ℕ) :
    ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedDerivWithin k
        (fun t => iteratedDeriv j (γ q.1 t) q.2.2) J q.2.1)
      (S ×ˢ J ×ˢ V) := by
  let u : ∀ n, (P × ℝ) → ℝ → ScalarFlowJetState n := fun n q =>
    scalarFlowJet J (γ q.1) (ξ q.1) n q.2
  have hperm : ContinuousOn (fun q : (P × ℝ) × ℝ => (q.1.1, q.2, q.1.2))
      ((S ×ˢ V) ×ˢ J) := by fun_prop
  have hmaps : MapsTo (fun q : (P × ℝ) × ℝ => (q.1.1, q.2, q.1.2))
      ((S ×ˢ V) ×ˢ J) (S ×ˢ J ×ˢ V) :=
    fun q hq => ⟨hq.1.1, hq.2, hq.1.2⟩
  have hu (n : ℕ) : ContinuousOn
      (fun q : (P × ℝ) × ℝ => u n q.1 q.2) ((S ×ˢ V) ×ˢ J) :=
    (continuousOn_scalarFlowJet hγjets hξjets n).comp hperm hmaps
  have hdu (n : ℕ) (q : P × ℝ) (hq : q ∈ S ×ˢ V) (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (u n q)
        (scalarFlowJetTimeLift n (u (n + 1) q t)) J t :=
    hasDerivWithinAt_scalarFlowJet hJ hacc hV (hγ q.1 hq.1) (hξ q.1 hq.1)
      (hode q.1 hq.1) n ht hq.2
  let Fproj : ScalarFlowJetState j → ℝ := fun v => v.1 ⟨j, Nat.lt_succ_self j⟩
  have hproj : ContDiffOn ℝ ∞ Fproj univ :=
    ((contDiff_apply ℝ (fun _ => ℝ) (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))).comp
      contDiff_fst).contDiffOn
  have hh : ContinuousOn
      (fun q : (P × ℝ) × ℝ => iteratedDerivWithin k
        (fun t => iteratedDeriv j (γ q.1.1 t) q.1.2) J q.2) ((S ×ˢ V) ×ˢ J) := by
    simpa only [Fproj, u, scalarFlowJet] using
      continuousOn_iteratedDerivWithin_of_smooth_lifts
        (P := P × ℝ) (S := S ×ˢ V) (J := J)
      (X := ScalarFlowJetState) (next := fun n => n + 1)
      scalarFlowJetProjection scalarFlowJetTimeLift (fun _ => univ)
      (fun _ => isOpen_univ) (fun _ _ _ => mem_univ _)
      (fun n => (contDiff_scalarFlowJetTimeLift n).contDiffOn) hJ u hu
      (fun _ _ _ _ _ => mem_univ _)
      (fun n q _ t _ => scalarFlowJetProjection_scalarFlowJet J (γ q.1) (ξ q.1) n q.2 t)
      hdu k j Fproj hproj
  have hp : ContinuousOn (fun q : P × ℝ × ℝ => ((q.1, q.2.2), q.2.1))
      (S ×ˢ J ×ˢ V) := by fun_prop
  exact hh.comp hp (fun q hq => ⟨⟨hq.1, hq.2.2⟩, hq.2.1⟩)

theorem continuousOn_iteratedFDerivWithin_of_scalar_ode
    {P : Type*} [TopologicalSpace P] {S : Set P} {J V : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hacc : J ⊆ closure (interior J)) (hV : IsOpen V)
    {γ ξ : P → ℝ → ℝ → ℝ}
    (hγ : ∀ p ∈ S, ContDiffOn ℝ ∞ (Function.uncurry (γ p)) (J ×ˢ V))
    (hξ : ∀ p ∈ S, ContDiffOn ℝ ∞ (Function.uncurry (ξ p)) (J ×ˢ univ))
    (hγjets : ∀ j : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedDeriv j (γ q.1 q.2.1) q.2.2)
      (S ×ˢ J ×ˢ V))
    (hξjets : ∀ k j : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ =>
        iteratedDerivWithin k (fun t => iteratedDeriv j (ξ q.1 t) q.2.2) J q.2.1)
      (S ×ˢ J ×ˢ univ))
    (hode : ∀ p ∈ S, ∀ t ∈ J, ∀ x ∈ V,
      HasDerivWithinAt (fun s => γ p s x) (ξ p t (γ p t x)) J t)
    (n : ℕ) :
    ContinuousOn
      (fun q : P × ℝ × ℝ =>
        iteratedFDerivWithin ℝ n (Function.uncurry (γ q.1)) (J ×ˢ V) q.2)
      (S ×ˢ J ×ˢ V) :=
  continuousOn_iteratedFDerivWithin_of_mixed_derivatives hJ hacc hV hγ
    (continuousOn_iteratedDerivWithin_iteratedDeriv_of_scalar_ode
      hJ hacc hV hγ hξ hγjets hξjets hode) n

end DifferentialGeometry.Analysis
