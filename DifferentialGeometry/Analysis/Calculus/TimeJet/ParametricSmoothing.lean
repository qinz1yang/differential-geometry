module

public import DifferentialGeometry.Analysis.Calculus.TimeJet.MixedJets
public import DifferentialGeometry.Analysis.Calculus.TimeJet.SpatialJetEvolution

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

private theorem continuousOn_scalar_jet_slice
    {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set P} {a b : ℝ} {G : P → ℝ → ℝ → F} {j : ℕ}
    (hjets : ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedDeriv j (G q.1 q.2.1) q.2.2)
      (S ×ˢ Icc a b ×ˢ univ)) {p : P} (hp : p ∈ S) :
    ContinuousOn (fun q : ℝ × ℝ => iteratedDeriv j (G p q.1) q.2)
      (Icc a b ×ˢ univ) :=
  hjets.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hq => ⟨hp, hq⟩)

theorem contDiffOn_uncurry_of_parabolic_jet_equation
    {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {S : Set P} {T : ℝ} (hT : 0 < T) {sigma : P → ℝ}
    (hsigma : ContinuousOn sigma S)
    {G : P → ℝ → ℝ → F} {Phi : ℝ × ℝ × (Fin 3 → F) → F}
    {Omega : Set (ℝ × ℝ × (Fin 3 → F))}
    (hOmega : IsOpen Omega) (hPhi : ContDiffOn ℝ ∞ Phi Omega)
    (hspace : ∀ p ∈ S, ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (G p t))
    (hjets : ∀ j : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedDeriv j (G q.1 q.2.1) q.2.2)
      (S ×ˢ Icc 0 T ×ˢ univ))
    (hmap : ∀ p ∈ S, ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      (sigma p + t, x, fun i : Fin 3 => iteratedDeriv i.val (G p t) x) ∈ Omega)
    (hpde : ∀ p ∈ S, ∀ t ∈ Ioo 0 T, ∀ x : ℝ,
      HasDerivAt (fun s => G p s x)
        (Phi (sigma p + t, x, fun i : Fin 3 => iteratedDeriv i.val (G p t) x)) t) :
    (∀ p ∈ S, ContDiffOn ℝ ∞ (Function.uncurry (G p)) (Icc 0 T ×ˢ univ)) ∧
      (∀ k j : ℕ, ContinuousOn
        (fun q : P × ℝ × ℝ => iteratedDerivWithin k
          (fun t => iteratedDeriv j (G q.1 t) q.2.2) (Icc 0 T) q.2.1)
        (S ×ˢ Icc 0 T ×ˢ univ)) ∧
      ∀ n : ℕ, ContinuousOn
        (fun q : P × ℝ × ℝ => iteratedFDerivWithin ℝ n
          (Function.uncurry (G q.1)) (Icc 0 T ×ˢ univ) q.2)
        (S ×ˢ Icc 0 T ×ˢ univ) := by
  have hG (p : P) (hp : p ∈ S) :
      ContDiffOn ℝ ∞ (Function.uncurry (G p)) (Icc 0 T ×ˢ univ) := by
    apply contDiffOn_of_scalar_jet_equation hT isOpen_univ hOmega hPhi
    · intro t ht
      exact (hspace p hp t ht).contDiffOn
    · intro j
      exact continuousOn_scalar_jet_slice (hjets j) hp
    · intro t ht x _
      exact hmap p hp t ht x
    · intro t ht x _
      exact hpde p hp t ht x
  have hmixed (k j : ℕ) : ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedDerivWithin k
        (fun t => iteratedDeriv j (G q.1 t) q.2.2) (Icc 0 T) q.2.1)
      (S ×ˢ Icc 0 T ×ˢ univ) :=
    continuousOn_iteratedDerivWithin_iteratedDeriv_of_jet_equation
      hT isOpen_univ hsigma Phi hOmega hPhi
      (fun p hp t ht x _ => hmap p hp t ht x)
      (fun p hp t ht => (hspace p hp t ht).contDiffOn) hjets
      (fun p hp t ht x _ => hpde p hp t ht x) k j
  refine ⟨hG, hmixed, ?_⟩
  intro n
  apply continuousOn_iteratedFDerivWithin_of_mixed_derivatives
    (uniqueDiffOn_Icc hT) ?_ isOpen_univ hG hmixed n
  rw [interior_Icc, closure_Ioo hT.ne]

end DifferentialGeometry.Analysis
