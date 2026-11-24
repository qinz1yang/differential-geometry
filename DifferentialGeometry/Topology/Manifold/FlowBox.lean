module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.SubmersionFiber

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

theorem exists_diffeomorph_prod_of_globalFlow
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hsub : ∀ x, Function.Surjective (mfderiv I 𝓘(ℝ, ℝ) f x))
    (Phi : ℝ → M → M) (hzero : ∀ x, Phi 0 x = x)
    (hadd : ∀ s t x, Phi (s + t) x = Phi t (Phi s x))
    (hcont : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Phi p.1 p.2))
    (hfPhi : ∀ t x, f (Phi t x) = f x + t) :
    letI : ChartedSpace ((Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ)) ({x : M // f x = 0}) :=
      DifferentialGeometry.Topology.Manifold.submersionFiberChartedSpace f 0
        (fun x _ => DifferentialGeometry.Topology.Manifold.isSubmersionAtOfComplement_of_surjective_mfderiv
          f hf x (hsub x));
      ∃ e : M ≃ₘ⟮I, (modelWithCornersSelf ℝ ((Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ))).prod 𝓘(ℝ, ℝ)⟯
          ({x : M // f x = 0}) × ℝ,
        (∀ x, (e x).2 = f x) ∧
        ∀ t x, e (Phi t x) = ((e x).1, (e x).2 + t) := by
  classical
  let : ChartedSpace ((Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ)) ({x : M // f x = 0}) :=
    DifferentialGeometry.Topology.Manifold.submersionFiberChartedSpace f 0
      (fun x _ => DifferentialGeometry.Topology.Manifold.isSubmersionAtOfComplement_of_surjective_mfderiv
        f hf x (hsub x))
  let F : M → ({x : M // f x = 0}) := fun x =>
    ⟨Phi (-f x) x, by rw [hfPhi, add_neg_cancel]⟩
  let e : M → ({x : M // f x = 0}) × ℝ := fun x => (F x, f x)
  let eInv : ({x : M // f x = 0}) × ℝ → M := fun p => Phi p.2 p.1.1
  have hleft : Function.LeftInverse eInv e := by
    intro x
    change Phi (f x) (Phi (-f x) x) = x
    rw [← hadd (-f x) (f x) x, neg_add_cancel, hzero]
  have hright : Function.RightInverse eInv e := by
    intro p
    obtain ⟨y, t⟩ := p
    have hy : f y.1 = 0 := y.2
    have h1 : Phi (-f (Phi t y.1)) (Phi t y.1) = y.1 := by
      rw [hfPhi, hy, zero_add]
      rw [← hadd t (-t) y.1, add_neg_cancel, hzero]
    have h2 : f (Phi t y.1) = t := by rw [hfPhi, hy, zero_add]
    change (F (Phi t y.1), f (Phi t y.1)) = (y, t)
    apply Prod.ext
    · exact Subtype.ext h1
    · exact h2
  have hFdiff : ContMDiff I (modelWithCornersSelf ℝ ((Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ))) ∞ F := by
    have hpair : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun x : M => (-f x, x)) :=
      (contDiff_neg.contMDiff.comp hf).prodMk contMDiff_id
    have hcomp : ContMDiff I I ∞ (fun x : M => Phi (-f x) x) :=
      hcont.comp hpair
    exact DifferentialGeometry.Topology.Manifold.contMDiff_submersionFiberCorestrict
      f 0 _ (fun x => Phi (-f x) x) hcomp (fun x => by
        rw [hfPhi, add_neg_cancel])
  have he : ContMDiff I ((modelWithCornersSelf ℝ ((Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ))).prod 𝓘(ℝ, ℝ)) ∞ e :=
    hFdiff.prodMk hf
  have heInv : ContMDiff ((modelWithCornersSelf ℝ ((Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ))).prod 𝓘(ℝ, ℝ)) I ∞ eInv := by
    have hinc : ContMDiff ((modelWithCornersSelf ℝ ((Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ))).prod 𝓘(ℝ, ℝ)) I ∞
        (fun p : ({x : M // f x = 0}) × ℝ => p.1.1) :=
      (DifferentialGeometry.Topology.Manifold.contMDiff_submersionFiberInclusion f 0 _).comp
        contMDiff_fst
    have htuple : ContMDiff ((modelWithCornersSelf ℝ ((Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ))).prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, ℝ).prod I) ∞ (fun p : ({x : M // f x = 0}) × ℝ => (p.2, p.1.1)) :=
      contMDiff_snd.prodMk hinc
    exact hcont.comp htuple
  let d : M ≃ₘ⟮I, (modelWithCornersSelf ℝ ((Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ))).prod 𝓘(ℝ, ℝ)⟯
      ({x : M // f x = 0}) × ℝ :=
    { toEquiv := ⟨e, eInv, hleft, hright⟩
      contMDiff_toFun := he
      contMDiff_invFun := heInv }
  exact ⟨d, fun x => rfl, fun t x => by
    apply Prod.ext
    · apply Subtype.ext
      change Phi (-f (Phi t x)) (Phi t x) = Phi (-f x) x
      calc Phi (-f (Phi t x)) (Phi t x)
          = Phi (-t - f x) (Phi t x) := by rw [hfPhi]; ring_nf
        _ = Phi (t + (-t - f x)) x := (hadd t (-t - f x) x).symm
        _ = Phi (-f x) x := by ring_nf
    · exact hfPhi t x⟩

end DifferentialGeometry.Manifold
