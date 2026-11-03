module

public import DifferentialGeometry.Geometry.Metric.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E Hm Hint H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Hm] [TopologicalSpace Hint]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {I : ModelWithCorners ℝ E Hm} {M : Type*} [TopologicalSpace M] [ChartedSpace Hm M]
  [IsManifold I ∞ M]
  {Iint : ModelWithCorners ℝ E Hint} {Mint : Type*} [TopologicalSpace Mint]
  [ChartedSpace Hint Mint] [IsManifold Iint ∞ Mint]

omit [IsManifold Iint ∞ Mint] in
theorem mvfderiv_clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : Mint → F} {x : Mint}
    (hf : MDifferentiableAt Iint 𝓘(ℝ, F) f x) (v : TangentSpace Iint x) :
    mvfderiv Iint (fun y => L (f y)) x v = L (mvfderiv Iint f x v) := by
  have h := L.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt
  rw [show mvfderiv Iint (fun y => L (f y)) x v =
      mfderiv Iint 𝓘(ℝ, G) (fun y => L (f y)) x v from rfl,
    show mvfderiv Iint f x v = mfderiv Iint 𝓘(ℝ, F) f x v from rfl]
  exact congrArg (fun T => T v) h.mfderiv

omit [IsManifold I ∞ M] [IsManifold Iint ∞ Mint] in
private theorem mvfderiv_comp_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M → F) (val : Mint → M) (x : Mint)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f (val x))
    (hval : MDifferentiableAt Iint I val x) (u : TangentSpace Iint x) :
    mvfderiv Iint (fun y => f (val y)) x u =
      mvfderiv I f (val x) (mfderiv Iint I val x u) := by
  have hcomp := mfderiv_comp (I := Iint) (I' := I) (I'' := 𝓘(ℝ, F)) x hf hval
  change (NormedSpace.fromTangentSpace (f (val x))).toContinuousLinearMap
      (mfderiv Iint 𝓘(ℝ, F) (f ∘ val) x u) =
    (NormedSpace.fromTangentSpace (f (val x))).toContinuousLinearMap
      (mfderiv I 𝓘(ℝ, F) f (val x) (mfderiv Iint I val x u))
  rw [hcomp]
  rfl

omit [IsManifold Iint ∞ Mint] in
theorem mvfderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Mint → F) (x : Mint) (v : TangentSpace Iint x) :
    mvfderiv Iint f x v = mfderiv Iint 𝓘(ℝ, F) f x v := rfl

omit [IsManifold Iint ∞ Mint] in
theorem mvfderiv_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : Mint → F} {x : Mint} (h : f =ᶠ[𝓝 x] f') (v : TangentSpace Iint x) :
    mvfderiv Iint f x v = mvfderiv Iint f' x v := by
  rw [mvfderiv_apply, mvfderiv_apply, h.mfderiv_eq]
  rfl

theorem abs_mvfderiv_sub_of_germ_of_deriv_close
    {g : SmoothRiemannianMetric I M} {ĝ : SmoothRiemannianMetric Iint Mint}
    (val : Mint → M) (ℓ : H →L[ℝ] ℝ) {Mconst Hd : ℝ} (hM0 : 0 ≤ Mconst)
    (hM : ∀ w, |ℓ w| ≤ Mconst * ‖w‖)
    (E F : M → H) (q : Mint)
    (hE : MDifferentiableAt I 𝓘(ℝ, H) E (val q))
    (hF : MDifferentiableAt I 𝓘(ℝ, H) F (val q))
    (hval : MDifferentiableAt Iint I val q) (φ : Mint → ℝ)
    (hev : (fun z : Mint => ℓ (F (val z))) =ᶠ[𝓝 q] φ)
    (hder : ∀ v : TangentSpace I (val q),
      ‖mvfderiv I E (val q) v - mvfderiv I F (val q) v‖ ≤
        Hd * Real.sqrt (g.inner (val q) v v))
    (hnorm : ∀ u : TangentSpace Iint q,
      g.inner (val q) (mfderiv Iint I val q u) (mfderiv Iint I val q u) =
        ĝ.inner q u u)
    (u : TangentSpace Iint q) :
    |mvfderiv Iint (fun z : Mint => ℓ (E (val z))) q u - mvfderiv Iint φ q u| ≤
      Mconst * (Hd * Real.sqrt (ĝ.inner q u u)) := by
  have hEval : MDifferentiableAt Iint 𝓘(ℝ, H) (fun z : Mint => E (val z)) q :=
    hE.comp q hval
  have hFval : MDifferentiableAt Iint 𝓘(ℝ, H) (fun z : Mint => F (val z)) q :=
    hF.comp q hval
  have e1 : mvfderiv Iint (fun z : Mint => ℓ (E (val z))) q u =
      ℓ (mvfderiv I E (val q) (mfderiv Iint I val q u)) := by
    rw [mvfderiv_clm_comp ℓ hEval u, mvfderiv_comp_val E val q hE hval u]
  have e2 : mvfderiv Iint φ q u =
      ℓ (mvfderiv I F (val q) (mfderiv Iint I val q u)) := by
    rw [← mvfderiv_congr hev u]
    exact (mvfderiv_clm_comp ℓ hFval u).trans
      (congrArg ℓ (mvfderiv_comp_val F val q hF hval u))
  have h4 := hder (mfderiv Iint I val q u)
  rw [hnorm u] at h4
  rw [e1, e2, ← map_sub]
  exact (hM _).trans (mul_le_mul_of_nonneg_left h4 hM0)

end DifferentialGeometry.Analysis
