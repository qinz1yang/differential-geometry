module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative
public import DifferentialGeometry.Analysis.FiniteDimensional.Coercivity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

def pullbackInner {n : WithTop ℕ∞}
    (g : Bundle.ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))
    (f : M → N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let D : TangentSpace I x →L[ℝ] TangentSpace J (f x) := mfderiv I J f x
  (ContinuousLinearMap.precomp ℝ D).comp ((g.inner (f x)).comp D)

@[simp]
theorem pullbackInner_apply {n : WithTop ℕ∞}
    (g : Bundle.ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))
    (f : M → N) (x : M) (v w : TangentSpace I x) :
    pullbackInner g f x v w =
      g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) := rfl

theorem ext_inner {n : WithTop ℕ∞}
    {g h : Bundle.ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _)}
    (hinner : ∀ (x : N) (v w : TangentSpace J x), g.inner x v w = h.inner x v w) :
    g = h := by
  obtain ⟨gi, gs, gp, gb, gc⟩ := g
  obtain ⟨hi, hs, hp, hb, hc⟩ := h
  have hfield : gi = hi :=
    funext fun x =>
      ContinuousLinearMap.ext fun v =>
        ContinuousLinearMap.ext fun w => hinner x v w
  subst hfield
  rfl

end Bundle.ContMDiffRiemannianMetric

namespace DifferentialGeometry.Geometry

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

private theorem pullbackMetricCoefficients_inCoordinates {n : WithTop ℕ∞}
    (g : Bundle.ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))
    (f : M → N) (x₀ x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hfx : f x ∈ (trivializationAt F (TangentSpace J) (f x₀)).baseSet) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
        (fun y => TangentSpace I y →L[ℝ] ℝ) x₀ x x₀ x
        (Bundle.ContMDiffRiemannianMetric.pullbackInner g f x) =
      DifferentialGeometry.Analysis.Calculus.MapConvergence.pullbackForm
        (ContinuousLinearMap.inCoordinates F (TangentSpace J) (F →L[ℝ] ℝ)
          (fun y => TangentSpace J y →L[ℝ] ℝ) (f x₀) (f x) (f x₀) (f x)
          (g.inner (f x)), inTangentCoordinates I J id f (mfderiv I J f) x₀ x) := by
  let e := trivializationAt E (TangentSpace I) x₀
  let e' := trivializationAt F (TangentSpace J) (f x₀)
  have hD (v : E) :
      e'.symm (f x) (inTangentCoordinates I J id f (mfderiv I J f) x₀ x v) =
        mfderiv I J f x (e.symm x v) := by
    rw [← e'.symmL_apply (R := ℝ) hfx]
    change e'.symmL ℝ (f x)
      (e'.continuousLinearMapAt ℝ (f x)
        (mfderiv I J f x (e.symmL ℝ x v))) = _
    rw [e'.symmL_continuousLinearMapAt (R := ℝ) hfx, e.symmL_apply hx]
  ext v w
  rw [DifferentialGeometry.Analysis.Calculus.MapConvergence.pullbackForm_apply,
    inCoordinates_apply_eq₂ hx hx (by simp),
    inCoordinates_apply_eq₂ hfx hfx (by simp)]
  simp only [Bundle.ContMDiffRiemannianMetric.pullbackInner_apply,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
  rw [hD, hD]

theorem contMDiffAt_pullbackMetricCoefficients
    {n s m : WithTop ℕ∞}
    (g : Bundle.ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))
    {f : M → N} {x : M} (hmn : m ≤ n) (hms : m + 1 ≤ s)
    (hf : ContMDiffAt I J s f x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) m
      (fun y => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y
        (Bundle.ContMDiffRiemannianMetric.pullbackInner g f y)) x := by
  let B (z : N) := ContinuousLinearMap.inCoordinates F (TangentSpace J) (F →L[ℝ] ℝ)
    (fun y => TangentSpace J y →L[ℝ] ℝ) (f x) z (f x) z (g.inner z)
  let D (y : M) := inTangentCoordinates I J id f (mfderiv I J f) x y
  have hB : ContMDiffAt J 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) m B (f x) :=
    (contMDiffAt_hom_bundle _).mp
      ((g.contMDiff.contMDiffAt (x := f x)).of_le hmn) |>.2
  have hfn : ContMDiffAt I J m f x := hf.of_le (le_self_add.trans hms)
  have hD : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) m D x :=
    hf.mfderiv_const hms
  have hflipEF : ContDiff ℝ m
      (fun z : E →L[ℝ] F →L[ℝ] ℝ => z.flip) :=
    (ContinuousLinearMap.flipₗᵢ (𝕜 := ℝ) (E := E) (Fₗ := F) (Gₗ := ℝ)).contDiff
  have hflipEE : ContDiff ℝ m
      (fun z : E →L[ℝ] E →L[ℝ] ℝ => z.flip) :=
    (ContinuousLinearMap.flipₗᵢ (𝕜 := ℝ) (E := E) (Fₗ := E) (Gₗ := ℝ)).contDiff
  have hpf : ContDiff ℝ m
      (DifferentialGeometry.Analysis.Calculus.MapConvergence.pullbackForm (E := E) (F := F)) := by
    unfold DifferentialGeometry.Analysis.Calculus.MapConvergence.pullbackForm
      ContinuousLinearMap.bilinearComp
    have hcomp₁ : ContDiff ℝ m
        (fun q : (F →L[ℝ] F →L[ℝ] ℝ) × (E →L[ℝ] F) => q.1.comp q.2) :=
      contDiff_fst.clm_comp contDiff_snd
    have hflip₁ : ContDiff ℝ m
        (fun q : (F →L[ℝ] F →L[ℝ] ℝ) × (E →L[ℝ] F) => (q.1.comp q.2).flip) :=
      hflipEF.comp hcomp₁
    have hcomp₂ : ContDiff ℝ m
        (fun q : (F →L[ℝ] F →L[ℝ] ℝ) × (E →L[ℝ] F) =>
          (q.1.comp q.2).flip.comp q.2) :=
      hflip₁.clm_comp contDiff_snd
    exact hflipEE.comp hcomp₂
  have hcomp : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) m
      (fun y => DifferentialGeometry.Analysis.Calculus.MapConvergence.pullbackForm (B (f y), D y)) x :=
    (hpf.contMDiff.contMDiffAt).comp x ((hB.comp x hfn).prodMk_space hD)
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, hcomp.congr_of_eventuallyEq ?_⟩
  have hsource : ∀ᶠ y in 𝓝 x, y ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x)
  have htarget : ∀ᶠ y in 𝓝 x,
      f y ∈ (trivializationAt F (TangentSpace J) (f x)).baseSet :=
    hf.continuousAt ((trivializationAt F (TangentSpace J) (f x)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F (TangentSpace J) (f x)))
  filter_upwards [hsource, htarget] with y hy hfy
  exact pullbackMetricCoefficients_inCoordinates g f x y hy hfy

end DifferentialGeometry.Geometry


namespace Bundle.ContMDiffRiemannianMetric

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

def pullback {n s m : WithTop ℕ∞}
    (g : Bundle.ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))
    (f : M → N) (hf : ContMDiff I J s f)
    (himm : ∀ x, Function.Injective (mfderiv I J f x))
    (hmn : m ≤ n) (hms : m + 1 ≤ s) :
    Bundle.ContMDiffRiemannianMetric I m E (TangentSpace I : M → Type _) where
  inner x := Bundle.ContMDiffRiemannianMetric.pullbackInner
    (H := H) (G := G) (I := I) (J := J) (g := g) f x
  symm x v w := by
    change g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) =
      g.inner (f x) (mfderiv I J f x w) (mfderiv I J f x v)
    exact g.symm (f x) _ _
  pos x v hv := by
    change 0 < g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v)
    exact g.pos (f x) _ fun hz => hv (himm x (hz.trans (map_zero (mfderiv I J f x)).symm))
  isVonNBounded x := by
    let B : E →L[ℝ] E →L[ℝ] ℝ := Bundle.ContMDiffRiemannianMetric.pullbackInner
      (H := H) (G := G) (I := I) (J := J) (g := g) f x
    have hp : ∀ v : E, v ≠ 0 → 0 < B v v := by
      intro v hv
      exact g.pos (f x) _ fun hz => hv (himm x (hz.trans (map_zero (mfderiv I J f x)).symm))
    have hc := B.isCoercive_of_posDef hp
    change Bornology.IsVonNBounded ℝ {v : E | B v v < 1}
    exact NormedSpace.isVonNBounded_of_isBounded ℝ
      ((hc.isBounded_le 1).subset (fun v hv => show B v v ≤ 1 from le_of_lt hv))
  contMDiff x :=
    DifferentialGeometry.Geometry.contMDiffAt_pullbackMetricCoefficients
      (I := I) (J := J) (M := M) (N := N) g hmn hms (hf x)

@[simp]
theorem pullback_inner {n s m : WithTop ℕ∞}
    (g : Bundle.ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))
    (f : M → N) (hf : ContMDiff I J s f)
    (himm : ∀ x, Function.Injective (mfderiv I J f x))
    (hmn : m ≤ n) (hms : m + 1 ≤ s) (x : M) (v w : TangentSpace I x) :
    (pullback g f hf himm hmn hms).inner x v w =
      g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  simp [pullback, Bundle.ContMDiffRiemannianMetric.pullbackInner_apply]

end Bundle.ContMDiffRiemannianMetric
