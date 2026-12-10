module

public import DifferentialGeometry.Geometry.Bundle.VectorField.LieBracket
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
public import DifferentialGeometry.Geometry.Metric.Pullback.Basic
public import DifferentialGeometry.Analysis.Calculus.ContDiff.AnisotropicJoint
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.Geometry.Manifold.VectorField.LieBracket
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle Manifold Set
open scoped Manifold _root_.Topology ContDiff
open _root_.VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M] in
private noncomputable def inverseMfderivAtImage
    (Φ : M ≃ₘ⟮I, I⟯ M) (x : M) :
    TangentSpace I (Φ x) →L[ℝ] TangentSpace I x :=
  (Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).symm

private def conjCovFun
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (Y : ∀ x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  let inner : TangentSpace I (Φ x) →L[ℝ] TangentSpace I x :=
    (inverseMfderivAtImage (I := I) Φ x).comp
      ((leviCivitaConnection (I := I) g).toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y) (Φ x))
  inner.comp (mfderiv I I (⇑Φ) x)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
@[simp] private lemma conjCovFun_apply
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (Y : ∀ x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    conjCovFun g Φ Y x v =
      inverseMfderivAtImage (I := I) Φ x
        ((leviCivitaConnection (I := I) g).toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y) (Φ x)
          (mfderiv I I (⇑Φ) x v)) := rfl

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma pushforward_mdiffAt
    (Φ : M ≃ₘ⟮I, I⟯ M) {Y : ∀ x : M, TangentSpace I x} {x : M}
    (hY : MDifferentiableAt I I.tangent
      (fun y : M => (TotalSpace.mk' E y (Y y) : TangentBundle I M)) x) :
    MDifferentiableAt I I.tangent
      (fun y : M => (TotalSpace.mk' E y (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y y) : TangentBundle I M))
      (Φ x) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hfun_eq := DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_eq_mpullback_symm (I := I) Φ Y
  have hY' : MDifferentiableAt I I.tangent
      (fun y : M => (TotalSpace.mk' E y (Y y) : TangentBundle I M))
      (Φ.symm (Φ x)) := by
    rw [Φ.symm_apply_apply]; exact hY
  have hΦsymm_smooth : ContMDiffAt I I (∞ : WithTop ℕ∞) (⇑Φ.symm) (Φ x) :=
    Φ.symm.contMDiffAt
  have hinv : (mfderiv I I (⇑Φ.symm) (Φ x)).IsInvertible := by
    refine ⟨(Diffeomorph.mfderivToContinuousLinearEquiv Φ.symm (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (Φ x)), ?_⟩
    exact Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Φ.symm) (x := Φ x) (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have hmn : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have hmpb := MDifferentiableAt.mpullback_vectorField (I := I) (I' := I)
    (V := Y) (f := (⇑Φ.symm)) (x₀ := Φ x) (n := (∞ : WithTop ℕ∞))
    hY' hΦsymm_smooth hinv hmn
  have hfun_total :
      (fun z : M => (TotalSpace.mk' E z (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y z) : TangentBundle I M))
        = (fun z : M => (TotalSpace.mk' E z (VectorField.mpullback I I (⇑Φ.symm) Y z) :
            TangentBundle I M)) := by
    funext z; congr 1
    exact congrFun hfun_eq z
  rw [hfun_total]
  exact hmpb

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma conjCovFun_torsion_free
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    {X Y : ∀ x : M, TangentSpace I x} {x : M}
    (hX : MDifferentiableAt I I.tangent
      (fun y : M => (TotalSpace.mk' E y (X y) : TangentBundle I M)) x)
    (hY : MDifferentiableAt I I.tangent
      (fun y : M => (TotalSpace.mk' E y (Y y) : TangentBundle I M)) x) :
    conjCovFun g Φ Y x (X x) - conjCovFun g Φ X x (Y x)
      = VectorField.mlieBracket I X Y x := by
  have hPushX := pushforward_mdiffAt (I := I) Φ hX
  have hPushY := pushforward_mdiffAt (I := I) Φ hY
  have htor_g : (leviCivitaConnection (I := I) g).torsion = 0 :=
    leviCivitaConnection_torsion_eq_zero (I := I) g
  have hTF_g := (CovariantDerivative.torsion_eq_zero_iff (leviCivitaConnection (I := I) g)).mp
    htor_g hPushX hPushY
  have hpfX : DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X (Φ x) = mfderiv I I (⇑Φ) x (X x) :=
    DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) Φ X x
  have hpfY : DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y (Φ x) = mfderiv I I (⇑Φ) x (Y x) :=
    DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) Φ Y x
  have hbracket := DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_mlieBracket (I := I) Φ X Y (Φ x)
    (by rw [Φ.symm_apply_apply]; exact hX)
    (by rw [Φ.symm_apply_apply]; exact hY)
  have hbracket_pf : DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ (VectorField.mlieBracket I X Y) (Φ x)
      = mfderiv I I (⇑Φ) x ((VectorField.mlieBracket I X Y) x) :=
    DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) Φ (VectorField.mlieBracket I X Y) x
  rw [hbracket_pf] at hbracket
  simp only [conjCovFun_apply]
  rw [show (leviCivitaConnection (I := I) g).toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y) (Φ x)
        (mfderiv I I (⇑Φ) x (X x)) =
      (leviCivitaConnection (I := I) g).toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y) (Φ x)
        (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X (Φ x)) from by rw [hpfX]]
  rw [show (leviCivitaConnection (I := I) g).toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X) (Φ x)
        (mfderiv I I (⇑Φ) x (Y x)) =
      (leviCivitaConnection (I := I) g).toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X) (Φ x)
        (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y (Φ x)) from by rw [hpfY]]
  set A := (leviCivitaConnection (I := I) g).toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y) (Φ x)
    (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X (Φ x)) with hA_def
  set B := (leviCivitaConnection (I := I) g).toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X) (Φ x)
    (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y (Φ x)) with hB_def
  have hAB : A - B = VectorField.mlieBracket I (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X)
      (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y) (Φ x) := hTF_g
  calc inverseMfderivAtImage (I := I) Φ x A - inverseMfderivAtImage (I := I) Φ x B
      = inverseMfderivAtImage (I := I) Φ x (A - B) := by
        rw [← ContinuousLinearMap.map_sub]
    _ = inverseMfderivAtImage (I := I) Φ x
          (VectorField.mlieBracket I (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X)
            (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y) (Φ x)) := by rw [hAB]
    _ = (VectorField.mlieBracket I X Y) x := by
      rw [hbracket]
      change (Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).symm
        ((Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x)
          ((VectorField.mlieBracket I X Y) x)) = _
      exact ContinuousLinearEquiv.symm_apply_apply _ _

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
private lemma pullbackMetric_inner_eval
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (Y Z : ∀ x : M, TangentSpace I x) (b : M) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner b (Y b) (Z b)
      = g.inner (Φ b) (mfderiv I I (⇑Φ) b (Y b)) (mfderiv I I (⇑Φ) b (Z b)) := by
  change DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackInner g Φ b (Y b) (Z b) = _
  unfold DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackInner
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private lemma conjCovFun_metric_compatible
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    {Y Z : ∀ x : M, TangentSpace I x} {x : M}
    (hY : MDifferentiableAt I I.tangent
      (fun y : M => (TotalSpace.mk' E y (Y y) : TangentBundle I M)) x)
    (hZ : MDifferentiableAt I I.tangent
      (fun y : M => (TotalSpace.mk' E y (Z y) : TangentBundle I M)) x)
    (v : TangentSpace I x) :
    (mfderiv I 𝓘(ℝ) (fun b =>
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner b (Y b) (Z b)) x) v
      = (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner x (conjCovFun g Φ Y x v) (Z x)
        + (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner x (Y x) (conjCovFun g Φ Z x v) := by
  have hPushY := pushforward_mdiffAt (I := I) Φ hY
  have hPushZ := pushforward_mdiffAt (I := I) Φ hZ
  have hfun_eq : (fun b : M => (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner b (Y b) (Z b))
      = (fun b' : M => g.inner b' (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y b')
          (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z b')) ∘ (⇑Φ) := by
    funext b
    change (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner b (Y b) (Z b)
      = g.inner (Φ b) (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y (Φ b))
          (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z (Φ b))
    rw [pullbackMetric_inner_eval, DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image, DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image]
  have hg_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b' => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) b' (g.inner b')) :=
    g.contMDiff
  have hinner_smooth_at_Φx : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun b' : M => g.inner b' (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y b')
          (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z b')) (Φ x) := by
    have hClmAt : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ))
        (fun b' => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) b' (g.inner b'))
        (Φ x) :=
      hg_smooth.contMDiffAt.mdifferentiableAt (by simp)
    have h_total :=
      MDifferentiableAt.clm_bundle_apply₂ (b := fun b' : M => b')
        (E₁ := fun b' : M => TangentSpace I b')
        (E₂ := fun b' : M => TangentSpace I b')
        (E₃ := fun _ : M => ℝ)
        (ψ := fun b' : M => g.inner b')
        (v := fun b' : M => DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y b')
        (w := fun b' : M => DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z b')
        (x := Φ x) hClmAt hPushY hPushZ
    have h_at_scalar : MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun b' : M =>
          g.inner b' (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y b') (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z b'))
        (Φ x) := by
      rw [mdifferentiableAt_totalSpace] at h_total
      exact h_total.2
    exact h_at_scalar
  have hΦ_smooth_at_x : MDifferentiableAt I I (⇑Φ) x :=
    Φ.mdifferentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
  have h_chain := mfderiv_comp (I := I) (I' := I) (I'' := 𝓘(ℝ)) x
    hinner_smooth_at_Φx hΦ_smooth_at_x
  rw [show (fun b : M => (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner b (Y b) (Z b))
        = (fun b' : M => g.inner b' (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y b')
            (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z b')) ∘ (⇑Φ) from hfun_eq]
  rw [h_chain]
  have hMC_g : IsMetricCompatible (leviCivitaConnection (I := I) g) g :=
    leviCivitaConnection_isMetricCompatible (I := I) g
  have hMC_at := hMC_g.apply hPushY hPushZ (mfderiv I I (⇑Φ) x v)
  change (mfderiv I 𝓘(ℝ) (fun b' : M => g.inner b'
        (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y b') (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z b')) (Φ x))
      (mfderiv I I (⇑Φ) x v)
    = (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner x (conjCovFun g Φ Y x v) (Z x) +
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner x (Y x) (conjCovFun g Φ Z x v)
  rw [hMC_at]
  have hrhs1 : (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner x (conjCovFun g Φ Y x v) (Z x)
      = g.inner (Φ x) ((leviCivitaConnection (I := I) g).toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y) (Φ x)
          (mfderiv I I (⇑Φ) x v)) (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z (Φ x)) := by
    change DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackInner g Φ x (conjCovFun g Φ Y x v) (Z x) = _
    unfold DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackInner
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
    have h1 : mfderiv I I (⇑Φ) x (conjCovFun g Φ Y x v)
        = (leviCivitaConnection (I := I) g).toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y) (Φ x)
            (mfderiv I I (⇑Φ) x v) := by
      simp only [conjCovFun_apply]
      change (Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x)
        ((Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).symm _) = _
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    have h2 : mfderiv I I (⇑Φ) x (Z x) = DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z (Φ x) :=
      (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) Φ Z x).symm
    rw [h1, h2]
  have hrhs2 : (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner x (Y x) (conjCovFun g Φ Z x v)
      = g.inner (Φ x) (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y (Φ x))
          ((leviCivitaConnection (I := I) g).toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z) (Φ x)
            (mfderiv I I (⇑Φ) x v)) := by
    change DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackInner g Φ x (Y x) (conjCovFun g Φ Z x v) = _
    unfold DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackInner
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
    have h1 : mfderiv I I (⇑Φ) x (Y x) = DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y (Φ x) :=
      (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image (I := I) Φ Y x).symm
    have h2 : mfderiv I I (⇑Φ) x (conjCovFun g Φ Z x v)
        = (leviCivitaConnection (I := I) g).toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Z) (Φ x)
            (mfderiv I I (⇑Φ) x v) := by
      simp only [conjCovFun_apply]
      change (Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x)
        ((Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).symm _) = _
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    rw [h1, h2]
  rw [hrhs1, hrhs2]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma conjCovFun_eq_LeviCivita_pullback
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    {X Y : ∀ x : M, TangentSpace I x} {x : M}
    (hX : MDifferentiableAt I I.tangent
      (fun y : M => (TotalSpace.mk' E y (X y) : TangentBundle I M)) x)
    (hY : MDifferentiableAt I I.tangent
      (fun y : M => (TotalSpace.mk' E y (Y y) : TangentBundle I M)) x) :
    conjCovFun g Φ Y x (X x)
      = (leviCivitaConnection (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ)).toFun Y x (X x) := by
  set cov₁ := fun (W : ∀ y : M, TangentSpace I y) (y : M) => conjCovFun g Φ W y with hcov₁_def
  set cov₂ := (leviCivitaConnection (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ)).toFun with hcov₂_def
  have hTF₁ : ∀ ⦃A B : ∀ y : M, TangentSpace I y⦄ ⦃y : M⦄,
      MDifferentiableAt I I.tangent
        (fun z : M => (TotalSpace.mk' E z (A z) : TangentBundle I M)) y →
      MDifferentiableAt I I.tangent
        (fun z : M => (TotalSpace.mk' E z (B z) : TangentBundle I M)) y →
      y ∈ (Set.univ : Set M) →
      cov₁ B y (A y) - cov₁ A y (B y) = VectorField.mlieBracket I A B y := by
    intro A B y hA hB _
    exact conjCovFun_torsion_free (I := I) g Φ hA hB
  have hTF₂ : ∀ ⦃A B : ∀ y : M, TangentSpace I y⦄ ⦃y : M⦄,
      MDifferentiableAt I I.tangent
        (fun z : M => (TotalSpace.mk' E z (A z) : TangentBundle I M)) y →
      MDifferentiableAt I I.tangent
        (fun z : M => (TotalSpace.mk' E z (B z) : TangentBundle I M)) y →
      y ∈ (Set.univ : Set M) →
      cov₂ B y (A y) - cov₂ A y (B y) = VectorField.mlieBracket I A B y := by
    intro A B y hA hB _
    exact (CovariantDerivative.torsion_eq_zero_iff _).mp
      (leviCivitaConnection_torsion_eq_zero (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ)) hA hB
  have hMC₁ : IsMetricCompatibleOn cov₁ (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ)
      (Set.univ : Set M) := by
    intro A B y hA hB _ v
    exact conjCovFun_metric_compatible (I := I) g Φ hA hB v
  have hMC₂ : IsMetricCompatibleOn cov₂ (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ)
      (Set.univ : Set M) := by
    exact (leviCivitaConnection_isMetricCompatible (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ))
  exact koszul_local_uniqueness (s := Set.univ) hTF₁ hTF₂ hMC₁ hMC₂ hX hY (Set.mem_univ _)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem leviCivitaConnection_covariantDerivative_pullback_pointwise
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    {X : ∀ y : M, TangentSpace I y} {x : M} (v : TangentSpace I x)
    (hX : MDifferentiableAt I I.tangent
      (fun y : M => (TotalSpace.mk' E y (X y) : TangentBundle I M)) x) :
    mfderiv I I (⇑Φ) x
        ((leviCivitaConnection (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ)).toFun X x v)
      = (leviCivitaConnection (I := I) g).toFun (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X) (Φ x)
          (mfderiv I I (⇑Φ) x v) := by
  obtain ⟨V, hVx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x v
  have hV_mdiff : MDifferentiableAt I I.tangent
      (fun y : M => (TotalSpace.mk' E y (V y) : TangentBundle I M)) x :=
    V.mdifferentiableAt
  have hKey : (leviCivitaConnection (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ)).toFun X x (V x)
      = conjCovFun g Φ X x (V x) :=
    (conjCovFun_eq_LeviCivita_pullback (I := I) g Φ hV_mdiff hX).symm
  rw [show v = V x from hVx.symm] at *
  rw [hKey]
  simp only [conjCovFun_apply]
  change (Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x)
    ((Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).symm _) = _
  exact ContinuousLinearEquiv.apply_symm_apply _ _

end DifferentialGeometry.Geometry.Connection
