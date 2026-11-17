module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

section

open scoped Manifold ContDiff

namespace Function.LeftInverse

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners 𝕜 E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners 𝕜 E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners 𝕜 E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

theorem contMDiffOn_of_comp {f : M₁ → M₂} {r : M₂ → M₁}
    (hleft : LeftInverse r f) {g : M₀ → M₁} {s : Set M₀} {u : Set M₂} {n : ℕ∞ω}
    (hr : ContMDiffOn I₂ I₁ n r u) (hg : ContMDiffOn I₀ I₂ n (f ∘ g) s)
    (hmem : Set.MapsTo (f ∘ g) s u) : ContMDiffOn I₀ I₁ n g s := by
  exact (hr.comp hg hmem).congr (fun x _ => (hleft (g x)).symm)

theorem contMDiff_of_comp {f : M₁ → M₂} {r : M₂ → M₁}
    (hleft : LeftInverse r f) {g : M₀ → M₁} {u : Set M₂} {n : ℕ∞ω}
    (hr : ContMDiffOn I₂ I₁ n r u) (hg : ContMDiff I₀ I₂ n (f ∘ g))
    (hmem : ∀ x, f (g x) ∈ u) : ContMDiff I₀ I₁ n g := by
  exact contMDiffOn_univ.mp
    (hleft.contMDiffOn_of_comp hr hg.contMDiffOn (fun x _ => hmem x))

end Function.LeftInverse

end

noncomputable section

open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Manifold

section Generic

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

theorem injective_mfderiv_of_leftInverse {b : B → M} {R : M → B} (hRb : ∀ s, R (b s) = s) {s : B}
    (hb : MDifferentiableAt IB IM b s) (hR : MDifferentiableAt IM IB R (b s)) :
    Injective (mfderiv IB IM b s) := by
  have hcomp : mfderiv IB IB (R ∘ b) s = (mfderiv IM IB R (b s)).comp (mfderiv IB IM b s) :=
    mfderiv_comp s hR hb
  have hid : R ∘ b = id := funext hRb
  rw [hid, mfderiv_id] at hcomp
  intro v w hvw
  have h := congrArg (mfderiv IM IB R (b s)) hvw
  have hv : ContinuousLinearMap.id ℝ (TangentSpace IB s) v =
      (mfderiv IM IB R (b s)) (mfderiv IB IM b s v) := by rw [hcomp]; rfl
  have hw : ContinuousLinearMap.id ℝ (TangentSpace IB s) w =
      (mfderiv IM IB R (b s)) (mfderiv IB IM b s w) := by rw [hcomp]; rfl
  have hvw' := hv.trans (h.trans hw.symm)
  simpa using hvw'

theorem injective_mfderiv_of_diffeomorph_zeroSection {n : ℕ∞ω} (hn : n ≠ 0)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ s, AddCommMonoid (V s)] [∀ s, Module ℝ (V s)] [∀ s, TopologicalSpace (V s)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (e : TotalSpace F V ≃ₘ^n⟮IB.prod 𝓘(ℝ, F), IM⟯ M) {b : B → M}
    (he : ∀ s, e ⟨s, 0⟩ = b s) (s : B) : Injective (mfderiv IB IM b s) := by
  have hb : b = fun s => e (zeroSection F V s) := funext fun s => (he s).symm
  have hbd : MDifferentiableAt IB IM b s := by
    rw [hb]
    exact ((e.contMDiff.comp (Bundle.contMDiff_zeroSection ℝ V)).contMDiffAt).mdifferentiableAt hn
  refine injective_mfderiv_of_leftInverse (R := fun x => (e.symm x).proj) (fun s => ?_) hbd
    (((Bundle.contMDiff_proj V).comp e.symm.contMDiff).contMDiffAt.mdifferentiableAt hn)
  rw [← he s, e.symm_apply_apply]

end Generic

theorem injective_mfderiv_of_eventually_leftInverse {E F H G X Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace G] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace G Y]
    {g : X → Y} {l : Y → X} {x : X} (hg : MDifferentiableAt I J g x)
    (hl : MDifferentiableAt J I l (g x)) (hlg : l ∘ g =ᶠ[𝓝 x] id) :
    Injective (mfderiv I J g x) := by
  have h1 := mfderiv_comp x hl hg
  rw [hlg.mfderiv_eq, mfderiv_id] at h1
  intro v w hvw
  have h2 := congrArg (fun L => L v) h1
  have h3 := congrArg (fun L => L w) h1
  simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_id', id_eq]
    at h2 h3
  exact (tangentSpaceCast I x (l (g x))).injective (h2.trans ((congrArg _ hvw).trans h3.symm))

end DifferentialGeometry.Manifold
