module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.FiniteOrder
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.FinitePullback
public import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
public import DifferentialGeometry.Geometry.Metric.Pullback.FiniteCoefficients

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite

open DifferentialGeometry.Geometry

theorem _root_.DifferentialGeometry.Analysis.Calculus.MapConvergence.MapCPConvergenceOn.of_comp_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {p : ℕ} {Φ : ℕ → E → F}
    {Φinf : E → F} (k₁ : ℕ) (h : Analysis.Calculus.MapConvergence.MapCPConvergenceOn K p (fun k => Φ (k + k₁)) Φinf) :
    Analysis.Calculus.MapConvergence.MapCPConvergenceOn K p Φ Φinf := by
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := h ε hε
  refine ⟨k₀ + k₁, fun k hk r hr x hx => ?_⟩
  have hb : Analysis.Calculus.MapConvergence.mapDerivNorm r (Φ (k - k₁ + k₁)) Φinf x ≤ ε := hk₀ (k - k₁) (by omega) r hr x hx
  rwa [Nat.sub_add_cancel (by omega)] at hb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

omit [FiniteDimensional ℝ E] in
theorem pullbackMetricCoefficients_comp_eq_pullbackForm {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M) {f : E → M}
    {τ : E → E} {u : E} (hf : MDifferentiableAt 𝓘(ℝ, E) I f (τ u))
    (hτ : DifferentiableAt ℝ τ u) :
    pullbackMetricCoefficients g (f ∘ τ) u =
      Analysis.Calculus.MapConvergence.pullbackForm (pullbackMetricCoefficients g f (τ u), fderiv ℝ τ u) := by
  have hd : mfderiv 𝓘(ℝ, E) I (f ∘ τ) u =
      (mfderiv 𝓘(ℝ, E) I f (τ u)).comp (fderiv ℝ τ u) := by
    rw [mfderiv_comp u hf hτ.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  ext v w
  rw [pullbackMetricCoefficients_apply, hd, Analysis.Calculus.MapConvergence.pullbackForm_apply,
    pullbackMetricCoefficients_apply]
  rfl

theorem mapCPConvergenceOn_pullbackMetricCoefficients_comp
    {Y : ℕ → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, ChartedSpace H (Y i)]
    [∀ i, IsManifold I ∞ (Y i)]
    (g : ∀ i, SmoothRiemannianMetric I (Y i)) {m : ℕ}
    (f : ∀ i, E → Y i) (τ : E → E) {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hτ : ContDiffOn ℝ (m + 1 : ℕ) τ U) (hτUV : MapsTo τ U V)
    (hf : ∀ᶠ i in atTop, ContMDiffOn 𝓘(ℝ, E) I (m + 1 : ℕ) (f i) V)
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (hB : ContDiffOn ℝ m B V)
    (hconv : ∀ S : Set E, IsCompact S → S ⊆ V →
      Analysis.Calculus.MapConvergence.MapCPConvergenceOn S m (fun i => pullbackMetricCoefficients (g i) (f i)) B)
    {L : Set E} (hL : IsCompact L) (hLU : L ⊆ U) :
    Analysis.Calculus.MapConvergence.MapCPConvergenceOn L m (fun i => pullbackMetricCoefficients (g i) (f i ∘ τ))
      (fun u => (B (τ u)).bilinearComp (fderiv ℝ τ u) (fderiv ℝ τ u)) := by
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp hf
  have hfk (k : ℕ) : ContMDiffOn 𝓘(ℝ, E) I (m + 1 : ℕ) (f (k + k₁)) V :=
    hk₁ (k + k₁) (Nat.le_add_left k₁ k)
  let P : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ := fun k =>
    pullbackMetricCoefficients (g (k + k₁)) (f (k + k₁))
  have hPc (k : ℕ) : ContDiffOn ℝ m (P k) V :=
    Bundle.ContMDiffRiemannianMetric.contDiffOn_pullback_inner (g (k + k₁))
      (r := (m : ℕ∞ω)) (s := ((m + 1 : ℕ) : ℕ∞ω)) (by exact_mod_cast le_top)
      (by push_cast; exact le_rfl) hV (hfk k)
  have hPconv : ∀ S : Set E, IsCompact S → S ⊆ V → Analysis.Calculus.MapConvergence.MapCPConvergenceOn S m P B :=
    fun S hS hSV => (hconv S hS hSV).comp_tendsto_atTop (tendsto_add_atTop_nat k₁)
  have hmain := Analysis.Calculus.MapConvergence.mapCPConvergenceOn_pullbackForm_comp_fderiv_locally (U := U) (p := m) hV hL
    (A := fun _ => τ) (Ainf := τ) (B := P) (Binf := B) (Analysis.Calculus.MapConvergence.MapCPConvergenceOn.const_seq τ) hPconv
    ⟨U, hU, hLU, subset_rfl, Eventually.of_forall fun _ => ⟨hτ, hτUV⟩⟩ hτ hPc hB hτUV
  have hm1 : ((m + 1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have heq (k : ℕ) : EqOn (pullbackMetricCoefficients (g (k + k₁)) (f (k + k₁) ∘ τ))
      (fun x => Analysis.Calculus.MapConvergence.pullbackForm (P k (τ x), fderiv ℝ τ x)) U := by
    intro x hx
    have hfx : MDifferentiableAt 𝓘(ℝ, E) I (f (k + k₁)) (τ x) :=
      ((hfk k).contMDiffAt (hV.mem_nhds (hτUV hx))).mdifferentiableAt hm1
    have hτx : DifferentiableAt ℝ τ x :=
      (hτ.differentiableOn (by exact_mod_cast hm1) x hx).differentiableAt (hU.mem_nhds hx)
    exact pullbackMetricCoefficients_comp_eq_pullbackForm (g (k + k₁)) hfx hτx
  exact Analysis.Calculus.MapConvergence.MapCPConvergenceOn.of_comp_add k₁
    (hmain.congr hU hLU heq (Set.eqOn_refl _ _))

theorem mapCPConvergenceOn_pullbackMetricCoefficients_comp_clm
    {Y : ℕ → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, ChartedSpace H (Y i)]
    [∀ i, IsManifold I ∞ (Y i)]
    (g : ∀ i, SmoothRiemannianMetric I (Y i)) {m : ℕ}
    (f : ∀ i, E → Y i) (A : E →L[ℝ] E) {V : Set E} (hV : IsOpen V)
    (hf : ∀ᶠ i in atTop, ContMDiffOn 𝓘(ℝ, E) I (m + 1 : ℕ) (f i) V)
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (hB : ContDiffOn ℝ m B V)
    (hconv : ∀ S : Set E, IsCompact S → S ⊆ V →
      Analysis.Calculus.MapConvergence.MapCPConvergenceOn S m (fun i => pullbackMetricCoefficients (g i) (f i)) B)
    {L : Set E} (hL : IsCompact L) (hLV : MapsTo A L V) :
    Analysis.Calculus.MapConvergence.MapCPConvergenceOn L m (fun i => pullbackMetricCoefficients (g i) (f i ∘ A))
      (fun u => (B (A u)).bilinearComp A A) := by
  have h := mapCPConvergenceOn_pullbackMetricCoefficients_comp g f A
    (hV.preimage A.continuous) hV A.contDiff.contDiffOn (fun _ hx => hx) hf B hB hconv hL hLV
  simpa only [ContinuousLinearMap.fderiv] using h

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite
