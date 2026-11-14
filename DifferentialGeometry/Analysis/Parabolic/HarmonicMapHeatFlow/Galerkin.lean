module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Analysis.Parabolic.HarmonicMapHeatFlow.WeakForm
public import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.CoerciveBilinearInverse
public import DifferentialGeometry.Analysis.Calculus.Retraction.Ball
public import DifferentialGeometry.Analysis.ODE.Existence.GlobalLipschitzAffine

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Calculus

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.ODE

theorem exists_solution_of_coercive_mass_ode
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V]
    {mass : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
    {resid : ℝ → V → (V →L[ℝ] ℝ)} {T c A : ℝ} {L : ℝ≥0}
    (hT : 0 < T) (hc : 0 < c) (hA : 0 ≤ A)
    (hmass : ContinuousOn mass (Icc (0 : ℝ) T))
    (hcoer : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      c * ‖v‖ * ‖v‖ ≤ mass t v v)
    (hlip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (resid t))
    (hcont : ∀ v : V, ContinuousOn (fun t => resid t v) (Icc (0 : ℝ) T))
    (haff : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      ‖resid t v‖ ≤ A + (L : ℝ) * ‖v‖)
    (v₀ : V) :
    let hco : ∀ t ∈ Icc (0 : ℝ) T, IsCoercive (mass t) := fun t ht =>
      ⟨c, hc, hcoer t ht⟩
    ∃ γ : ℝ → V, γ 0 = v₀ ∧ ContinuousOn γ (Icc (0 : ℝ) T) ∧
      ∀ t, (ht : t ∈ Ico (0 : ℝ) T) →
        HasDerivWithinAt γ
          ((hco t ⟨ht.1, le_of_lt ht.2⟩).sharpCLM (resid t (γ t)))
          (Ici (0 : ℝ)) t := by
  classical
  dsimp only
  let hco : ∀ t ∈ Icc (0 : ℝ) T, IsCoercive (mass t) := fun t ht =>
    ⟨c, hc, hcoer t ht⟩
  let cinv : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  let K : ℝ≥0 := cinv * L
  let f : ℝ → V → V := fun t v =>
    if ht : t ∈ Icc (0 : ℝ) T then
      (hco t ht).sharpCLM (resid t v)
    else 0
  have hsharp_norm : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(hco t ht).sharpCLM‖ ≤ c⁻¹ := by
    intro t ht
    exact (hco t ht).sharpCLM_norm_le hc (hcoer t ht)
  have hlip_f : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith K (f t) := by
    intro t ht
    have hsharp : LipschitzWith ‖(hco t ht).sharpCLM‖₊
        (hco t ht).sharpCLM := (hco t ht).sharpCLM.lipschitzWith
    have hcomp := hsharp.comp (hlip t ht)
    have hnorm_nn : ‖(hco t ht).sharpCLM‖₊ ≤ cinv := by
      exact_mod_cast hsharp_norm t ht
    have hKL : ‖(hco t ht).sharpCLM‖₊ * L ≤ K := by
      simpa only [K, mul_comm] using mul_le_mul_left hnorm_nn L
    rw [show f t = (hco t ht).sharpCLM ∘ resid t by
      funext v
      simp only [f, dite_eq_left ht, Function.comp_apply]]
    exact hcomp.weaken hKL
  have hsharp_cont : Continuous
      (fun t : Icc (0 : ℝ) T => (hco t t.2).sharpCLM) := by
    exact IsCoercive.sharpCLM_cont_sub mass hmass hco
  have hcont_f : ∀ v : V, ContinuousOn (fun t => f t v) (Icc (0 : ℝ) T) := by
    intro v
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : Continuous (fun t : Icc (0 : ℝ) T => resid t v) :=
      (hcont v).domRestrict
    have happ := hsharp_cont.clm_apply hres
    convert happ using 1
    ext t
    simp only [f, Set.domRestrict_apply, dite_eq_left t.property]
  have haff_f : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      ‖f t v‖ ≤ c⁻¹ * A + (K : ℝ) * ‖v‖ := by
    intro t ht v
    have hop := ContinuousLinearMap.le_opNorm
      (hco t ht).sharpCLM (resid t v)
    have hcnn : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    calc
      ‖f t v‖ = ‖(hco t ht).sharpCLM (resid t v)‖ := by
        simp only [f, dite_eq_left ht]
      _ ≤ ‖(hco t ht).sharpCLM‖ * ‖resid t v‖ := hop
      _ ≤ c⁻¹ * (A + (L : ℝ) * ‖v‖) :=
        mul_le_mul (hsharp_norm t ht) (haff t ht v) (norm_nonneg _) hcnn
      _ = c⁻¹ * A + (K : ℝ) * ‖v‖ := by
        simp only [K, NNReal.coe_mul]
        rw [show (cinv : ℝ) = c⁻¹ from rfl, mul_add, mul_assoc]
  have hA' : 0 ≤ c⁻¹ * A := mul_nonneg (inv_nonneg.mpr hc.le) hA
  obtain ⟨γ, hγ0, hγcont, hγderiv⟩ :=
    forward_solution_of_lipschitzWith_affine_bound
      (E := V) (f := f) hT hA' hlip_f hcont_f haff_f v₀
  refine ⟨γ, hγ0, hγcont, ?_⟩
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1, le_of_lt ht.2⟩
  simpa only [f, dite_eq_left ht'] using hγderiv t ht

theorem exists_ballRetraction_lipschitz_continuous_affine_bound
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : ℝ → V → W) {T R : ℝ} (hR : 0 ≤ R)
    (hF : ContinuousOn (Function.uncurry F)
      (Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : V) R))
    (hD : ContinuousOn
      (fun p : ℝ × V => fderiv ℝ (F p.1) p.2)
      (Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : V) R))
    (hdiff : ∀ t ∈ Icc (0 : ℝ) T, ∀ v ∈ Metric.closedBall (0 : V) R,
      DifferentiableAt ℝ (F t) v) :
    ∃ A : ℝ, ∃ L : ℝ≥0, 0 ≤ A ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        LipschitzWith L (fun v => F t (ballRetraction R v))) ∧
      (∀ v : V, ContinuousOn
        (fun t => F t (ballRetraction R v)) (Icc (0 : ℝ) T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
        ‖F t (ballRetraction R v)‖ ≤ A + (L : ℝ) * ‖v‖) := by
  let Q : Set (ℝ × V) :=
    Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : V) R
  have hQ : IsCompact Q :=
    isCompact_Icc.prod (isCompact_closedBall (0 : V) R)
  have hDnorm : ContinuousOn
      (fun p : ℝ × V => ‖fderiv ℝ (F p.1) p.2‖) Q := by
    exact hD.norm
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hDnorm
  let D : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  let L : ℝ≥0 := D * 2
  have hDbound : ∀ t ∈ Icc (0 : ℝ) T,
      ∀ v ∈ Metric.closedBall (0 : V) R,
        ‖fderiv ℝ (F t) v‖₊ ≤ D := by
    intro t ht v hv
    change ‖fderiv ℝ (F t) v‖ ≤ max C 0
    simpa only [norm_norm] using
      (hC (t, v) ⟨ht, hv⟩).trans (le_max_left C 0)
  have hballLip : ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzOnWith D (F t) (Metric.closedBall (0 : V) R) := by
    intro t ht
    exact (convex_closedBall (0 : V) R).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun v hv => hdiff t ht v hv) (hDbound t ht)
  have hret : LipschitzWith 2 (ballRetraction (X := V) R) :=
    lipschitzWith_ballRetraction hR
  have hret_mem : ∀ v : V, ballRetraction R v ∈
      Metric.closedBall (0 : V) R := by
    intro v
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ballRetraction_mem_closedBall hR v
  have hglobalLip : ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzWith L (fun v => F t (ballRetraction R v)) := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul (fun u v => ?_)
    have hlocal := (hballLip t ht).dist_le_mul
      (ballRetraction R u) (hret_mem u)
      (ballRetraction R v) (hret_mem v)
    have htwo : dist (ballRetraction R u) (ballRetraction R v) ≤
        2 * dist u v := by
      simpa using hret.dist_le_mul u v
    calc
      dist (F t (ballRetraction R u)) (F t (ballRetraction R v)) ≤
          (D : ℝ) * dist (ballRetraction R u) (ballRetraction R v) := hlocal
      _ ≤ (D : ℝ) * (2 * dist u v) :=
        mul_le_mul_of_nonneg_left htwo D.coe_nonneg
      _ = (L : ℝ) * dist u v := by
        simp only [L, NNReal.coe_mul, NNReal.coe_ofNat]
        ring
  have htime : ∀ v : V, ContinuousOn
      (fun t => F t (ballRetraction R v)) (Icc (0 : ℝ) T) := by
    intro v
    exact hF.comp (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => ⟨ht, hret_mem v⟩)
  have hzero_mem : (0 : V) ∈ Metric.closedBall (0 : V) R := by
    rw [Metric.mem_closedBall, dist_self]
    exact hR
  have hzero_cont : ContinuousOn (fun t => F t (0 : V)) (Icc (0 : ℝ) T) := by
    exact hF.comp (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => ⟨ht, hzero_mem⟩)
  obtain ⟨C₀, hC₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hzero_cont
  let A : ℝ := |C₀|
  have hret_zero : ballRetraction R (0 : V) = 0 :=
    ballRetraction_eq_self_of_mem (by simpa using hR)
  have hzero_bound : ∀ t ∈ Icc (0 : ℝ) T,
      ‖F t (ballRetraction R (0 : V))‖ ≤ A := by
    intro t ht
    rw [hret_zero]
    exact (hC₀ t ht).trans (le_abs_self C₀)
  have haff : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      ‖F t (ballRetraction R v)‖ ≤ A + (L : ℝ) * ‖v‖ := by
    intro t ht v
    let G : V → W := fun w => F t (ballRetraction R w)
    have hdist := (hglobalLip t ht).dist_le_mul v 0
    have hdiff_norm : ‖G v - G 0‖ ≤ (L : ℝ) * ‖v‖ := by
      simpa only [G, dist_eq_norm, sub_zero] using hdist
    calc
      ‖F t (ballRetraction R v)‖ = ‖(G v - G 0) + G 0‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖G v - G 0‖ + ‖G 0‖ := norm_add_le _ _
      _ ≤ (L : ℝ) * ‖v‖ + A :=
        add_le_add hdiff_norm (hzero_bound t ht)
      _ = A + (L : ℝ) * ‖v‖ := add_comm _ _
  exact ⟨A, L, abs_nonneg C₀, hglobalLip, htime, haff⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M]

section FiniteNormed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

noncomputable def harmonicMapFlowFiniteDimensionalMass
    (q h : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] SmoothCcTensor q 0 1) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun u v => harmonicMapFlowMass (I := I) (M := M) q h (J u) (J v))
    (fun u₁ u₂ v => by simp only [map_add, harmonicMapFlowMass_add_left])
    (fun a u v => by simp only [map_smul, harmonicMapFlowMass_smul_left, smul_eq_mul])
    (fun u v₁ v₂ => by simp only [map_add, harmonicMapFlowMass_add_right])
    (fun a u v => by
      simp only [map_smul, harmonicMapFlowMass_smul_right, smul_eq_mul])).toContinuousBilinearMap

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M]
  [BoundarylessManifold I M] in
@[simp] theorem harmonicMapFlowFiniteDimensionalMass_apply
    (q h : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] SmoothCcTensor q 0 1) (u v : V) :
    harmonicMapFlowFiniteDimensionalMass (I := I) (M := M) q h J u v =
      harmonicMapFlowMass (I := I) (M := M) q h (J u) (J v) := rfl

noncomputable def harmonicMapFlowFiniteDimensionalForm
    (q h : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] SmoothCcTensor q 0 1) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun u v => harmonicMapFlowWeakForm (I := I) (M := M) q h (J u) (J v))
    (fun u₁ u₂ v => by simp only [map_add, harmonicMapFlowWeak_add_left])
    (fun a u v => by simp only [map_smul, harmonicMapFlowWeak_smul_left, smul_eq_mul])
    (fun u v₁ v₂ => by simp only [map_add, harmonicMapFlowWeak_add_right])
    (fun a u v => by
      simp only [map_smul, harmonicMapFlowWeak_smul_right, smul_eq_mul])).toContinuousBilinearMap

omit [BoundarylessManifold I M] [I.Boundaryless] in
@[simp] theorem harmonicMapFlowFiniteDimensionalForm_apply
    (q h : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] SmoothCcTensor q 0 1) (u v : V) :
    harmonicMapFlowFiniteDimensionalForm (I := I) (M := M) q h J u v =
      harmonicMapFlowWeakForm (I := I) (M := M) q h (J u) (J v) := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem harmonicMapFlowFiniteDimensionalMass_continuousOn
    (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} (hK : IsCompact K)
    (hcont : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)), ContinuousOn
      (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
      (K ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (J : V →ₗ[ℝ] SmoothCcTensor q 0 1) :
    ContinuousOn (fun t => harmonicMapFlowFiniteDimensionalMass (I := I) (M := M) q (g t) J) K := by
  rw [continuousOn_clm_apply]
  intro u
  rw [continuousOn_clm_apply]
  intro v
  simpa only [harmonicMapFlowFiniteDimensionalMass_apply] using
    harmonicMapFlowMass_time_continuousOn (I := I) (M := M) q g hK hcont (J u) (J v)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M]
  [BoundarylessManifold I M] in
theorem harmonicMapFlowFiniteDimensionalMass_lower
    (q h : SmoothRiemannianMetric I M) (C : ℝ≥0∞)
    (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := I) (M := M) q ≤
      C • riemannianVolumeMeasure (I := I) (M := M) h)
    (J : V →ₗ[ℝ] SmoothCcTensor q 0 1)
    (horth : ∀ u : V,
      harmonicMapFlowMass (I := I) (M := M) q q (J u) (J u) = ‖u‖ ^ 2)
    (u : V) :
    C.toReal⁻¹ * ‖u‖ * ‖u‖ ≤
      harmonicMapFlowFiniteDimensionalMass (I := I) (M := M) q h J u u := by
  have hCr : 0 < C.toReal := ENNReal.toReal_pos hC0 hCtop
  have hrev := harmonicMapFlowMass_self_rev (I := I) (M := M)
    q h C hC0 hCtop hvol (J u)
  rw [horth u] at hrev
  calc
    C.toReal⁻¹ * ‖u‖ * ‖u‖ = C.toReal⁻¹ * ‖u‖ ^ 2 := by ring
    _ ≤ harmonicMapFlowMass (I := I) (M := M) q h (J u) (J u) :=
      (inv_mul_le_iff₀ hCr).2 hrev
    _ = harmonicMapFlowFiniteDimensionalMass (I := I) (M := M) q h J u u := by
      rw [harmonicMapFlowFiniteDimensionalMass_apply]

end FiniteNormed

section FiniteHilbert

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M]
  [BoundarylessManifold I M] in
omit [CompleteSpace V] in
theorem harmonicMapFlowFiniteDimensionalMass_coercive
    (q h : SmoothRiemannianMetric I M) (C : ℝ≥0∞)
    (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := I) (M := M) q ≤
      C • riemannianVolumeMeasure (I := I) (M := M) h)
    (J : V →ₗ[ℝ] SmoothCcTensor q 0 1)
    (horth : ∀ u : V,
      harmonicMapFlowMass (I := I) (M := M) q q (J u) (J u) = ‖u‖ ^ 2) :
    IsCoercive (harmonicMapFlowFiniteDimensionalMass (I := I) (M := M) q h J) := by
  refine ⟨C.toReal⁻¹, inv_pos.mpr (ENNReal.toReal_pos hC0 hCtop), ?_⟩
  exact harmonicMapFlowFiniteDimensionalMass_lower (I := I) (M := M)
    q h C hC0 hCtop hvol J horth

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem harmonicMapFlowFiniteDimensionalSharp_continuousOn
    (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} (hK : IsCompact K)
    (hcont : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)), ContinuousOn
      (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
      (K ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (C : ℝ≥0∞) (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hvol : ∀ t ∈ K, riemannianVolumeMeasure (I := I) (M := M) q ≤
      C • riemannianVolumeMeasure (I := I) (M := M) (g t))
    (J : V →ₗ[ℝ] SmoothCcTensor q 0 1)
    (horth : ∀ u : V,
      harmonicMapFlowMass (I := I) (M := M) q q (J u) (J u) = ‖u‖ ^ 2) :
    Continuous (fun t : K =>
      (harmonicMapFlowFiniteDimensionalMass_coercive (I := I) (M := M) q (g t) C hC0 hCtop
        (hvol t t.2) J horth).sharpCLM) := by
  exact IsCoercive.sharpCLM_cont_sub
    (fun t => harmonicMapFlowFiniteDimensionalMass (I := I) (M := M) q (g t) J)
    (harmonicMapFlowFiniteDimensionalMass_continuousOn (I := I) (M := M) q g hK hcont J)
    (fun t ht =>
      harmonicMapFlowFiniteDimensionalMass_coercive (I := I) (M := M) q (g t) C hC0 hCtop
        (hvol t ht) J horth)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem exists_harmonic_map_flow_finite_dimensional_solution
    (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T)
    (hcont : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)), ContinuousOn
      (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
      (Icc (0 : ℝ) T ×ˢ
        (trivializationAt E (TangentSpace I) x₀).baseSet))
    (C : ℝ≥0∞) (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hvol : ∀ t ∈ Icc (0 : ℝ) T,
      riemannianVolumeMeasure (I := I) (M := M) q ≤
        C • riemannianVolumeMeasure (I := I) (M := M) (g t))
    (J : V →ₗ[ℝ] SmoothCcTensor q 0 1)
    (horth : ∀ u : V,
      harmonicMapFlowMass (I := I) (M := M) q q (J u) (J u) = ‖u‖ ^ 2)
    (resid : ℝ → V → (V →L[ℝ] ℝ)) {A : ℝ} {L : ℝ≥0} (hA : 0 ≤ A)
    (hlip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (resid t))
    (hres_cont : ∀ v : V,
      ContinuousOn (fun t => resid t v) (Icc (0 : ℝ) T))
    (haff : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      ‖resid t v‖ ≤ A + (L : ℝ) * ‖v‖)
    (v₀ : V) :
    ∃ γ : ℝ → V, γ 0 = v₀ ∧ ContinuousOn γ (Icc (0 : ℝ) T) ∧
      ∀ t, (ht : t ∈ Ico (0 : ℝ) T) →
        HasDerivWithinAt γ
          ((harmonicMapFlowFiniteDimensionalMass_coercive (I := I) (M := M) q (g t) C hC0 hCtop
              (hvol t ⟨ht.1, le_of_lt ht.2⟩) J horth).sharpCLM
            (resid t (γ t)))
          (Ici (0 : ℝ)) t := by
  have hCr : 0 < C.toReal := ENNReal.toReal_pos hC0 hCtop
  let mass : ℝ → V →L[ℝ] V →L[ℝ] ℝ := fun t =>
    harmonicMapFlowFiniteDimensionalMass (I := I) (M := M) q (g t) J
  have hmass : ContinuousOn mass (Icc (0 : ℝ) T) :=
    harmonicMapFlowFiniteDimensionalMass_continuousOn (I := I) (M := M) q g isCompact_Icc hcont J
  have hcoer : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      C.toReal⁻¹ * ‖v‖ * ‖v‖ ≤ mass t v v := by
    intro t ht v
    exact harmonicMapFlowFiniteDimensionalMass_lower (I := I) (M := M)
      q (g t) C hC0 hCtop (hvol t ht) J horth v
  simpa only [mass] using
    (exists_solution_of_coercive_mass_ode (mass := mass) (resid := resid) hT (inv_pos.mpr hCr)
      hA hmass hcoer hlip hres_cont haff v₀)

end FiniteHilbert

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [BoundarylessManifold I M] in
theorem harmonic_map_flow_spectral_eigenvectors_orthonormal
    (q : SmoothRiemannianMetric I M) :
    Orthonormal ℝ
      (fun i : TensorEigenIdx (I := I) (M := M) q 0 1 =>
        eigenvectorSmooth (I := I) (M := M) q 0 1 i) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [← DifferentialGeometry.Integral.L2.SmoothCcTensor.inner_toL2,
    show SmoothCcTensor.toL2
        (eigenvectorSmooth (I := I) (M := M) q 0 1 i) =
          (eigenvectorSmooth (I := I) (M := M) q 0 1 i :
            TensorL2 0 1 q) from rfl,
    show SmoothCcTensor.toL2
        (eigenvectorSmooth (I := I) (M := M) q 0 1 j) =
          (eigenvectorSmooth (I := I) (M := M) q 0 1 j :
            TensorL2 0 1 q) from rfl,
    eigenvectorSmooth_toL2 (I := I) (M := M) q 0 1 i,
    eigenvectorSmooth_toL2 (I := I) (M := M) q 0 1 j]
  have horth :=
    (tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 1)).orthonormal
  rw [orthonormal_iff_ite] at horth
  simpa only [tensorResolventHilbertEigenbasisSigma_apply] using horth i j

noncomputable def harmonicMapFlowSpectralInclusion
    (q : SmoothRiemannianMetric I M)
    (S : Finset (TensorEigenIdx (I := I) (M := M) q 0 1)) :
    EuclideanSpace ℝ {i // i ∈ S} →ₗ[ℝ] SmoothCcTensor q 0 1 where
  toFun u := ∑ j : {i // i ∈ S},
    u j • eigenvectorSmooth (I := I) (M := M) q 0 1 j.1
  map_add' u v := by
    simp only [WithLp.ofLp_add, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum, RingHom.id_apply]

omit [BoundarylessManifold I M] in
@[simp] theorem harmonicMapFlowSpectralInclusion_apply
    (q : SmoothRiemannianMetric I M)
    (S : Finset (TensorEigenIdx (I := I) (M := M) q 0 1))
    (u : EuclideanSpace ℝ {i // i ∈ S}) :
    harmonicMapFlowSpectralInclusion (I := I) (M := M) q S u =
      ∑ j : {i // i ∈ S},
        u j • eigenvectorSmooth (I := I) (M := M) q 0 1 j.1 := rfl

omit [BoundarylessManifold I M] in
theorem harmonicMapFlowSpectralInclusion_mass_self_eq_norm_sq
    (q : SmoothRiemannianMetric I M)
    (S : Finset (TensorEigenIdx (I := I) (M := M) q 0 1))
    (u : EuclideanSpace ℝ {i // i ∈ S}) :
    harmonicMapFlowMass (I := I) (M := M) q q
        (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S u)
        (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S u) = ‖u‖ ^ 2 := by
  rw [harmonicMapFlowMass_self]
  change ⟪harmonicMapFlowSpectralInclusion (I := I) (M := M) q S u,
      harmonicMapFlowSpectralInclusion (I := I) (M := M) q S u⟫_ℝ = ‖u‖ ^ 2
  rw [harmonicMapFlowSpectralInclusion_apply]
  have horth : Orthonormal ℝ
      (fun j : {i // i ∈ S} =>
        eigenvectorSmooth (I := I) (M := M) q 0 1 j.1) :=
    (harmonic_map_flow_spectral_eigenvectors_orthonormal (I := I) (M := M) q).comp
      Subtype.val Subtype.val_injective
  rw [horth.inner_sum (fun j => u j) (fun j => u j) Finset.univ]
  simp only [RCLike.conj_to_real]
  rw [EuclideanSpace.norm_sq_eq]
  congr 1
  funext j
  rw [Real.norm_eq_abs, sq_abs]
  ring

omit [BoundarylessManifold I M] in
theorem exists_harmonic_map_flow_spectral_solution
    (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T)
    (hcont : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)), ContinuousOn
      (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
      (Icc (0 : ℝ) T ×ˢ
        (trivializationAt E (TangentSpace I) x₀).baseSet))
    (C : ℝ≥0∞) (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hvol : ∀ t ∈ Icc (0 : ℝ) T,
      riemannianVolumeMeasure (I := I) (M := M) q ≤
        C • riemannianVolumeMeasure (I := I) (M := M) (g t))
    (S : Finset (TensorEigenIdx (I := I) (M := M) q 0 1))
    (resid : ℝ → EuclideanSpace ℝ {i // i ∈ S} →
      (EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ))
    {A : ℝ} {L : ℝ≥0} (hA : 0 ≤ A)
    (hlip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (resid t))
    (hres_cont : ∀ v : EuclideanSpace ℝ {i // i ∈ S},
      ContinuousOn (fun t => resid t v) (Icc (0 : ℝ) T))
    (haff : ∀ t ∈ Icc (0 : ℝ) T,
      ∀ v : EuclideanSpace ℝ {i // i ∈ S},
        ‖resid t v‖ ≤ A + (L : ℝ) * ‖v‖)
    (v₀ : EuclideanSpace ℝ {i // i ∈ S}) :
    ∃ γ : ℝ → EuclideanSpace ℝ {i // i ∈ S},
      γ 0 = v₀ ∧ ContinuousOn γ (Icc (0 : ℝ) T) ∧
        ∀ t, (ht : t ∈ Ico (0 : ℝ) T) →
          HasDerivWithinAt γ
            ((harmonicMapFlowFiniteDimensionalMass_coercive (I := I) (M := M) q (g t) C hC0 hCtop
                (hvol t ⟨ht.1, le_of_lt ht.2⟩)
                (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S)
                (harmonicMapFlowSpectralInclusion_mass_self_eq_norm_sq (I := I) (M := M) q S)).sharpCLM
              (resid t (γ t)))
            (Ici (0 : ℝ)) t := by
  exact exists_harmonic_map_flow_finite_dimensional_solution (I := I) (M := M) q g hT hcont C hC0 hCtop hvol
    (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S)
    (harmonicMapFlowSpectralInclusion_mass_self_eq_norm_sq (I := I) (M := M) q S)
    resid hA hlip hres_cont haff v₀

end DifferentialGeometry.Analysis.Parabolic

end
