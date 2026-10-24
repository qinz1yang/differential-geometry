import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Gradient.QuadraticLowerSemicontinuity
import DifferentialGeometry.Geometry.Metric.Pullback.Localization
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.LocalWeakCompactness
import DifferentialGeometry.Analysis.Sobolev.Manifold.ChartEnergy.WeightedLowerSemicontinuity

section

noncomputable section

open Manifold MeasureTheory Set
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

private theorem mfderiv_comp_linearEquiv
    {V W E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (U : W → M) (L : V ≃L[ℝ] W) (z : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (U ∘ L) z =
      (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E) U (L z)).comp L.toContinuousLinearMap := by
  have hL : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, W) L z := L.differentiableAt.mdifferentiableAt
  by_cases hU : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, E) U (L z)
  · rw [mfderiv_comp z hU hL, mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
    rfl
  · have hc : ¬ MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) (U ∘ L) z := by
      intro h
      have hi : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, V) L.symm (L z) :=
        L.symm.differentiableAt.mdifferentiableAt
      have h' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) (U ∘ L) (L.symm (L z)) :=
        (L.symm_apply_apply z).symm ▸ h
      have heq : ((U ∘ L) ∘ L.symm) = U := by
        funext w
        simp only [Function.comp_apply, L.apply_symm_apply]
      exact hU (heq ▸ h'.comp (L z) hi)
    rw [mfderiv_zero_of_not_mdifferentiableAt hc, mfderiv_zero_of_not_mdifferentiableAt hU]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem sum_metric_mfderiv_plane_isometry
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ j : Fin 2, g.inner (U (Complex.orthonormalBasisOneI.repr.symm x))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E)
        (U ∘ Complex.orthonormalBasisOneI.repr.symm) x (EuclideanSpace.single j 1))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E)
        (U ∘ Complex.orthonormalBasisOneI.repr.symm) x (EuclideanSpace.single j 1))) =
      2 * diskMapEnergyDensity g U (Complex.orthonormalBasisOneI.repr.symm x) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hd := mfderiv_comp_linearEquiv (E := E) U e.toContinuousLinearEquiv x
  have hde (j : Fin 2) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (U ∘ e) x
        (EuclideanSpace.single j 1) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (e x) (e (EuclideanSpace.single j 1)) := by
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E =>
      L (EuclideanSpace.single j 1)) hd
  have h0 : e (EuclideanSpace.single 0 (1 : ℝ)) = (1 : ℂ) := by simp [e]
  have h1 : e (EuclideanSpace.single 1 (1 : ℝ)) = Complex.I := by simp [e]
  change (∑ j : Fin 2, g.inner (U (e x))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (U ∘ e) x
        (EuclideanSpace.single j 1))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (U ∘ e) x
        (EuclideanSpace.single j 1))) = 2 * diskMapEnergyDensity g U (e x)
  simp only [Fin.sum_univ_two, hde, h0, h1, diskMapEnergyDensity, diskMapPartial]
  ring

theorem sum_integral_metric_mfderiv_plane_isometry
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    (hi : ∀ j : Fin 2, IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) =>
      g.inner (U (Complex.orthonormalBasisOneI.repr.symm x))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E)
          (U ∘ Complex.orthonormalBasisOneI.repr.symm) x (EuclideanSpace.single j 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E)
          (U ∘ Complex.orthonormalBasisOneI.repr.symm) x (EuclideanSpace.single j 1)))
        (Metric.ball 0 1)) :
    (∑ j : Fin 2, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      g.inner (U (Complex.orthonormalBasisOneI.repr.symm x))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E)
          (U ∘ Complex.orthonormalBasisOneI.repr.symm) x (EuclideanSpace.single j 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E)
          (U ∘ Complex.orthonormalBasisOneI.repr.symm) x (EuclideanSpace.single j 1))) =
      2 * ∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g U z := by
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [sum_metric_mfderiv_plane_isometry]
  rw [integral_const_mul]
  congr 1
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hset : e ⁻¹' Metric.ball (0 : ℂ) 1 = Metric.ball 0 1 := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, e.norm_map]
  have hchange := e.measurePreserving.setIntegral_preimage_emb
    e.toMeasurableEquiv.measurableEmbedding (diskMapEnergyDensity g U) (Metric.ball (0 : ℂ) 1)
  rw [hset] at hchange
  apply hchange.trans
  apply setIntegral_congr_set
  have hball := (ae_restrict_iff' measurableSet_closedBall).mp ae_disk_interior
  filter_upwards [hball] with z hz
  exact propext ⟨fun h => Metric.ball_subset_closedBall h, hz⟩

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T3Space M]

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [T3Space M] in
private theorem coefficient_pullback_continuous_compact_posSemidef
    {m : ℕ} (Q : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hQ : Continuous Q) (hQc : HasCompactSupport Q)
    (hQpos : ∀ p, LinearMap.IsPosSemidef (Q p).toBilinForm)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
    let B : M → EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun p =>
      CheegerGromovCompactness.pullbackForm (Q p, L.symm.toContinuousLinearMap)
    Continuous B ∧ HasCompactSupport B ∧
      (∀ p y, 0 ≤ B p y y) ∧ ∃ C : ℝ, ∀ p, ‖B p‖ ≤ C := by
  let : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let B : M → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun p =>
    CheegerGromovCompactness.pullbackForm (Q p, L.symm.toContinuousLinearMap)
  have hB : Continuous B :=
    (CheegerGromovCompactness.pullbackForm.contDiff
      (E := EuclideanSpace ℝ (Fin m)) (F := E)).continuous.comp
      (hQ.prodMk (continuous_const (y := L.symm.toContinuousLinearMap)))
  have hBc : HasCompactSupport B := by
    apply hQc.mono
    intro p hp
    by_contra hn
    have hz : Q p = 0 := not_ne_iff.mp hn
    exact hp (by simp only [B, CheegerGromovCompactness.pullbackForm, hz,
      ContinuousLinearMap.bilinearComp_zero])
  exact ⟨hB, hBc, fun p y => (hQpos p).isNonneg.nonneg (L.symm y),
    hB.bounded_above_of_compact_support hBc⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem pullbackForm_fderiv_linearEquiv_self
    {m : ℕ} (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : E →L[ℝ] E →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → E)
    (x w : EuclideanSpace ℝ (Fin 2)) :
    CheegerGromovCompactness.pullbackForm (Q, L.symm.toContinuousLinearMap)
      (fderiv ℝ (L ∘ f) x w) (fderiv ℝ (L ∘ f) x w) =
      Q (fderiv ℝ f x w) (fderiv ℝ f x w) := by
  have hd : fderiv ℝ (L ∘ f) x =
      L.toContinuousLinearMap.comp (fderiv ℝ f x) := L.comp_fderiv
  rw [hd]
  change Q (L.symm (L (fderiv ℝ f x w))) (L.symm (L (fderiv ℝ f x w))) = _
  exact congrArg (fun v : E => Q v v) (L.symm_apply_apply _)

private theorem sum_integral_bilinear_fderiv_eq_of_ae
    {m : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure μ]
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
    {K : ℝ≥0} (hf : LipschitzWith K f)
    (B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (hB : AEStronglyMeasurable B μ) (C : ℝ) (hC : ∀ x, ‖B x‖ ≤ C)
    (r : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hpoint : ∀ᵐ x ∂μ,
      (∑ j : Fin 2, B x (fderiv ℝ f x (EuclideanSpace.single j 1))
        (fderiv ℝ f x (EuclideanSpace.single j 1))) = 2 * r x) :
    (∑ j : Fin 2, ∫ x, B x (fderiv ℝ f x (EuclideanSpace.single j 1))
      (fderiv ℝ f x (EuclideanSpace.single j 1)) ∂μ) = 2 * ∫ x, r x ∂μ := by
  have hjMem (j : Fin 2) : MemLp
      (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) 2 μ := by
    refine MemLp.of_bound
      ((measurable_fderiv ℝ f).apply_continuousLinearMap _).aestronglyMeasurable
      (K : ℝ) (Eventually.of_forall fun x => ?_)
    have h := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single j 1)
    have hle : ‖fderiv ℝ f x (EuclideanSpace.single j 1)‖ ≤ ‖fderiv ℝ f x‖ := by
      simpa only [PiLp.norm_single, norm_one, mul_one] using h
    exact hle.trans (norm_fderiv_le_of_lipschitz ℝ hf)
  have hiInt (j : Fin 2) : Integrable
      (fun x => B x (fderiv ℝ f x (EuclideanSpace.single j 1))
        (fderiv ℝ f x (EuclideanSpace.single j 1))) μ :=
    integrable_bilinear_of_apply_aestronglyMeasurable B
      (fun a b => (hB.apply_continuousLinearMap a).apply_continuousLinearMap b)
      (Eventually.of_forall hC) (hjMem j) (hjMem j)
  exact (integral_finsetSum Finset.univ (fun j _ => hiInt j)).symm.trans
    ((integral_congr_ae hpoint).trans (integral_const_mul (2 : ℝ) r))

private theorem half_mul_le_of_le_two_mul {a b : ℝ} (h : a ≤ 2 * b) :
    (1 / 2 : ℝ) * a ≤ b := by
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] using hh

omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_weighted_chart_energy_le_liminf_of_cutoffs
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞)
    (χ ρ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχsupport : tsupport χ ⊆ Φ.target)
    (hρsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρnonneg : ∀ p, 0 ≤ ρ p)
    (hρ : tsupport ρ ⊆ interior {p | χ p = 1} ∩ Φ.target)
    (u : ℕ → C(closedDisk, M)) (v : ℂ → M) {A : ℝ}
    (hLip : ∀ n, ∃ C : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u n z) (u n w) ≤ (C : ℝ≥0∞) * edist z w)
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z)))
    (henergy : ∀ n, (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u n)) z) ≤ A) :
    let P : M → EuclideanSpace ℝ (Fin m) := fun p => L (χ p • Φ.symm p)
    let B : M → EuclideanSpace ℝ (Fin m) →L[ℝ]
          EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun p =>
        (ρ p • pullbackMetricCoefficients g Φ (Φ.symm p)).bilinearComp
          L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ hv : ∀ i : Fin m,
          DeGiorgi.MemW1pWitness 2 (fun x => P (v (e x)) i) (ball 0 1),
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball 0 1,
          B (v (e x)) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ≤
          liminf (fun n => ∫ z in closedBall (0 : ℂ) 1,
            ρ (diskExtension (u n) z) * diskMapEnergyDensity g (diskExtension (u n)) z)
            atTop := by
  classical
  let : FiniteDimensional ℝ E := L.symm.toLinearEquiv.finiteDimensional
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let U (n : ℕ) : ℂ → M := diskExtension (u n)
  let uE : ℕ → EuclideanSpace ℝ (Fin 2) → M := fun n x => U n (e x)
  let vE : EuclideanSpace ℝ (Fin 2) → M := fun x => v (e x)
  have hball : e ⁻¹' Metric.ball (0 : ℂ) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, e.norm_map]
  have hLipE : ∀ n, ∃ C : ℝ≥0, ∀ x y : EuclideanSpace ℝ (Fin 2),
      riemannianEDistOf g (uE n x) (uE n y) ≤ (C : ℝ≥0∞) * edist x y := by
    intro n
    obtain ⟨C, hC⟩ := hLip n
    refine ⟨C, fun x y => ?_⟩
    simpa only [uE, U, e.isometry.edist_eq] using
      diskExtension_riemannian_lipschitz g hC (e x) (e y)
  have haeE : ∀ᵐ x ∂volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      Tendsto (fun n => uE n x) atTop (𝓝 (vE x)) := by
    have he := e.measurePreserving.restrict_preimage
      (s := Metric.ball (0 : ℂ) 1) measurableSet_ball
    rw [hball] at he
    simpa only [uE, vE, U] using he.quasiMeasurePreserving.ae hae
  have hdir (n : ℕ) :
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        diskMapEnergyDensity g (U n) (e x)) =
      ∫ z in Metric.ball (0 : ℂ) 1, diskMapEnergyDensity g (U n) z := by
    have hchange := e.measurePreserving.setIntegral_preimage_emb
      e.toHomeomorph.measurableEmbedding (fun z => diskMapEnergyDensity g (U n) z)
      (Metric.ball (0 : ℂ) 1)
    rw [hball] at hchange
    exact hchange
  have hdirE (n : ℕ) :
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        dirichletEnergyDensity g (uE n) x) =
      ∫ z in Metric.ball (0 : ℂ) 1, diskMapEnergyDensity g (U n) z := by
    calc
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          dirichletEnergyDensity g (uE n) x) =
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            diskMapEnergyDensity g (U n) (e x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact DifferentialGeometry.Analysis.dirichletEnergyDensity_comp_orthonormalBasis g (U n) x
      _ = ∫ z in Metric.ball (0 : ℂ) 1, diskMapEnergyDensity g (U n) z := hdir n
  have hInt : ∀ n : ℕ, IntegrableOn (diskMapEnergyDensity g (U n))
      (Metric.closedBall (0 : ℂ) 1) := fun n => by
    obtain ⟨C, hC⟩ := hLip n
    exact integrable_diskMapEnergyDensity g hC
  have hnonneg (n : ℕ) (z : ℂ) : 0 ≤ diskMapEnergyDensity g (U n) z :=
    div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
      (metric_inner_self_nonneg g _ _)) (by norm_num)
  have hraw (n : ℕ) : (∫ z in Metric.ball (0 : ℂ) 1,
      diskMapEnergyDensity g (U n) z) ≤ A := by
    exact (setIntegral_mono_set (hInt n)
      (Eventually.of_forall fun z => hnonneg n z)
      (Eventually.of_forall Metric.ball_subset_closedBall)).trans (henergy n)
  have henergyE : ∀ n, (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      dirichletEnergyDensity g (uE n) x) ≤ A := fun n =>
    (hdirE n).trans_le (hraw n)
  obtain ⟨hv, hbound⟩ :=
    DifferentialGeometry.Analysis.exists_weighted_chart_energy_le_liminf
      (g := g) (L := L) (Φ := Φ) (χ := χ) (ρ := ρ)
      hχ hχc hχsupport hρsmooth hρc hρnonneg hρ
      (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) isOpen_ball
      measure_ball_ne_top uE vE hLipE haeE henergyE
  have hweighted (n : ℕ) :
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ρ (uE n x) * dirichletEnergyDensity g (uE n) x) =
      ∫ z in Metric.closedBall (0 : ℂ) 1,
        ρ (U n z) * diskMapEnergyDensity g (U n) z := by
    have hchange := e.measurePreserving.setIntegral_preimage_emb
      e.toHomeomorph.measurableEmbedding
      (fun z => ρ (U n z) * diskMapEnergyDensity g (U n) z) (Metric.ball (0 : ℂ) 1)
    rw [hball] at hchange
    have hrestrict : (volume.restrict (Metric.closedBall (0 : ℂ) 1)).restrict
        (Metric.ball (0 : ℂ) 1) = volume.restrict (Metric.closedBall (0 : ℂ) 1) :=
      Measure.restrict_eq_self_of_ae_mem ae_disk_interior
    rw [Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.mpr Metric.ball_subset_closedBall] at hrestrict
    calc
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ρ (uE n x) * dirichletEnergyDensity g (uE n) x) =
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ρ (U n (e x)) * diskMapEnergyDensity g (U n) (e x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [DifferentialGeometry.Analysis.dirichletEnergyDensity_comp_orthonormalBasis g (U n) x]
      _ = ∫ z in Metric.ball (0 : ℂ) 1,
            ρ (U n z) * diskMapEnergyDensity g (U n) z := hchange
      _ = ∫ z in Metric.closedBall (0 : ℂ) 1,
            ρ (U n z) * diskMapEnergyDensity g (U n) z := by
        exact congrArg (fun ν : Measure ℂ => ∫ z,
          ρ (U n z) * diskMapEnergyDensity g (U n) z ∂ν) hrestrict
  refine ⟨hv, ?_⟩
  simpa only [hweighted] using hbound
omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_weighted_chart_energy_le_liminf
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (center : M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (u : ℕ → C(closedDisk, M)) (v : ℂ → M) {A : ℝ}
    (hLip : ∀ n, ∃ C : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u n z) (u n w) ≤ (C : ℝ≥0∞) * edist z w)
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z)))
    (henergy : ∀ n, (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u n)) z) ≤ A) :
    let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞ :=
      (extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ center).symm
    ∃ χ ρ : SmoothBumpFunction 𝓘(ℝ, E) center,
      tsupport (ρ : M → ℝ) ⊆ interior {p | χ p = 1} ∩ Φ.target ∧
      ρ center = 1 ∧ (∀ p, 0 ≤ ρ p ∧ ρ p ≤ 1) ∧
      let P : M → EuclideanSpace ℝ (Fin m) := fun p => L (χ p • Φ.symm p)
      let B : M → EuclideanSpace ℝ (Fin m) →L[ℝ]
          EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun p =>
        (ρ p • pullbackMetricCoefficients g Φ (Φ.symm p)).bilinearComp
          L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
      let e := Complex.orthonormalBasisOneI.repr.symm
      ∃ hv : ∀ i : Fin m,
          DeGiorgi.MemW1pWitness 2 (fun x => P (v (e x)) i) (ball 0 1),
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball 0 1,
          B (v (e x)) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ≤
          liminf (fun n => ∫ z in closedBall (0 : ℂ) 1,
            ρ (diskExtension (u n) z) * diskMapEnergyDensity g (diskExtension (u n)) z)
            atTop := by
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞ :=
    (extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ center).symm
  obtain ⟨χ, ρ, hρ, hρcenter, hρrange, _⟩ :=
    exists_nested_chart_cutoffs_pullback_metric_coefficients g center
  have htarget : Φ.target = (chartAt E center).source := by
    change (extChartAt 𝓘(ℝ, E) center).source = _
    exact extChartAt_source 𝓘(ℝ, E) center
  have hχsupport : tsupport (χ : M → ℝ) ⊆ Φ.target := by
    rw [htarget]
    exact χ.tsupport_subset_chartAt_source
  refine ⟨χ, ρ, hρ, hρcenter, hρrange, ?_⟩
  exact exists_weighted_chart_energy_le_liminf_of_cutoffs g L Φ χ ρ
    χ.contMDiff χ.hasCompactSupport hχsupport ρ.contMDiff ρ.hasCompactSupport
    (fun p => (hρrange p).1) hρ u v hLip hae henergy

end DifferentialGeometry.Geometry

end

end
