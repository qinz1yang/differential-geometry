import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative
import DifferentialGeometry.Analysis.Integration.Lp.BoundedComposition
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.SmoothHolderBound
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Gradient.QuadraticLowerSemicontinuity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.LipschitzWitness
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.WeakLimit
import DifferentialGeometry.Geometry.Metric.DirichletEnergy.Composition
import DifferentialGeometry.Geometry.Metric.Pullback.Localization
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.Lipschitz

section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

namespace DifferentialGeometry.Geometry

def dirichletEnergyDensity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (u : EuclideanSpace ℝ (Fin 2) → M) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (g.inner (u x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) u x
        (EuclideanSpace.single 0 1))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) u x
        (EuclideanSpace.single 0 1)) +
    g.inner (u x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) u x
        (EuclideanSpace.single 1 1))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) u x
        (EuclideanSpace.single 1 1))) / 2

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Analysis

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

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T3Space M] in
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

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M] in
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

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T3Space M] in
private theorem dirichletEnergyDensity_nonneg
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : EuclideanSpace ℝ (Fin 2) → M)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ dirichletEnergyDensity g u x := by
  unfold dirichletEnergyDensity
  exact div_nonneg
    (add_nonneg (metric_inner_self_nonneg g (u x) _) (metric_inner_self_nonneg g (u x) _))
    (by norm_num)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T3Space M] in
theorem dirichletEnergyDensity_comp_orthonormalBasis
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    (x : EuclideanSpace ℝ (Fin 2)) :
    dirichletEnergyDensity g (fun y : EuclideanSpace ℝ (Fin 2) =>
      U (Complex.orthonormalBasisOneI.repr.symm y)) x =
      diskMapEnergyDensity g U (Complex.orthonormalBasisOneI.repr.symm x) := by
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
  change (g.inner (U (e x))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (U ∘ e) x
        (EuclideanSpace.single 0 1))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (U ∘ e) x
        (EuclideanSpace.single 0 1)) +
    g.inner (U (e x))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (U ∘ e) x
        (EuclideanSpace.single 1 1))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (U ∘ e) x
        (EuclideanSpace.single 1 1))) / 2 =
    diskMapEnergyDensity g U (e x)
  rw [hde 0, hde 1, h0, h1]
  unfold diskMapEnergyDensity diskMapPartial
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private theorem dirichletEnergyDensity_le_of_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : EuclideanSpace ℝ (Fin 2) → M}
    {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (x : EuclideanSpace ℝ (Fin 2)) : dirichletEnergyDensity g u x ≤ (C : ℝ) ^ 2 := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let U : ℂ → M := fun z => u (e.symm z)
  have hU : ∀ z w, riemannianEDistOf g (U z) (U w) ≤ (C : ℝ≥0∞) * edist z w := by
    intro z w
    simpa only [U, e.symm.isometry.edist_eq] using hu (e.symm z) (e.symm w)
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) => U (e y)) = u := by
    funext y
    exact congrArg u (e.symm_apply_apply y)
  rw [show dirichletEnergyDensity g u x =
      dirichletEnergyDensity g (fun y : EuclideanSpace ℝ (Fin 2) => U (e y)) x by rw [hfun]]
  rw [dirichletEnergyDensity_comp_orthonormalBasis g U x]
  exact diskMapEnergyDensity_le_of_lipschitz g hU (e x)

omit [NeZero (Module.finrank ℝ E)] in
private theorem measurable_dirichletEnergyDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : EuclideanSpace ℝ (Fin 2) → M}
    {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y) :
    Measurable (dirichletEnergyDensity g u) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let U : ℂ → M := fun z => u (e.symm z)
  have hU : ∀ z w, riemannianEDistOf g (U z) (U w) ≤ (C : ℝ≥0∞) * edist z w := by
    intro z w
    simpa only [U, e.symm.isometry.edist_eq] using hu (e.symm z) (e.symm w)
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) =>
      diskMapEnergyDensity g U (e x)) = dirichletEnergyDensity g u := by
    funext x
    rw [← dirichletEnergyDensity_comp_orthonormalBasis g U x]
    exact congrArg (fun w => dirichletEnergyDensity g w x)
      (by funext y; exact congrArg u (e.symm_apply_apply y))
  rw [← hfun]
  exact (measurable_diskMapEnergyDensity g (continuous_of_riemannian_lipschitz g hU)).comp
    e.continuous.measurable

omit [NeZero (Module.finrank ℝ E)] in
private theorem integrableOn_dirichletEnergyDensity_of_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : EuclideanSpace ℝ (Fin 2) → M}
    {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (S : Set (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure (volume.restrict S)] :
    IntegrableOn (dirichletEnergyDensity g u) S := by
  apply Integrable.mono' (integrable_const ((C : ℝ) ^ 2))
    (measurable_dirichletEnergyDensity g hu).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (dirichletEnergyDensity_nonneg g u x)]
  exact dirichletEnergyDensity_le_of_lipschitz g hu x

private theorem norm_sq_le_two_mul_norm_single_zero_sq_add_single_one_sq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] F) :
    ‖A‖ ^ 2 ≤ 2 * (‖A (EuclideanSpace.single 0 1)‖ ^ 2 +
      ‖A (EuclideanSpace.single 1 1)‖ ^ 2) := by
  have hA : ‖A‖ ≤ ‖A (EuclideanSpace.single 0 1)‖ +
      ‖A (EuclideanSpace.single 1 1)‖ := by
    refine A.opNorm_le_bound (by positivity) fun z => ?_
    have hz : z = z 0 • (EuclideanSpace.single 0 1) +
        z 1 • (EuclideanSpace.single 1 1) := by
      ext i
      fin_cases i <;> simp
    have hAz := congrArg A hz
    simp only [map_add, map_smul] at hAz
    calc
      ‖A z‖ ≤ |z 0| * ‖A (EuclideanSpace.single 0 1)‖ +
          |z 1| * ‖A (EuclideanSpace.single 1 1)‖ := by
        rw [hAz]
        simpa only [norm_smul, Real.norm_eq_abs] using
          norm_add_le (z 0 • A (EuclideanSpace.single 0 1))
            (z 1 • A (EuclideanSpace.single 1 1))
      _ ≤ ‖z‖ * ‖A (EuclideanSpace.single 0 1)‖ +
          ‖z‖ * ‖A (EuclideanSpace.single 1 1)‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le z 0) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le z 1) (norm_nonneg _))
      _ = (‖A (EuclideanSpace.single 0 1)‖ +
          ‖A (EuclideanSpace.single 1 1)‖) * ‖z‖ := by ring
  have hsq := mul_self_le_mul_self (norm_nonneg A) hA
  nlinarith [sq_nonneg (‖A (EuclideanSpace.single 0 1)‖ -
    ‖A (EuclideanSpace.single 1 1)‖)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T3Space M] in
private theorem norm_fderiv_comp_sq_le_dirichletEnergyDensity
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F} {C : ℝ≥0}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    (hC : ∀ p (v : TangentSpace 𝓘(ℝ, E) p),
      ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ p v : F)‖ ≤ C * Real.sqrt (g.inner p v v))
    {u : EuclideanSpace ℝ (Fin 2) → M} {z : EuclideanSpace ℝ (Fin 2)}
    (hu : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) u z) :
    ‖fderiv ℝ (Φ ∘ u) z‖ ^ 2 ≤ 4 * (C : ℝ) ^ 2 * dirichletEnergyDensity g u z := by
  have hchain : fderiv ℝ (Φ ∘ u) z =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ (u z)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) u z) := by
    have h := mfderiv_comp z (hΦ.mdifferentiableAt one_ne_zero) hu
    rw [mfderiv_eq_fderiv] at h
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (u z))
      (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using! hv
  have hdir (v : EuclideanSpace ℝ (Fin 2)) :
      ‖fderiv ℝ (Φ ∘ u) z v‖ ^ 2 ≤
        (C : ℝ) ^ 2 * g.inner (u z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) u z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) u z v) := by
    rw [hchain]
    change ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ (u z))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) u z v)‖ ^ 2 ≤ _
    have h := hC (u z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) u z v)
    have hs := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg C.coe_nonneg (Real.sqrt_nonneg _))).mpr h
    simpa only [mul_pow, Real.sq_sqrt (metric_inner_self_nonneg g (u z) _)] using hs
  have hnorm := norm_sq_le_two_mul_norm_single_zero_sq_add_single_one_sq
    (fderiv ℝ (Φ ∘ u) z)
  have h0 := hdir (EuclideanSpace.single 0 1)
  have h1 := hdir (EuclideanSpace.single 1 1)
  unfold dirichletEnergyDensity
  nlinarith

omit [NeZero (Module.finrank ℝ E)] in
private theorem integral_norm_fderiv_comp_sq_le_dirichletEnergyDensity
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F} {C : ℝ≥0}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    (hC : ∀ p (v : TangentSpace 𝓘(ℝ, E) p),
      ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ p v : F)‖ ≤ C * Real.sqrt (g.inner p v v))
    {u : EuclideanSpace ℝ (Fin 2) → M} {K : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (K : ℝ≥0∞) * edist x y)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : volume S ≠ ⊤) :
    ∫ z in S, ‖fderiv ℝ (Φ ∘ u) z‖ ^ 2 ≤
      4 * (C : ℝ) ^ 2 * ∫ z in S, dirichletEnergyDensity g u z := by
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS
  have hdensity : IntegrableOn (dirichletEnergyDensity g u) S :=
    integrableOn_dirichletEnergyDensity_of_lipschitz g hu S
  have hpoint : ∀ᵐ z ∂volume.restrict S,
      ‖fderiv ℝ (Φ ∘ u) z‖ ^ 2 ≤ 4 * (C : ℝ) ^ 2 * dirichletEnergyDensity g u z := by
    filter_upwards [ae_restrict_of_ae (s := S)
      (ae_mdifferentiableAt_of_metric_lipschitz (μ := volume) g hu)] with z hz
    exact norm_fderiv_comp_sq_le_dirichletEnergyDensity g hΦ hC hz
  have hInt : IntegrableOn (fun z => ‖fderiv ℝ (Φ ∘ u) z‖ ^ 2) S := by
    apply (hdensity.const_mul (4 * (C : ℝ) ^ 2)).mono'
      ((measurable_fderiv ℝ (Φ ∘ u)).norm.pow_const 2).aestronglyMeasurable
    filter_upwards [hpoint] with z hz
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hz
  simpa only [integral_const_mul] using
    integral_mono_ae hInt (hdensity.const_mul (4 * (C : ℝ) ^ 2)) hpoint


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T3Space M] in
private theorem sum_metric_mfderiv_plane
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (u : EuclideanSpace ℝ (Fin 2) → M) (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ j : Fin 2, g.inner (u x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) u x
        (EuclideanSpace.single j 1))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) u x
        (EuclideanSpace.single j 1))) =
      2 * dirichletEnergyDensity g u x := by
  unfold dirichletEnergyDensity
  rw [Fin.sum_univ_two]
  ring

omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_weighted_chart_energy_le_liminf
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞)
    (χ ρ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχsupport : tsupport χ ⊆ Φ.target)
    (hρsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρnonneg : ∀ p, 0 ≤ ρ p)
    (hρ : tsupport ρ ⊆ interior {p | χ p = 1} ∩ Φ.target)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (_hΩ : IsOpen Ω) (hvol : volume Ω ≠ ⊤)
    (u : ℕ → EuclideanSpace ℝ (Fin 2) → M) (v : EuclideanSpace ℝ (Fin 2) → M) {A : ℝ}
    (hLip : ∀ n, ∃ C : ℝ≥0, ∀ x y : EuclideanSpace ℝ (Fin 2),
      riemannianEDistOf g (u n x) (u n y) ≤ (C : ℝ≥0∞) * edist x y)
    (hae : ∀ᵐ z ∂volume.restrict Ω, Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (henergy : ∀ n, (∫ z in Ω, dirichletEnergyDensity g (u n) z) ≤ A) :
    let P : M → EuclideanSpace ℝ (Fin m) := fun p => L (χ p • Φ.symm p)
    let B : M → EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun p =>
      (ρ p • pullbackMetricCoefficients g Φ (Φ.symm p)).bilinearComp
        L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
    ∃ hv : ∀ i : Fin m,
        DeGiorgi.MemW1pWitness 2 (fun x : EuclideanSpace ℝ (Fin 2) => P (v x) i) Ω,
      (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in Ω,
        B (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ≤
        liminf (fun n => ∫ z in Ω,
          ρ (u n z) * dirichletEnergyDensity g (u n) z) atTop := by
  classical
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hvol
  let Fchart : M → E := fun p => χ p • Φ.symm p
  let P : M → EuclideanSpace ℝ (Fin m) := fun p => L (Fchart p)
  let Q : M → E →L[ℝ] E →L[ℝ] ℝ :=
    fun p => ρ p • pullbackMetricCoefficients g Φ (Φ.symm p)
  let B : M → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun p =>
    CheegerGromovCompactness.pullbackForm (Q p, L.symm.toContinuousLinearMap)
  have hFchart : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Fchart := by
    refine contMDiff_of_tsupport fun p hp => ?_
    have hpTarget : p ∈ Φ.target :=
      hχsupport (tsupport_smul_subset_left χ (fun p => Φ.symm p) hp)
    exact hχ.contMDiffAt.smul
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hpTarget))
  have hFchartc : HasCompactSupport Fchart :=
    hχc.mono (Function.support_smul_subset_left χ (fun p => Φ.symm p))
  have hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 P :=
    L.toContinuousLinearMap.contMDiff.comp (hFchart.of_le (by simp))
  have hPc : HasCompactSupport P := hFchartc.comp_left L.map_zero
  obtain ⟨KP, hKP, hPbound⟩ :=
    exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport g hP hPc
  obtain ⟨D, hD⟩ := hP.continuous.bounded_above_of_compact_support hPc
  let D' : ℝ := max D 0
  have hD'0 : 0 ≤ D' := le_max_right _ _
  have hD' : ∀ p, ‖P p‖ ≤ D' := fun p => (hD p).trans (le_max_left _ _)
  have hQOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun p => pullbackMetricCoefficients g Φ (Φ.symm p)) Φ.target :=
    (contDiffOn_pullback_metric_coefficients g Φ.open_source
      Φ.contMDiffOn_toFun).contMDiffOn.comp Φ.contMDiffOn_invFun
        (fun p hp => Φ.toOpenPartialHomeomorph.map_target hp)
  have hQ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ Q := by
    refine contMDiff_of_tsupport fun p hp => ?_
    have hpTarget : p ∈ Φ.target :=
      (hρ (tsupport_smul_subset_left ρ
        (fun p => pullbackMetricCoefficients g Φ (Φ.symm p)) hp)).2
    exact hρsmooth.contMDiffAt.smul (hQOn.contMDiffAt (Φ.open_target.mem_nhds hpTarget))
  have hQc : HasCompactSupport Q := hρc.mono (Function.support_smul_subset_left ρ
    (fun p => pullbackMetricCoefficients g Φ (Φ.symm p)))
  have hQpos (p : M) : LinearMap.IsPosSemidef (Q p).toBilinForm := by
    have hp := pullbackMetricCoefficients_isPosSemidef g Φ (Φ.symm p)
    refine ⟨⟨fun v w => ?_⟩, ⟨fun v => ?_⟩⟩
    · change ρ p * pullbackMetricCoefficients g Φ (Φ.symm p) v w =
        ρ p * pullbackMetricCoefficients g Φ (Φ.symm p) w v
      exact congrArg (fun r : ℝ => ρ p * r) (hp.isSymm.eq v w)
    · change 0 ≤ ρ p * pullbackMetricCoefficients g Φ (Φ.symm p) v v
      exact mul_nonneg (hρnonneg p) (hp.isNonneg.nonneg v)
  obtain ⟨hBcont, hBcompact, hBpos, CB, hCB⟩ :=
    coefficient_pullback_continuous_compact_posSemidef Q hQ.continuous hQc hQpos L
  have hBpos' : ∀ p y, 0 ≤ B p y y := by
    simpa only [B] using hBpos
  have hCB' : ∀ p, ‖B p‖ ≤ CB := by
    simpa only [B] using hCB
  choose C hC using hLip
  let F : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) :=
    fun n x => P (u n x)
  let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) := fun x => P (v x)
  have hproj (i : Fin m) : LipschitzWith 1
      (fun x : EuclideanSpace ℝ (Fin m) => x i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [one_mul, NNReal.coe_one, dist_eq_norm, PiLp.sub_apply] using
      PiLp.norm_apply_le (x - y) i
  have hcoordLip (n : ℕ) (i : Fin m) :
      LipschitzWith (KP * C n) (fun x : EuclideanSpace ℝ (Fin 2) => F n x i) := by
    intro x y
    have hp := hproj i (P (u n x)) (P (u n y))
    rw [ENNReal.coe_one, one_mul] at hp
    refine hp.trans ((hPbound _ _).trans ?_)
    simpa only [ENNReal.coe_mul, mul_assoc] using
      mul_le_mul_right (hC n x y) (KP : ℝ≥0∞)
  have hFLip (n : ℕ) : LipschitzWith
      (Fintype.card (Fin m) * (KP * C n)) (F n) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hsum : dist (F n x) (F n y) ≤
        ∑ i : Fin m, dist (F n x i) (F n y i) := by
      rw [dist_eq_norm]
      calc
        ‖F n x - F n y‖ ≤ ∑ i : Fin m, ‖(F n x - F n y) i‖ :=
          DifferentialGeometry.Analysis.Sobolev.EuclideanMorrey.euclidean_norm_le_sum_norms
            (d := m) (F n x - F n y)
        _ = ∑ i : Fin m, dist (F n x i) (F n y i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [PiLp.sub_apply, dist_eq_norm, Real.norm_eq_abs]
    calc
      dist (F n x) (F n y) ≤ ∑ i : Fin m, dist (F n x i) (F n y i) := hsum
      _ ≤ ∑ _i : Fin m, (KP * C n : ℝ) * dist x y :=
        Finset.sum_le_sum fun i _ => (hcoordLip n i).dist_le_mul x y
      _ = (Fintype.card (Fin m) : ℝ) * (KP * C n : ℝ) * dist x y := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hFmem (n : ℕ) : MemLp (F n) 2 (volume.restrict Ω) := by
    apply MemLp.of_bound (hFLip n).continuous.aestronglyMeasurable D'
    filter_upwards with x
    exact hD' (u n x)
  have hcoordMem (n : ℕ) (i : Fin m) :
      MemLp (fun x => F n x i) 2 (volume.restrict Ω) :=
    (hFmem n).eval_piLp i
  have hcoordDerMem (n : ℕ) (i : Fin m) :
      MemLp (fderiv ℝ (fun x => F n x i)) 2 (volume.restrict Ω) := by
    apply MemLp.of_bound ((measurable_fderiv ℝ (fun x => F n x i)).aestronglyMeasurable)
      (KP * C n : ℝ)
    filter_upwards with x
    exact norm_fderiv_le_of_lipschitz ℝ (hcoordLip n i)
  choose hs hrep hnorm using fun n i =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_memW1pWitness_fderiv_of_lipschitz
      (hcoordLip n i) (hcoordMem n i) (hcoordDerMem n i)
  have hPi (i : Fin m) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun p => P p i) :=
    (EuclideanSpace.proj i).contMDiff.comp hP
  have hPic (i : Fin m) : HasCompactSupport (fun p => P p i) := by
    apply hPc.mono
    intro p hp hzero
    exact hp (by simp [hzero])
  choose Ci hCi using fun i =>
    exists_metric_mfderiv_bound_of_hasCompactSupport g (hPi i) (hPic i)
  have hcoordEnergy (n : ℕ) (i : Fin m) :
      (∫ x in Ω, ‖fderiv ℝ (fun x => F n x i) x‖ ^ 2) ≤
        4 * (Ci i : ℝ) ^ 2 * A := by
    have h := integral_norm_fderiv_comp_sq_le_dirichletEnergyDensity (g := g)
      (Φ := fun p => P p i) (C := Ci i) (hΦ := hPi i) (hC := hCi i)
      (u := u n) (K := C n) (hu := hC n) (S := Ω) hvol
    have h' : (∫ x in Ω, ‖fderiv ℝ (fun x => F n x i) x‖ ^ 2) ≤
        4 * (Ci i : ℝ) ^ 2 * ∫ x in Ω, dirichletEnergyDensity g (u n) x := by
      change (∫ x in Ω, ‖fderiv ℝ (fun x => (P (u n x)) i) x‖ ^ 2) ≤ _
      rw [show (fun x => (P (u n x)) i) =
        (fun p => (P p) i) ∘ u n from rfl]
      exact h
    exact h'.trans (mul_le_mul_of_nonneg_left (henergy n) (by positivity))
  have hgradBound (n : ℕ) (i : Fin m) :
      ‖DeGiorgi.gradLpOfWitness (hs n i)‖ ≤
        Real.sqrt (4 * (Ci i : ℝ) ^ 2 * A) := by
    rw [DeGiorgi.gradLpOfWitness, Lp.norm_toLp, hnorm n i]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (DifferentialGeometry.Analysis.Integration.eLpNorm_two_le_of_integral_norm_sq_le
        (hcoordDerMem n i) (hcoordEnergy n i))).trans_eq
      (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
  have hDcoord (i : Fin m) : ∀ p, ‖P p i‖ ≤ D' := fun p =>
    (PiLp.norm_apply_le (P p) i).trans (hD' p)
  have hVmemconv (i : Fin m) :
      MemLp (fun x => V x i) 2 (volume.restrict Ω) ∧
        Tendsto (fun n => eLpNorm (fun x => F n x i - V x i) 2
          (volume.restrict Ω)) atTop (𝓝 0) := by
    exact MeasureTheory.memLp_and_tendsto_eLpNorm_comp_of_ae_tendsto_of_bounded
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
      (Φ := fun p : M => P p i)
      ((EuclideanSpace.proj i).continuous.comp hP.continuous) (D := D')
      (hD := hDcoord i) (U := u) (v := v)
      (fun n => (hcoordLip n i).continuous.aestronglyMeasurable) hae
  let q : ℕ → ℝ := fun n => ∫ x in Ω, ρ (u n x) * dirichletEnergyDensity g (u n) x
  have hq0 (n : ℕ) : 0 ≤ q n := integral_nonneg fun x =>
    mul_nonneg (hρnonneg _) (dirichletEnergyDensity_nonneg g (u n) x)
  obtain ⟨Cρ, hCρ⟩ := hρsmooth.continuous.bounded_above_of_compact_support hρc
  let Dρ : ℝ := max Cρ 0
  have hDρ0 : 0 ≤ Dρ := le_max_right _ _
  have hρle : ∀ p, ρ p ≤ Dρ := fun p =>
    (le_abs_self (ρ p)).trans ((hCρ p).trans (le_max_left Cρ 0))
  have hqBound (n : ℕ) : q n ≤ Dρ * A := by
    calc
      q n ≤ ∫ x in Ω, Dρ * dirichletEnergyDensity g (u n) x := by
        change (∫ x in Ω, ρ (u n x) * dirichletEnergyDensity g (u n) x) ≤ _
        have hIntρ : IntegrableOn
            (fun x => ρ (u n x) * dirichletEnergyDensity g (u n) x) Ω :=
          (integrableOn_dirichletEnergyDensity_of_lipschitz g (hC n) Ω).bdd_mul
            (hρsmooth.continuous.comp
              (continuous_of_riemannian_lipschitz g (hC n))).aestronglyMeasurable
            (Eventually.of_forall fun x =>
              (hCρ (u n x)).trans (le_max_left Cρ 0))
        exact integral_mono_ae hIntρ
          ((integrableOn_dirichletEnergyDensity_of_lipschitz g (hC n) Ω).const_mul Dρ)
          (by
            filter_upwards with x
            exact mul_le_mul_of_nonneg_right (hρle _)
              (dirichletEnergyDensity_nonneg g (u n) x))
      _ = Dρ * ∫ x in Ω, dirichletEnergyDensity g (u n) x := integral_const_mul _ _
      _ ≤ Dρ * A := mul_le_mul_of_nonneg_left (henergy n) hDρ0
  obtain ⟨τ₀, hτ₀q, hτ₀⟩ := exists_seq_tendsto_liminf
    (isCoboundedUnder_ge_of_eventually_le atTop (Eventually.of_forall hqBound))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall hq0))
  obtain ⟨τ₁, hτ₁, hτmono⟩ := strictMono_subseq_of_tendsto_atTop hτ₀
  let τ := τ₀ ∘ τ₁
  have hτ : StrictMono τ := hτmono
  have hτq : Tendsto (fun n => q (τ n)) atTop (𝓝 (liminf q atTop)) :=
    hτ₀q.comp hτ₁.tendsto_atTop
  obtain ⟨σ, hv, hσ, hvbound, hweak⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_subseq_memW1pWitnesses_of_tendsto_L2_norm_bounded
      (fun i n => fun x => F (τ n) x i) (fun i => fun x => V x i)
      (fun i n => hs (τ n) i) (fun i => (hVmemconv i).1)
      (fun i => Real.sqrt (4 * (Ci i : ℝ) ^ 2 * A)) (fun i n => hgradBound (τ n) i)
      (fun i => (hVmemconv i).2.comp hτ.tendsto_atTop)
  let κ : ℕ → ℕ := τ ∘ σ
  have hκ : StrictMono κ := hτ.comp hσ
  have hqκ : Tendsto (fun n => q (κ n)) atTop (𝓝 (liminf q atTop)) :=
    hτq.comp hσ.tendsto_atTop
  have hBseq (n : ℕ) : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 2) => B (u (κ n) x)) (volume.restrict Ω) :=
    (hBcont.comp ((continuous_of_riemannian_lipschitz g (hC (κ n))).comp
      continuous_id)).aestronglyMeasurable
  have hconvB : ∀ᵐ x ∂volume.restrict Ω,
      Tendsto (fun n => B (u (κ n) x)) atTop (𝓝 (B (v x))) := by
    filter_upwards [hae.mono fun x hx => hx.comp hκ.tendsto_atTop] with x hx
    exact (hBcont.tendsto (v x)).comp hx
  let Bseq : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun n x => B (u (κ n) x)
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) := fun n x => F (κ n) x
  have hls := DifferentialGeometry.Analysis.Sobolev.Euclidean.sum_integral_quadratic_gradient_column_le_liminf_of_tendsto_inner
      (Ω := Ω) f V (fun n i => hs (κ n) i) hv
      (fun n => Fintype.card (Fin m) * (KP * C (κ n)))
      (fun n => hFLip (κ n))
      (fun n i j => Eventually.of_forall fun x => hrep (κ n) i x j) (fun i z => hweak i z)
      Bseq (fun x => B (v x)) hBseq CB (fun n => Eventually.of_forall fun x => hCB' _)
      hconvB (fun n => Eventually.of_forall fun x y => hBpos' _ y)
  have hidentity (n : ℕ) :
      (∑ j : Fin 2, ∫ x in Ω, Bseq n x
        (fderiv ℝ (f n) x (EuclideanSpace.single j 1))
        (fderiv ℝ (f n) x (EuclideanSpace.single j 1))) = 2 * q (κ n) := by
    have hpoint : ∀ᵐ x ∂volume.restrict Ω,
        (∑ j : Fin 2, Bseq n x
          (fderiv ℝ (f n) x (EuclideanSpace.single j 1))
          (fderiv ℝ (f n) x (EuclideanSpace.single j 1))) =
        2 * (ρ (u (κ n) x) * dirichletEnergyDensity g (u (κ n)) x) := by
      filter_upwards [ae_restrict_of_ae (s := Ω)
        (ae_mdifferentiableAt_of_metric_lipschitz (μ := volume) g (hC (κ n)))] with x hx
      have hi (j : Fin 2) :
          Bseq n x (fderiv ℝ (f n) x (EuclideanSpace.single j 1))
            (fderiv ℝ (f n) x (EuclideanSpace.single j 1)) =
          ρ (u (κ n) x) * g.inner (u (κ n) x)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (u (κ n)) x
              (EuclideanSpace.single j 1))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (u (κ n)) x
              (EuclideanSpace.single j 1)) := by
        have hpull := pullbackForm_fderiv_linearEquiv_self L (Q (u (κ n) x))
          (Fchart ∘ (u (κ n))) x (EuclideanSpace.single j 1)
        have hsmul := smul_pullbackMetricCoefficients_fderiv_of_tsupport_subset
          g Φ χ ρ hρ hx (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)
        exact hpull.trans hsmul
      calc
        (∑ j : Fin 2, Bseq n x
          (fderiv ℝ (f n) x (EuclideanSpace.single j 1))
          (fderiv ℝ (f n) x (EuclideanSpace.single j 1))) =
            ∑ j : Fin 2, ρ (u (κ n) x) * g.inner (u (κ n) x)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (u (κ n)) x
                (EuclideanSpace.single j 1))
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (u (κ n)) x
                (EuclideanSpace.single j 1)) :=
          Finset.sum_congr rfl fun j _ => hi j
        _ = ρ (u (κ n) x) * ∑ j : Fin 2, g.inner (u (κ n) x)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (u (κ n)) x
                (EuclideanSpace.single j 1))
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) (u (κ n)) x
                (EuclideanSpace.single j 1)) :=
          (Finset.mul_sum _ _ _).symm
        _ = ρ (u (κ n) x) * (2 * dirichletEnergyDensity g (u (κ n)) x) := by
          rw [sum_metric_mfderiv_plane]
        _ = 2 * (ρ (u (κ n) x) * dirichletEnergyDensity g (u (κ n)) x) := by ring
    have hquad := sum_integral_bilinear_fderiv_eq_of_ae (μ := volume.restrict Ω)
      (f n) (hFLip (κ n)) (Bseq n) (hBseq n) CB (fun x => hCB' _)
      (fun x => ρ (u (κ n) x) * dirichletEnergyDensity g (u (κ n)) x) hpoint
    simpa only [q] using hquad
  have hlim2 : liminf (fun n => 2 * q (κ n)) atTop = 2 * liminf q atTop := by
    simpa only using (hqκ.const_mul 2).liminf_eq
  have hls' : (∑ j : Fin 2, ∫ x in Ω, B (v x)
      (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ≤ 2 * liminf q atTop := by
    rw [← hlim2]
    simpa only [hidentity] using hls
  exact ⟨hv, half_mul_le_of_le_two_mul hls'⟩


end DifferentialGeometry.Analysis

end

end
