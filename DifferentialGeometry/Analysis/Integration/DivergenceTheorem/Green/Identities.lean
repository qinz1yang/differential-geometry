module

public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.GradientFormula
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Divergence.Leibniz

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hh_support : HasCompactSupport h) :
    ∫ x, g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g ⟨_, hh⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, f x * ΔG (I := I) g ⟨_, hh⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  set X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG (I := I) g ⟨_, hh⟩ with hX_def
  have hX_cs : HasCompactSupport X := hasCompactSupport_grad_g (I := I) g ⟨_, hh⟩ hh_support
  have h_ibp := Global.integral_tangentSectionAction_eq_neg_integral_smul_divergence
    (I := I) g hf X hX_cs
  have hLHS_eq : ∀ x : M,
      DirectionalDerivative.tangentSectionAction (I := I) X f x =
        g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g ⟨_, hh⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) := by
    intro x
    let fb : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
    change DirectionalDerivative.tangentSectionAction (I := I) X (⇑fb) x =
      g.inner x ((gradG (I := I) g fb : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g ⟨_, hh⟩ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
    rw [tangentSectionAction_eq_inner_grad_g (I := I) g fb X x]
    change g.inner x (X x) ((gradG (I := I) g fb : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
      g.inner x ((gradG (I := I) g fb : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) (X x)
    exact g.symm x _ _
  have hRHS_eq : ∀ x : M,
      f x * Local.Formula.divergenceG (I := I) g X x = f x * ΔG (I := I) g ⟨_, hh⟩ x := by
    intro x
    rfl
  have hLHS_int : ∫ x, DirectionalDerivative.tangentSectionAction (I := I) X f x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨_, hh⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    integral_congr_ae (Filter.Eventually.of_forall hLHS_eq)
  have hRHS_int : ∫ x, f x * Local.Formula.divergenceG (I := I) g X x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, f x * ΔG (I := I) g ⟨_, hh⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    integral_congr_ae (Filter.Eventually.of_forall hRHS_eq)
  rw [← hLHS_int, h_ibp, hRHS_int]

theorem green_second_identity_of_hasCompactSupport
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hsupp : HasCompactSupport f ∨ HasCompactSupport h) :
    ∫ x, (f x * ΔG (I := I) g ⟨_, hh⟩ x - h x * ΔG (I := I) g ⟨_, hf⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  classical
  let gradF : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    gradG (I := I) g ⟨f, hf⟩
  let gradH : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    gradG (I := I) g ⟨h, hh⟩
  let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    Geometry.Connection.sectionSmul (I := I) f hf gradH
  let Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    Geometry.Connection.sectionSmul (I := I) (-h) hh.neg gradF
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := X + Y
  have hXY_cs : HasCompactSupport X ∧ HasCompactSupport Y := by
    rcases hsupp with hf_cs | hh_cs
    · have hgradF_cs : HasCompactSupport gradF := by
        simpa [gradF] using hasCompactSupport_grad_g (I := I) g ⟨f, hf⟩ hf_cs
      constructor
      · change HasCompactSupport
          (f • (gradH : (x : M) → TangentSpace I x))
        exact hf_cs.smul_right
      · change HasCompactSupport
          ((-h) • (gradF : (x : M) → TangentSpace I x))
        exact hgradF_cs.smul_left
    · have hgradH_cs : HasCompactSupport gradH := by
        simpa [gradH] using hasCompactSupport_grad_g (I := I) g ⟨h, hh⟩ hh_cs
      constructor
      · change HasCompactSupport
          (f • (gradH : (x : M) → TangentSpace I x))
        exact hgradH_cs.smul_left
      · change HasCompactSupport
          ((-h) • (gradF : (x : M) → TangentSpace I x))
        exact hh_cs.neg.smul_right
  have hZ_cs : HasCompactSupport Z := by
    change HasCompactSupport
      ((X : (x : M) → TangentSpace I x) +
        (Y : (x : M) → TangentSpace I x))
    exact hXY_cs.1.add hXY_cs.2
  have hact_f (x : M) :
      DirectionalDerivative.tangentSectionAction (I := I) gradH f x =
        g.inner x (gradH x) (gradF x) := by
    simpa [gradF] using
      tangentSectionAction_eq_inner_grad_g (I := I) g ⟨f, hf⟩ gradH x
  have hact_neg_h (x : M) :
      DirectionalDerivative.tangentSectionAction (I := I) gradF (-h) x =
        -g.inner x (gradF x) (gradH x) := by
    have hhx : MDifferentiableAt I 𝓘(ℝ, ℝ) h x :=
      hh.mdifferentiable (by simp) x
    have hmf :
        mfderiv I 𝓘(ℝ, ℝ) (-h) x = -mfderiv I 𝓘(ℝ, ℝ) h x := by
      exact hhx.hasMFDerivAt.neg.mfderiv
    have hneg :
        DirectionalDerivative.tangentSectionAction (I := I) gradF (-h) x =
          -DirectionalDerivative.tangentSectionAction (I := I) gradF h x := by
      change mfderiv I 𝓘(ℝ, ℝ) (-h) x (gradF x) =
        -(mfderiv I 𝓘(ℝ, ℝ) h x (gradF x))
      rw [hmf]
      rfl
    rw [hneg]
    congr 1
    simpa [gradH] using
      tangentSectionAction_eq_inner_grad_g (I := I) g ⟨h, hh⟩ gradF x
  have hdiv (x : M) :
      Local.Formula.divergenceG (I := I) g Z x =
        f x * ΔG (I := I) g ⟨h, hh⟩ x -
          h x * ΔG (I := I) g ⟨f, hf⟩ x := by
    change Local.Formula.divergenceG (I := I) g (X + Y) x = _
    rw [Global.divergence_g_add (I := I) g X Y x]
    change
      Local.Formula.divergenceG (I := I) g (Geometry.Connection.sectionSmul (I := I) f hf gradH) x +
          Local.Formula.divergenceG (I := I) g (Geometry.Connection.sectionSmul (I := I) (-h) hh.neg gradF) x = _
    rw [Global.divergence_g_smoothSmul (I := I) g f hf gradH x]
    rw [Global.divergence_g_smoothSmul (I := I) g (-h) hh.neg gradF x]
    rw [hact_f x, hact_neg_h x]
    change
      f x * ΔG (I := I) g ⟨h, hh⟩ x + g.inner x (gradH x) (gradF x) +
          (-h x * ΔG (I := I) g ⟨f, hf⟩ x -
            g.inner x (gradF x) (gradH x)) =
        f x * ΔG (I := I) g ⟨h, hh⟩ x -
          h x * ΔG (I := I) g ⟨f, hf⟩ x
    rw [g.symm x (gradH x) (gradF x)]
    ring
  calc
    ∫ x, (f x * ΔG (I := I) g ⟨_, hh⟩ x - h x * ΔG (I := I) g ⟨_, hf⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ x, Local.Formula.divergenceG (I := I) g Z x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      exact integral_congr_ae (Filter.Eventually.of_forall (fun x ↦ (hdiv x).symm))
    _ = 0 := Global.integral_divergence_eq_zero_of_hasCompactSupport (I := I) g Z hZ_cs

theorem green_second_integral_smul_laplacian_sub_eq_zero
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    ∫ x, (f x * ΔG (I := I) g ⟨_, hh⟩ x - h x * ΔG (I := I) g ⟨_, hf⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  exact green_second_identity_of_hasCompactSupport (I := I) g hf hh
    (Or.inl (HasCompactSupport.of_compactSpace f))

theorem expNegWeightedGreen
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f q : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q) :
    ∫ x, Real.exp (-(f x)) * ΔG (I := I) g ⟨_, hq⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, q x *
        ΔG (I := I) g
          ⟨fun x : M => Real.exp (-(f x)),
            Real.contDiff_exp.contMDiff.comp hf.neg⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  let expNeg : M → ℝ := fun x => Real.exp (-(f x))
  have hexp : ContMDiff I 𝓘(ℝ, ℝ) ∞ expNeg := by
    exact Real.contDiff_exp.contMDiff.comp hf.neg
  have hgreen := green_second_integral_smul_laplacian_sub_eq_zero
    (I := I) g (f := expNeg) (h := q) hexp hq
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hΔq_cont : Continuous (ΔG (I := I) g ⟨_, hq⟩) :=
    (Δ_g_contMDiff (I := I) g ⟨_, hq⟩).continuous
  have hΔexp_cont : Continuous (ΔG (I := I) g ⟨_, hexp⟩) :=
    (Δ_g_contMDiff (I := I) g ⟨_, hexp⟩).continuous
  have hexp_cont : Continuous expNeg := hexp.continuous
  have hq_cont : Continuous q := hq.continuous
  have h_int_expΔq :
      Integrable (fun x : M => expNeg x * ΔG (I := I) g ⟨_, hq⟩ x)
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hcont : Continuous (fun x : M => expNeg x * ΔG (I := I) g ⟨_, hq⟩ x) :=
      hexp_cont.mul hΔq_cont
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_int_qΔexp :
      Integrable (fun x : M => q x * ΔG (I := I) g ⟨_, hexp⟩ x)
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hcont : Continuous (fun x : M => q x * ΔG (I := I) g ⟨_, hexp⟩ x) :=
      hq_cont.mul hΔexp_cont
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero :
      ∫ x, expNeg x * ΔG (I := I) g ⟨_, hq⟩ x -
          q x * ΔG (I := I) g ⟨_, hexp⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
    simpa [expNeg] using hgreen
  rw [integral_sub h_int_expΔq h_int_qΔexp] at hzero
  have h_eq :
      ∫ x, expNeg x * ΔG (I := I) g ⟨_, hq⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, q x * ΔG (I := I) g ⟨_, hexp⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    linarith
  simpa [expNeg] using h_eq

theorem expNegLap
    [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    ΔG (I := I) g
        ⟨fun x : M => Real.exp (-(f x)),
          Real.contDiff_exp.contMDiff.comp hf.neg⟩ x =
      Real.exp (-(f x)) *
        (-ΔG (I := I) g ⟨_, hf⟩ x +
          g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)) := by
  classical
  let expNeg : M → ℝ := fun y => Real.exp (-(f y))
  let phi : M → ℝ := fun y => -expNeg y
  have hexp : ContMDiff I 𝓘(ℝ, ℝ) ∞ expNeg := by
    exact Real.contDiff_exp.contMDiff.comp hf.neg
  have hphi : ContMDiff I 𝓘(ℝ, ℝ) ∞ phi := by
    simpa [phi] using hexp.neg
  let expNegMap : C^∞⟮I, M; ℝ⟯ := ⟨expNeg, hexp⟩
  let fMap : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
  have hsection :
      (gradG (I := I) g expNegMap :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) =
        Geometry.Connection.sectionSmul (I := I) phi hphi (gradG (I := I) g fMap) := by
    ext y
    rw [grad_g_apply, Geometry.Connection.sectionSmul_apply, grad_g_apply]
    change gradFun (I := I) g (fun y : M => Real.exp (-(f y))) y =
      phi y • gradFun (I := I) g f y
    dsimp [phi, expNeg]
    exact gradFun_exp_neg (I := I) g (hf.mdifferentiable (by simp) y)
  have hactExp := tangentSectionAction_grad_g_eq_inner
    (I := I) g hexp (gradG (I := I) g fMap) x
  rw [hsection] at hactExp
  have hactPhi :
      DirectionalDerivative.tangentSectionAction (I := I) (gradG (I := I) g fMap) phi x =
        Real.exp (-(f x)) *
          g.inner x ((gradG (I := I) g fMap :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g fMap :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) := by
    have hneg :
        DirectionalDerivative.tangentSectionAction (I := I) (gradG (I := I) g fMap) phi x =
          -DirectionalDerivative.tangentSectionAction (I := I) (gradG (I := I) g fMap) expNeg x := by
      have hmdiff_exp : MDifferentiableAt I 𝓘(ℝ, ℝ) expNeg x :=
        hexp.mdifferentiable (by simp) x
      have hmf :
          mfderiv I 𝓘(ℝ, ℝ) phi x =
            -mfderiv I 𝓘(ℝ, ℝ) expNeg x := by
        dsimp [phi]
        change mfderiv I 𝓘(ℝ, ℝ) (-expNeg) x = -mfderiv I 𝓘(ℝ, ℝ) expNeg x
        exact hmdiff_exp.hasMFDerivAt.neg.mfderiv
      change mfderiv I 𝓘(ℝ, ℝ) phi x
          ((gradG (I := I) g fMap :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
        -(mfderiv I 𝓘(ℝ, ℝ) expNeg x
          ((gradG (I := I) g fMap :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
      rw [hmf]
      rfl
    rw [hneg, hactExp]
    rw [Geometry.Connection.sectionSmul_apply, grad_g_apply]
    dsimp [phi, expNeg]
    simp [smul_eq_mul]
  change Local.Formula.divergenceG (I := I) g
      (gradG (I := I) g expNegMap) x =
    Real.exp (-(f x)) *
      (-Local.Formula.divergenceG (I := I) g (gradG (I := I) g fMap) x +
        g.inner x ((gradG (I := I) g fMap :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g fMap :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
  rw [hsection]
  rw [Global.divergence_g_smoothSmul (I := I) g phi hphi (gradG (I := I) g fMap) x]
  rw [hactPhi]
  simp [phi, expNeg]
  ring

theorem expNegGreen
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f q : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q) :
    ∫ x, Real.exp (-(f x)) * ΔG (I := I) g ⟨_, hq⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, q x *
        (Real.exp (-(f x)) *
          (-ΔG (I := I) g ⟨_, hf⟩ x +
            g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
              ((gradG (I := I) g ⟨_, hf⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [expNegWeightedGreen (I := I) g hf hq]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro x
  change q x *
      ΔG (I := I) g
        ⟨fun x : M => Real.exp (-(f x)),
          Real.contDiff_exp.contMDiff.comp hf.neg⟩ x =
    q x *
      (Real.exp (-(f x)) *
        (-ΔG (I := I) g ⟨_, hf⟩ x +
          g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)))
  rw [expNegLap (I := I) g hf x]

theorem expNegLap_eq_gradSq
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ∫ x, Real.exp (-(f x)) * ΔG (I := I) g ⟨_, hf⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, Real.exp (-(f x)) *
        g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g ⟨_, hf⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  let expNeg : M → ℝ := fun y => Real.exp (-(f y))
  let G : M → ℝ := fun x =>
    g.inner x ((gradG (I := I) g ⟨f, hf⟩ :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
      ((gradG (I := I) g ⟨f, hf⟩ :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
  have hexp : ContMDiff I 𝓘(ℝ, ℝ) ∞ expNeg := by
    simpa only [Function.comp_def] using Real.contDiff_exp.contMDiff.comp hf.neg
  have hfin : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hzero : ∫ x, ΔG (I := I) g ⟨expNeg, hexp⟩ x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 :=
    Global.integral_laplacian_eq_zero_of_hasCompactSupport (I := I) g hexp
      (HasCompactSupport.of_compactSpace expNeg)
  have hpoint : ∀ x : M, ΔG (I := I) g ⟨expNeg, hexp⟩ x =
      -(expNeg x * ΔG (I := I) g ⟨f, hf⟩ x) + expNeg x * G x := by
    intro x
    have h := expNegLap (I := I) g hf x
    simp only [expNeg] at h ⊢
    rw [h]
    simp only [G]
    ring
  have hΔInt : Integrable (fun x => ΔG (I := I) g ⟨expNeg, hexp⟩ x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (Δ_g_contMDiff (I := I) g ⟨expNeg, hexp⟩).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hLInt : Integrable (fun x => expNeg x * ΔG (I := I) g ⟨f, hf⟩ x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (hexp.continuous.mul
      (Δ_g_contMDiff (I := I) g ⟨f, hf⟩).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnegInt : Integrable (fun x => -(expNeg x * ΔG (I := I) g ⟨f, hf⟩ x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := hLInt.neg
  have hsumInt : Integrable (fun x =>
      -(expNeg x * ΔG (I := I) g ⟨f, hf⟩ x) + expNeg x * G x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hΔInt.congr (Filter.Eventually.of_forall hpoint)
  have hRInt : Integrable (fun x => expNeg x * G x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine (hsumInt.add hLInt).congr ?_
    filter_upwards with x
    simp only [Pi.add_apply]
    ring
  have hsum : ∫ x, (-(expNeg x * ΔG (I := I) g ⟨f, hf⟩ x) + expNeg x * G x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
    rw [← hzero]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => (hpoint x).symm))
  rw [integral_add hnegInt hRInt, integral_neg] at hsum
  simp only [expNeg, G] at hsum ⊢
  linarith

theorem expNegIBP
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hlap :
      Integrable (fun x : M =>
        Real.exp (-(f x)) * ΔG (I := I) g ⟨_, hf⟩ x)
        (riemannianVolumeMeasure (I := I) (M := M) g))
    (hgrad :
      Integrable (fun x : M =>
        Real.exp (-(f x)) *
          g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
        (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ∫ x, Real.exp (-(f x)) *
        (ΔG (I := I) g ⟨_, hf⟩ x -
          g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  have hbase := expNegLap_eq_gradSq (I := I) g hf
  have hpoint :
      (fun x : M =>
        Real.exp (-(f x)) *
          (ΔG (I := I) g ⟨_, hf⟩ x -
            g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
              ((gradG (I := I) g ⟨_, hf⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))) =
      fun x : M =>
        Real.exp (-(f x)) * ΔG (I := I) g ⟨_, hf⟩ x -
          Real.exp (-(f x)) *
            g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
              ((gradG (I := I) g ⟨_, hf⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) := by
    funext x
    ring
  rw [hpoint]
  rw [integral_sub hlap hgrad]
  rw [hbase, sub_self]

theorem laplacian_integral_eq_zero
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    ∫ x, ΔG (I := I) g ⟨h, hh⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 :=
  Global.integral_laplacian_eq_zero_of_hasCompactSupport (I := I) g hh
    (HasCompactSupport.of_compactSpace h)



end DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green
