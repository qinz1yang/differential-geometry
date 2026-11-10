module

public import DifferentialGeometry.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.TensorAction.HomBundleLeibniz
public import DifferentialGeometry.Geometry.Metric.OrthonormalFrame.Parseval

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle CovariantDerivative
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

section Raw

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

def rawBundleConnLap
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (s : (x : M) → V x) (x : M) : V x :=
  ∑ i : Fin (Module.finrank ℝ E),
    (cov (covApply cov (smoothOrthoFrame (I := I) g x i) s) x
        (smoothOrthoFrame (I := I) g x i x) -
      cov s x
        ((leviCivitaConnection (I := I) g)
          (smoothOrthoFrame (I := I) g x i) x
          (smoothOrthoFrame (I := I) g x i x)))

omit [T2Space M] [FiniteDimensional ℝ F] in
@[simp] theorem rawBundleConnLap_def
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (s : (x : M) → V x) (x : M) :
    rawBundleConnLap (I := I) g cov s x =
      ∑ i : Fin (Module.finrank ℝ E),
        (cov (covApply cov (smoothOrthoFrame (I := I) g x i) s) x
            (smoothOrthoFrame (I := I) g x i x) -
          cov s x
            ((leviCivitaConnection (I := I) g)
              (smoothOrthoFrame (I := I) g x i) x
              (smoothOrthoFrame (I := I) g x i x))) := rfl

omit [FiniteDimensional ℝ F] in
theorem rawBundleConnLap_congr_of_agree
    [VectorBundle ℝ F V]
    (g : SmoothRiemannianMetric I M) (D C : CovariantDerivative I F V)
    [hD : ContMDiffCovariantDerivative D ∞]
    (hDC : ∀ (σ : (y : M) → V y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) y → D σ y = C σ y)
    {s : (x : M) → V x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% s)) (x : M) :
    rawBundleConnLap g D s x = rawBundleConnLap g C s x := by
  unfold rawBundleConnLap
  apply Finset.sum_congr rfl
  intro i _
  let _ : NeZero (Module.finrank ℝ E) :=
    ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  have hDs : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y => (⟨y, D s y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) := by
    rw [← contMDiffOn_univ]
    exact hD.contMDiff.contMDiff (by simpa using hs.contMDiffOn)
  have hinner : covApply D (smoothOrthoFrame g x i) s =
      covApply C (smoothOrthoFrame g x i) s := by
    funext y
    exact covApply_congr D C (fun σ hσ => hDC σ y hσ) _
      ((hs y).mdifferentiableAt (by simp))
  have hinner_at : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (T% (covApply D (smoothOrthoFrame g x i) s)) x :=
    ((hDs x).mdifferentiableAt (by simp)).clm_bundle_apply
      ((smoothOrthoFrame_smooth (I := I) g x i).mdifferentiableAt (by simp))
  rw [hDC _ x hinner_at, hDC s x ((hs x).mdifferentiableAt (by simp)), hinner]

end Raw

section Smoothness

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private noncomputable def rawBundleConnLapFixedFrame
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (s : (x : M) → V x) (x : M) : V x :=
  ∑ i : Fin (Module.finrank ℝ E),
    (cov (covApply cov (B i) s) x (B i x) -
      cov s x ((leviCivitaConnection (I := I) g) (B i) x (B i x)))

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
theorem rawBundleConnLap_eq_sum_hessian_of_mdifferentiableAt
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {s : (x : M) → V x} {x : M}
    (hDs : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y => (⟨y, cov s y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) x) :
    rawBundleConnLap (I := I) g cov s x =
      ∑ i : Fin (Module.finrank ℝ E),
        cov.hessian (leviCivitaConnection (I := I) g) s x
          (smoothOrthoFrame (I := I) g x i x)
          (smoothOrthoFrame (I := I) g x i x) := by
  rw [rawBundleConnLap_def]
  apply Finset.sum_congr rfl
  intro i _
  let _ : NeZero (Module.finrank ℝ E) :=
    ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  exact (cov.hessian_apply (leviCivitaConnection (I := I) g) hDs
    ((smoothOrthoFrame_smooth (I := I) g x i).mdifferentiableAt (by simp)) _).symm

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] [VectorBundle ℝ F V] in
private lemma rawBundleConnLapFixedFrame_def
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (s : (x : M) → V x) (x : M) :
    rawBundleConnLapFixedFrame (I := I) g cov B s x =
      ∑ i : Fin (Module.finrank ℝ E),
        (cov (covApply cov (B i) s) x (B i x) -
          cov s x ((leviCivitaConnection (I := I) g) (B i) x (B i x))) := rfl

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private lemma rawBundleConnLap_eq_fixedFrame_of_orthonormal
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {s : (x : M) → V x} {x : M}
    (hDs : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y => (⟨y, cov s y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) x)
    {B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b}
    (hB : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (B i)) x)
    (horth : ∀ i j, g.inner x (B i x) (B j x) = if i = j then 1 else 0) :
    rawBundleConnLap (I := I) g cov s x =
      rawBundleConnLapFixedFrame (I := I) g cov B s x := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · simp [rawBundleConnLap, rawBundleConnLapFixedFrame, hdim]
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  let A := cov.hessian (leviCivitaConnection (I := I) g) s x
  let C : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] V x :=
    { toFun := fun v => (A v).toLinearMap
      map_add' := by intro v w; ext z; simp
      map_smul' := by intro c v; ext z; simp }
  have hframe : ∀ u : TangentSpace I x,
      (∑ i : Fin (Module.finrank ℝ E),
        g.inner x (smoothOrthoFrame (I := I) g x i x) u •
          smoothOrthoFrame (I := I) g x i x) = u :=
    orthonormal_tangent_expansion (I := I) g x
      (fun i => smoothOrthoFrame (I := I) g x i x)
      (smoothOrthoFrame_orthonormal_at_center (I := I) g x)
  have hparse := parseval_family_sum_bilin_eq (I := I) g x
    (W := fun i => smoothOrthoFrame (I := I) g x i x) hframe
    (e := fun i => B i x) horth C
  rw [rawBundleConnLap_eq_sum_hessian_of_mdifferentiableAt (I := I) g cov hDs]
  change (∑ i : Fin (Module.finrank ℝ E),
      C (smoothOrthoFrame (I := I) g x i x)
        (smoothOrthoFrame (I := I) g x i x)) =
    rawBundleConnLapFixedFrame (I := I) g cov B s x
  rw [rawBundleConnLapFixedFrame_def, hparse]
  apply Finset.sum_congr rfl
  intro i _
  change ((cov.hessian (leviCivitaConnection (I := I) g) s x) (B i x)) (B i x) =
    cov (covApply cov (B i) s) x (B i x) -
      cov s x ((leviCivitaConnection (I := I) g) (B i) x (B i x))
  exact cov.hessian_apply (leviCivitaConnection (I := I) g) hDs (hB i) (B i x)

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private lemma rawBundleConnLapFixedFrame_summand_contMDiff
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞]
    [hLC : ContMDiffCovariantDerivative (leviCivitaConnection (I := I) g) ∞]
    {s : (x : M) → V x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% s))
    {B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b}
    (hB : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (B i)))
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y,
        cov (covApply cov (B i) s) y (B i y) -
          cov s y ((leviCivitaConnection (I := I) g) (B i) y (B i y))⟩ :
        TotalSpace F V)) := by
  classical
  have hs_plus : ContMDiff I (I.prod 𝓘(ℝ, F)) ((∞ : WithTop ℕ∞) + 1) (T% s) := by
    rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ from rfl]
    exact hs
  have hDs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, covApply cov (B i) s y⟩ : TotalSpace F V)) :=
    contMDiffOn_univ.mp (covApply_contMDiffOn (cov := cov) (hB i) hs_plus)
  have hDs_plus : ContMDiff I (I.prod 𝓘(ℝ, F)) ((∞ : WithTop ℕ∞) + 1)
      (fun y => (⟨y, covApply cov (B i) s y⟩ : TotalSpace F V)) := by
    rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ from rfl]
    exact hDs
  have hfirst : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, covApply cov (B i) (covApply cov (B i) s) y⟩ :
        TotalSpace F V)) :=
    contMDiffOn_univ.mp (covApply_contMDiffOn (cov := cov) (hB i) hDs_plus)
  have hB_plus : ContMDiff I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1) (T% (B i)) := by
    rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ from rfl]
    exact hB i
  have hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, (leviCivitaConnection (I := I) g) (B i) y (B i y)⟩ :
        TotalSpace E (TangentSpace I))) :=
    contMDiffOn_univ.mp
      (covApply_contMDiffOn (cov := leviCivitaConnection (I := I) g) (hB i) hB_plus)
  have hsecond : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, covApply cov
        (fun z => (leviCivitaConnection (I := I) g) (B i) z (B i z)) s y⟩ :
        TotalSpace F V)) :=
    contMDiffOn_univ.mp (covApply_contMDiffOn (cov := cov) hW hs_plus)
  exact hfirst.sub_section hsecond

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private lemma rawBundleConnLapFixedFrame_contMDiff
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞]
    [hLC : ContMDiffCovariantDerivative (leviCivitaConnection (I := I) g) ∞]
    {s : (x : M) → V x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% s))
    {B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b}
    (hB : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (B i))) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, rawBundleConnLapFixedFrame (I := I) g cov B s y⟩ :
        TotalSpace F V)) := by
  classical
  have hterm := fun i : Fin (Module.finrank ℝ E) =>
    rawBundleConnLapFixedFrame_summand_contMDiff (I := I) g cov hs hB i
  have hsum := ContMDiff.sum_section (s := Finset.univ)
    (fun i _ => hterm i)
  simpa only [rawBundleConnLapFixedFrame_def] using hsum

theorem rawBundleConnLap_contMDiff
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hcov : ContMDiffCovariantDerivative cov ∞]
    [hLC : ContMDiffCovariantDerivative (leviCivitaConnection (I := I) g) ∞]
    {s : (x : M) → V x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% s)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, rawBundleConnLap (I := I) g cov s x⟩ :
        TotalSpace F V)) := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · have hzero : (fun x => (⟨x, rawBundleConnLap (I := I) g cov s x⟩ :
        TotalSpace F V)) = fun x => (⟨x, (0 : V x)⟩ : TotalSpace F V) := by
      funext x
      simp [rawBundleConnLap, hdim]
    rw [hzero]
    change ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (Bundle.zeroSection F V)
    exact Bundle.contMDiff_zeroSection ℝ (F := F) (E := V) (IB := I)
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  intro x₀
  have hfixed : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, rawBundleConnLapFixedFrame (I := I) g cov
        (smoothOrthoFrame (I := I) g x₀) s y⟩ : TotalSpace F V)) :=
    rawBundleConnLapFixedFrame_contMDiff (I := I) g cov hs
      (fun i => smoothOrthoFrame_smooth (I := I) g x₀ i)
  have heq : (fun y => (⟨y, rawBundleConnLap (I := I) g cov s y⟩ :
        TotalSpace F V)) =ᶠ[𝓝 x₀]
      (fun y => (⟨y, rawBundleConnLapFixedFrame (I := I) g cov
        (smoothOrthoFrame (I := I) g x₀) s y⟩ : TotalSpace F V)) := by
    filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x₀]
      with y hy
    refine congrArg (TotalSpace.mk' F (E := V) y) ?_
    exact rawBundleConnLap_eq_fixedFrame_of_orthonormal (I := I) g cov
      ((hcov.contMDiffAt (m := 1) (hs y) (by norm_num)).mdifferentiableAt (by simp))
      (fun i => (smoothOrthoFrame_smooth (I := I) g x₀ i).contMDiffAt.mdifferentiableAt
        (by simp))
      (fun i j => smoothOrthoFrame_orthonormal (I := I) g x₀ hy i j)
  exact hfixed.contMDiffAt.congr_of_eventuallyEq heq

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
theorem rawBundleConnLap_zero
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V) (x : M) :
    rawBundleConnLap (I := I) g cov (0 : (x : M) → V x) x = 0 := by
  classical
  rw [rawBundleConnLap_def]
  apply Finset.sum_eq_zero
  intro i _
  have hcov0 : cov (0 : (x : M) → V x) x = 0 :=
    congrArg (fun φ => φ x) cov.zero
  have h0apply : (fun y : M => covApply cov (smoothOrthoFrame (I := I) g x i)
      (0 : (x : M) → V x) y) = 0 := by
    funext y
    change cov (0 : (x : M) → V x) y
      (smoothOrthoFrame (I := I) g x i y) = 0
    rw [congrArg (fun φ => φ y) cov.zero]
    rfl
  have hfirst : cov (fun y : M => covApply cov (smoothOrthoFrame (I := I) g x i)
        (0 : (x : M) → V x) y) x = 0 := by
    rw [h0apply, hcov0]
  rw [hfirst, hcov0]
  simp

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] [VectorBundle ℝ F V] in
theorem rawBundleConnLap_add
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {s s' : (x : M) → V x}
    (hs : ∀ x : M, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% s) x)
    (hs' : ∀ x : M, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% s') x)
    (hcs : ∀ (x : M) (i : Fin (Module.finrank ℝ E)),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y => (⟨y, covApply cov (smoothOrthoFrame (I := I) g x i) s y⟩ :
          TotalSpace F V)) x)
    (hcs' : ∀ (x : M) (i : Fin (Module.finrank ℝ E)),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y => (⟨y, covApply cov (smoothOrthoFrame (I := I) g x i) s' y⟩ :
          TotalSpace F V)) x)
    (x : M) :
    rawBundleConnLap (I := I) g cov (s + s') x =
      rawBundleConnLap (I := I) g cov s x +
        rawBundleConnLap (I := I) g cov s' x := by
  classical
  have hcov_local := cov.isCovariantDerivativeOn (s := (Set.univ : Set M))
  unfold rawBundleConnLap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have h_adds : cov.toFun (fun y => s y + s' y) x =
      cov.toFun s x + cov.toFun s' x := by
    have h_add := hcov_local.add (σ := s) (σ' := s') (hs x) (hs' x)
    have heq : (fun y => s y + s' y) = s + s' := by
      funext y
      rfl
    rw [heq]
    exact h_add
  have h_covApply_add : covApply cov (smoothOrthoFrame (I := I) g x i)
      (fun y => s y + s' y) =
      covApply cov (smoothOrthoFrame (I := I) g x i) s +
        covApply cov (smoothOrthoFrame (I := I) g x i) s' := by
    funext y
    have h_add_at_y : cov.toFun (fun y => s y + s' y) y =
        cov.toFun s y + cov.toFun s' y := by
      change cov.toFun (s + s') y = cov.toFun s y + cov.toFun s' y
      exact hcov_local.add (σ := s) (σ' := s') (hs y) (hs' y)
    change cov.toFun (fun y => s y + s' y) y (smoothOrthoFrame (I := I) g x i y) =
      covApply cov (smoothOrthoFrame (I := I) g x i) s y +
        covApply cov (smoothOrthoFrame (I := I) g x i) s' y
    rw [h_add_at_y]
    rfl
  have h_second_deriv_add : cov.toFun
      (covApply cov (smoothOrthoFrame (I := I) g x i) (fun y => s y + s' y)) x =
      cov.toFun (covApply cov (smoothOrthoFrame (I := I) g x i) s) x +
        cov.toFun (covApply cov (smoothOrthoFrame (I := I) g x i) s') x := by
    rw [h_covApply_add]
    exact hcov_local.add
      (σ := covApply cov (smoothOrthoFrame (I := I) g x i) s)
      (σ' := covApply cov (smoothOrthoFrame (I := I) g x i) s')
      (hcs x i) (hcs' x i)
  change
    (cov.toFun (covApply cov (smoothOrthoFrame (I := I) g x i)
        (fun y => s y + s' y)) x
        (smoothOrthoFrame (I := I) g x i x) -
      cov.toFun (fun y => s y + s' y) x
        ((leviCivitaConnection (I := I) g).toFun
          (smoothOrthoFrame (I := I) g x i) x
          (smoothOrthoFrame (I := I) g x i x))) =
    (cov.toFun (covApply cov (smoothOrthoFrame (I := I) g x i) s) x
        (smoothOrthoFrame (I := I) g x i x) -
      cov.toFun s x
        ((leviCivitaConnection (I := I) g).toFun
          (smoothOrthoFrame (I := I) g x i) x
          (smoothOrthoFrame (I := I) g x i x))) +
    (cov.toFun (covApply cov (smoothOrthoFrame (I := I) g x i) s') x
        (smoothOrthoFrame (I := I) g x i x) -
      cov.toFun s' x
        ((leviCivitaConnection (I := I) g).toFun
          (smoothOrthoFrame (I := I) g x i) x
          (smoothOrthoFrame (I := I) g x i x)))
  rw [h_second_deriv_add, h_adds]
  simp only [add_apply]
  abel

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] [VectorBundle ℝ F V] in
theorem rawBundleConnLap_smul
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {s : (x : M) → V x} (c : ℝ)
    (hs : ∀ x : M, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% s) x)
    (hcs : ∀ (x : M) (i : Fin (Module.finrank ℝ E)),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y => (⟨y, covApply cov (smoothOrthoFrame (I := I) g x i) s y⟩ :
          TotalSpace F V)) x)
    (x : M) :
    rawBundleConnLap (I := I) g cov (fun y => c • s y) x =
      c • rawBundleConnLap (I := I) g cov s x := by
  classical
  have hcov_local := cov.isCovariantDerivativeOn (s := (Set.univ : Set M))
  unfold rawBundleConnLap
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have h_smuls : cov.toFun (fun y => c • s y) x = c • cov.toFun s x := by
    change cov.toFun (c • s) x = c • cov.toFun s x
    exact hcov_local.smul_const (σ := s) c (hs x)
  have h_covApply_smul : covApply cov (smoothOrthoFrame (I := I) g x i)
      (fun y => c • s y) =
      fun y => c • covApply cov (smoothOrthoFrame (I := I) g x i) s y := by
    funext y
    have h_smul_at_y : cov.toFun (fun y => c • s y) y = c • cov.toFun s y := by
      change cov.toFun (c • s) y = c • cov.toFun s y
      exact hcov_local.smul_const (σ := s) c (hs y)
    change cov.toFun (fun y => c • s y) y (smoothOrthoFrame (I := I) g x i y) =
      c • covApply cov (smoothOrthoFrame (I := I) g x i) s y
    rw [h_smul_at_y]
    rfl
  have h_second_smul : cov.toFun
      (covApply cov (smoothOrthoFrame (I := I) g x i) (fun y => c • s y)) x =
      c • cov.toFun (covApply cov (smoothOrthoFrame (I := I) g x i) s) x := by
    rw [h_covApply_smul]
    exact hcov_local.smul_const
      (σ := covApply cov (smoothOrthoFrame (I := I) g x i) s) c (hcs x i)
  change
    (cov.toFun (covApply cov (smoothOrthoFrame (I := I) g x i)
        (fun y => c • s y)) x
        (smoothOrthoFrame (I := I) g x i x) -
      cov.toFun (fun y => c • s y) x
        ((leviCivitaConnection (I := I) g).toFun
          (smoothOrthoFrame (I := I) g x i) x
          (smoothOrthoFrame (I := I) g x i x))) =
    c • (cov.toFun (covApply cov (smoothOrthoFrame (I := I) g x i) s) x
        (smoothOrthoFrame (I := I) g x i x) -
      cov.toFun s x
        ((leviCivitaConnection (I := I) g).toFun
          (smoothOrthoFrame (I := I) g x i) x
          (smoothOrthoFrame (I := I) g x i x)))
  rw [h_second_smul, h_smuls]
  simp only [smul_apply, smul_sub]

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
theorem rawBundleConnLap_eq_zero_of_eventually_zero_of_mdifferentiableAt
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {s : (x : M) → V x} {x : M} {U : Set M}
    (hU : IsOpen U) (hxU : x ∈ U) (hs : ∀ y ∈ U, s y = 0)
    (hDs : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% s) x)
    (hcovApply : ∀ i : Fin (Module.finrank ℝ E),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y => (⟨y, covApply cov (smoothOrthoFrame (I := I) g x i) s y⟩ :
          TotalSpace F V)) x) :
    rawBundleConnLap (I := I) g cov s x = 0 := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · simp [rawBundleConnLap, hdim]
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  have cov_eq_zero_of_eqOn
      (T : (y : M) → V y) (hT : ∀ y ∈ U, T y = 0)
      (y : M) (hyU : y ∈ U) (hTdiff : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% T) y) :
      cov T y = 0 := by
    have hzeroDiff : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (T% fun z : M => (0 : V z)) y :=
      mdifferentiableAt_zeroSection (𝕜 := ℝ) (F := F) (E := V) (IB := I)
    have hEq : ∀ᶠ z in 𝓝 y, T z = (0 : V z) :=
      Filter.eventually_of_mem (hU.mem_nhds hyU) hT
    have hcovEq := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hTdiff hzeroDiff Filter.univ_mem hEq
    rw [hcovEq]
    exact congrArg (fun phi => phi y) cov.zero
  rw [rawBundleConnLap_def]
  apply Finset.sum_eq_zero
  intro i _
  let X := smoothOrthoFrame (I := I) g x i
  have hcovs : cov (fun y => s y) x = 0 :=
    cov_eq_zero_of_eqOn (fun y => s y) hs x hxU hDs
  have hs_diff_on_U : ∀ y ∈ U, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% s) y := by
    intro y hyU
    have hU_nhds_y : U ∈ 𝓝 y := hU.mem_nhds hyU
    have hzeroDiff : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (T% (0 : (z : M) → V z)) y :=
      mdifferentiableAt_zeroSection (𝕜 := ℝ) (F := F) (E := V) (IB := I)
    apply hzeroDiff.congr_of_eventuallyEq
    filter_upwards [hU_nhds_y] with z hzU
    exact congrArg (TotalSpace.mk' F (E := V) z) (hs z hzU)
  have hcovApplyZero : ∀ y ∈ U,
      covApply cov X (fun z => s z) y = 0 := by
    intro y hyU
    change cov (fun z => s z) y (X y) = 0
    rw [cov_eq_zero_of_eqOn (fun z => s z) hs y hyU (hs_diff_on_U y hyU)]
    rfl
  have hcovCovApply : cov
      (covApply cov X (fun y => s y)) x = 0 :=
    cov_eq_zero_of_eqOn (covApply cov X (fun y => s y)) hcovApplyZero x hxU
      (by simpa only [covApply_apply] using hcovApply i)
  change
    cov (covApply cov X (fun y => s y)) x (X x) -
      cov (fun y => s y) x (leviCivitaConnection (I := I) g X x (X x)) = 0
  rw [hcovCovApply, hcovs]
  simp

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
theorem rawBundleConnLap_support_subset_tsupport
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞]
    (s : Cₛ^∞⟮I; F, V⟯)
    (Φ : (x : M) → V x → F)
    (hΦ0 : ∀ x, Φ x 0 = 0)
    (hΦ : ∀ x, Function.Injective (Φ x)) :
    Function.support
        (fun x : M => Φ x (rawBundleConnLap (I := I) g cov (fun y => s y) x)) ⊆
      tsupport (fun x : M => Φ x (s x)) := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · intro x hx
    have hzero : rawBundleConnLap (I := I) g cov (fun y => s y) x = 0 := by
      rw [rawBundleConnLap_def]
      simp [hdim]
    have hx' : Φ x (rawBundleConnLap (I := I) g cov (fun y => s y) x) ≠ 0 := hx
    exact (hx' (by rw [hzero, hΦ0 x])).elim
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  intro x hx
  by_contra hxnot
  apply hx
  have h_eq : (fun y : M => Φ y (s y)) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hxnot
  rw [Filter.eventuallyEq_iff_exists_mem] at h_eq
  obtain ⟨W, hW_nhds, hW_eq⟩ := h_eq
  obtain ⟨U, hUW, hU_open, hxU⟩ := mem_nhds_iff.mp hW_nhds
  have hs_zero : ∀ y ∈ U, (fun z : M => s z) y = 0 := by
    intro y hyU
    have hΦs : Φ y (s y) = 0 := by simpa using hW_eq (hUW hyU)
    apply hΦ y
    rw [hΦs, hΦ0 y]
  have hDs : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (fun z : M => s z)) x :=
    s.mdifferentiableAt
  have hs_plus : ContMDiff I (I.prod 𝓘(ℝ, F)) ((∞ : WithTop ℕ∞) + 1)
      (T% (fun y : M => s y)) := by
    rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ from rfl]
    exact s.contMDiff
  have hcovApply : ∀ i : Fin (Module.finrank ℝ E),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y => (⟨y, covApply cov (smoothOrthoFrame (I := I) g x i)
          (fun z => s z) y⟩ : TotalSpace F V)) x :=
    fun i => covApply_mdifferentiableAt (cov := cov)
      (smoothOrthoFrame_smooth (I := I) g x i) hs_plus
  have hzero := rawBundleConnLap_eq_zero_of_eventually_zero_of_mdifferentiableAt
    (I := I) g cov hU_open hxU hs_zero hDs hcovApply
  change Φ x (rawBundleConnLap (I := I) g cov (fun y => s y) x) = 0
  rw [hzero, hΦ0 x]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
theorem rawBundleConnLap_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞]
    (s : Cₛ^∞⟮I; F, V⟯)
    (Φ : (x : M) → V x → F)
    (hΦ0 : ∀ x, Φ x 0 = 0)
    (hΦ : ∀ x, Function.Injective (Φ x))
    (hs : HasCompactSupport (fun x : M => Φ x (s x))) :
    HasCompactSupport
      (fun x : M => Φ x (rawBundleConnLap (I := I) g cov (fun y => s y) x)) := by
  exact HasCompactSupport.mono' (f := fun x : M => Φ x (s x)) hs
    (rawBundleConnLap_support_subset_tsupport (I := I) g cov s Φ hΦ0 hΦ)

end Smoothness


variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
theorem rawBundleConnLap_eq_sum_hessian
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {σ : ∀ x, V x} {x : M}
    (hDσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y => (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) x) :
    rawBundleConnLap g cov σ x =
      ∑ i : Fin (Module.finrank ℝ E),
        cov.hessian (leviCivitaConnection g) σ x
          (smoothOrthoFrame g x i x) (smoothOrthoFrame g x i x) := by
  exact rawBundleConnLap_eq_sum_hessian_of_mdifferentiableAt (I := I) g cov hDσ


theorem rawBundleConnLap_eq_sum_hessian_of_contMDiffAt
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    {σ : ∀ x, V x} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x) :
    rawBundleConnLap g cov σ x =
      ∑ i : Fin (Module.finrank ℝ E),
        cov.hessian (leviCivitaConnection g) σ x
          (smoothOrthoFrame g x i x) (smoothOrthoFrame g x i x) := by
  exact rawBundleConnLap_eq_sum_hessian g cov
    ((hcov.contMDiffAt (m := 1) hσ (by norm_num)).mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
theorem rawBundleConnLap_eq_zero_of_eventually_zero
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞]
    (s : Cₛ^∞⟮I; F, V⟯) {x : M} {U : Set M}
    (hU : IsOpen U) (hxU : x ∈ U) (hs : ∀ y ∈ U, s y = 0) :
    rawBundleConnLap (I := I) g cov (fun y => s y) x = 0 := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · simp [rawBundleConnLap, hdim]
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  have hs_plus : ContMDiff I (I.prod 𝓘(ℝ, F)) ((∞ : WithTop ℕ∞) + 1)
      (T% (fun y : M => s y)) := by
    rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ from rfl]
    exact s.contMDiff
  exact rawBundleConnLap_eq_zero_of_eventually_zero_of_mdifferentiableAt
    (I := I) g cov hU hxU hs s.mdifferentiableAt
    (fun i => covApply_mdifferentiableAt (cov := cov)
      (smoothOrthoFrame_smooth (I := I) g x i) hs_plus)


omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
theorem rawBundleConnLap_mem_of_isCovariantlyInvariant
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞]
    (S : ∀ x, Submodule ℝ (V x))
    (hS : IsCovariantlyInvariantSubmoduleFamily cov S)
    (s : Cₛ^∞⟮I; F, V⟯) {x : M} {U : Set M}
    (hU : IsOpen U) (hxU : x ∈ U) (hs : ∀ y ∈ U, s y ∈ S y) :
    rawBundleConnLap (I := I) g cov (fun y => s y) x ∈ S x := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · let _ : IsEmpty (Fin (Module.finrank ℝ E)) := by
      simp [hdim]
    simp [rawBundleConnLap]
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  rw [rawBundleConnLap_def]
  apply Submodule.sum_mem
  intro i hi
  let X := smoothOrthoFrame (I := I) g x i
  let u : Cₛ^∞⟮I; F, V⟯ :=
    ⟨covApply cov X (fun y => s y),
      contMDiffOn_univ.mp (covApply_contMDiffOn (cov := cov)
        (smoothOrthoFrame_smooth (I := I) g x i)
        (by simpa using s.contMDiff))⟩
  have hu : ∀ y ∈ U, u y ∈ S y := by
    intro y hy
    exact hS.covariantDerivative_mem s hU hs hy (X y)
  apply Submodule.sub_mem
  · exact hS.covariantDerivative_mem u hU hu hxU (X x)
  · exact hS.covariantDerivative_mem s hU hs hxU
      ((leviCivitaConnection (I := I) g) X x (X x))

def rawBundleEndomorphismConnLap
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (A : (x : M) → V x →L[ℝ] V x) (x : M) : V x →L[ℝ] V x :=
  rawBundleConnLap (I := I) g
    (HomConnectionGen.homBundleCovariantDerivativeGen
      I M F V F V cov cov) A x

@[simp] theorem rawBundleEndomorphismConnLap_def
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (A : (x : M) → V x →L[ℝ] V x) (x : M) :
    rawBundleEndomorphismConnLap (I := I) g cov A x =
      rawBundleConnLap (I := I) g
        (HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V cov cov) A x := rfl

theorem rawBundleEndomorphismConnLap_apply
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞]
    (A : Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (w : Cₛ^∞⟮I; F, V⟯) (x : M) :
    rawBundleEndomorphismConnLap (I := I) g cov (fun y => A y) x (w x) =
      rawBundleConnLap (I := I) g cov (fun y => A y (w y)) x -
        A x (rawBundleConnLap (I := I) g cov (fun y => w y) x) -
        (2 : ℝ) • ∑ i : Fin (Module.finrank ℝ E),
          (HomConnectionGen.homBundleCovariantDerivativeGen
              I M F V F V cov cov (fun y => A y) x
              (smoothOrthoFrame (I := I) g x i x))
            (cov (fun y => w y) x (smoothOrthoFrame (I := I) g x i x)) := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · let _ : IsEmpty (Fin (Module.finrank ℝ E)) := by
      simp [hdim]
    simp [rawBundleEndomorphismConnLap, rawBundleConnLap]
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  let covHom := HomConnectionGen.homBundleCovariantDerivativeGen
    I M F V F V cov cov
  simp only [rawBundleEndomorphismConnLap_def, rawBundleConnLap_def]
  simp only [_root_.sum_apply, map_sub, map_sum]
  rw [Finset.smul_sum]
  conv_rhs =>
    rw [← Finset.sum_sub_distrib]
    rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothOrthoFrame (I := I) g x i,
      smoothOrthoFrame_smooth (I := I) g x i⟩
  have hsecond := HomConnection.cov_V_toFun_covApply_pairedSection_apply
    I M F V F V cov cov Z A w (x := x) (Z x)
  have hfirst := HomConnectionGen.homBundleCovariantDerivativeGen_apply
    I M F V F V cov cov A w x
      ((leviCivitaConnection (I := I) g) (fun y => Z y) x (Z x))
  simp only [covApply_apply] at hsecond
  change
    cov (covApply cov (fun y => Z y) (fun y => A y (w y))) x (Z x) =
      (covHom (covApply covHom (fun y => Z y) (fun y => A y)) x (Z x)) (w x) +
          (covHom (fun y => A y) x (Z x))
            (cov (fun y => w y) x (Z x)) +
        (covHom (fun y => A y) x (Z x))
          (cov (fun y => w y) x (Z x)) +
      A x (cov (covApply cov (fun y => Z y) (fun y => w y)) x (Z x)) at hsecond
  change
    (covHom (fun y => A y) x
        ((leviCivitaConnection (I := I) g) (fun y => Z y) x (Z x))) (w x) =
      cov (fun y => A y (w y)) x
          ((leviCivitaConnection (I := I) g) (fun y => Z y) x (Z x)) -
        A x (cov (fun y => w y) x
          ((leviCivitaConnection (I := I) g) (fun y => Z y) x (Z x))) at hfirst
  change
    ((covHom (covApply covHom (fun y => Z y) (fun y => A y)) x (Z x)) (w x) -
        (covHom (fun y => A y) x
          ((leviCivitaConnection (I := I) g) (fun y => Z y) x (Z x))) (w x)) =
      (cov (covApply cov (fun y => Z y) (fun y => A y (w y))) x (Z x) -
          cov (fun y => A y (w y)) x
            ((leviCivitaConnection (I := I) g) (fun y => Z y) x (Z x))) -
        (A x (cov (covApply cov (fun y => Z y) (fun y => w y)) x (Z x)) -
          A x (cov (fun y => w y) x
            ((leviCivitaConnection (I := I) g) (fun y => Z y) x (Z x)))) -
        (2 : ℝ) • (covHom (fun y => A y) x (Z x))
          (cov (fun y => w y) x (Z x))
  rw [hsecond, hfirst, two_smul]
  abel

end DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

theorem rawBundleEndomorphismConnLap_isSymmetric_of_eventually
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible)
    (A : Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    {x : M} (hA : ∀ᶠ y in 𝓝 x, (A y : V y →ₗ[ℝ] V y).IsSymmetric) :
    ((rawBundleEndomorphismConnLap g cov A x :
      V x →L[ℝ] V x) : V x →ₗ[ℝ] V x).IsSymmetric := by
  let : ∀ y, FiniteDimensional ℝ (V y) :=
    fun y => VectorBundle.finiteDimensional ℝ F V y
  let : ∀ y, CompleteSpace (V y) := fun y => FiniteDimensional.complete ℝ (V y)
  obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp hA
  have h := rawBundleConnLap_mem_of_isCovariantlyInvariant g
    (HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov)
    (fun y => selfAdjoint.submodule ℝ (V y →L[ℝ] V y))
    (HomConnectionGen.homBundleCovariantDerivativeGen_isCovariantlyInvariant_selfAdjoint
      cov hcov) A hUopen hxU
    (fun y hy => ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (hU hy))
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h

omit [IsContMDiffRiemannianBundle I 1 F V] in
theorem rawBundleEndomorphismConnLap_apply_eq_zero_of_isCovariantlyInvariant
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞]
    (A : Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (w : Cₛ^∞⟮I; F, V⟯) (S : ∀ x, Submodule ℝ (V x))
    (hS : IsCovariantlyInvariantSubmoduleFamily cov S)
    (hAk : ∀ y v, v ∈ S y → A y v = 0) {x : M} {U : Set M}
    (hU : IsOpen U) (hxU : x ∈ U) (hs : ∀ y ∈ U, w y ∈ S y) :
    rawBundleEndomorphismConnLap (I := I) g cov (fun y => A y) x (w x) = 0 := by
  classical
  have hAw : ∀ y ∈ U, A y (w y) = 0 := by
    intro y hy
    exact hAk y (w y) (hs y hy)
  by_cases hdim : Module.finrank ℝ E = 0
  · let _ : IsEmpty (Fin (Module.finrank ℝ E)) := by
      simp [hdim]
    simp [rawBundleEndomorphismConnLap, rawBundleConnLap]
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  let Aw : Cₛ^∞⟮I; F, V⟯ :=
    ⟨fun y => A y (w y),
      ContMDiff.clm_bundle_apply (b := id) A.contMDiff w.contMDiff⟩
  have hLapAw : rawBundleConnLap (I := I) g cov (fun y => Aw y) x = 0 :=
    rawBundleConnLap_eq_zero_of_eventually_zero g cov Aw hU hxU hAw
  have hLapw : rawBundleConnLap (I := I) g cov (fun y => w y) x ∈ S x :=
    rawBundleConnLap_mem_of_isCovariantlyInvariant g cov S hS w hU hxU hs
  have hAlapw : A x (rawBundleConnLap (I := I) g cov (fun y => w y) x) = 0 :=
    hAk x _ hLapw
  have hcross (i : Fin (Module.finrank ℝ E)) :
      (HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V cov cov (fun y => A y) x
          (smoothOrthoFrame (I := I) g x i x))
        (cov (fun y => w y) x (smoothOrthoFrame (I := I) g x i x)) = 0 := by
    let X := smoothOrthoFrame (I := I) g x i
    let u : Cₛ^∞⟮I; F, V⟯ :=
      ⟨covApply cov X (fun y => w y),
        contMDiffOn_univ.mp (covApply_contMDiffOn (cov := cov)
          (smoothOrthoFrame_smooth (I := I) g x i)
          (by simpa using w.contMDiff))⟩
    have huS : ∀ y ∈ U, u y ∈ S y := by
      intro y hy
      exact hS.covariantDerivative_mem w hU hs hy (X y)
    have huA : ∀ y ∈ U, A y (u y) = 0 := by
      intro y hy
      exact hAk y _ (huS y hy)
    have hDA := HomConnectionGen.homBundleCovariantDerivativeGen_apply_of_eventually_mem_ker
      (I := I) (M := M) (F := F) (V := V) cov A u hU hxU huA (X x)
    have hcovuS : cov (fun y => u y) x (X x) ∈ S x :=
      hS.covariantDerivative_mem u hU huS hxU (X x)
    have hcovuA : A x (cov (fun y => u y) x (X x)) = 0 :=
      hAk x _ hcovuS
    change
      (HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V cov cov (fun y => A y) x (X x)) (u x) = 0
    rw [hDA, hcovuA, neg_zero]
  rw [rawBundleEndomorphismConnLap_apply g cov A w x]
  have hLapAw' : rawBundleConnLap (I := I) g cov (fun y => A y (w y)) x = 0 := by
    simpa [Aw] using hLapAw
  rw [hLapAw', hAlapw]
  simp only [zero_sub]
  have hsum :
      ∑ i : Fin (Module.finrank ℝ E),
        (HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V cov cov (fun y => A y) x
            (smoothOrthoFrame (I := I) g x i x))
          (cov (fun y => w y) x (smoothOrthoFrame (I := I) g x i x)) = 0 :=
    Finset.sum_eq_zero (fun i _ => hcross i)
  rw [hsum]
  simp

theorem inner_rawBundleEndomorphismConnLap_apply_of_eventually_mem_ker
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (A : Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (hA : ∀ y, (A y : V y →ₗ[ℝ] V y).IsSymmetric)
    (w : Cₛ^∞⟮I; F, V⟯) {x : M} {U : Set M}
    (hU : IsOpen U) (hxU : x ∈ U) (hw : ∀ y ∈ U, A y (w y) = 0) :
    inner ℝ
        (rawBundleEndomorphismConnLap (I := I) g cov (fun y => A y) x (w x))
        (w x) =
      2 * ∑ i : Fin (Module.finrank ℝ E),
        inner ℝ
          (A x (cov (fun y => w y) x
            (smoothOrthoFrame (I := I) g x i x)))
          (cov (fun y => w y) x
            (smoothOrthoFrame (I := I) g x i x)) := by
  classical
  let Aw : Cₛ^∞⟮I; F, V⟯ :=
    ⟨fun y => A y (w y),
      ContMDiff.clm_bundle_apply (b := id) A.contMDiff w.contMDiff⟩
  have hAwZero : ∀ y ∈ U, Aw y = 0 := hw
  have hLapAw : rawBundleConnLap (I := I) g cov (fun y => Aw y) x = 0 :=
    rawBundleConnLap_eq_zero_of_eventually_zero g cov Aw hU hxU hAwZero
  have hcovAw : cov (fun y => Aw y) x = 0 := by
    have hzeroDiff : MDiffAt (T% fun y : M => (0 : V y)) x :=
      mdifferentiableAt_zeroSection (𝕜 := ℝ) (F := F) (E := V) (IB := I)
    have hEq : ∀ᶠ y in 𝓝 x, Aw y = (0 : V y) :=
      Filter.eventually_of_mem (hU.mem_nhds hxU) hAwZero
    have hcovEq := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      Aw.mdifferentiableAt hzeroDiff Filter.univ_mem hEq
    rw [hcovEq]
    exact congrArg (fun phi => phi x) cov.zero
  have hDAw (i : Fin (Module.finrank ℝ E)) :
      (HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V cov cov (fun y => A y) x
          (smoothOrthoFrame (I := I) g x i x)) (w x) =
        -A x (cov (fun y => w y) x
          (smoothOrthoFrame (I := I) g x i x)) := by
    have happly := HomConnectionGen.homBundleCovariantDerivativeGen_apply
      I M F V F V cov cov A w x
        (smoothOrthoFrame (I := I) g x i x)
    change
      (HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V cov cov (fun y => A y) x
          (smoothOrthoFrame (I := I) g x i x)) (w x) =
        cov (fun y => Aw y) x (smoothOrthoFrame (I := I) g x i x) -
          A x (cov (fun y => w y) x
            (smoothOrthoFrame (I := I) g x i x)) at happly
    rw [hcovAw] at happly
    simpa using happly
  have hDAself (i : Fin (Module.finrank ℝ E)) :
      ((HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V cov cov (fun y => A y) x
          (smoothOrthoFrame (I := I) g x i x) : V x →L[ℝ] V x) :
        V x →ₗ[ℝ] V x).IsSymmetric :=
    HomConnectionGen.homBundleCovariantDerivativeGen_isSymmetric
      cov hcov A hA x (smoothOrthoFrame (I := I) g x i x)
  have hwx : A x (w x) = 0 := hw x hxU
  have hAlap :
      inner ℝ
        (A x (rawBundleConnLap (I := I) g cov (fun y => w y) x)) (w x) = 0 := by
    calc
      inner ℝ
          (A x (rawBundleConnLap (I := I) g cov (fun y => w y) x)) (w x) =
        inner ℝ (rawBundleConnLap (I := I) g cov (fun y => w y) x)
          (A x (w x)) := hA x _ _
      _ = 0 := by rw [hwx, inner_zero_right]
  have hcross (i : Fin (Module.finrank ℝ E)) :
      inner ℝ
          ((HomConnectionGen.homBundleCovariantDerivativeGen
              I M F V F V cov cov (fun y => A y) x
              (smoothOrthoFrame (I := I) g x i x))
            (cov (fun y => w y) x
              (smoothOrthoFrame (I := I) g x i x)))
          (w x) =
        -inner ℝ
          (A x (cov (fun y => w y) x
            (smoothOrthoFrame (I := I) g x i x)))
          (cov (fun y => w y) x
            (smoothOrthoFrame (I := I) g x i x)) := by
    calc
      _ = inner ℝ
          (cov (fun y => w y) x
            (smoothOrthoFrame (I := I) g x i x))
          ((HomConnectionGen.homBundleCovariantDerivativeGen
              I M F V F V cov cov (fun y => A y) x
              (smoothOrthoFrame (I := I) g x i x)) (w x)) :=
        hDAself i _ _
      _ = inner ℝ
          (cov (fun y => w y) x
            (smoothOrthoFrame (I := I) g x i x))
          (-A x (cov (fun y => w y) x
            (smoothOrthoFrame (I := I) g x i x))) := by rw [hDAw i]
      _ = -inner ℝ
          (A x (cov (fun y => w y) x
            (smoothOrthoFrame (I := I) g x i x)))
          (cov (fun y => w y) x
            (smoothOrthoFrame (I := I) g x i x)) := by
        rw [inner_neg_right, real_inner_comm]
  have hLeib := rawBundleEndomorphismConnLap_apply
    g cov A w x
  have hLapAw' :
      rawBundleConnLap (I := I) g cov (fun y => A y (w y)) x = 0 := by
    simpa [Aw] using hLapAw
  rw [hLapAw'] at hLeib
  have hInner := congrArg (fun q : V x => inner ℝ q (w x)) hLeib
  simp only [inner_sub_left, zero_sub, inner_neg_left,
    inner_smul_left, starRingEnd_apply, star_trivial, sum_inner] at hInner
  simp_rw [hcross] at hInner
  rw [Finset.sum_neg_distrib] at hInner
  rw [hAlap] at hInner
  simpa [smul_eq_mul] using hInner

end DifferentialGeometry.Geometry.Connection
