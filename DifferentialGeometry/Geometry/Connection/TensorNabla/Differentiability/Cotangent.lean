module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import DifferentialGeometry.Geometry.Bundle.ContinuousLinearMapSection.Basic
public import DifferentialGeometry.Geometry.Connection.DualConnection
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Analysis.Integration.Measure.BorelManifold.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

local instance cotangentFiberBundle :
    FiberBundle (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
  inferInstance

def MDiffAtCotangent
    (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) : Prop :=
  MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
    (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) b (θ b)) x

def cotangentScalar
    (cov : (Π x : M, TangentSpace I x) →
      (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x))
    (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M)
    (X Y : Π x : M, TangentSpace I x) : ℝ :=
  mvfderiv (I := I) (fun b => θ b (Y b)) x (X x) - θ x (cov Y x (X x))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
lemma cotangentScalar_def
    (cov : (Π x : M, TangentSpace I x) →
      (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x))
    (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M)
    (X Y : Π x : M, TangentSpace I x) :
    cotangentScalar cov θ x X Y =
      mvfderiv (I := I) (fun b => θ b (Y b)) x (X x) - θ x (cov Y x (X x)) := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
lemma mvfderiv_mul_apply
    {p q : M → ℝ} {x : M}
    (hp : MDifferentiableAt I 𝓘(ℝ, ℝ) p x) (hq : MDifferentiableAt I 𝓘(ℝ, ℝ) q x)
    (v : TangentSpace I x) :
    mvfderiv (I := I) (fun b => p b * q b) x v =
      p x * mvfderiv (I := I) q x v + q x * mvfderiv (I := I) p x v := by
  let mp : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) p x
  let mq : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) q x
  let mpq : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) (fun b : M => p b * q b) x
  have hLeib : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun b : M => p b * q b) x
      (p x • mq + q x • mp) := hp.hasMFDerivAt.mul hq.hasMFDerivAt
  have hmf : mpq = p x • mq + q x • mp := hLeib.mfderiv
  have hmf_v : mpq v = p x • mq v + q x • mp v := by
    have := congrArg (fun (L : TangentSpace I x →L[ℝ] ℝ) => L v) hmf
    simpa [add_apply, smul_apply] using this
  change mpq v = p x * mq v + q x * mp v
  rw [hmf_v]
  rw [smul_eq_mul, smul_eq_mul]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma mdifferentiableAt_pairing
    {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {Y : Π x : M, TangentSpace I x} {x : M}
    (hθ : MDiffAtCotangent θ x) (hY : MDiffAt (T% Y) x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => θ b (Y b)) x := by
  have h : MDifferentiableAt I (I.prod 𝓘(ℝ, ℝ))
      (fun m => TotalSpace.mk' ℝ (E := fun _ : M => ℝ) m (θ m (Y m))) x :=
    MDifferentiableAt.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun _ : M => ℝ)
      (b := fun b : M => b)
      (ϕ := fun b => θ b) (v := fun b => Y b) hθ hY
  rw [mdifferentiableAt_totalSpace] at h
  exact h.2

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma cotangentScalar_tensorialAt_X
    (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (x : M) (Y : Π x : M, TangentSpace I x)
    :
    TensorialAt I E (cotangentScalar cov θ x · Y) x where
  smul {f X} _hf _hX := by
    classical
    unfold cotangentScalar
    have hfX : (f • X) x = f x • X x := rfl
    rw [hfX]
    rw [(mvfderiv (I := I) (fun b => θ b (Y b)) x).map_smul,
        ContinuousLinearMap.map_smul, map_smul]
    rw [smul_sub]
  add {X X'} _hX _hX' := by
    classical
    unfold cotangentScalar
    have hXX' : (X + X') x = X x + X' x := rfl
    rw [hXX', map_add, ContinuousLinearMap.map_add, map_add]
    abel

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma cotangentScalar_tensorialAt_Y
    (covOn : IsCovariantDerivativeOn (V := (TangentSpace I : M → Type _)) E
      (cov : (Π x : M, TangentSpace I x) →
        (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x))
      Set.univ)
    {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hθ : MDiffAtCotangent θ x)
    (X : Π x : M, TangentSpace I x)
    :
    TensorialAt I E (cotangentScalar cov θ x X ·) x where
  smul {g Y} hg hY := by
    classical
    set h : M → ℝ := fun b => θ b (Y b) with hh_def
    have hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x := mdifferentiableAt_pairing hθ hY
    have hg' : MDifferentiableAt I 𝓘(ℝ, ℝ) g x := hg
    have hfun : (fun b : M => θ b ((g • Y) b)) = (fun b : M => g b * h b) := by
      funext b
      have : (g • Y) b = g b • Y b := rfl
      rw [this, ContinuousLinearMap.map_smul, smul_eq_mul]
    change mvfderiv (I := I) (fun b => θ b ((g • Y) b)) x (X x) -
        θ x (cov (g • Y) x (X x)) =
      g x • (mvfderiv (I := I) h x (X x) - θ x (cov Y x (X x)))
    rw [hfun, mvfderiv_mul_apply hg' hh, covOn.leibniz hY hg (Set.mem_univ x)]
    rw [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
    have hhx : h x = θ x (Y x) := rfl
    rw [hhx]
    change g x * mvfderiv (I := I) h x (X x) +
        θ x (Y x) * mvfderiv (I := I) g x (X x) -
        (g x • θ x (cov Y x (X x)) + θ x (mvfderiv (I := I) g x (X x) • Y x)) =
      g x • (mvfderiv (I := I) h x (X x) - θ x (cov Y x (X x)))
    rw [θ x |>.map_smul]
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  add {Y Y'} hY hY' := by
    classical
    change mvfderiv (I := I) (fun b => θ b ((Y + Y') b)) x (X x) -
        θ x (cov (Y + Y') x (X x)) =
      (mvfderiv (I := I) (fun b => θ b (Y b)) x (X x) - θ x (cov Y x (X x))) +
      (mvfderiv (I := I) (fun b => θ b (Y' b)) x (X x) - θ x (cov Y' x (X x)))
    have hadd_fun : (fun b : M => θ b ((Y + Y') b)) =
        (fun b : M => θ b (Y b)) + (fun b : M => θ b (Y' b)) := by
      funext b
      change θ b ((Y + Y') b) = θ b (Y b) + θ b (Y' b)
      have : (Y + Y') b = Y b + Y' b := rfl
      rw [this, ContinuousLinearMap.map_add]
    have h1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => θ b (Y b)) x :=
      mdifferentiableAt_pairing hθ hY
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => θ b (Y' b)) x :=
      mdifferentiableAt_pairing hθ hY'
    have hext_add : mvfderiv (I := I) (fun b => θ b ((Y + Y') b)) x =
        mvfderiv (I := I) (fun b => θ b (Y b)) x +
        mvfderiv (I := I) (fun b => θ b (Y' b)) x := by
      rw [hadd_fun, mvfderiv_add h1 h2]
    rw [hext_add, add_apply,
        covOn.add hY hY' (Set.mem_univ x), add_apply,
        ContinuousLinearMap.map_add]
    abel

def cotangentCovAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) := by
  classical
  by_cases hθ : MDiffAtCotangent θ x
  · exact TensorialAt.mkHom₂
      (Φ := fun X Y => cotangentScalar (cov.toFun) θ x X Y)
      x
      (fun Y _hY => cotangentScalar_tensorialAt_X θ x Y)
      (fun X _hX => cotangentScalar_tensorialAt_Y cov.isCovariantDerivativeOnUniv hθ X)
  · exact 0

omit [NeZero (Module.finrank ℝ E)] in
lemma cotangentCovAt_apply_of_diff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hθ : MDiffAtCotangent θ x)
    {X Y : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cotangentCovAt cov θ x (X x) (Y x) = cotangentScalar (cov.toFun) θ x X Y := by
  classical
  unfold cotangentCovAt
  rw [dite_eq_left hθ]
  exact TensorialAt.mkHom₂_apply _ _ hX hY

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma cotangentCovAt_of_not_diff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hθ : ¬ MDiffAtCotangent θ x) :
    cotangentCovAt cov θ x = 0 := by
  classical
  unfold cotangentCovAt
  rw [dite_eq_right hθ]

def cotangentCovFun
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    (Π x : M, TangentSpace I x →L[ℝ] ℝ) →
      (Π x : M, TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)) :=
  fun θ x => cotangentCovAt cov θ x

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma cotangentCovFun_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) :
    cotangentCovFun cov θ x = cotangentCovAt cov θ x := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma cotangentCovFun_isCovariantDerivativeOn
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    IsCovariantDerivativeOn (V := (fun x : M => TangentSpace I x →L[ℝ] ℝ))
      (E →L[ℝ] ℝ)
      (cotangentCovFun cov) Set.univ where
  add {θ θ'} {x} hθ hθ' _hx := by
    classical
    have hθ_cot : MDiffAtCotangent θ x := hθ
    have hθ'_cot : MDiffAtCotangent θ' x := hθ'
    have hsum_θ : MDiffAtCotangent (θ + θ') x := mdifferentiableAt_add_section hθ hθ'
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro y
    set X : Π x : M, TangentSpace I x := FiberBundle.extend E v
    set Y : Π x : M, TangentSpace I x := FiberBundle.extend E y
    have hX : MDiffAt (T% X) x := mdifferentiableAt_extend ..
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
    have hXx : X x = v := by simp [X]
    have hYx : Y x = y := by simp [Y]
    change (cotangentCovFun cov (θ + θ') x) v y =
      ((cotangentCovFun cov θ x) + (cotangentCovFun cov θ' x)) v y
    rw [add_apply, add_apply]
    change cotangentCovFun cov (θ + θ') x v y =
      cotangentCovFun cov θ x v y + cotangentCovFun cov θ' x v y
    rw [show v = X x from hXx.symm, show y = Y x from hYx.symm]
    rw [cotangentCovFun_apply, cotangentCovFun_apply, cotangentCovFun_apply]
    rw [cotangentCovAt_apply_of_diff cov hsum_θ hX hY,
        cotangentCovAt_apply_of_diff cov hθ_cot hX hY,
        cotangentCovAt_apply_of_diff cov hθ'_cot hX hY]
    change mvfderiv (I := I) (fun b => (θ + θ') b (Y b)) x (X x) -
        (θ + θ') x (cov.toFun Y x (X x)) =
      (mvfderiv (I := I) (fun b => θ b (Y b)) x (X x) -
        θ x (cov.toFun Y x (X x))) +
      (mvfderiv (I := I) (fun b => θ' b (Y b)) x (X x) -
        θ' x (cov.toFun Y x (X x)))
    have hpair_θ : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => θ b (Y b)) x :=
      mdifferentiableAt_pairing hθ_cot hY
    have hpair_θ' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => θ' b (Y b)) x :=
      mdifferentiableAt_pairing hθ'_cot hY
    have hpair_eq : (fun b : M => (θ + θ') b (Y b)) =
        (fun b : M => θ b (Y b)) + (fun b : M => θ' b (Y b)) := by
      funext b
      change (θ + θ') b (Y b) = θ b (Y b) + θ' b (Y b)
      have : (θ + θ') b = θ b + θ' b := rfl
      rw [this, add_apply]
    have hext_add : mvfderiv (I := I) (fun b => (θ + θ') b (Y b)) x =
        mvfderiv (I := I) (fun b => θ b (Y b)) x +
        mvfderiv (I := I) (fun b => θ' b (Y b)) x := by
      rw [hpair_eq, mvfderiv_add hpair_θ hpair_θ']
    rw [hext_add, add_apply]
    have h_omega_add : (θ + θ') x (cov.toFun Y x (X x)) =
        θ x (cov.toFun Y x (X x)) + θ' x (cov.toFun Y x (X x)) := by
      have : (θ + θ') x = θ x + θ' x := rfl
      rw [this, add_apply]
    rw [h_omega_add]
    ring
  leibniz {θ g x} hθ hg _hx := by
    classical
    have hθ' : MDiffAtCotangent θ x := hθ
    have hsum_θ : MDiffAtCotangent (g • θ) x := hg.smul_section hθ
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro y
    set X : Π x : M, TangentSpace I x := FiberBundle.extend E v
    set Y : Π x : M, TangentSpace I x := FiberBundle.extend E y
    have hX : MDiffAt (T% X) x := mdifferentiableAt_extend ..
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
    have hXx : X x = v := by simp [X]
    have hYx : Y x = y := by simp [Y]
    rw [show v = X x from hXx.symm, show y = Y x from hYx.symm]
    rw [cotangentCovFun_apply, cotangentCovFun_apply]
    rw [cotangentCovAt_apply_of_diff cov hsum_θ hX hY]
    rw [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply,
        add_apply, smul_apply,
        smul_apply]
    rw [cotangentCovAt_apply_of_diff cov hθ' hX hY]
    change mvfderiv (I := I) (fun b => (g • θ) b (Y b)) x (X x) -
        (g • θ) x (cov.toFun Y x (X x)) =
      g x • (mvfderiv (I := I) (fun b => θ b (Y b)) x (X x) -
        θ x (cov.toFun Y x (X x))) +
      mvfderiv (I := I) g x (X x) • θ x (Y x)
    set h : M → ℝ := fun b => θ b (Y b) with hh_def
    have hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x := mdifferentiableAt_pairing hθ' hY
    have hg' : MDifferentiableAt I 𝓘(ℝ, ℝ) g x := hg
    have hpair_eq : (fun b : M => (g • θ) b (Y b)) = (fun b : M => g b * h b) := by
      funext b
      have : (g • θ) b = g b • θ b := rfl
      rw [this, smul_apply, smul_eq_mul]
    rw [hpair_eq, mvfderiv_mul_apply hg' hh]
    have h_g_omega_apply : (g • θ) x (cov.toFun Y x (X x)) =
        g x • θ x (cov.toFun Y x (X x)) := by
      have : (g • θ) x = g x • θ x := rfl
      rw [this, smul_apply]
    rw [h_g_omega_apply]
    have hhx : h x = θ x (Y x) := rfl
    rw [hhx]
    simp only [smul_eq_mul]
    ring

def cotangentCov
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    CovariantDerivative I (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) where
  toFun := cotangentCovFun cov
  isCovariantDerivativeOnUniv := cotangentCovFun_isCovariantDerivativeOn cov

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma cotangentCov_toFun
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    (cotangentCov cov).toFun = cotangentCovFun cov := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem cotangentCov_eq_dual [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    cotangentCov cov = CovariantDerivative.dual cov := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem cotangentCov_dualPairing
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hθ : MDiffAtCotangent θ x)
    {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    mvfderiv (I := I) (fun b => θ b (Y b)) x v =
      ((cotangentCov cov).toFun θ x v) (Y x) + θ x (cov.toFun Y x v) := by
  classical
  set X : Π x : M, TangentSpace I x := FiberBundle.extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend ..
  have hXx : X x = v := by simp [X]
  rw [show v = X x from hXx.symm]
  rw [cotangentCov_toFun, cotangentCovFun_apply,
      cotangentCovAt_apply_of_diff cov hθ hX hY]
  change mvfderiv (I := I) (fun b => θ b (Y b)) x (X x) =
      cotangentScalar (cov.toFun) θ x X Y + θ x (cov.toFun Y x (X x))
  unfold cotangentScalar
  ring

variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def metricFlat (g : SmoothRiemannianMetric I M) (X : Π x : M, TangentSpace I x) :
    Π x : M, TangentSpace I x →L[ℝ] ℝ :=
  fun b => g.inner b (X b)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
@[simp] lemma metricFlat_apply
    (g : SmoothRiemannianMetric I M) (X : Π x : M, TangentSpace I x)
    (b : M) (Y : TangentSpace I b) :
    metricFlat g X b Y = g.inner b (X b) Y := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
lemma metricFlat_mdiff_total
    (g : SmoothRiemannianMetric I M) {X : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) b (metricFlat g X b)) x := by
  have hg : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ))
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b
        (g.inner b)) x := by
    have := g.contMDiff
    exact (this.contMDiffAt).mdifferentiableAt (by norm_num)
  exact MDifferentiableAt.clm_bundle_apply
    (E₁ := fun x : M => TangentSpace I x)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (b := fun b : M => b)
    (ϕ := fun b => g.inner b) (v := fun b => X b) hg hX

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
lemma metricFlat_mdiff
    (g : SmoothRiemannianMetric I M) {X : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) :
    MDiffAtCotangent (metricFlat g X) x :=
  metricFlat_mdiff_total g hX

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [T2Space M] [BoundarylessManifold I M] in
theorem cotangentCov_metricDuality
    (g : SmoothRiemannianMetric I M)
    {X : Π x : M, TangentSpace I x} {x : M} (hX : MDiffAt (T% X) x)
    (v y : TangentSpace I x) :
    ((cotangentCov (leviCivitaConnection (I := I) g)).toFun (metricFlat g X) x v) y =
      g.inner x ((leviCivitaConnection (I := I) g).toFun X x v) y := by
  classical
  set Y : Π x : M, TangentSpace I x := FiberBundle.extend E y
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
  have hYx : Y x = y := by simp [Y]
  have hflat : MDiffAtCotangent (metricFlat g X) x := metricFlat_mdiff g hX
  have hpair :=
    cotangentCov_dualPairing (leviCivitaConnection (I := I) g) hflat hY v
  have hpair_eq : (fun b : M => (metricFlat g X) b (Y b)) =
      (fun b : M => g.inner b (X b) (Y b)) := by
    funext b; rfl
  rw [hpair_eq] at hpair
  have hMC :=
    (leviCivitaConnection_isMetricCompatible (I := I) g) hX hY (Set.mem_univ x) v
  have heq := hpair.symm.trans hMC
  have h_flat_apply : (metricFlat g X) x ((leviCivitaConnection (I := I) g).toFun Y x v) =
      g.inner x (X x) ((leviCivitaConnection (I := I) g).toFun Y x v) := rfl
  rw [h_flat_apply] at heq
  rw [hYx] at heq
  exact add_right_cancel heq

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem mdiffAtCotangent_mvfderiv_of_contMDiffAt
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    MDiffAtCotangent (mvfderiv (I := I) f) x := by
  have hf_cmd1 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) 1
      (inTangentCoordinates I 𝓘(ℝ, ℝ) id f (mfderiv I 𝓘(ℝ, ℝ) f) x) x := by
    have := hf.mfderiv_const (m := 1) (le_refl _)
    simpa using this
  change MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
    (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) b
      (mvfderiv (I := I) f b)) x
  rw [mdifferentiableAt_hom_bundle]
  refine ⟨mdifferentiableAt_id, ?_⟩
  refine (hf_cmd1.mdifferentiableAt (by norm_num)).congr_of_eventuallyEq ?_
  filter_upwards with y
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    TangentBundle.continuousLinearMapAt_model_space, mvfderiv, id_eq]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem cotangentCov_mvfderiv_smooth
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => (TangentSpace I x →L[ℝ] (Bundle.Trivial M ℝ) x))
    x (mvfderiv (I := I) h x)) := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_pointwise (IB := I) (X := M)
  intro v
  have hmfderiv : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (inTangentCoordinates I 𝓘(ℝ, ℝ) id h (mfderiv I 𝓘(ℝ, ℝ) h) x₀) x₀ :=
    hh.contMDiffAt.mfderiv_const (le_refl _)
  have hmfderiv_v : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x => inTangentCoordinates I 𝓘(ℝ, ℝ) id h (mfderiv I 𝓘(ℝ, ℝ) h) x₀ x v) x₀ :=
    ((ContinuousLinearMap.apply ℝ ℝ v).contMDiff.contMDiffAt).comp x₀ hmfderiv
  convert hmfderiv_v using 1
  ext x
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    TangentBundle.continuousLinearMapAt_model_space,
    mvfderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem cotangentCov_pairing_contMDiff
    {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) x (θ x)))
    {Y : Π x : M, TangentSpace I x}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := TangentSpace I) x (Y x))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => θ x (Y x)) := by
  have hap : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (θ x (Y x))) :=
    ContMDiff.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun _ : M => ℝ)
      (b := fun x : M => x)
      (ϕ := fun x => θ x) (v := fun x => Y x) hθ hY
  intro x
  exact (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) x).mp (hap x)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem cotangentCov_covApply_smooth
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {Y : Π x : M, TangentSpace I x}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := TangentSpace I) x (Y x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) x (cov.toFun Y x)) := by
  have hY' : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1)
      (fun x : M => TotalSpace.mk' E (E := TangentSpace I) x (Y x)) Set.univ := by
    have h_le : ((∞ : WithTop ℕ∞) + 1) ≤ ∞ := by rw [ENat.coe_top_add_one]
    exact (hY.of_le h_le).contMDiffOn
  have hres := hcov.contMDiff.contMDiff (σ := Y) hY'
  intro x
  exact (hres x (Set.mem_univ x)).contMDiffAt Filter.univ_mem

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem cotangentCov_double_apply_smooth
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) x (θ x)))
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => ((cotangentCov cov).toFun θ x (Y x)) (Z x)) := by
  have h_eq : ∀ x : M,
      ((cotangentCov cov).toFun θ x (Y x)) (Z x) =
        mvfderiv (I := I) (fun b => θ b (Z b)) x (Y x) -
          θ x (cov.toFun Z x (Y x)) := by
    intro x
    have hθx : MDiffAtCotangent θ x := (hθ x).mdifferentiableAt (by simp)
    have hYx : MDiffAt (T% (fun y : M => Y y)) x :=
      (Y.contMDiff x).mdifferentiableAt (by simp)
    have hZx : MDiffAt (T% (fun y : M => Z y)) x :=
      (Z.contMDiff x).mdifferentiableAt (by simp)
    have := cotangentCovAt_apply_of_diff cov hθx hYx hZx
    rw [cotangentCov_toFun, cotangentCovFun_apply]
    rw [this]
    rfl
  have h_pair_θZ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun b : M => θ b (Z b)) :=
    cotangentCov_pairing_contMDiff hθ Z.contMDiff
  have h_extDeriv : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] (Bundle.Trivial M ℝ) x)
        x (mvfderiv (I := I) (fun b => θ b (Z b)) x)) :=
    cotangentCov_mvfderiv_smooth h_pair_θZ
  have h_extDeriv_Y : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => mvfderiv (I := I) (fun b => θ b (Z b)) x (Y x)) := by
    have hap : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun x => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x
          (mvfderiv (I := I) (fun b => θ b (Z b)) x (Y x))) :=
      ContMDiff.clm_bundle_apply
        (E₁ := fun x : M => TangentSpace I x)
        (E₂ := fun x : M => (Bundle.Trivial M ℝ) x)
        (b := fun x : M => x)
        (ϕ := fun x => mvfderiv (I := I) (fun b => θ b (Z b)) x)
        (v := fun x => Y x) h_extDeriv Y.contMDiff
    intro x
    exact (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) x).mp (hap x)
  have h_covZ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) x
        (cov.toFun Z x)) :=
    cotangentCov_covApply_smooth cov Z.contMDiff
  have h_covZY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => TotalSpace.mk' E (E := TangentSpace I) x (cov.toFun Z x (Y x))) :=
    ContMDiff.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x)
      (b := fun x : M => x)
      (ϕ := fun x => cov.toFun Z x) (v := fun x => Y x) h_covZ Y.contMDiff
  have h_θ_covZY : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => θ x (cov.toFun Z x (Y x))) :=
    cotangentCov_pairing_contMDiff hθ h_covZY
  have h_combined : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => mvfderiv (I := I) (fun b => θ b (Z b)) x (Y x) -
        θ x (cov.toFun Z x (Y x))) :=
    h_extDeriv_Y.sub h_θ_covZY
  refine h_combined.congr ?_
  intro x
  exact h_eq x

instance cotangentCov_isContMDiff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    CovariantDerivative.ContMDiffCovariantDerivative (cotangentCov cov) ∞ where
  contMDiff :=
    { contMDiff := by
        intro θ hθ
        have hθ_inf : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
            (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ)
              (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) x (θ x)) := by
          have h_le : (∞ : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) + 1 := by
            rw [ENat.coe_top_add_one]
          exact contMDiffOn_univ.mp (hθ.of_le h_le)
        have hglobal : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] ℝ))) ∞
            (fun x : M => TotalSpace.mk'
              (E →L[ℝ] (E →L[ℝ] ℝ))
              (E := fun x : M => TangentSpace I x →L[ℝ]
                (TangentSpace I x →L[ℝ] ℝ)) x
              ((cotangentCov cov).toFun θ x)) := by
          apply contMDiff_continuousLinearMap_section_of_apply
            (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
            (φ := fun x => (cotangentCov cov).toFun θ x)
          intro Y
          apply contMDiff_continuousLinearMap_section_of_apply
            (V₂ := fun _ : M => ℝ)
            (φ := fun x => (cotangentCov cov).toFun θ x (Y x))
          intro Z
          have h_scalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
              (fun x => ((cotangentCov cov).toFun θ x (Y x)) (Z x)) :=
            cotangentCov_double_apply_smooth cov hθ_inf Y Z
          intro x
          rw [contMDiffAt_section]
          refine (h_scalar.contMDiffAt).congr_of_eventuallyEq ?_
          filter_upwards with y
          change ((cotangentCov cov).toFun θ y (Y y)) (Z y) =
            (trivializationAt ℝ (Bundle.Trivial M ℝ) x
              ⟨y, ((cotangentCov cov).toFun θ y (Y y)) (Z y)⟩).2
          rfl
        exact hglobal.contMDiffOn }

end Connection
end Geometry
end DifferentialGeometry
