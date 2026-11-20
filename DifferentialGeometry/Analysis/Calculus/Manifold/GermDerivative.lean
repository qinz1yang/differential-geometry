module

public import DifferentialGeometry.Geometry.Metric.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import DifferentialGeometry.Analysis.Calculus.Derivative.Comp

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E Hm Hint H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Hm] [TopologicalSpace Hint]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {I : ModelWithCorners ℝ E Hm} {M : Type*} [TopologicalSpace M] [ChartedSpace Hm M]
  [IsManifold I ∞ M]
  {Iint : ModelWithCorners ℝ E Hint} {Mint : Type*} [TopologicalSpace Mint]
  [ChartedSpace Hint Mint] [IsManifold Iint ∞ Mint]

omit [IsManifold Iint ∞ Mint] in
theorem mvfderiv_clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : Mint → F} {x : Mint}
    (hf : MDifferentiableAt Iint 𝓘(ℝ, F) f x) (v : TangentSpace Iint x) :
    mvfderiv Iint (fun y => L (f y)) x v = L (mvfderiv Iint f x v) := by
  have h := L.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt
  rw [show mvfderiv Iint (fun y => L (f y)) x v =
      mfderiv Iint 𝓘(ℝ, G) (fun y => L (f y)) x v from rfl,
    show mvfderiv Iint f x v = mfderiv Iint 𝓘(ℝ, F) f x v from rfl]
  exact congrArg (fun T => T v) h.mfderiv

omit [IsManifold I ∞ M] [IsManifold Iint ∞ Mint] in
private theorem mvfderiv_comp_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M → F) (val : Mint → M) (x : Mint)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f (val x))
    (hval : MDifferentiableAt Iint I val x) (u : TangentSpace Iint x) :
    mvfderiv Iint (fun y => f (val y)) x u =
      mvfderiv I f (val x) (mfderiv Iint I val x u) := by
  have hcomp := mfderiv_comp (I := Iint) (I' := I) (I'' := 𝓘(ℝ, F)) x hf hval
  change (NormedSpace.fromTangentSpace (f (val x))).toContinuousLinearMap
      (mfderiv Iint 𝓘(ℝ, F) (f ∘ val) x u) =
    (NormedSpace.fromTangentSpace (f (val x))).toContinuousLinearMap
      (mfderiv I 𝓘(ℝ, F) f (val x) (mfderiv Iint I val x u))
  rw [hcomp]
  rfl

omit [IsManifold Iint ∞ Mint] in
theorem mvfderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Mint → F) (x : Mint) (v : TangentSpace Iint x) :
    mvfderiv Iint f x v = mfderiv Iint 𝓘(ℝ, F) f x v := rfl

omit [IsManifold Iint ∞ Mint] in
theorem mvfderiv_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : Mint → F} {x : Mint} (h : f =ᶠ[𝓝 x] f') (v : TangentSpace Iint x) :
    mvfderiv Iint f x v = mvfderiv Iint f' x v := by
  rw [mvfderiv_apply, mvfderiv_apply, h.mfderiv_eq]
  rfl

omit [IsManifold I ∞ M] in
theorem mfderiv_ne_zero_of_mvfderiv {f : M → ℝ} {x : M} {w : TangentSpace I x}
    (hw : mvfderiv I f x w ≠ 0) : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := by
  intro h
  apply hw
  unfold mvfderiv
  rw [h]
  rfl

omit [IsManifold I ∞ M] in
theorem mfderiv_ne_zero_of_mvfderiv_pos {η : M → ℝ} {x : M}
    {v : TangentSpace I x} (h : 0 < mvfderiv I η x v) : mfderiv I 𝓘(ℝ, ℝ) η x ≠ 0 :=
  mfderiv_ne_zero_of_mvfderiv (w := v) h.ne'

omit [IsManifold I ∞ M] [IsManifold Iint ∞ Mint] in
theorem mvfderiv_ne_zero_iff {f : M → ℝ} {x : M} :
    mvfderiv I f x ≠ 0 ↔ mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := by
  constructor
  · intro h h0
    apply h
    unfold mvfderiv
    rw [h0]
    ext v
    rfl
  · intro h h0
    apply h
    ext v
    exact congrArg (fun L => L v) h0

theorem abs_mvfderiv_sub_of_germ_of_deriv_close
    {g : SmoothRiemannianMetric I M} {ĝ : SmoothRiemannianMetric Iint Mint}
    (val : Mint → M) (ℓ : H →L[ℝ] ℝ) {Mconst Hd : ℝ} (hM0 : 0 ≤ Mconst)
    (hM : ∀ w, |ℓ w| ≤ Mconst * ‖w‖)
    (E F : M → H) (q : Mint)
    (hE : MDifferentiableAt I 𝓘(ℝ, H) E (val q))
    (hF : MDifferentiableAt I 𝓘(ℝ, H) F (val q))
    (hval : MDifferentiableAt Iint I val q) (φ : Mint → ℝ)
    (hev : (fun z : Mint => ℓ (F (val z))) =ᶠ[𝓝 q] φ)
    (hder : ∀ v : TangentSpace I (val q),
      ‖mvfderiv I E (val q) v - mvfderiv I F (val q) v‖ ≤
        Hd * Real.sqrt (g.inner (val q) v v))
    (hnorm : ∀ u : TangentSpace Iint q,
      g.inner (val q) (mfderiv Iint I val q u) (mfderiv Iint I val q u) =
        ĝ.inner q u u)
    (u : TangentSpace Iint q) :
    |mvfderiv Iint (fun z : Mint => ℓ (E (val z))) q u - mvfderiv Iint φ q u| ≤
      Mconst * (Hd * Real.sqrt (ĝ.inner q u u)) := by
  have hEval : MDifferentiableAt Iint 𝓘(ℝ, H) (fun z : Mint => E (val z)) q :=
    hE.comp q hval
  have hFval : MDifferentiableAt Iint 𝓘(ℝ, H) (fun z : Mint => F (val z)) q :=
    hF.comp q hval
  have e1 : mvfderiv Iint (fun z : Mint => ℓ (E (val z))) q u =
      ℓ (mvfderiv I E (val q) (mfderiv Iint I val q u)) := by
    rw [mvfderiv_clm_comp ℓ hEval u, mvfderiv_comp_val E val q hE hval u]
  have e2 : mvfderiv Iint φ q u =
      ℓ (mvfderiv I F (val q) (mfderiv Iint I val q u)) := by
    rw [← mvfderiv_congr hev u]
    exact (mvfderiv_clm_comp ℓ hFval u).trans
      (congrArg ℓ (mvfderiv_comp_val F val q hF hval u))
  have h4 := hder (mfderiv Iint I val q u)
  rw [hnorm u] at h4
  rw [e1, e2, ← map_sub]
  exact (hM _).trans (mul_le_mul_of_nonneg_left h4 hM0)

section Composition

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']

theorem mvfderiv_comp_hasFDerivAt {f : M' → F'} {x : M'}
    (hf : MDifferentiableAt I' 𝓘(ℝ, F') f x) {φ : F' → G'} {φ' : F' →L[ℝ] G'}
    (hφ : HasFDerivAt φ φ' (f x)) (v : TangentSpace I' x) :
    mvfderiv I' (fun y => φ (f y)) x v = φ' (mvfderiv I' f x v) := by
  have h := hφ.hasMFDerivAt.comp x hf.hasMFDerivAt
  rw [DifferentialGeometry.Analysis.mvfderiv_apply,
    DifferentialGeometry.Analysis.mvfderiv_apply]
  change mfderiv I' 𝓘(ℝ, G') (φ ∘ f) x v = _
  rw [h.mfderiv]
  rfl

end Composition

omit [IsManifold I ∞ M] [IsManifold Iint ∞ Mint] in
theorem mvfderiv_affineHeight {η : M → ℝ} {x : M}
    (hη : MDifferentiableAt I 𝓘(ℝ, ℝ) η x) (a R : ℝ) (u : TangentSpace I x) :
    mvfderiv I (fun y => (η y - a) / R) x u = R⁻¹ * mvfderiv I η x u := by
  have h1 : HasDerivAt (fun t : ℝ => t - a) 1 (η x) := by
    convert HasDerivAt.sub (hasDerivAt_id (η x)) (hasDerivAt_const (x := η x) a) using 1
    · ext t
      simp
    · norm_num
  have hφ : HasDerivAt (fun t : ℝ => (t - a) / R) (1 / R) (η x) :=
    HasDerivAt.div_const h1 R
  rw [mvfderiv_comp_hasFDerivAt hη hφ.hasFDerivAt u]
  simp only [one_div, ContinuousLinearMap.toSpanSingleton_apply]
  ring

section ConstSmul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mvfderiv_const_smul
    {F : M → EuclideanSpace ℝ (Fin 2)} {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) F x) (c : ℝ) :
    mvfderiv (I := I) (c • F) x = c • mvfderiv (I := I) F x := by
  have hh := mvfderiv_smul (a := fun _z : M => c) mdifferentiableAt_const hF
  rw [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at hh
  exact hh

end ConstSmul


section PiLp

variable {κ : Type*} [Fintype κ] {W : κ → Type*} [∀ t, NormedAddCommGroup (W t)]
  [∀ t, InnerProductSpace ℝ (W t)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

theorem mvfderiv_piLp_apply {F : M' → PiLp 2 W} {x : M'}
    (hF : MDifferentiableAt I' 𝓘(ℝ, PiLp 2 W) F x) (w : TangentSpace I' x) (t : κ) :
    mvfderiv I' F x w t = mvfderiv I' (fun y => F y t) x w :=
  (DifferentialGeometry.Analysis.mvfderiv_comp_hasFDerivAt hF
    (PiLp.proj 2 W t).hasFDerivAt w).symm

end PiLp

section Component

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]

theorem mvfderiv_component_apply (χ : M → EuclideanSpace ℝ (Fin 2)) {y : M}
    (hχ : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) χ y)
    (w : TangentSpace I y) (j : Fin 2) :
    mvfderiv I (fun z => χ z j) y w = mvfderiv I χ y w j :=
  (mvfderiv_piLp_apply hχ w j).symm

end Component


theorem mfderiv_comp_prodMap_id_apply {EZ ES EN : Type*} [NormedAddCommGroup EZ]
    [NormedSpace ℝ EZ] [NormedAddCommGroup ES] [NormedSpace ℝ ES] [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] {HZ HS HN : Type*} [TopologicalSpace HZ] [TopologicalSpace HS]
    [TopologicalSpace HN] {IZ : ModelWithCorners ℝ EZ HZ} {IS : ModelWithCorners ℝ ES HS}
    {IN : ModelWithCorners ℝ EN HN} {Z S N : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z]
    [TopologicalSpace S] [ChartedSpace HS S] [TopologicalSpace N] [ChartedSpace HN N]
    (Ψ : ℝ × Z → N) (φ : S → Z) (q : ℝ × S)
    (hΨ : MDifferentiableAt (𝓘(ℝ, ℝ).prod IZ) IN Ψ (q.1, φ q.2))
    (hφ : MDifferentiableAt IS IZ φ q.2) (v : TangentSpace (𝓘(ℝ, ℝ).prod IS) q) :
    mfderiv (𝓘(ℝ, ℝ).prod IS) IN (fun q : ℝ × S => Ψ (q.1, φ q.2)) q v =
      mfderiv (𝓘(ℝ, ℝ).prod IZ) IN Ψ (q.1, φ q.2) (v.1, mfderiv IS IZ φ q.2 v.2) := by
  have hf : (fun q : ℝ × S => Ψ (q.1, φ q.2)) = Ψ ∘ Prod.map id φ := rfl
  rw [hf, mfderiv_comp q hΨ (mdifferentiableAt_id.prodMap' hφ),
    mfderiv_prodMap mdifferentiableAt_id hφ, mfderiv_id]
  rfl

theorem mvfderiv_pair {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} {T : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (hT : MDifferentiableAt I 𝓘(ℝ, ℝ) T x)
    (v : TangentSpace I x) :
    mvfderiv I (fun z => (f z, T z)) x v = (mvfderiv I f x v, mvfderiv I T x v) := by
  have hP : MDifferentiableAt I 𝓘(ℝ, F × ℝ) (fun z => (f z, T z)) x := hf.prodMk_space hT
  have h1 := mvfderiv_clm_comp (Iint := I) (ContinuousLinearMap.fst ℝ F ℝ) hP v
  have h2 := mvfderiv_clm_comp (Iint := I) (ContinuousLinearMap.snd ℝ F ℝ) hP v
  exact Prod.ext h1.symm h2.symm

theorem mvfderiv_real_sub_const (c x v : ℝ) :
    mvfderiv (I := 𝓘(ℝ, ℝ)) (fun y : ℝ => y - c) x v = v := by
  simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, fderiv_sub_const, fderiv_fun_id]
  rfl

end DifferentialGeometry.Analysis


namespace DifferentialGeometry.Analysis

theorem abs_mvfderiv_comp_div_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) {P : ℝ}
    (hP : ∀ s, |deriv f s| ≤ P) {c : ℝ} (hc : 0 < c) {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) (v : TangentSpace I x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => f (u y / c)) x ∧
      |mvfderiv I (fun y => f (u y / c)) x v| ≤ P / c * |mvfderiv I u x v| := by
  have hd : HasDerivAt (fun s => f (s / c)) (deriv f (u x / c) * (1 / c)) (u x) :=
    hasDerivAt_comp_div hf c (u x)
  refine ⟨hd.differentiableAt.comp_mdifferentiableAt hu, ?_⟩
  have hchain : mvfderiv I (fun y => f (u y / c)) x v =
      (deriv f (u x / c) * (1 / c)) * mvfderiv I u x v := by
    rw [mvfderiv_comp_hasFDerivAt hu hd.hasFDerivAt v]
    simp [mul_comm]
  rw [hchain, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hc)]
  calc |deriv f (u x / c)| * (1 / c) * |mvfderiv I u x v| ≤
        P * (1 / c) * |mvfderiv I u x v| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hP _) (one_div_pos.mpr hc).le)
          (abs_nonneg _)
    _ = P / c * |mvfderiv I u x v| := by ring

theorem surjective_mfderiv_clm_equiv_comp {EM HM M F G : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : F ≃L[ℝ] G) {f : M → F} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (hs : Surjective (mfderiv I 𝓘(ℝ, F) f x)) :
    Surjective (mfderiv I 𝓘(ℝ, G) (fun y => L (f y)) x) := by
  intro v
  obtain ⟨w, hw⟩ := hs (L.symm v)
  refine ⟨w, ?_⟩
  have h := L.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt
  have hcomp : mfderiv I 𝓘(ℝ, G) (fun y => L (f y)) x w =
      (L : F →L[ℝ] G) (mfderiv I 𝓘(ℝ, F) f x w) :=
    congrArg (fun T => T w) h.mfderiv
  rw [hcomp, hw]
  exact L.apply_symm_apply v

section CompOfPointwise

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {G : Type*} [TopologicalSpace G] {I : ModelWithCorners ℝ E' G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem contMDiff_comp_of_contDiffAt {f : M → H} {Ψ : H → H}
    (hf : ContMDiff I 𝓘(ℝ, H) ∞ f) (hΨ : ∀ p, ContDiffAt ℝ ∞ Ψ (f p)) :
    ContMDiff I 𝓘(ℝ, H) ∞ (Ψ ∘ f) :=
  fun p => (hΨ p).contMDiffAt.comp p (hf p)

end CompOfPointwise

end DifferentialGeometry.Analysis
