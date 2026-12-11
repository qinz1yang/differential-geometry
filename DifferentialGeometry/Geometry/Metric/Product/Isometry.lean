module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Geometry.Metric.Pullback.Euclidean
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Commute
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup W] [NormedSpace Real W]

private theorem prod_linear_snd_zero
    (L : (V × Real) ≃L[Real] (W × Real))
    (hsnd : ∀ u v, (L u).2 * (L v).2 = u.2 * v.2) (v : V) :
    (L (v, 0)).2 = 0 := by
  have h := hsnd (v, 0) (v, 0)
  have hz : (L (v, 0)).2 * (L (v, 0)).2 = 0 := by
    simpa using h
  exact mul_self_eq_zero.mp hz

private theorem prod_linear_symm_snd_zero
    (L : (V × Real) ≃L[Real] (W × Real))
    (hsnd : ∀ u v, (L u).2 * (L v).2 = u.2 * v.2) (w : W) :
    (L.symm (w, 0)).2 = 0 := by
  have h := hsnd (L.symm (w, 0)) (L.symm (w, 0))
  rw [L.apply_symm_apply] at h
  have hz : (L.symm (w, 0)).2 * (L.symm (w, 0)).2 = 0 := by
    simpa using h
  exact mul_self_eq_zero.mp hz

private def prodLinearHorizontal
    (L : (V × Real) ≃L[Real] (W × Real))
    (hsnd : ∀ u v, (L u).2 * (L v).2 = u.2 * v.2) : V ≃L[Real] W where
  toFun v := (L (v, 0)).1
  invFun w := (L.symm (w, 0)).1
  left_inv v := by
    have h := L.symm_apply_apply (v, 0)
    have hz := prod_linear_snd_zero L hsnd v
    have hpair : ((L (v, 0)).1, 0) = L (v, 0) := Prod.ext rfl hz.symm
    dsimp only
    rw [hpair]
    exact congrArg Prod.fst h
  right_inv w := by
    have h := L.apply_symm_apply (w, 0)
    have hz := prod_linear_symm_snd_zero L hsnd w
    have hpair : ((L.symm (w, 0)).1, 0) = L.symm (w, 0) := Prod.ext rfl hz.symm
    dsimp only
    rw [hpair]
    exact congrArg Prod.fst h
  map_add' v w := by
    have h := congrArg Prod.fst (L.map_add (v, 0) (w, 0))
    simpa using h
  map_smul' a v := by
    have h := congrArg Prod.fst (L.map_smul a (v, 0))
    simpa using h
  continuous_toFun := continuous_fst.comp (L.continuous.comp
    (continuous_id.prodMk continuous_const))
  continuous_invFun := continuous_fst.comp (L.symm.continuous.comp
    (continuous_id.prodMk continuous_const))

theorem exists_linearEquiv_prod_isometry_splitting
    (b : V →L[Real] V →L[Real] Real) (c : W →L[Real] W →L[Real] Real)
    (hc : ∀ w : W, w ≠ 0 → 0 < c w w)
    (L : (V × Real) ≃L[Real] (W × Real))
    (hmetric : ∀ u v, c (L u).1 (L v).1 + (L u).2 * (L v).2 =
      b u.1 v.1 + u.2 * v.2)
    (hsnd : ∀ u v, (L u).2 * (L v).2 = u.2 * v.2) :
    ∃ A : V ≃L[Real] W, ∃ ε : Real,
      (ε = 1 ∨ ε = -1) ∧
      (∀ v s, L (v, s) = (A v, ε * s)) ∧
      ∀ v w, c (A v) (A w) = b v w := by
  let A := prodLinearHorizontal L hsnd
  let ε := (L (0, 1)).2
  have heps : ε = 1 ∨ ε = -1 := by
    have h := hsnd (0, 1) (0, 1)
    simp only [one_mul] at h
    exact mul_self_eq_one_iff.mp h
  have hvzero : (L (0, 1)).1 = 0 := by
    by_contra hne
    have hpos := hc _ hne
    have h := hmetric (0, 1) (0, 1)
    rw [hsnd] at h
    simp only [map_zero, zero_add] at h
    linarith
  have hvertical (s : Real) : L (0, s) = (0, ε * s) := by
    have hpair : ((0 : V), s) = s • ((0 : V), (1 : Real)) := by simp
    rw [hpair, map_smul]
    apply Prod.ext
    · simp [hvzero]
    · change s * ε = ε * s
      exact mul_comm _ _
  refine ⟨A, ε, heps, ?_, ?_⟩
  · intro v s
    have hpair : (v, s) = (v, 0) + (0, s) := by simp
    rw [hpair, map_add, hvertical]
    apply Prod.ext
    · change (L (v, 0)).1 + 0 = A v
      exact add_zero _
    · change (L (v, 0)).2 + ε * s = ε * s
      rw [prod_linear_snd_zero L hsnd, zero_add]
  · intro v w
    have h := hmetric (v, 0) (w, 0)
    rw [hsnd] at h
    change c (L (v, 0)).1 (L (w, 0)).1 = b v w
    simpa only [mul_zero, add_zero] using h

end DifferentialGeometry

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [PreconnectedSpace M]

private theorem not_level_of_lt {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hx : f x = f y) (hz : f y = f z) : False := by
  have hxz : x ≠ z := by linarith
  let t : ℝ := (z - y) / (z - x)
  have ht0 : 0 < t := by
    apply div_pos (by linarith) (by linarith)
  have ht1 : 0 < 1 - t := by
    rw [show (1 : ℝ) - t = (y - x) / (z - x) by
      simp only [t]
      field_simp
      ring]
    exact div_pos (by linarith) (by linarith)
  have hsum : t + (1 - t) = 1 := by ring
  have hkey := hf.2 (Set.mem_univ x) (Set.mem_univ z) hxz ht0 ht1 hsum
  have harg : t • x + (1 - t) • z = y := by
    simp only [t, smul_eq_mul]
    field_simp
    ring
  rw [harg, smul_eq_mul, smul_eq_mul] at hkey
  nlinarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem prod_snd_eq_of_preserves_height
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f)
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (M × ℝ))
    (hheight : ∀ x, f (Φ x).2 = f x.2) (y y₀ : M) (s : ℝ) :
    (Φ (y, s)).2 = (Φ (y₀, s)).2 := by
  let gs : M → ℝ := fun z => (Φ (z, s)).2
  have hpair : Continuous (fun z : M => (z, s)) :=
    continuous_id.prodMk continuous_const
  have hcont : Continuous gs :=
    continuous_snd.comp (Φ.continuous.comp hpair)
  have himg : IsPreconnected (gs '' Set.univ) :=
    isPreconnected_univ.image gs hcont.continuousOn
  have hord : Set.OrdConnected (gs '' Set.univ) := himg.ordConnected
  have hlev : ∀ z, f (gs z) = f s := fun z => hheight (z, s)
  have key : ∀ a b, a ∈ gs '' Set.univ → b ∈ gs '' Set.univ → a < b → False := by
    intro a b ha hb hab
    have hmid : (a + b) / 2 ∈ gs '' Set.univ :=
      hord.out' ha hb ⟨by linarith, by linarith⟩
    obtain ⟨z, -, hz⟩ := hmid
    obtain ⟨za, -, hza⟩ := ha
    obtain ⟨zb, -, hzb⟩ := hb
    have hfa : f a = f ((a + b) / 2) := by
      conv_lhs => rw [← hza]
      conv_rhs => rw [← hz]
      exact (hlev za).trans (hlev z).symm
    have hfb : f ((a + b) / 2) = f b := by
      conv_lhs => rw [← hz]
      conv_rhs => rw [← hzb]
      exact (hlev z).trans (hlev zb).symm
    exact not_level_of_lt (x := a) (y := (a + b) / 2) (z := b) hf (by linarith) (by linarith) hfa hfb
  by_contra hne
  have ha : gs y ∈ gs '' Set.univ := ⟨y, Set.mem_univ _, rfl⟩
  have hb : gs y₀ ∈ gs '' Set.univ := ⟨y₀, Set.mem_univ _, rfl⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key _ _ ha hb hlt
  · exact key _ _ hb ha hlt


omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [PreconnectedSpace M] in
private theorem product_snd_mfderiv
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (M × ℝ))
    (r : ℝ) (y : M) (v : TangentSpace I y) :
    mfderiv I 𝓘(ℝ) (fun z : M => (Φ (z, r)).2) y v =
      (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ (y, r) (v, 0)).2 := by
  have hΦ := Φ.mdifferentiable (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hin : MDifferentiableAt I (I.prod 𝓘(ℝ)) (fun z : M => (z, r)) y :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hcomp : MDifferentiableAt I (I.prod 𝓘(ℝ)) (fun z : M => Φ (z, r)) y :=
    (hΦ (y, r)).comp y hin
  have h₁ := mfderiv_comp_apply y mdifferentiableAt_snd hcomp v
  have h₂ := mfderiv_comp_apply y (hΦ (y, r)) hin v
  rw [mfderiv_snd] at h₁
  rw [mfderiv_prod_left] at h₂
  exact h₁.trans (congrArg Prod.snd h₂)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [PreconnectedSpace M] in
private theorem product_snd_mfderiv_vertical
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (M × ℝ))
    (y : M) (s a : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => (Φ (y, t)).2) s a =
      (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ (y, s) (0, a)).2 := by
  have hΦ := Φ.mdifferentiable (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hin : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun t : ℝ => (y, t)) s :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hcomp : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun t : ℝ => Φ (y, t)) s :=
    (hΦ (y, s)).comp s hin
  have h₁ := mfderiv_comp_apply s mdifferentiableAt_snd hcomp a
  have h₂ := mfderiv_comp_apply s (hΦ (y, s)) hin a
  rw [mfderiv_snd] at h₁
  rw [mfderiv_prod_right] at h₂
  exact h₁.trans (congrArg Prod.snd h₂)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem prod_snd_mfderiv_horizontal_eq_zero
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f)
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (M × ℝ))
    (hheight : ∀ x, f (Φ x).2 = f x.2) (y : M) (s : ℝ)
    (v : TangentSpace I y) :
    (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ (y, s) (v, 0)).2 = 0 := by
  have hv := (product_snd_mfderiv Φ s y v).symm
  have hconst : ∀ z, (Φ (z, s)).2 = (Φ (y, s)).2 := fun z =>
    prod_snd_eq_of_preserves_height hf Φ hheight z y s
  have hfun : (fun z : M => (Φ (z, s)).2) = fun _ => (Φ (y, s)).2 := funext hconst
  have hzero : mfderiv I 𝓘(ℝ) (fun z : M => (Φ (z, s)).2) y = 0 := by
    rw [hfun, mfderiv_const]
  rw [hv, hzero]
  rfl


omit [I.Boundaryless] in
private theorem prod_fst_mfderiv_vertical_eq_zero
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f)
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (M × ℝ))
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g.prod (euclideanMetric (E := ℝ))) Φ =
      g.prod (euclideanMetric (E := ℝ)))
    (hheight : ∀ x, f (Φ x).2 = f x.2) (y : M) (s a : ℝ) :
    (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ (y, s) (0, a)).1 = 0 := by
  let T : TangentSpace (I.prod 𝓘(ℝ)) (y, s) →L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ)) (Φ (y, s)) :=
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ (y, s)
  let L : TangentSpace I y →L[ℝ] TangentSpace I (Φ (y, s)).1 :=
    (ContinuousLinearMap.fst ℝ (TangentSpace I (Φ (y, s)).1)
        (TangentSpace 𝓘(ℝ) (Φ (y, s)).2)).comp
      (T.comp (ContinuousLinearMap.inl ℝ (TangentSpace I y) (TangentSpace 𝓘(ℝ) s)))
  have hL (v : TangentSpace I y) : L v = (T (v, 0)).1 := rfl
  have hsnd : ∀ v : TangentSpace I y, (T (v, 0)).2 = 0 := fun v =>
    prod_snd_mfderiv_horizontal_eq_zero hf Φ hheight y s v
  have hinjT : Function.Injective T := by
    rw [show T = (Φ.mfderivToContinuousLinearEquiv (by decide : (∞ : ℕ∞ω) ≠ 0) (y, s) :
      TangentSpace (I.prod 𝓘(ℝ)) (y, s) →L[ℝ] TangentSpace (I.prod 𝓘(ℝ)) (Φ (y, s)))
        from rfl]
    exact (Φ.mfderivToContinuousLinearEquiv (by decide : (∞ : ℕ∞ω) ≠ 0) (y, s)).injective
  have hinjL : Function.Injective L := by
    intro v w hvw
    have hT : T (v, (0 : ℝ)) = T (w, (0 : ℝ)) := by
      apply Prod.ext
      · rw [← hL v, ← hL w]
        exact hvw
      · rw [hsnd v, hsnd w]
    have hpair : (v, (0 : ℝ)) = (w, (0 : ℝ)) := hinjT hT
    exact congrArg Prod.fst hpair
  have hdim : Module.finrank ℝ (TangentSpace I y) =
      Module.finrank ℝ (TangentSpace I (Φ (y, s)).1) := rfl
  have hsurjL : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinjL
  have horth : ∀ v : TangentSpace I y,
      g.inner (Φ (y, s)).1 (L v) ((T (0, a)).1) = 0 := by
    intro v
    let vE : E := show E from v
    have hsrc : (g.prod (euclideanMetric (E := ℝ))).inner (y, s) (v, 0) (0, a) = 0 := by
      change (g.prod (euclideanMetric (E := ℝ))).inner (y, s)
        (show TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y, s) from (vE, (0 : ℝ)))
        (show TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y, s) from ((0 : E), a)) = 0
      rw [SmoothRiemannianMetric.prod_inner]
      change g.inner y vE (0 : TangentSpace I y) + inner ℝ (0 : ℝ) a = 0
      simp
    have htgt : (g.prod (euclideanMetric (E := ℝ))).inner (Φ (y, s))
        (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ (y, s) (v, 0))
        (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ (y, s) (0, a)) =
        g.inner (Φ (y, s)).1 (L v) ((T (0, a)).1) := by
      let W : E × ℝ := show E × ℝ from
        mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ (y, s) (v, 0)
      let Z : E × ℝ := show E × ℝ from
        mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ (y, s) (0, a)
      change (g.prod (euclideanMetric (E := ℝ))).inner (Φ (y, s))
        (show TangentSpace (I.prod 𝓘(ℝ, ℝ)) (Φ (y, s)) from W)
        (show TangentSpace (I.prod 𝓘(ℝ, ℝ)) (Φ (y, s)) from Z) =
        g.inner (Φ (y, s)).1 (L v) ((T (0, a)).1)
      rw [SmoothRiemannianMetric.prod_inner]
      change g.inner (Φ (y, s)).1 W.1 Z.1 + inner ℝ W.2 Z.2 =
        g.inner (Φ (y, s)).1 (L v) ((T (0, a)).1)
      have hW1 : W.1 = L v := by
        change (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ (y, s) (v, 0)).1 = L v
        exact (hL v).symm
      have hW2 : W.2 = 0 := hsnd v
      have hZ1 : Z.1 = (T (0, a)).1 := rfl
      rw [hW1, hW2, hZ1]
      simp
    have hpb : (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g.prod (euclideanMetric (E := ℝ))) Φ).inner
        (y, s) (v, 0) (0, a) = 0 := by
      rw [hmetric]
      exact hsrc
    have hinner := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner (g.prod (euclideanMetric (E := ℝ))) Φ
      (y, s) (v, 0) (0, a)
    rw [hinner, htgt] at hpb
    exact hpb
  have hw : g.inner (Φ (y, s)).1 ((T (0, a)).1) ((T (0, a)).1) = 0 := by
    obtain ⟨v, hv⟩ := hsurjL ((T (0, a)).1)
    nth_rewrite 1 [← hv]
    exact horth v
  by_contra hne
  have hpos := g.pos (Φ (y, s)).1 (T (0, a)).1 hne
  rw [hw] at hpos
  exact lt_irrefl 0 hpos

theorem isometry_prod_real_eq_prodCongr_of_preserves_height
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → ℝ} (hfconv : StrictConvexOn ℝ univ f)
    (hfmin : ∀ t, f 0 ≤ f t)
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (M × ℝ))
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g.prod (euclideanMetric (E := ℝ))) Φ =
      g.prod (euclideanMetric (E := ℝ)))
    (hheight : ∀ x, f (Φ x).2 = f x.2) :
    ∃ (φ : M ≃ₘ⟮I, I⟯ M) (ψ : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ),
      Φ = φ.prodCongr ψ ∧ DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g φ = g ∧
        (ψ = Diffeomorph.refl 𝓘(ℝ) ℝ ∞ ∨
          ψ = (ContinuousLinearEquiv.neg ℝ).toDiffeomorph) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have := hM
    refine ⟨Diffeomorph.refl I M ∞, Diffeomorph.refl 𝓘(ℝ) ℝ ∞, ?_, ?_, Or.inl rfl⟩
    · apply Diffeomorph.ext
      intro x
      exact isEmptyElim x.1
    · rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_refl]
  · obtain ⟨y₀⟩ := hM
    have hsnd : ∀ (x : M × ℝ) (v : TangentSpace I x.1),
        (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ x
          (show TangentSpace (I.prod 𝓘(ℝ)) x from (v, 0))).2 = 0 := by
      rintro ⟨y, s⟩ v
      exact prod_snd_mfderiv_horizontal_eq_zero hfconv Φ hheight y s v
    have hfst : ∀ (x : M × ℝ) (a : ℝ),
        (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ x
          (show TangentSpace (I.prod 𝓘(ℝ)) x from (0, a))).1 = 0 := by
      rintro ⟨y, s⟩ a
      exact prod_fst_mfderiv_vertical_eq_zero g hfconv Φ hmetric hheight y s a
    obtain ⟨φ, ψ, hsplit⟩ :=
      DifferentialGeometry.exists_prod_diffeomorph_of_mfderiv_off_diagonal_zero
        Φ hfst hsnd y₀
    refine ⟨φ, ψ, ?_, ?_, ?_⟩
    · apply Diffeomorph.ext
      intro x
      exact hsplit x.1 x.2
    · have hΦ : Φ = φ.prodCongr ψ := by
        apply Diffeomorph.ext
        intro x
        exact hsplit x.1 x.2
      rw [hΦ, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_prodCongr] at hmetric
      apply SmoothRiemannianMetric.ext_inner
      intro y v w
      have h := congrArg (fun q : SmoothRiemannianMetric (I.prod 𝓘(ℝ)) (M × ℝ) =>
        q.inner (y, 0) (show TangentSpace (I.prod 𝓘(ℝ)) (y, 0) from (v, 0))
          (show TangentSpace (I.prod 𝓘(ℝ)) (y, 0) from (w, 0))) hmetric
      rw [SmoothRiemannianMetric.prod_inner, SmoothRiemannianMetric.prod_inner] at h
      change (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g φ).inner y v w +
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (euclideanMetric (E := ℝ)) ψ).inner
            (0 : ℝ) 0 0 =
        g.inner y v w + (euclideanMetric (E := ℝ)).inner (0 : ℝ) 0 0 at h
      have hzψ : (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (euclideanMetric (E := ℝ)) ψ).inner 0 0 0 = 0 := by
        rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
        simp
      have hzE : (euclideanMetric (E := ℝ)).inner (0 : ℝ) 0 0 = 0 := by
        simp
      rw [hzψ, hzE, add_zero, add_zero] at h
      exact h
    · have hψf : ∀ r, f (ψ r) = f r := by
        intro r
        have h := hheight (y₀, r)
        rw [hsplit y₀ r] at h
        simpa using h
      have hfuniq : ∀ t, f t = f 0 → t = 0 := by
        intro t ht
        by_contra hne
        have hkey := hfconv.2 (Set.mem_univ t) (Set.mem_univ (0 : ℝ)) hne
          (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
          (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
        have harg : (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • (0 : ℝ) = t / 2 := by ring
        rw [harg] at hkey
        have hval : (1 / 2 : ℝ) • f t + (1 / 2 : ℝ) • f 0 = f 0 := by
          rw [ht]
          ring
        rw [hval] at hkey
        linarith [hfmin (t / 2)]
      have hψ0 : ψ 0 = 0 := hfuniq (ψ 0) (hψf 0)
      have hψmetric :
          DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (euclideanMetric (E := ℝ)) ψ =
            euclideanMetric := by
        apply SmoothRiemannianMetric.ext_inner
        intro r a b
        have h := congrArg (fun q : SmoothRiemannianMetric (I.prod 𝓘(ℝ)) (M × ℝ) =>
          q.inner (y₀, r) (show TangentSpace (I.prod 𝓘(ℝ)) (y₀, r) from (0, a))
            (show TangentSpace (I.prod 𝓘(ℝ)) (y₀, r) from (0, b))) hmetric
        rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, SmoothRiemannianMetric.prod_inner,
          SmoothRiemannianMetric.prod_inner] at h
        have hsnda : (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ (y₀, r) (0, a)).2 =
            mfderiv 𝓘(ℝ) 𝓘(ℝ) ψ r a := by
          rw [← product_snd_mfderiv_vertical Φ y₀ r a]
          rw [show (fun t : ℝ => (Φ (y₀, t)).2) = ψ from funext fun t =>
            congrArg Prod.snd (hsplit y₀ t)]
          rfl
        have hsndb : (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ (y₀, r) (0, b)).2 =
            mfderiv 𝓘(ℝ) 𝓘(ℝ) ψ r b := by
          rw [← product_snd_mfderiv_vertical Φ y₀ r b]
          rw [show (fun t : ℝ => (Φ (y₀, t)).2) = ψ from funext fun t =>
            congrArg Prod.snd (hsplit y₀ t)]
          rfl
        rw [hfst (y₀, r) a, hfst (y₀, r) b, hsnda, hsndb] at h
        change g.inner (Φ (y₀, r)).1
              (0 : TangentSpace I (Φ (y₀, r)).1) 0 +
            (euclideanMetric (E := ℝ)).inner (Φ (y₀, r)).2
              (show ℝ from (mfderiv 𝓘(ℝ) 𝓘(ℝ) ψ r) a)
              (show ℝ from (mfderiv 𝓘(ℝ) 𝓘(ℝ) ψ r) b) =
          g.inner y₀ (0 : TangentSpace I y₀) 0 +
            (euclideanMetric (E := ℝ)).inner r
              (show ℝ from a) (show ℝ from b) at h
        have hzΦ : g.inner (Φ (y₀, r)).1 (0 : TangentSpace I (Φ (y₀, r)).1) 0 = 0 := by
          simp
        have hzy : g.inner y₀ (0 : TangentSpace I y₀) 0 = 0 := by
          simp
        rw [hzΦ, hzy, zero_add, zero_add] at h
        change inner ℝ (show ℝ from (mfderiv 𝓘(ℝ) 𝓘(ℝ) ψ r) a)
            (show ℝ from (mfderiv 𝓘(ℝ) 𝓘(ℝ) ψ r) b) =
          inner ℝ (show ℝ from a) (show ℝ from b) at h
        rw [Real.inner_apply, Real.inner_apply] at h
        rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
        change inner ℝ (show ℝ from (mfderiv 𝓘(ℝ) 𝓘(ℝ) ψ r) a)
            (show ℝ from (mfderiv 𝓘(ℝ) 𝓘(ℝ) ψ r) b) =
          inner ℝ (show ℝ from a) (show ℝ from b)
        rw [Real.inner_apply, Real.inner_apply]
        simpa only [mul_comm] using h
      obtain ⟨ε, hε, haff⟩ :=
        DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.real_affine_of_pullbackMetric_eq_euclidean ψ hψmetric
      have hψε : ∀ r, ψ r = ε * r := by
        intro r
        rw [haff r, hψ0]
        ring
      rcases hε with rfl | rfl
      · left
        apply Diffeomorph.ext
        intro r
        rw [hψε r]
        simp
      · right
        apply Diffeomorph.ext
        intro r
        rw [hψε r]
        simp

end DifferentialGeometry.Geometry

end
