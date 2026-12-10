module

public import DifferentialGeometry.Geometry.Metric.Pullback.Cross
public import DifferentialGeometry.Geometry.Metric.Pullback.FinitePullbackMetric
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Group.Units.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.AddGroupWithTop
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.WithTop
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.ENat.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

section LocalFrame

omit [FiniteDimensional ℝ E] in
theorem contMDiffAt_tangent_symmL_frame {n : WithTop ℕ∞} (x₀ : M) (v : E) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) n
      (fun x => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) x
        ((trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ x v)) x₀ := by
  rw [contMDiffAt_section_iff]
  set e := trivializationAt E (TangentSpace I : M → Type _) x₀
  refine (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x₀)] with x hx
  rw [e.symmL_apply hx, e.apply_mk_symm hx]

theorem contMDiffAt_tangent_clm_section_of_symmL_apply {n : WithTop ℕ∞}
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {V₂ : M → Type*} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
    [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
    [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
    [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    (φ : ∀ x : M, TangentSpace I x →L[ℝ] V₂ x) (x₀ : M)
    (h : ∀ v : E, ContMDiffAt I (I.prod 𝓘(ℝ, F₂)) n
      (fun x => TotalSpace.mk' F₂ (E := V₂) x
        (φ x ((trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ x v))) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F₂)) n
      (fun x => TotalSpace.mk' (E →L[ℝ] F₂)
        (E := fun x : M => TangentSpace I x →L[ℝ] V₂ x) x (φ x)) x₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_pointwise
  intro v
  let e₂ := trivializationAt F₂ V₂ x₀
  have he₂ : x₀ ∈ e₂.baseSet := mem_baseSet_trivializationAt F₂ V₂ x₀
  have hv := (contMDiffAt_section_iff (F := F₂) (E := V₂) x₀).mp (h v)
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [e₂.open_baseSet.mem_nhds he₂] with x hx
  change (e₂.continuousLinearMapAt ℝ x)
      ((φ x) ((trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ x v)) = _
  rw [show ⇑(e₂.continuousLinearMapAt ℝ x) = ⇑(e₂.linearMapAt ℝ x) from rfl,
    e₂.coe_linearMapAt_of_mem hx]

end LocalFrame

section Pullback

variable {n s m : WithTop ℕ∞}

def finitePullbackInner
    (g : ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))
    (f : Diffeomorph I J M N s) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (mfderiv I J f x) :
      (TangentSpace J (f x) →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)).comp
    ((g.inner (f x)).comp (mfderiv I J f x))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] in
@[simp]
theorem finitePullbackInner_apply
    (g : ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))
    (f : Diffeomorph I J M N s) (x : M) (v w : TangentSpace I x) :
    finitePullbackInner g f x v w = g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) :=
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem withTop_ne_zero_of_add_one_le (hms : m + 1 ≤ s) : s ≠ 0 := by
  rintro rfl
  rw [nonpos_iff_eq_zero, add_eq_zero] at hms
  exact one_ne_zero hms.2

omit [FiniteDimensional ℝ F] in
theorem contMDiffAt_finitePullbackInner
    (g : ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))
    (f : Diffeomorph I J M N s) (hmn : m ≤ n) (hms : m + 1 ≤ s) (x₀ : M) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) m
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (finitePullbackInner g f x)) x₀ := by
  have hE : FiniteDimensional ℝ E := inferInstance
  have h := DifferentialGeometry.Geometry.contMDiffAt_pullbackMetricCoefficients
    (I := I) (J := J) (M := M) (N := N) (n := n) (s := s) (m := m)
    g hmn hms (f.contMDiff.contMDiffAt (x := x₀))
  simpa [finitePullbackInner, Bundle.ContMDiffRiemannianMetric.pullbackInner] using h

def finitePullbackMetric
    (g : ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))
    (f : Diffeomorph I J M N s) (hmn : m ≤ n) (hms : m + 1 ≤ s) :
    ContMDiffRiemannianMetric I m E (TangentSpace I : M → Type _) where
  inner x := finitePullbackInner g f x
  symm x v w := by
    simp only [finitePullbackInner_apply]
    exact g.symm _ _ _
  pos x v hv := by
    have hs : s ≠ 0 := withTop_ne_zero_of_add_one_le hms
    have hne : f.mfderivToContinuousLinearEquiv hs x v ≠ 0 :=
      (f.mfderivToContinuousLinearEquiv hs x).map_ne_zero_iff.mpr hv
    exact g.pos (f x) _ hne
  isVonNBounded x := by
    have hs : s ≠ 0 := withTop_ne_zero_of_add_one_le hms
    let e := f.mfderivToContinuousLinearEquiv hs x
    have hb := (g.isVonNBounded (f x)).image
      (e.symm : TangentSpace J (f x) →L[ℝ] TangentSpace I x)
    have hset : {v : TangentSpace I x | finitePullbackInner g f x v v < 1} =
        ((e.symm : TangentSpace J (f x) →L[ℝ] TangentSpace I x) : _ → _) ''
          {w : TangentSpace J (f x) | g.inner (f x) w w < 1} := by
      rw [ContinuousLinearEquiv.coe_coe, e.image_symm_eq_preimage]
      rfl
    rw [hset]
    exact hb
  contMDiff x₀ := contMDiffAt_finitePullbackInner g f hmn hms x₀

omit [FiniteDimensional ℝ F] in
@[simp]
theorem finitePullbackMetric_inner
    (g : ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))
    (f : Diffeomorph I J M N s) (hmn : m ≤ n) (hms : m + 1 ≤ s)
    (x : M) (v w : TangentSpace I x) :
    (finitePullbackMetric g f hmn hms).inner x v w =
      g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) :=
  rfl

omit [FiniteDimensional ℝ F] in
theorem finitePullbackMetric_eq_pullback
    (g : ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))
    (f : Diffeomorph I J M N s) (hmn : m ≤ n) (hms : m + 1 ≤ s) :
    finitePullbackMetric g f hmn hms =
      Bundle.ContMDiffRiemannianMetric.pullback g f f.contMDiff
        (fun x => by
          have hs : s ≠ 0 := withTop_ne_zero_of_add_one_le hms
          rw [← f.mfderivToContinuousLinearEquiv_coe hs]
          exact (f.mfderivToContinuousLinearEquiv hs x).injective)
        hmn hms := by
  apply Bundle.ContMDiffRiemannianMetric.ext_inner
  intro x v w
  rw [finitePullbackMetric_inner,
    Bundle.ContMDiffRiemannianMetric.pullback_inner]

omit [FiniteDimensional ℝ E] in
theorem contMDiffRiemannianMetric_ext_inner
    {g h : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)}
    (hinner : ∀ (x : M) (v w : TangentSpace I x), g.inner x v w = h.inner x v w) :
    g = h := by
  obtain ⟨gi, gs, gp, gb, gc⟩ := g
  obtain ⟨hi, hs, hp, hb, hc⟩ := h
  have hfield : gi = hi :=
    funext fun x =>
      ContinuousLinearMap.ext fun v =>
        ContinuousLinearMap.ext fun w => hinner x v w
  subst hfield
  rfl

theorem finitePullbackMetric_refl_inner
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hmn : m ≤ n) (hms : m + 1 ≤ s) (x : M) (v w : TangentSpace I x) :
    (finitePullbackMetric g (Diffeomorph.refl I M s) hmn hms).inner x v w = g.inner x v w := by
  rw [finitePullbackMetric_inner,
    show mfderiv I I (Diffeomorph.refl I M s) x v = v from by
      change mfderiv I I (id : M → M) x v = v
      rw [mfderiv_id]
      rfl,
    show mfderiv I I (Diffeomorph.refl I M s) x w = w from by
      change mfderiv I I (id : M → M) x w = w
      rw [mfderiv_id]
      rfl]
  rfl

theorem finitePullbackMetric_refl
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (hns : n + 1 ≤ s) :
    finitePullbackMetric g (Diffeomorph.refl I M s) le_rfl hns = g :=
  contMDiffRiemannianMetric_ext_inner fun x v w => finitePullbackMetric_refl_inner g le_rfl hns x v w

theorem finitePullbackMetric_trans_inner
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : Type*} [TopologicalSpace L] {K : ModelWithCorners ℝ W L}
    {P : Type*} [TopologicalSpace P] [ChartedSpace L P] [IsManifold K ∞ P]
    {m' : WithTop ℕ∞}
    (g : ContMDiffRiemannianMetric K n W (TangentSpace K : P → Type _))
    (Φ : Diffeomorph I J M N s) (Ψ : Diffeomorph J K N P s)
    (hm'n : m' ≤ n) (hm's : m' + 1 ≤ s) (hmm' : m ≤ m') (hms : m + 1 ≤ s) (hmn : m ≤ n)
    (x : M) (v w : TangentSpace I x) :
    (finitePullbackMetric (finitePullbackMetric g Ψ hm'n hm's) Φ hmm' hms).inner x v w =
      (finitePullbackMetric g (Φ.trans Ψ) hmn hms).inner x v w := by
  have hs : s ≠ 0 := withTop_ne_zero_of_add_one_le hms
  rw [finitePullbackMetric_inner, finitePullbackMetric_inner, finitePullbackMetric_inner]
  have hcomp : mfderiv I K (Φ.trans Ψ : M → P) x =
      (mfderiv J K (Ψ : N → P) (Φ x)).comp (mfderiv I J (Φ : M → N) x) :=
    mfderiv_comp x (Ψ.contMDiff.mdifferentiableAt hs) (Φ.contMDiff.mdifferentiableAt hs)
  rw [hcomp]
  rfl

end Pullback

section Smooth

omit [FiniteDimensional ℝ F] in
theorem finitePullbackMetric_inner_eq_pullbackMetricCross_inner [T2Space M]
    {m : WithTop ℕ∞} (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (hmn : m ≤ ∞) (hms : m + 1 ≤ ∞) (x : M) (v w : TangentSpace I x) :
    (finitePullbackMetric g Φ hmn hms).inner x v w =
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ).inner x v w := by
  rw [finitePullbackMetric_inner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]

omit [FiniteDimensional ℝ F] in
theorem finitePullbackMetric_eq_pullbackMetricCross [T2Space M]
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (hms : (∞ : WithTop ℕ∞) + 1 ≤ ∞) :
    finitePullbackMetric g Φ le_rfl hms = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ :=
  SmoothRiemannianMetric.ext_inner fun x v w =>
    finitePullbackMetric_inner_eq_pullbackMetricCross_inner g Φ le_rfl hms x v w

end Smooth

omit [FiniteDimensional ℝ F] in
theorem exists_pullbackMetric_of_contMDiffDiffeomorph
    (K s r : ℕ) (hrK : r ≤ K) (hrs : r + 1 ≤ s)
    (g : ContMDiffRiemannianMetric J (K : WithTop ℕ∞) F (TangentSpace J : N → Type _))
    (f : Diffeomorph I J M N (s : WithTop ℕ∞)) :
    ∃ h : ContMDiffRiemannianMetric I (r : WithTop ℕ∞)
        E (TangentSpace I : M → Type _),
      ∀ (x : M) (v w : TangentSpace I x),
        h.inner x v w = g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have hs : (s : WithTop ℕ∞) ≠ 0 := by
    exact_mod_cast Nat.ne_zero_of_lt ((Nat.succ_pos r).trans_le hrs)
  exact ⟨Bundle.ContMDiffRiemannianMetric.pullback g f f.contMDiff
      (fun x => by
        rw [← f.mfderivToContinuousLinearEquiv_coe hs]
        exact (f.mfderivToContinuousLinearEquiv hs x).injective)
      (by exact_mod_cast hrK) (by exact_mod_cast hrs),
    fun x v w => by
      rw [Bundle.ContMDiffRiemannianMetric.pullback_inner]⟩

end DifferentialGeometry.Geometry
