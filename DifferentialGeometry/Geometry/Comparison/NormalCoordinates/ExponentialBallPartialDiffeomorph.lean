module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Exponential.GaussLemma.Pullback
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

public section


set_option autoImplicit false

open Set Function Manifold
open scoped Topology Manifold ContDiff

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.NormalCoordinates



section GenericGlue

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H]
  {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {n : WithTop ℕ∞}

theorem exists_partial_diffeomorph_of_is_local_diffeomorph_on_inj_on [Nonempty M]
    {f : M → N} {s : Set M} (hf : IsLocalDiffeomorphOn I J n f s)
    (hs : IsOpen s) (hinj : InjOn f s) :
    ∃ Φ : PartialDiffeomorph I J M N n,
      Φ.source = s ∧ Φ.target = f '' s ∧ EqOn Φ f s := by
  classical
  have htgt : IsOpen (f '' s) := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨φ, hxφ, hEq⟩ := hf ⟨x, hx⟩
    refine ⟨φ '' (s ∩ φ.source), ?_, ?_, ⟨x, ⟨hx, hxφ⟩, (hEq hxφ).symm⟩⟩
    · rintro z ⟨x', ⟨hx's, hx'φ⟩, rfl⟩
      exact ⟨x', hx's, hEq hx'φ⟩
    · exact φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (hs.inter φ.open_source) inter_subset_right
  have hinv : ContMDiffOn J I n (invFunOn f s) (f '' s) := by
    apply contMDiffOn_of_locally_contMDiffOn
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨φ, hxφ, hEq⟩ := hf ⟨x, hx⟩
    refine ⟨φ '' (s ∩ φ.source),
      φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (hs.inter φ.open_source) inter_subset_right,
      ⟨x, ⟨hx, hxφ⟩, (hEq hxφ).symm⟩, ?_⟩
    have hsub : φ '' (s ∩ φ.source) ⊆ φ.target := by
      rintro z ⟨x', ⟨_, hx'φ⟩, rfl⟩
      exact φ.toPartialEquiv.map_source hx'φ
    refine ((φ.symm.contMDiffOn.mono hsub).mono inter_subset_right).congr ?_
    rintro z ⟨-, x', ⟨hx's, hx'φ⟩, rfl⟩
    have h2 : f x' = φ x' := hEq hx'φ
    have hmem : invFunOn f s (φ x') ∈ s := invFunOn_mem ⟨x', hx's, h2⟩
    have happ : f (invFunOn f s (φ x')) = φ x' := invFunOn_eq ⟨x', hx's, h2⟩
    have h1 : φ.toPartialEquiv.symm (φ x') = x' := φ.toPartialEquiv.left_inv hx'φ
    change invFunOn f s (φ x') = φ.toPartialEquiv.symm (φ x')
    rw [h1]
    exact hinj hmem hx's (by rw [happ, h2])
  refine ⟨{
    toFun := f
    invFun := invFunOn f s
    source := s
    target := f '' s
    map_source' := fun x hx => ⟨x, hx, rfl⟩
    map_target' := fun y ⟨x', hx', hxy⟩ => invFunOn_mem ⟨x', hx', hxy⟩
    left_inv' := fun x hx => hinj.leftInvOn_invFunOn hx
    right_inv' := fun y ⟨x', hx', hxy⟩ => invFunOn_eq ⟨x', hx', hxy⟩
    open_source := hs
    open_target := htgt
    contMDiffOn_toFun := hf.contMDiffOn
    contMDiffOn_invFun := hinv }, rfl, rfl, fun x _ => rfl⟩

end GenericGlue

section GeneralExpBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

open DifferentialGeometry.Geometry.Exponential

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
    [T2Space (TangentBundle I M)] in
theorem exists_exponential_ball_partial_diffeomorph
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ}
    (hr : ENNReal.ofReal (Real.sqrt (InjectivityRadius.metricUpperConst (I := I) g p) * r) <
      InjectivityRadius.injRadius (I := I) g p)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I 1
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (Metric.ball (0 : E) r)) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1,
      Φ.source = Metric.ball (0 : E) r ∧
      Φ.target = (fun v : E =>
        (expMap (I := I) g p (show TangentSpace I p from v) : M)) ''
          Metric.ball (0 : E) r ∧
      EqOn Φ (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
        (Metric.ball (0 : E) r) :=
  exists_partial_diffeomorph_of_is_local_diffeomorph_on_inj_on hloc Metric.isOpen_ball
    (InjectivityRadius.injOn_expMap_modelBall_of_ofReal_lt_injRadius (I := I) g p hr)

omit [NeZero (Module.finrank ℝ E)] in
theorem exponential_map_is_local_diffeomorph_on_ball
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ}
    (hr : r ≤ GaussLemma.expMapC2Radius (I := I) g p) :
    IsLocalDiffeomorphOn 𝓘(ℝ, E) I 1
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (Metric.ball (0 : E) r) := by
  have : IsManifold I 1 M := by
    have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (by decide : (1 : ℕ∞) ≤ ⊤)
    exact IsManifold.of_le h1
  rintro ⟨x, hx⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hxR : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p := lt_of_lt_of_le hx hr
  have hsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source := by
    have h := GaussLemma.ball_subset_normalChartAt_target (I := I) g p hxR
    rwa [NormalCoordinates.normalChartAt_target_eq] at h
  exact ⟨NormalCoordinates.expMapDiffeo (I := I) g p, hsrc,
    fun y hy => (NormalCoordinates.expMapDiffeo_apply_eq (I := I) g p hy).symm⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_exponential_ball_partial_diffeomorph_of_lt
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ}
    (hrinj : ENNReal.ofReal (Real.sqrt (InjectivityRadius.metricUpperConst (I := I) g p) * r) <
      InjectivityRadius.injRadius (I := I) g p)
    (hrC2 : r ≤ GaussLemma.expMapC2Radius (I := I) g p) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1,
      Φ.source = Metric.ball (0 : E) r ∧
      Φ.target = (fun v : E =>
        (expMap (I := I) g p (show TangentSpace I p from v) : M)) ''
          Metric.ball (0 : E) r ∧
      EqOn Φ (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
        (Metric.ball (0 : E) r) :=
  exists_exponential_ball_partial_diffeomorph (I := I) g p hrinj
    (exponential_map_is_local_diffeomorph_on_ball (I := I) g p hrC2)

end GeneralExpBall

section FramedExpBall

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
    [T2Space (TangentBundle I M)] in
theorem exists_framed_exponential_ball_partial_diffeomorph
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ}
    (hr : ENNReal.ofReal r < InjectivityRadius.framedInjRadius (I := I) g p)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I 1
      (framedExpMap (I := I) g p)
      (Metric.ball (0 : E) r)) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1,
      Φ.source = Metric.ball (0 : E) r ∧
      Φ.target = framedExpMap (I := I) g p '' Metric.ball (0 : E) r ∧
      EqOn Φ (framedExpMap (I := I) g p)
        (Metric.ball (0 : E) r) :=
  exists_partial_diffeomorph_of_is_local_diffeomorph_on_inj_on hloc Metric.isOpen_ball
    (InjectivityRadius.injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius (I := I) g p hr)

theorem framed_exponential_map_is_local_diffeomorph_on_ball
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ}
    (hr : r ≤ GaussLemma.metricCoerciveExpRadius (I := I) g p) :
    IsLocalDiffeomorphOn 𝓘(ℝ, E) I 1
      (framedExpMap (I := I) g p)
      (Metric.ball (0 : E) r) := by
  have : IsManifold I 1 M := by
    have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (by decide : (1 : ℕ∞) ≤ ⊤)
    exact IsManifold.of_le h1
  rintro ⟨x, hx⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hxGp : ‖x‖ < GaussLemma.metricCoerciveExpRadius (I := I) g p := lt_of_lt_of_le hx hr
  have hxR : ‖normalFrame (I := I) g p x‖ <
      GaussLemma.expMapC2Radius (I := I) g p := by
    apply GaussLemma.norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) g p
    simpa only [normalFrame_sqrt] using hxGp
  have hsrc : x ∈ (framedExpDiffeo (I := I) g p).source := by
    rw [framedExp_source]
    exact GaussLemma.mem_expMapDiffeo_source_of_norm_lt_radius (I := I) g p hxR
  exact ⟨framedExpDiffeo (I := I) g p, hsrc,
    fun y hy => (framedExp_eq_expMap (I := I) g p hy).symm⟩

theorem exists_framed_exponential_ball_partial_diffeomorph_of_lt
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ}
    (hrinj : ENNReal.ofReal r < InjectivityRadius.framedInjRadius (I := I) g p)
    (hrC2 : r ≤ GaussLemma.metricCoerciveExpRadius (I := I) g p) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1,
      Φ.source = Metric.ball (0 : E) r ∧
      Φ.target = framedExpMap (I := I) g p '' Metric.ball (0 : E) r ∧
      EqOn Φ (framedExpMap (I := I) g p)
        (Metric.ball (0 : E) r) :=
  exists_framed_exponential_ball_partial_diffeomorph (I := I) g p hrinj
    (framed_exponential_map_is_local_diffeomorph_on_ball (I := I) g p hrC2)

end FramedExpBall



end DifferentialGeometry.Geometry.Comparison.NormalCoordinates
