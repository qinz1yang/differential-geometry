module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Norm
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Metric.Convergence.BackgroundJetComparison
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Derivative

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Topology.Manifold

universe u


theorem derivWithin_add_of_eq {f₁ f₂ : ℝ → ℝ} {T : Set ℝ} {s d₁ d₂ : ℝ}
    (h₁ : derivWithin f₁ T s = d₁) (h₂ : derivWithin f₂ T s = d₂)
    (hdiff : UniqueDiffWithinAt ℝ T s →
      DifferentiableWithinAt ℝ f₁ T s ∧ DifferentiableWithinAt ℝ f₂ T s) :
    derivWithin (fun a => f₁ a + f₂ a) T s = d₁ + d₂ := by
  by_cases hu : UniqueDiffWithinAt ℝ T s
  · obtain ⟨hf₁, hf₂⟩ := hdiff hu
    rw [derivWithin_fun_add hf₁ hf₂, h₁, h₂]
  · have e0 : ∀ f : ℝ → ℝ, derivWithin f T s = 0 := fun f =>
      derivWithin_zero_of_not_uniqueDiffWithinAt (f := f) hu
    rw [e0, ← h₁, ← h₂, e0, e0, add_zero]
section Restriction

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

def _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.mono {h : ℝ → SmoothRiemannianMetric J N}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {F : N → M} {U U' : Set N} {times : Set ℝ}
    {order order' : ℕ} {eps eps' : ℝ}
    (C : Neck.MetricComparisonOn h g F U times order eps)
    (hU : U' ⊆ U) (horder : order' ≤ order) (heps : eps ≤ eps') :
    Neck.MetricComparisonOn h g F U' times order' eps' where
  pullback := C.pullback
  pullback_eq s y hy := C.pullback_eq s y (hU hy)
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ b s hs y hy := C.jet_succ b s hs y (hU hy)
  equivalence := by
    intro s hs y hy v
    have hnn : 0 ≤ (h s).inner y v v := DifferentialGeometry.metric_inner_self_nonneg (h s) y v
    obtain ⟨hlo, hhi⟩ := C.equivalence s hs y (hU hy) v
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) hnn
    · exact mul_le_mul_of_nonneg_right (by linarith) hnn
  close a b hab s hs y hy :=
    le_trans (C.close a b (hab.trans horder) s hs y (hU hy)) heps

end Restriction
section Composition

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

structure MetricTransportedErrorTower {k : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {F : P → M} {V : Set P} {times' : Set ℝ}
    {order' : ℕ} {eps : ℝ} (c : Neck.MetricComparisonOn k g F V times' order' eps)
    (h : ℝ → SmoothRiemannianMetric J N) (G : N → P)
    (U : Set N) (times : Set ℝ) (order : ℕ) (K : ℝ) where
  tower : ℕ → ℝ → Tensor0SField (I := J) (M := N) (n := ∞) 2
  zero_eq : ∀ s, ∀ y ∈ U, ∀ v : Fin 2 → TangentSpace J y,
    tower 0 s y v = c.jet 0 s (G y) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y (v q))
  succ_eq : ∀ b s, s ∈ times → ∀ y ∈ U, ∀ v : Fin 2 → TangentSpace J y,
    tower (b + 1) s y v = derivWithin (fun a => tower b a y v) times s
  differentiableWithinAt : ∀ b s, s ∈ times → UniqueDiffWithinAt ℝ times s →
    ∀ y ∈ U, ∀ v : Fin 2 → TangentSpace J y,
      DifferentiableWithinAt ℝ (fun a => tower b a y v) times s
  close : ∀ a b, a + 2 * b ≤ order → ∀ s ∈ times, ∀ y ∈ U,
    tensor02CovDerivNormWith (I := J) a (tower b s) (h s) (h s) y ≤ K * eps


omit [SigmaCompactSpace N] in
theorem quadratic_comparison_of_error_norm
    (g : SmoothRiemannianMetric J N)
    (P A : Tensor0SField (I := J) (M := N) (n := ∞) 2) (x : N) {eps : ℝ}
    (hzero : ∀ v : Fin 2 → TangentSpace J x,
      A x v = P x v - g.inner x (v 0) (v 1))
    (hbound : tensor02CovDerivNormWith (I := J) 0 A g g x ≤ eps)
    (v : TangentSpace J x) :
    (1 - eps) * g.inner x v v ≤ P x (fun _ => v) ∧
      P x (fun _ => v) ≤ (1 + eps) * g.inner x v v := by
  have hnonneg : 0 ≤ g.inner x v v := by
    rcases eq_or_ne v 0 with hv | hv
    · rw [hv]; simp
    · exact (g.pos x v hv).le
  have habs := TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq_mul_prod g x 2 (A x) (fun _ => v)
  have hproduct : (∏ _j : Fin 2, Real.sqrt (g.inner x v v)) = g.inner x v v := by
    simp only [Fin.prod_univ_two, Real.mul_self_sqrt hnonneg]
  rw [hproduct, hzero (fun _ => v)] at habs
  have hn : Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) g x 2 (A x)) ≤ eps := hbound
  have hh := abs_le.mp (habs.trans (mul_le_mul_of_nonneg_right hn hnonneg))
  constructor <;> nlinarith [hh.1, hh.2]

omit [T2Space M] [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.hasDerivWithinAt_jet
    {h : ℝ → SmoothRiemannianMetric J N} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {F : N → M} {U : Set N} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (c : Neck.MetricComparisonOn h g F U times order eps) {b : ℕ} {s : ℝ} {x : N}
    (hs : s ∈ times) (hx : x ∈ U)
    (hdiff : ∀ v : Fin 2 → TangentSpace J x,
      DifferentiableWithinAt ℝ (fun a => c.jet b a x v) times s) :
    HasDerivWithinAt (fun a => c.jet b a x) (c.jet (b + 1) s x) times s := by
  let basis := Module.finBasis ℝ (TangentSpace J x)
  apply TensorField.Coordinates.tensor0S_hasDerivWithinAt_of_components basis
  intro slots
  change HasDerivWithinAt (fun a => c.jet b a x (fun j => basis (slots j)))
    (c.jet (b + 1) s x (fun j => basis (slots j))) times s
  rw [c.jet_succ b s hs x hx]
  exact (hdiff (fun j => basis (slots j))).hasDerivWithinAt

def _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.trans {h : ℝ → SmoothRiemannianMetric J N}
    {k : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {G : N → P} {F : P → M} {U : Set N} {V : Set P} {times times' : Set ℝ}
    {order order' : ℕ} {alpha eps K : ℝ}
    (c₁ : Neck.MetricComparisonOn h k G U times order alpha)
    (c₂ : Neck.MetricComparisonOn k g F V times' order' eps)
    (T : MetricTransportedErrorTower c₂ h G U times order K)
    (hGV : ∀ y ∈ U, G y ∈ V)
    (hG : ∀ y ∈ U, MDifferentiableAt J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y)
    (hF : ∀ y ∈ U, MDifferentiableAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (G y))
    (hc₁ : ∀ b s, s ∈ times → UniqueDiffWithinAt ℝ times s → ∀ y ∈ U,
      ∀ v : Fin 2 → TangentSpace J y,
        DifferentiableWithinAt ℝ (fun a => c₁.jet b a y v) times s) :
    Neck.MetricComparisonOn h g (fun y => F (G y)) U times order (alpha + K * eps) where
  pullback s := c₁.pullback s + T.tower 0 s
  pullback_eq := by
    intro s y hy v
    have h1 : c₁.pullback s y v =
        (k s).inner (G y) (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y (v 0)) (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y (v 1)) :=
      c₁.pullback_eq s y hy v
    have h2 : T.tower 0 s y v = c₂.jet 0 s (G y) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y (v q)) :=
      T.zero_eq s y hy v
    have h3 : c₂.jet 0 s (G y) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y (v q)) =
        c₂.pullback s (G y) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y (v q)) -
          (k s).inner (G y) (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y (v 0)) (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y (v 1)) :=
      c₂.jet_zero s (G y) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y (v q))
    have h4 : c₂.pullback s (G y) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y (v q)) =
        (g s).inner (F (G y))
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (G y) (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y (v 0)))
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (G y) (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y (v 1))) :=
      c₂.pullback_eq s (G y) (hGV y hy) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y (v q))
    have hchain : ∀ z : TangentSpace J y,
        mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun r => F (G r)) y z =
          mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (G y) (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y z) := by
      intro z
      simpa only [Function.comp_def] using
        mfderiv_comp_apply (I := J) (I' := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (I'' := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) y (hF y hy) (hG y hy) z
    change c₁.pullback s y v + T.tower 0 s y v =
      (g s).inner (F (G y)) (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun r => F (G r)) y (v 0))
        (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun r => F (G r)) y (v 1))
    rw [h1, h2, h3, h4, hchain (v 0), hchain (v 1)]
    ring
  jet b s := c₁.jet b s + T.tower b s
  jet_zero := by
    intro s y v
    change c₁.jet 0 s y v + T.tower 0 s y v =
      c₁.pullback s y v + T.tower 0 s y v - (h s).inner y (v 0) (v 1)
    rw [c₁.jet_zero s y v]
    ring
  jet_succ := by
    intro b s hs y hy v
    change c₁.jet (b + 1) s y v + T.tower (b + 1) s y v =
      derivWithin (fun a => c₁.jet b a y v + T.tower b a y v) times s
    exact (derivWithin_add_of_eq (c₁.jet_succ b s hs y hy v).symm
      (T.succ_eq b s hs y hy v).symm
      (fun hu => ⟨hc₁ b s hs hu y hy v, T.differentiableWithinAt b s hs hu y hy v⟩)).symm
  equivalence := by
    intro s hs y hy v
    refine quadratic_comparison_of_error_norm (J := J) (h s)
      (c₁.pullback s + T.tower 0 s) (c₁.jet 0 s + T.tower 0 s) y
      (eps := alpha + K * eps) ?_ ?_ v
    · intro w
      change c₁.jet 0 s y w + T.tower 0 s y w =
        c₁.pullback s y w + T.tower 0 s y w - (h s).inner y (w 0) (w 1)
      rw [c₁.jet_zero s y w]
      ring
    · refine le_trans (DifferentialGeometry.Geometry.Connection.tensor02CovDerivNorm_add_le (J := J) 0 (c₁.jet 0 s)
        (T.tower 0 s) (h s) (h s) y) ?_
      exact add_le_add (c₁.close 0 0 (by simp) s hs y hy) (T.close 0 0 (by simp) s hs y hy)
  close := by
    intro a b hab s hs y hy
    refine le_trans (DifferentialGeometry.Geometry.Connection.tensor02CovDerivNorm_add_le (J := J) a (c₁.jet b s)
      (T.tower b s) (h s) (h s) y) ?_
    exact add_le_add (c₁.close a b hab s hs y hy) (T.close a b hab s hs y hy)

end Composition

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {h : ℝ → SmoothRiemannianMetric I N} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
  {F : N → M} {U : Set N} {times : Set ℝ} {order : ℕ} {eps : ℝ}

omit [SigmaCompactSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.jet_succ_eq_derivWithin
    (c : Neck.MetricComparisonOn h g F U times order eps) {b : ℕ} {s : ℝ} {x : N}
    (hs : s ∈ times) (hx : x ∈ U) (hunique : UniqueDiffWithinAt ℝ times s)
    (hdiff : ∀ v : Fin 2 → TangentSpace I x,
      DifferentiableWithinAt ℝ (fun a => c.jet b a x v) times s) :
    c.jet (b + 1) s x = derivWithin (fun a => c.jet b a x) times s :=
  ((DifferentialGeometry.Geometry.Neck.MetricComparisonOn.hasDerivWithinAt_jet c hs hx hdiff).derivWithin hunique).symm

end

end DifferentialGeometry.Geometry.Metric
