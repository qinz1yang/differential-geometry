module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat


open scoped Manifold ContDiff _root_.Topology
open TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
theorem codRestr_contMDiffAt
    {A B : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H B]
    {W : Opens B} {f : A → B} (hmem : ∀ y, f y ∈ W) {x : A}
    (hf : ContMDiffAt I I (∞ : WithTop ℕ∞) f x) :
    ContMDiffAt I I (∞ : WithTop ℕ∞) (fun y => (⟨f y, hmem y⟩ : W)) x := by
  rw [contMDiffAt_iff] at hf ⊢
  obtain ⟨hcont, hdiff⟩ := hf
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    (by simpa [Function.comp_def] using hcont), ?_⟩
  convert hdiff using 2
  funext y
  rfl

def nestedOpen {U V : Opens M} : Opens U :=
  ⟨Subtype.val ⁻¹' (V : Set M), V.isOpen.preimage continuous_subtype_val⟩

def flatNestedEquiv {U V : Opens M} (hVU : V ≤ U) :
    V ≃ nestedOpen (M := M) (U := U) (V := V) where
  toFun x := ⟨⟨x.1, hVU x.2⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

noncomputable def flatNestedDiffeo {U V : Opens M} (hVU : V ≤ U) :
    V ≃ₘ⟮I, I⟯ nestedOpen (M := M) (U := U) (V := V) where
  toEquiv := flatNestedEquiv (M := M) hVU
  contMDiff_toFun := by
    intro x
    exact codRestr_contMDiffAt (fun y => y.2) (contMDiff_inclusion hVU).contMDiffAt
  contMDiff_invFun := by
    intro x
    apply codRestr_contMDiffAt (fun y => y.2)
    exact ((contMDiff_subtype_val (I := I) (U := U)).comp
      (contMDiff_subtype_val (I := I)
        (U := nestedOpen (M := M) (U := U) (V := V)))).contMDiffAt

omit [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
theorem flatNested_mfderiv {U V : Opens M} (hVU : V ≤ U) (x : V) :
    mfderiv I I (flatNestedDiffeo (H := H) (I := I) (M := M) hVU :
      V → nestedOpen (M := M) (U := U) (V := V)) x =
      ContinuousLinearMap.id Real E := by
  let F := flatNestedDiffeo (H := H) (I := I) (M := M) hVU
  have hF : MDifferentiableAt I I
      (F : V → nestedOpen (M := M) (U := U) (V := V)) x :=
    F.contMDiff.contMDiffAt.mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hval : MDifferentiableAt I I
      (Subtype.val : nestedOpen (M := M) (U := U) (V := V) → U) (F x) :=
    (contMDiff_subtype_val (I := I)
      (U := nestedOpen (M := M) (U := U) (V := V))).contMDiffAt.mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hcomp := mfderiv_comp x hval hF
  change mfderiv I I (Opens.inclusion hVU : V → U) x =
    (mfderiv I I (Subtype.val : nestedOpen (M := M) (U := U) (V := V) → U) (F x)).comp
      (mfderiv I I (F : V → nestedOpen (M := M) (U := U) (V := V)) x) at hcomp
  rw [mfderiv_opens_incl (I := I) hVU x,
    mfderiv_subtype_val (I := I) (nestedOpen (M := M) (U := U) (V := V)) (F x)] at hcomp
  ext v
  have hv := DFunLike.congr_fun hcomp v
  change v = mfderiv I I (F : V → nestedOpen (M := M) (U := U) (V := V)) x v at hv
  exact hv.symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [T2Space M]
    [SigmaCompactSpace M] in
private theorem metric_ext
    {U : Opens M} {g g' : SmoothRiemannianMetric I U}
    (h : ∀ (x : U) (v w : TangentSpace I x), g.inner x v w = g'.inner x v w) :
    g = g' := by
  obtain ⟨i₁, s₁, p₁, b₁, c₁⟩ := g
  obtain ⟨i₂, s₂, p₂, b₂, c₂⟩ := g'
  have hi : i₁ = i₂ :=
    funext fun x => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => h x v w
  subst hi
  rfl

omit [T2Space M] [SigmaCompactSpace M] [CompleteSpace E]
    [NeZero (Module.finrank ℝ E)] in
theorem restrictSubset_pull
    {U V : Opens M} (hVU : V ≤ U)
    [T2Space U]
    [T2Space V]
    (g : SmoothRiemannianMetric I U) :
    g.restrictOpenOfSubset (I := I) hVU =
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
        (g.restrictOpen (I := I) (nestedOpen (M := M) (U := U) (V := V)))
        (flatNestedDiffeo (H := H) (I := I) (M := M) hVU) := by
  apply metric_ext
  intro x v w
  rw [SmoothRiemannianMetric.restrictSubset_inner,
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner,
    SmoothRiemannianMetric.restrictOpen_inner,
    flatNested_mfderiv (I := I)]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem metricDerivNorm_eq_of_pullbackMetric
    {P Q : Type*} [TopologicalSpace P] [ChartedSpace H P]
    [TopologicalSpace Q] [ChartedSpace H Q]
    [IsManifold I ∞ P] [IsManifold I ∞ Q]
    [T2Space P]
    [T2Space Q]
    [IsManifold I 1 P] [IsManifold I 2 P]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) P]
    [IsManifold I 1 Q] [IsManifold I 2 Q]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) Q]
    (A B C : SmoothRiemannianMetric I P)
    (gk gInf gRef : SmoothRiemannianMetric I Q)
    (F : P ≃ₘ⟮I, I⟯ Q)
    (hA : A = DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gk F)
    (hB : B = DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gInf F)
    (hC : C = DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef F)
    (a : Nat) (x : P) :
    metricDerivNorm (I := I) a A B C x =
      metricDerivNorm (I := I) a gk gInf gRef (F x) := by
  subst A
  subst B
  subst C
  exact Convergence.CovariantDerivative.metricDerivNorm_pullback (E := E) (H := H) (I := I)
    (M := P) (N := Q) gk gInf gRef F a x

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricDerivNorm_flat
    {U V : Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [T2Space U]
    [T2Space V]
    (gk gInf gRef : SmoothRiemannianMetric I U) (a : Nat) (x : V) :
    metricDerivNorm (I := I) a
        (gk.restrictOpenOfSubset (I := I) hVU)
        (gInf.restrictOpenOfSubset (I := I) hVU)
        (gRef.restrictOpenOfSubset (I := I) hVU) x =
      metricDerivNorm (I := I) a gk gInf gRef (Opens.inclusion hVU x) := by
  let W := nestedOpen (M := M) (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I W.isOpen)
  let : IsManifold I 1 V :=
    IsManifold.of_le (I := I) (M := V) (n := ∞) (by decide)
  let : IsManifold I 2 V :=
    IsManifold.of_le (I := I) (M := V) (n := ∞) (by decide)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) V := by
    change IsManifold I ∞ V
    infer_instance
  let : IsManifold I 1 W :=
    IsManifold.of_le (I := I) (M := W) (n := ∞) (by decide)
  let : IsManifold I 2 W :=
    IsManifold.of_le (I := I) (M := W) (n := ∞) (by decide)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) W := by
    change IsManifold I ∞ W
    infer_instance
  let F := flatNestedDiffeo (H := H) (I := I) (M := M) hVU
  calc
    metricDerivNorm (I := I) a
        (gk.restrictOpenOfSubset (I := I) hVU)
        (gInf.restrictOpenOfSubset (I := I) hVU)
        (gRef.restrictOpenOfSubset (I := I) hVU) x =
      metricDerivNorm (I := I) a (gk.restrictOpen (I := I) W)
        (gInf.restrictOpen (I := I) W)
        (gRef.restrictOpen (I := I) W) (F x) :=
      metricDerivNorm_eq_of_pullbackMetric (E := E) (H := H) (I := I)
        (gk.restrictOpenOfSubset (I := I) hVU)
        (gInf.restrictOpenOfSubset (I := I) hVU)
        (gRef.restrictOpenOfSubset (I := I) hVU)
        (gk.restrictOpen (I := I) W)
        (gInf.restrictOpen (I := I) W)
        (gRef.restrictOpen (I := I) W) F
        (restrictSubset_pull (I := I) hVU gk)
        (restrictSubset_pull (I := I) hVU gInf)
        (restrictSubset_pull (I := I) hVU gRef) a x
    _ = metricDerivNorm (I := I) a gk gInf gRef ((F x : W) : U) :=
      DerivativeNorm.Restriction.metricDerivNorm_restrictOpen (I := I) gk gInf gRef W a (F x)
    _ = metricDerivNorm (I := I) a gk gInf gRef (Opens.inclusion hVU x) := by
      rfl


end DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat
