module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import DifferentialGeometry.Topology.Double.NegativeTransition
public import DifferentialGeometry.Topology.Manifold.OpenCoverAtlas
public import DifferentialGeometry.Topology.VectorField.Pushforward
public import DifferentialGeometry.Topology.VectorField.Transport
public import DifferentialGeometry.Geometry.VectorField.DoubleExtension

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold Topology TopologicalSpace Bundle
open scoped ContDiff Topology Manifold

namespace DifferentialGeometry.Topology

private theorem exists_doubleAtlas_chartSmoothness
    {M E H F G : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (B : Set M) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] [ChartedSpace G B] (J : ModelWithCorners ℝ F G)
    [IsManifold J ∞ B] [BoundarylessManifold J B]
    (L : (F × ℝ) ≃L[ℝ] E)
    (r : C(M, ℝ)) (hr : ∀ b : B, r b.val = 0)
    (hz : ∀ x, r x = 0 → x ∈ B) (hn : ∀ x, 0 ≤ r x)
    (hI : ∀ x, 0 < r x → I.IsInteriorPoint x)
    {a : ℝ} (c : C(B × Icc (0 : ℝ) a, M))
    (hheight : ∀ q, r (c q) = q.2.val)
    (hsmall : ∀ x, r x ≤ a → x ∈ range c) (hc : IsEmbedding c) (ha : 0 < a)
    (d : Diffeomorph (J.prod 𝓘(ℝ, ℝ)) I
      (doublePositiveStrip B (a := a)) (doublePositiveBand r (a := a)) ∞)
    (hd : ∀ q, (d q).val = c (q.val.1, ⟨q.val.2, q.property.1.le, q.property.2.le⟩)) :
    ∃ A : ChartedSpace E (Double B), let _ := A;
      IsManifold 𝓘(ℝ, E) ∞ (Double B) ∧
      T2Space (Double B) ∧
      ContMDiffOn I 𝓘(ℝ, E) ∞ (doublePositive B) {x | 0 < r x} ∧
      ContMDiffOn I 𝓘(ℝ, E) ∞ (doubleNegative B) {x | 0 < r x} ∧
      ContMDiffOn 𝓘(ℝ, E) I ∞ (doubleFold B) {z | 0 < doubleHeight B r hr z} ∧
      ContMDiffOn 𝓘(ℝ, E) I ∞ (doubleFold B) {z | doubleHeight B r hr z < 0} ∧
      (∀ b : B, ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
        (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b) {q | |q.2| < a}) ∧
      (∀ b : B, ContMDiffOn 𝓘(ℝ, E) (J.prod 𝓘(ℝ, ℝ)) ∞
        (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b).symm
        {z | |doubleHeight B r hr z| < a}) := by
  let K := Bool ⊕ B
  let VK : K → Type := fun k => match k with | .inl _ => E | .inr _ => F × ℝ
  let WK : K → Type := fun k => match k with | .inl _ => H | .inr _ => ModelProd G ℝ
  let NK : K → Type := fun k => match k with | .inl _ => M | .inr _ => B × ℝ
  let _ : ∀ k, NormedAddCommGroup (VK k) := by rintro (i | b) <;> exact inferInstance
  let _ : ∀ k, NormedSpace ℝ (VK k) := by rintro (i | b) <;> exact inferInstance
  let _ : ∀ k, TopologicalSpace (WK k) := by rintro (i | b) <;> exact inferInstance
  let _ : ∀ k, TopologicalSpace (NK k) := by rintro (i | b) <;> exact inferInstance
  let _ : ∀ k, ChartedSpace (WK k) (NK k) := by rintro (i | b) <;> exact inferInstance
  let Q : ∀ k, ModelWithCorners ℝ (VK k) (WK k) := fun k =>
    match k with | .inl _ => I | .inr _ => J.prod 𝓘(ℝ, ℝ)
  let _ : ∀ k, IsManifold (Q k) ∞ (NK k) := by rintro (i | b) <;> exact inferInstance
  let C : ∀ k, VK k ≃L[ℝ] E := fun k =>
    match k with | .inl _ => ContinuousLinearEquiv.refl ℝ E | .inr _ => L
  let e : ∀ k, OpenPartialHomeomorph (NK k) (Double B) := fun k => match k with
    | .inl false => doublePositivePatch B r hr hn
    | .inl true => doubleNegativePatch B r hr hn
    | .inr b => doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b
  have hcover : ∀ z : Double B, ∃ k, z ∈ (e k).target := by
    intro z
    rcases lt_trichotomy 0 (doubleHeight B r hr z) with hp | he | hm
    · exact ⟨.inl false, hp⟩
    · have hb : doubleFold B z ∈ B := by
        apply hz
        rw [← abs_doubleHeight B r hr hn, ← he, abs_zero]
      refine ⟨.inr ⟨doubleFold B z, hb⟩, ?_⟩
      change z ∈ (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha
          ⟨doubleFold B z, hb⟩).target
      rw [doubleSeamPatch_target]
      change |doubleHeight B r hr z| < a
      simpa [← he] using ha
    · exact ⟨.inl true, hm⟩
  have hinterior : ∀ k p, p ∈ (e k).source → (Q k).IsInteriorPoint p := by
    rintro (i | b) p hp
    · cases i <;> exact hI p hp
    · exact BoundarylessManifold.isInteriorPoint
  have htrans : ∀ i j, ContMDiffOn (Q i) (Q j) ∞
      ((e i).trans (e j).symm) ((e i).trans (e j).symm).source := by
    rintro (i | b) (j | b')
    · cases i <;> cases j <;> exact contMDiff_id.contMDiffOn
    · cases i
      · exact contMDiffOn_doublePositive_seam_transition I B J r hr hz hn c hheight hsmall hc
          ha b' d hd
      · exact contMDiffOn_doubleNegative_seam_transition I B J r hr hz hn c hheight hsmall hc
          ha b' d hd
    · cases j
      · exact contMDiffOn_doubleSeam_positive_transition I B J r hr hz hn c hheight hsmall hc
          ha b d hd
      · exact contMDiffOn_doubleSeam_negative_transition I B J r hr hz hn c hheight hsmall hc
          ha b d hd
    · apply contMDiff_id.contMDiffOn.congr
      intro q hq
      exact doubleSeamPatch_transition_apply B r hr hz hn c hheight hsmall hc ha b b' hq
  let A := DifferentialGeometry.Manifold.openCoverChartedSpace VK WK NK Q C e hcover hinterior
  refine ⟨A, DifferentialGeometry.Manifold.isManifold_openCoverChartedSpace VK WK NK Q C e hcover
    hinterior htrans, t2Space_double B r hr hz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact DifferentialGeometry.Manifold.contMDiffOn_openCover_parametrization VK WK NK Q C e
      hcover hinterior htrans (.inl false)
  · exact DifferentialGeometry.Manifold.contMDiffOn_openCover_parametrization VK WK NK Q C e
      hcover hinterior htrans (.inl true)
  · exact DifferentialGeometry.Manifold.contMDiffOn_openCover_inverse VK WK NK Q C e
      hcover hinterior htrans (.inl false)
  · exact DifferentialGeometry.Manifold.contMDiffOn_openCover_inverse VK WK NK Q C e
      hcover hinterior htrans (.inl true)
  · intro b
    have h := DifferentialGeometry.Manifold.contMDiffOn_openCover_parametrization VK WK NK Q C e
      hcover hinterior htrans (.inr b)
    convert h using 2
    rw [doubleSeamPatch_source]
  · intro b
    have h := DifferentialGeometry.Manifold.contMDiffOn_openCover_inverse VK WK NK Q C e
      hcover hinterior htrans (.inr b)
    convert h using 2
    rw [doubleSeamPatch_target]

private def partialDiffeomorphOfOpenPartialHomeomorph
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    (e : OpenPartialHomeomorph M₁ M₂) (h₁ : ContMDiffOn I₁ I₂ ∞ e e.source)
    (h₂ : ContMDiffOn I₂ I₁ ∞ e.symm e.target) :
    PartialDiffeomorph I₁ I₂ M₁ M₂ ∞ where
  toPartialEquiv := e.toPartialEquiv
  open_source := e.open_source
  open_target := e.open_target
  contMDiffOn_toFun := h₁
  contMDiffOn_invFun := h₂

private def pushforwardField
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    (e : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞) (v : ∀ x : M₁, TangentSpace I₁ x) :
    (z : M₂) → TangentSpace I₂ z := by
  classical
  exact fun z => if z ∈ e.target then _root_.VectorField.mpullback I₂ I₁ e.symm v z else 0

private theorem pushforwardField_of_mem
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    (e : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞) (v : ∀ x : M₁, TangentSpace I₁ x)
    {z : M₂} (hz : z ∈ e.target) :
    pushforwardField I₁ I₂ e v z = _root_.VectorField.mpullback I₂ I₁ e.symm v z := by
  classical
  simp only [pushforwardField, ite_eq_left hz]

private theorem pushforwardField_of_not_mem
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    (e : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞) (v : ∀ x : M₁, TangentSpace I₁ x)
    {z : M₂} (hz : z ∉ e.target) :
    pushforwardField I₁ I₂ e v z = 0 := by
  classical
  simp only [pushforwardField, ite_eq_right hz]

private theorem contMDiffOn_pushforwardField
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    (e : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞) (v : ∀ x : M₁, TangentSpace I₁ x)
    [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    (hv : ContMDiff I₁ I₁.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I₁ M₁))) :
    ContMDiffOn I₂ I₂.tangent ∞
      (fun z => (⟨z, pushforwardField I₁ I₂ e v z⟩ : TangentBundle I₂ M₂))
          e.target := by
  refine (DifferentialGeometry.VectorField.contMDiffOn_mpullback_partialDiffeomorph
    (m := ∞) (n := ∞) e.symm (by simp) hv.contMDiffOn).congr (fun z hz => ?_)
  rw [pushforwardField_of_mem I₁ I₂ e v hz]

private theorem support_pushforwardField_subset
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    (e : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞) (v : ∀ x : M₁, TangentSpace I₁ x)
    {z : M₂} (hz : pushforwardField I₁ I₂ e v z ≠ 0) :
    z ∈ e '' (tsupport v) := by
  by_cases hzt : z ∈ e.target
  · rw [pushforwardField_of_mem I₁ I₂ e v hzt] at hz
    have hne : v (e.symm z) ≠ 0 := by
      intro h0
      refine hz ?_
      change (mfderiv I₂ I₁ e.symm z).inverse (v (e.symm z)) = 0
      rw [h0, map_zero]
    exact ⟨e.symm z, subset_tsupport _ hne, by
      simpa using e.right_inv hzt⟩
  · exact absurd (pushforwardField_of_not_mem I₁ I₂ e v hzt) hz

private theorem mfderiv_doubleSeamPatch_eq_comp_doubleFold
    {M E H F G : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H)
    (B : Set M) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] [ChartedSpace G B] (J : ModelWithCorners ℝ F G)
    [ChartedSpace E (Double B)]
    (r : C(M, ℝ)) (hr : ∀ b : B, r b.val = 0)
    (hz : ∀ x, r x = 0 → x ∈ B) (hn : ∀ x, 0 ≤ r x)
    {a : ℝ} (c : C(B × Icc (0 : ℝ) a, M))
    (hheight : ∀ q, r (c q) = q.2.val)
    (hsmall : ∀ x, r x ≤ a → x ∈ range c) (hc : IsEmbedding c) (ha : 0 < a)
    (b : B)
    (hpos : ContMDiffOn I 𝓘(ℝ, E) ∞ (doublePositive B) {x | 0 < r x})
    (hfold : ContMDiffOn 𝓘(ℝ, E) I ∞ (doubleFold B)
      {z | 0 < doubleHeight B r hr z})
    (hseam : ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b) {q | |q.2| < a})
    {q : B × ℝ} (hq : q ∈ doublePositiveStrip B (a := a)) :
    mfderiv (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E)
        (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b) q =
      (mfderiv I 𝓘(ℝ, E) (doublePositive B)
        (doubleFold B (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b q))).comp
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) I
          (fun q' : B × ℝ => doubleFold B
            (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b q')) q) := by
  have hq' : 0 < q.2 ∧ q.2 < a := hq
  have hqa : |q.2| < a := by rw [abs_of_pos hq'.1]; exact hq'.2
  have hfoldEq : doubleFold B (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b q) =
      c (q.1, ⟨q.2, hq'.1.le, (le_abs_self q.2).trans hqa.le⟩) := by
    rw [doubleSeamPatch_of_nonneg B r hr hz hn c hheight hsmall hc ha b hqa hq'.1.le]
    rfl
  have hposn : 0 < doubleHeight B r hr
      (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b q) := by
    rw [doubleHeight_seamPatch B r hr hz hn c hheight hsmall hc ha b hqa]
    exact hq'.1
  have hfdC : ContMDiffAt (J.prod 𝓘(ℝ, ℝ)) I ∞
      (fun q' : B × ℝ => doubleFold B
        (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b q')) q :=
    (hfold.contMDiffAt ((isOpen_lt continuous_const (doubleHeight B r hr).continuous).mem_nhds
      hposn)).comp
      q (hseam.contMDiffAt ((isOpen_lt continuous_snd.abs continuous_const).mem_nhds hqa))
  have hfd : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) I
      (fun q' : B × ℝ => doubleFold B
        (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b q')) q :=
    hfdC.mdifferentiableAt (by norm_num)
  have hpeq : (fun q' : B × ℝ => doublePositive B (doubleFold B
      (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b q'))) =ᶠ[𝓝 q]
      (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b) := by
    filter_upwards [(doublePositiveStrip B (a := a)).isOpen.mem_nhds hq] with q' hq''
    have hq''a : |q'.2| < a := by rw [abs_of_pos hq''.1]; exact hq''.2
    rw [doubleSeamPatch_of_nonneg B r hr hz hn c hheight hsmall hc ha b hq''a hq''.1.le]
    rfl
  have hrc : 0 < r (c (q.1, ⟨q.2, hq'.1.le, (le_abs_self q.2).trans hqa.le⟩)) := by
    rw [hheight]
    exact hq'.1
  have hposAt : MDifferentiableAt I 𝓘(ℝ, E) (doublePositive B)
      (doubleFold B (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b q)) := by
    refine (hpos.contMDiffAt ?_).mdifferentiableAt (by norm_num)
    refine (isOpen_lt continuous_const r.continuous).mem_nhds ?_
    rw [hfoldEq]
    exact hrc
  have hchain : mfderiv% (fun q' : B × ℝ => doublePositive B (doubleFold B
        (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b q'))) q =
      mfderiv% (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b) q :=
    Filter.EventuallyEq.mfderiv_eq hpeq
  have hcomp : mfderiv% (fun q' : B × ℝ => doublePositive B (doubleFold B
        (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b q'))) q =
      (mfderiv% (doublePositive B : M → Double B)
        (doubleFold B (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b q))).comp
        (mfderiv% (fun q' : B × ℝ => doubleFold B
          (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b q')) q) :=
    mfderiv_comp (I := J.prod 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓘(ℝ, E))
      (M := B × ℝ) (M' := M) (M'' := Double B)
      (f := fun q' : B × ℝ => doubleFold B
        (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b q'))
      (g := (doublePositive B : M → Double B)) q hposAt hfd
  rw [← hchain]
  exact hcomp

private theorem comp_inverse_apply_eq
    {E₁ H₁ M₁ E₂ H₂ M₂ E₃ H₃ M₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {I₃ : ModelWithCorners ℝ E₃ H₃}
    {f : M₁ → M₂} {g : M₂ → M₃} {s : M₁ → M₃} {x : M₁}
    {u : (y : M₁) → TangentSpace I₁ y} {w : (z : M₂) → TangentSpace I₂ z}
    (hchain : mfderiv I₁ I₃ s x = (mfderiv I₂ I₃ g (f x)).comp (mfderiv I₁ I₂ f x))
    (hinv : (mfderiv I₁ I₂ f x).IsInvertible)
    (hu : u x = (mfderiv I₁ I₂ f x).inverse (w (f x))) :
    mfderiv I₁ I₃ s x (u x) = (mfderiv I₂ I₃ g (f x)) (w (f x)) := by
  rw [hchain]
  change (mfderiv I₂ I₃ g (f x)) ((mfderiv I₁ I₂ f x) (u x)) = _
  rw [hu, hinv.self_apply_inverse]

theorem exists_doubleSeam_transport
    {M E H F G : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (B : Set M) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] [ChartedSpace G B] (J : ModelWithCorners ℝ F G)
    [IsManifold J ∞ B] [BoundarylessManifold J B]
    (L : (F × ℝ) ≃L[ℝ] E)
    (r : C(M, ℝ)) (hr : ∀ b : B, r b.val = 0)
    (hrsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hz : ∀ x, r x = 0 → x ∈ B) (hn : ∀ x, 0 ≤ r x)
    (hI : ∀ x, 0 < r x → I.IsInteriorPoint x)
    {a : ℝ} (c : C(B × Icc (0 : ℝ) a, M))
    (hheight : ∀ q, r (c q) = q.2.val)
    (hsmall : ∀ x, r x ≤ a → x ∈ range c) (hc : IsEmbedding c) (ha : 0 < a)
    (d : Diffeomorph (J.prod 𝓘(ℝ, ℝ)) I
      (doublePositiveStrip B (a := a)) (doublePositiveBand r (a := a)) ∞)
    (hd : ∀ q, (d q).val = c (q.val.1, ⟨q.val.2, q.property.1.le, q.property.2.le⟩))
    (b₀ : B)
    (V : ∀ x : M, TangentSpace I x)
    (hV : ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport V))
    (W : ∀ q : B × ℝ, TangentSpace (J.prod 𝓘(ℝ, ℝ)) q)
    (hW : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun q => (⟨q, W q⟩ : TangentBundle (J.prod 𝓘(ℝ, ℝ)) (B × ℝ))))
    (hWsupp : IsCompact (tsupport W))
    (hWtan : ∀ q : B × ℝ, q.2 = 0 → (W q).2 = 0)
    (hWdatum : ∀ q : B × ℝ, q ∈ doublePositiveStrip B (a := a) →
      W q = (mfderiv (J.prod 𝓘(ℝ, ℝ)) I
        (fun q' : B × ℝ => doubleFold B
          (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀ q')) q).inverse
        (V (doubleFold B (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀ q)))) :
    ∃ (A : ChartedSpace E (Double B)) (hA : IsManifold 𝓘(ℝ, E) ∞ (Double B))
      (hT : T2Space (Double B)),
      let _ := A
      let _ := hA
      let _ := hT
      ∃ X : (z : Double B) → TangentSpace 𝓘(ℝ, E) z,
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
          (fun z => (⟨z, X z⟩ : TangentBundle 𝓘(ℝ, E) (Double B))) ∧
        IsCompact (tsupport X) ∧
        (∀ x : M, 0 < r x →
          X (doublePositive B x) = mfderiv I 𝓘(ℝ, E) (doublePositive B) x (V x)) ∧
        (∀ q : B × ℝ, q.2 = 0 →
          X (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀ q) =
            mfderiv (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E)
              (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀) q (W q)) ∧
        (∀ q : B × ℝ, q.2 = 0 →
          ((mfderiv (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E)
              (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀) q).inverse
            (X (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀ q))).2 = 0) := by
  exact DifferentialGeometry.Geometry.VectorField.exists_contMDiff_vectorField_extension_of_double
    I B J L r hr hrsmooth hz hn hI c hheight hsmall hc ha d hd b₀ V hV hsupp W hW hWsupp hWtan hWdatum

theorem exists_doubleSeam_transport_of_eq_zero_on_collar
    {M E H F G : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (B : Set M) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] [ChartedSpace G B] (J : ModelWithCorners ℝ F G)
    [IsManifold J ∞ B] [BoundarylessManifold J B]
    (L : (F × ℝ) ≃L[ℝ] E)
    (r : C(M, ℝ)) (hr : ∀ b : B, r b.val = 0)
    (hrsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hz : ∀ x, r x = 0 → x ∈ B) (hn : ∀ x, 0 ≤ r x)
    (hI : ∀ x, 0 < r x → I.IsInteriorPoint x)
    {a : ℝ} (c : C(B × Icc (0 : ℝ) a, M))
    (hheight : ∀ q, r (c q) = q.2.val)
    (hsmall : ∀ x, r x ≤ a → x ∈ range c) (hc : IsEmbedding c) (ha : 0 < a)
    (d : Diffeomorph (J.prod 𝓘(ℝ, ℝ)) I
      (doublePositiveStrip B (a := a)) (doublePositiveBand r (a := a)) ∞)
    (hd : ∀ q, (d q).val = c (q.val.1, ⟨q.val.2, q.property.1.le, q.property.2.le⟩))
    (b₀ : B)
    (V : ∀ x : M, TangentSpace I x)
    (hV : ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport V))
    (hVzero : ∀ x : M, r x < a → V x = 0) :
    ∃ (A : ChartedSpace E (Double B)) (hA : IsManifold 𝓘(ℝ, E) ∞ (Double B))
      (hT : T2Space (Double B)),
      let _ := A
      let _ := hA
      let _ := hT
      ∃ X : (z : Double B) → TangentSpace 𝓘(ℝ, E) z,
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
          (fun z => (⟨z, X z⟩ : TangentBundle 𝓘(ℝ, E) (Double B))) ∧
        IsCompact (tsupport X) ∧
        (∀ x : M, 0 < r x →
          X (doublePositive B x) = mfderiv I 𝓘(ℝ, E) (doublePositive B) x (V x)) ∧
        (∀ q : B × ℝ, q.2 = 0 →
          X (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀ q) =
            mfderiv (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E)
              (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀) q 0) ∧
        (∀ q : B × ℝ, q.2 = 0 →
          ((mfderiv (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E)
              (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀) q).inverse
            (X (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀ q))).2 = 0) := by
  refine DifferentialGeometry.Geometry.VectorField.exists_contMDiff_vectorField_extension_of_double
    I B J L r hr hrsmooth hz hn hI c hheight hsmall hc ha d hd b₀ V hV hsupp 0
    (Bundle.contMDiff_zeroSection (𝕜 := ℝ) (IB := J.prod 𝓘(ℝ, ℝ))
      (F := F × ℝ) (E := TangentSpace (J.prod 𝓘(ℝ, ℝ))))
    (by
      refine isCompact_empty.of_isClosed_subset (isClosed_tsupport _) ?_
      refine (IsClosed.closure_subset_iff isClosed_empty).mpr ?_
      intro z hz
      exact Function.mem_support.mp hz rfl)
    (fun q _ => rfl) ?_
  intro q hq
  have hqa : |q.2| < a := by rw [abs_of_pos hq.1]; exact hq.2
  have hdh : doubleHeight B r hr
      (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀ q) = q.2 :=
    doubleHeight_seamPatch B r hr hz hn c hheight hsmall hc ha b₀ hqa
  have hpos : 0 < doubleHeight B r hr
      (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀ q) := by
    rw [hdh]; exact hq.1
  have hzEq : doublePositive B
      (doubleFold B (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀ q)) =
      doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀ q := by
    simpa using (doublePositivePatch B r hr hn).right_inv hpos
  have hrfold : r (doubleFold B
      (doubleSeamPatch B r hr hz hn c hheight hsmall hc ha b₀ q)) = q.2 := by
    rw [← hdh, ← hzEq]
    simp
  rw [hVzero _ (by rw [hrfold]; exact hq.2)]
  simp

end DifferentialGeometry.Topology
