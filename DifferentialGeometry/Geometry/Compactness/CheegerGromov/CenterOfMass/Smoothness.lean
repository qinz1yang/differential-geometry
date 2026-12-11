module

public import Mathlib.Analysis.Calculus.Implicit
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.Existence
public import DifferentialGeometry.Geometry.Exponential.DiagonalExponential.InverseCoordinates
public import DifferentialGeometry.Geometry.Exponential.DiagonalExponential.LocalInverse
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass

attribute [local instance] Fintype.ofFinite Classical.propDecidable


open scoped _root_.Topology

theorem implicitFunction_firstComponent_hasStrictFDerivAt
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Ey : Type*} [NormedAddCommGroup Ey] [NormedSpace 𝕜 Ey] [CompleteSpace Ey]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
    (φ : ImplicitFunctionData 𝕜 (Ey × P) F P) :
    HasStrictFDerivAt
      (fun params : P => (φ.implicitFunction (φ.leftFun φ.pt) params).1)
      ((ContinuousLinearMap.fst 𝕜 Ey P).comp
        (fderiv 𝕜 (φ.implicitFunction (φ.leftFun φ.pt)) (φ.rightFun φ.pt)))
      (φ.rightFun φ.pt) :=
  (ContinuousLinearMap.fst 𝕜 Ey P).hasStrictFDerivAt.comp (φ.rightFun φ.pt)
    φ.hasStrictFDerivAt_implicitFunction_fderiv

section ChartEquation

open Set _root_.Bundle _root_.Manifold
open scoped _root_.Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] [T3Space M]

noncomputable def normalChartCenterOfMassEquation (g : SmoothRiemannianMetric I M) {ι : Type} [Fintype ι]
    (p : M) (z : E) (params : (ι → ℝ) × (ι → E)) : E :=
  ∑ i : ι, params.1 i •
    (NormalCoordinates.normalChartAt (I := I) g
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) : E)

theorem normalChartCenterOfMassEquation_center (g : SmoothRiemannianMetric I M) {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (points : ι → M) (join : M → M → ℝ → M) (p : M) (r : ℝ)
    (h : CenterOfMassConditions (I := I) g μ points join p r)
    (hcm : (centerOfMass (I := I) g μ points join p r h) ∈
      (NormalCoordinates.normalChartAt (I := I) g p).source)
    (hpts : ∀ i : ι, points i ∈ (NormalCoordinates.normalChartAt (I := I) g p).source) :
    normalChartCenterOfMassEquation (I := I) g p
        (NormalCoordinates.normalChartAt (I := I) g p (centerOfMass (I := I) g μ points join p r h))
        (μ, fun i => NormalCoordinates.normalChartAt (I := I) g p (points i))
      = ∑ i : ι, μ i •
          (NormalCoordinates.normalChartAt (I := I) g
            (centerOfMass (I := I) g μ points join p r h) (points i) : E) := by
  unfold normalChartCenterOfMassEquation
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [NormalCoordinates.normalChartAt_left_inv (I := I) g p hcm,
    NormalCoordinates.normalChartAt_left_inv (I := I) g p (hpts i)]

def CenterOfMassEquationHasInvertibleDerivative (g : SmoothRiemannianMetric I M) {ι : Type} [Fintype ι]
    (p : M) (z₀ : E) (params : (ι → ℝ) × (ι → E)) : Prop :=
  ∃ L : E ≃L[ℝ] E,
    HasFDerivAt (fun z : E => normalChartCenterOfMassEquation (I := I) g p z params) (L : E →L[ℝ] E) z₀

omit [NeZero (Module.finrank ℝ E)] in
theorem implicitSolution_hasStrictFDerivAt
    {ι : Type} [Finite ι]
    (G : E → ((ι → ℝ) × (ι → E)) → E) (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (D : (E × ((ι → ℝ) × (ι → E))) →L[ℝ] E)
    (hjoint : HasStrictFDerivAt
      (fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2) D (z₀, params₀))
    (hinv : ∃ L : E ≃L[ℝ] E, HasFDerivAt (fun z : E => G z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀ : G z₀ params₀ = 0) :
    ∃ (f : ((ι → ℝ) × (ι → E)) → E) (Df : ((ι → ℝ) × (ι → E)) →L[ℝ] E),
      f params₀ = z₀ ∧ HasStrictFDerivAt f Df params₀ ∧
        (∀ᶠ params in nhds params₀, G (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          G zp.1 zp.2 = 0 → zp.1 = f zp.2) := by
  classical
  obtain ⟨L, hL⟩ := hinv
  let S := ContinuousLinearEquiv.prodComm ℝ ((ι → ℝ) × (ι → E)) E
  let F : ((ι → ℝ) × (ι → E)) × E → E := fun r => G r.2 r.1
  have hF : HasStrictFDerivAt F (D.comp S.toContinuousLinearMap) (params₀, z₀) := by
    simpa [F, S, Function.comp_def] using
      (HasStrictFDerivAt.comp (x := (params₀, z₀)) hjoint S.hasStrictFDerivAt)
  have hright : (D.comp S.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ ((ι → ℝ) × (ι → E)) E) = (L : E →L[ℝ] E) := by
    have h1 : HasFDerivAt (fun z : E => F (params₀, z))
        (D.comp S.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ ((ι → ℝ) × (ι → E)) E) z₀ :=
      hF.hasFDerivAt.comp z₀
        ((hasFDerivAt_const params₀ z₀).prodMk (hasFDerivAt_id z₀))
    have h2 : HasFDerivAt (fun z : E => F (params₀, z)) (L : E →L[ℝ] E) z₀ := by
      simpa [F] using hL
    exact h1.unique h2
  have hif : (D.comp S.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ ((ι → ℝ) × (ι → E)) E).IsInvertible := by
    rw [hright]
    exact ⟨L, rfl⟩
  let ψ := hF.implicitFunctionOfProdDomain hif
  refine ⟨ψ, _, ?_, hF.hasStrictFDerivAt_implicitFunctionOfProdDomain hif, ?_, ?_⟩
  · exact eq_of_tendsto_nhds (hF.tendsto_implicitFunctionOfProdDomain hif)
  · filter_upwards [hF.eventually_apply_implicitFunctionOfProdDomain hif] with p hp
    simpa [F, hz₀, ψ] using hp
  · have hiff : ∀ᶠ zp in nhds (z₀, params₀),
        G zp.1 zp.2 = 0 ↔ ψ zp.2 = zp.1 := by
      have h := (continuous_swap.tendsto (z₀, params₀)).eventually
        (hF.eventually_apply_eq_iff_implicitFunctionOfProdDomain hif)
      simpa [F, hz₀, ψ] using h
    filter_upwards [hiff] with zp hzp hG
    exact (hzp.mp hG).symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem existsPinnedDeriv
    {ι : Type} [Fintype ι]
    (G : E → ((ι → ℝ) × (ι → E)) → E) (z₀ : E)
    (params₀ : (ι → ℝ) × (ι → E)) {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hjoint : ContDiffAt ℝ n
      (fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2) (z₀, params₀))
    (hinv : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => G z params₀) (L : E →L[ℝ] E) z₀) :
    ∃ Deq : (E × ((ι → ℝ) × (ι → E))) ≃L[ℝ]
        (E × ((ι → ℝ) × (ι → E))),
      HasStrictFDerivAt
        (fun w : E × ((ι → ℝ) × (ι → E)) => (G w.1 w.2, w.2))
        (Deq : (E × ((ι → ℝ) × (ι → E))) →L[ℝ]
          (E × ((ι → ℝ) × (ι → E)))) (z₀, params₀) := by
  classical
  obtain ⟨L, hL⟩ := hinv
  let S := ContinuousLinearEquiv.prodComm ℝ ((ι → ℝ) × (ι → E)) E
  let D : E × ((ι → ℝ) × (ι → E)) →L[ℝ] E :=
    fderiv ℝ (fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2) (z₀, params₀)
  have hD : HasStrictFDerivAt (fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2) D (z₀, params₀) :=
    hjoint.hasStrictFDerivAt_fderiv hn
  let F : ((ι → ℝ) × (ι → E)) × E → E := fun r => G r.2 r.1
  have hF : HasStrictFDerivAt F (D.comp S.toContinuousLinearMap) (params₀, z₀) := by
    simpa [F, S, Function.comp_def] using
      (HasStrictFDerivAt.comp (x := (params₀, z₀)) hD S.hasStrictFDerivAt)
  have hright : (D.comp S.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ ((ι → ℝ) × (ι → E)) E) = (L : E →L[ℝ] E) := by
    have h1 : HasFDerivAt (fun z : E => F (params₀, z))
        (D.comp S.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ ((ι → ℝ) × (ι → E)) E) z₀ :=
      hF.hasFDerivAt.comp z₀
        ((hasFDerivAt_const params₀ z₀).prodMk (hasFDerivAt_id z₀))
    have h2 : HasFDerivAt (fun z : E => F (params₀, z)) (L : E →L[ℝ] E) z₀ := by
      simpa [F] using hL
    exact h1.unique h2
  let T := (ContinuousLinearEquiv.refl ℝ ((ι → ℝ) × (ι → E))).skewProd L
      ((D.comp S.toContinuousLinearMap).comp
        (ContinuousLinearMap.inl ℝ ((ι → ℝ) × (ι → E)) E))
  have hT : T.toContinuousLinearMap =
      (ContinuousLinearMap.fst ℝ ((ι → ℝ) × (ι → E)) E).prod
        (D.comp S.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro q
    rcases q with ⟨⟨p, z⟩, e⟩
    change ((p, z), L e + (D.comp S.toContinuousLinearMap) ((p, z), 0)) =
      ((p, z), (D.comp S.toContinuousLinearMap) ((p, z), e))
    have hsplit : (D.comp S.toContinuousLinearMap) ((p, z), e) =
        (D.comp S.toContinuousLinearMap) ((p, z), 0) +
          (D.comp S.toContinuousLinearMap) ((0 : (ι → ℝ) × (ι → E)), e) := by
      conv_lhs => rw [show ((p, z), e) = ((p, z), 0) + ((0 : (ι → ℝ) × (ι → E)), e) by ext <;> simp]
      rw [map_add]
    have hz : (D.comp S.toContinuousLinearMap)
        ((0 : (ι → ℝ) × (ι → E)), e) = L e := by
      have := DFunLike.congr_fun hright e
      simpa using this
    rw [hsplit, hz]
    simp [add_comm]
  have hΦ : HasStrictFDerivAt (fun r : ((ι → ℝ) × (ι → E)) × E => (r.1, F r))
      T.toContinuousLinearMap (params₀, z₀) := by
    rw [hT]
    exact hasStrictFDerivAt_fst.prodMk hF
  let Deq := S.symm.trans (T.trans S)
  have hcomp : HasStrictFDerivAt (fun w : E × ((ι → ℝ) × (ι → E)) => (G w.1 w.2, w.2))
      Deq.toContinuousLinearMap (z₀, params₀) := by
    have h1 : HasStrictFDerivAt ((fun r : ((ι → ℝ) × (ι → E)) × E => (r.1, F r)) ∘ S.symm)
        (T.toContinuousLinearMap.comp S.symm.toContinuousLinearMap) (z₀, params₀) :=
      HasStrictFDerivAt.comp (x := (z₀, params₀)) hΦ S.symm.hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (S ∘ ((fun r : ((ι → ℝ) × (ι → E)) × E => (r.1, F r)) ∘ S.symm))
        (S.toContinuousLinearMap.comp (T.toContinuousLinearMap.comp S.symm.toContinuousLinearMap)) (z₀, params₀) :=
      HasStrictFDerivAt.comp (x := (z₀, params₀)) S.hasStrictFDerivAt h1
    convert h2 using 1 <;> ext w <;> simp [Deq, S, F, Function.comp_def]
  exact ⟨Deq, hcomp⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem existsPinnedLocal
    {ι : Type} [Fintype ι]
    (G : E → ((ι → ℝ) × (ι → E)) → E) (z₀ : E)
    (params₀ : (ι → ℝ) × (ι → E)) {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hjoint : ContDiffAt ℝ n
      (fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2) (z₀, params₀))
    (hinv : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => G z params₀) (L : E →L[ℝ] E) z₀) :
    ∃ e : OpenPartialHomeomorph
        (E × ((ι → ℝ) × (ι → E))) (E × ((ι → ℝ) × (ι → E))),
      (z₀, params₀) ∈ e.source ∧
        (e : (E × ((ι → ℝ) × (ι → E))) →
          (E × ((ι → ℝ) × (ι → E)))) =
          fun w => (G w.1 w.2, w.2) := by
  obtain ⟨Deq, hΦ⟩ := existsPinnedDeriv G z₀ params₀ hn hjoint hinv
  exact ⟨hΦ.toOpenPartialHomeomorph _, hΦ.mem_toOpenPartialHomeomorph_source, rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem implicitSolution_contDiffAt
    {ι : Type} [Fintype ι]
    (G : E → ((ι → ℝ) × (ι → E)) → E) (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (n : ℕ) (hn : 1 ≤ n)
    (hjoint : ContDiffAt ℝ (n : ℕ∞)
      (fun w : E × ((ι → ℝ) × (ι → E)) => G w.1 w.2) (z₀, params₀))
    (hinv : ∃ L : E ≃L[ℝ] E, HasFDerivAt (fun z : E => G z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀ : G z₀ params₀ = 0) :
    ∃ f : ((ι → ℝ) × (ι → E)) → E,
      f params₀ = z₀ ∧ ContDiffAt ℝ (n : ℕ∞) f params₀ ∧
        (∀ᶠ params in nhds params₀, G (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          G zp.1 zp.2 = 0 → zp.1 = f zp.2) := by
  classical
  have hn0 : ((n : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  obtain ⟨L, hL⟩ := hinv
  let F : ((ι → ℝ) × (ι → E)) × E → E := fun r => G r.2 r.1
  have hF : ContDiffAt ℝ (n : ℕ∞) F (params₀, z₀) := by
    have hswap : ContDiffAt ℝ (n : ℕ∞)
        (Prod.swap : ((ι → ℝ) × (ι → E)) × E → E × ((ι → ℝ) × (ι → E))) (params₀, z₀) := by
      change ContDiffAt ℝ (n : ℕ∞) (fun r : ((ι → ℝ) × (ι → E)) × E => (r.2, r.1)) (params₀, z₀)
      exact ((ContinuousLinearEquiv.prodComm ℝ ((ι → ℝ) × (ι → E)) E).toContinuousLinearMap.contDiff).contDiffAt
    simpa [F, Function.comp_def, Prod.swap] using hjoint.comp (params₀, z₀) hswap
  have hright : (fderiv ℝ F (params₀, z₀) ∘L
      ContinuousLinearMap.inr ℝ ((ι → ℝ) × (ι → E)) E) = (L : E →L[ℝ] E) := by
    have h1 : HasFDerivAt (fun z : E => F (params₀, z))
        (fderiv ℝ F (params₀, z₀) ∘L ContinuousLinearMap.inr ℝ ((ι → ℝ) × (ι → E)) E) z₀ :=
      (hF.differentiableAt hn0).hasFDerivAt.comp z₀
        ((hasFDerivAt_const params₀ z₀).prodMk (hasFDerivAt_id z₀))
    have h2 : HasFDerivAt (fun z : E => F (params₀, z)) (L : E →L[ℝ] E) z₀ := by
      simpa [F] using hL
    exact h1.unique h2
  have hif : ((fderiv ℝ F (params₀, z₀)) ∘L
      ContinuousLinearMap.inr ℝ ((ι → ℝ) × (ι → E)) E).IsInvertible := by
    rw [hright]
    exact ⟨L, rfl⟩
  let ψ := hF.implicitFunction hn0 hif
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · exact hF.implicitFunction_apply_self hn0 hif
  · exact hF.contDiffAt_implicitFunction hn0 hif
  · filter_upwards [hF.eventually_apply_implicitFunction hn0 hif] with p hp
    simpa [F, hz₀, ψ] using hp
  · have hiff : ∀ᶠ zp in nhds (z₀, params₀),
        G zp.1 zp.2 = 0 ↔ ψ zp.2 = zp.1 := by
      have h := (continuous_swap.tendsto (z₀, params₀)).eventually
        (hF.eventually_apply_eq_iff_implicitFunction hn0 hif)
      simpa [F, hz₀, ψ] using h
    filter_upwards [hiff] with zp hzp hG
    exact (hzp.mp hG).symm

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [T3Space M] in
theorem normalChartCenterOfMass_hasStrictFDerivAt
    (g : SmoothRiemannianMetric I M) {ι : Type} [Fintype ι]
    (p : M) (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (D : (E × ((ι → ℝ) × (ι → E))) →L[ℝ] E)
    (hjoint : HasStrictFDerivAt
      (fun w : E × ((ι → ℝ) × (ι → E)) => normalChartCenterOfMassEquation (I := I) g p w.1 w.2) D (z₀, params₀))
    (hinv : CenterOfMassEquationHasInvertibleDerivative (I := I) g p z₀ params₀)
    (hz₀ : normalChartCenterOfMassEquation (I := I) g p z₀ params₀ = 0) :
    ∃ (f : ((ι → ℝ) × (ι → E)) → E) (Df : ((ι → ℝ) × (ι → E)) →L[ℝ] E),
      f params₀ = z₀ ∧ HasStrictFDerivAt f Df params₀ ∧
        (∀ᶠ params in nhds params₀, normalChartCenterOfMassEquation (I := I) g p (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          normalChartCenterOfMassEquation (I := I) g p zp.1 zp.2 = 0 → zp.1 = f zp.2) :=
  implicitSolution_hasStrictFDerivAt (fun z params => normalChartCenterOfMassEquation (I := I) g p z params)
    z₀ params₀ D hjoint hinv hz₀

end ChartEquation

section DiagExpIdentification

open Set _root_.Bundle _root_.Manifold
open scoped _root_.Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Exponential.DiagonalExponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] [T3Space M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChart_eq_diagExpInv_snd
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p y q : M)
    (hsrc : (diagExpInv (I := I) g hEnorm p (y, q)).snd ∈
      (NormalCoordinates.expMapDiffeo (I := I) g y).source)
    (hexp : NormalCoordinates.expMapDiffeo (I := I) g y
        (show TangentSpace I y from (diagExpInv (I := I) g hEnorm p (y, q)).snd) = q) :
    (NormalCoordinates.normalChartAt (I := I) g y q : E)
      = (diagExpInv (I := I) g hEnorm p (y, q)).snd := by
  have h := (NormalCoordinates.expMapDiffeo (I := I) g y).left_inv hsrc
  rw [hexp] at h
  exact h

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem diagExpInv_eq_normal
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p y q : M)
    (hproj : (diagExpInv (I := I) g hEnorm p (y, q)).proj = y)
    (hsrc : (diagExpInv (I := I) g hEnorm p (y, q)).snd ∈
      (NormalCoordinates.expMapDiffeo (I := I) g y).source)
    (hexp : NormalCoordinates.expMapDiffeo (I := I) g y
        (show TangentSpace I y from
          (diagExpInv (I := I) g hEnorm p (y, q)).snd) = q) :
    diagExpInv (I := I) g hEnorm p (y, q) =
      (⟨y, (show TangentSpace I y from
        NormalCoordinates.normalChartAt (I := I) g y q)⟩ : TangentBundle I M) := by
  refine TotalSpace.ext hproj ?_
  exact heq_of_eq
    (normalChart_eq_diagExpInv_snd (I := I) g hEnorm p y q hsrc hexp).symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem diagInv_eq_normal_lt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p y q : M)
    (hproj : (diagExpInv (I := I) g hEnorm p (y, q)).proj = y)
    (hintr : Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm y
      (diagExpInv (I := I) g hEnorm p (y, q)).snd = q)
    (hsmall : Real.sqrt
      (g.inner y
        (diagExpInv (I := I) g hEnorm p (y, q)).snd
        (diagExpInv (I := I) g hEnorm p (y, q)).snd) <
      Exponential.expDiffeoRadius (I := I) g hEnorm y) :
    diagExpInv (I := I) g hEnorm p (y, q) =
      (⟨y, (show TangentSpace I y from
        NormalCoordinates.normalChartAt (I := I) g y q)⟩ : TangentBundle I M) := by
  have hsrc := Exponential.expDiffeo_mem_of_lt (I := I) g hEnorm y hsmall
  have hcompat := Exponential.expDiffeo_eq_intr (I := I) g hEnorm y hsmall
  exact diagExpInv_eq_normal (I := I) g hEnorm p y q
    hproj hsrc (hcompat.trans hintr)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem trivialized_diagExpInv_contMDiffAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, E) 1
      (fun yq : M × M =>
        (trivializationAt E (TangentSpace I) p (diagExpInv (I := I) g hEnorm p yq)).2) (p, p) := by
  have h := diagExpInv_contMDiffAt (I := I) g hEnorm p
  rw [contMDiffAt_totalSpace_iff] at h
  have hproj : (diagExpInv (I := I) g hEnorm p (p, p)).proj = p := by
    rw [diagExpInv_center]
  rw [hproj] at h
  exact h.2

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem trivialized_diagExpInv_contMDiffAt_order
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (n : ℕ) (hn : 1 ≤ n) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M × M =>
        (trivializationAt E (TangentSpace I) p (diagExpInv (I := I) g hEnorm p yq)).2) (p, p) := by
  have h := diagExpInv_contMDiffAt_order (I := I) g hEnorm p n hn
  rw [contMDiffAt_totalSpace_iff] at h
  have hproj : (diagExpInv (I := I) g hEnorm p (p, p)).proj = p := by
    rw [diagExpInv_center]
  rw [hproj] at h
  exact h.2

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem diagonalInverseCoordinates_of_md
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (yq : M × M) (n : ℕ)
    (hsm : ContMDiffAt (I.prod I) I.tangent (n : ℕ∞)
      (diagExpInv (I := I) g hEnorm p) yq)
    (hbase : (diagExpInv (I := I) g hEnorm p yq).proj ∈
      (trivializationAt E (TangentSpace I) p).baseSet) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun w : M × M =>
        (trivializationAt E (TangentSpace I) p
          (diagExpInv (I := I) g hEnorm p w)).2) yq := by
  exact (((trivializationAt E (TangentSpace I) p).contMDiffAt_iff
    ((trivializationAt E (TangentSpace I) p).mem_source.2 hbase)).mp hsm).2

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem exists_trivialized_diagExpInv_contMDiffAt_neighborhood
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (n : ℕ) (hn : 1 ≤ n) :
    ∃ U : Set (M × M), IsOpen U ∧ (p, p) ∈ U ∧
      ∀ y ∈ U,
        ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
          (fun w : M × M =>
            (trivializationAt E (TangentSpace I) p
              (diagExpInv (I := I) g hEnorm p w)).2) y ∧
        Exponential.Variation.Smoothness.diagExp (I := I) g hEnorm (diagExpInv (I := I) g hEnorm p y) = y ∧
        (diagExpInv (I := I) g hEnorm p y).proj = y.1 ∧
        Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm y.1
          (diagExpInv (I := I) g hEnorm p y).snd = y.2 := by
  obtain ⟨U, hUopen, hpU, hU⟩ := exists_diagInvDom (I := I) g hEnorm p n hn
  let e := trivializationAt E (TangentSpace I) p
  let V := U ∩ Prod.fst ⁻¹' e.baseSet
  have hVopen : IsOpen V := hUopen.inter (e.open_baseSet.preimage continuous_fst)
  have hpV : (p, p) ∈ V :=
    ⟨hpU, mem_baseSet_trivializationAt E (TangentSpace I) p⟩
  refine ⟨V, hVopen, hpV, ?_⟩
  intro y hy
  have hbranch := hU y hy.1
  have hbase : (diagExpInv (I := I) g hEnorm p y).proj ∈ e.baseSet := by
    rw [hbranch.2.2.1]
    exact hy.2
  exact ⟨diagonalInverseCoordinates_of_md (I := I) g hEnorm p y n hbranch.1 hbase,
    hbranch.2⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem exists_trivialized_diagExpInv_contMDiffOn_neighborhood
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    ∃ U : Set (M × M), IsOpen U ∧ (p, p) ∈ U ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞
        (fun y : M × M =>
          (trivializationAt E (TangentSpace I) p
            (diagExpInv (I := I) g hEnorm p y)).2) U ∧
      ∀ y ∈ U,
        Exponential.Variation.Smoothness.diagExp (I := I) g hEnorm (diagExpInv (I := I) g hEnorm p y) = y ∧
        (diagExpInv (I := I) g hEnorm p y).proj = y.1 ∧
        Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm y.1
          (diagExpInv (I := I) g hEnorm p y).snd = y.2 := by
  obtain ⟨U, hUopen, hpU, hUsmooth, hU⟩ :=
    exists_diagonalInverse_smooth_domain (I := I) g hEnorm p
  let e := trivializationAt E (TangentSpace I) p
  let V := U ∩ Prod.fst ⁻¹' e.baseSet
  have hVopen : IsOpen V := hUopen.inter (e.open_baseSet.preimage continuous_fst)
  have hpV : (p, p) ∈ V :=
    ⟨hpU, mem_baseSet_trivializationAt E (TangentSpace I) p⟩
  have hVsmooth : ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞
      (fun y : M × M =>
        (trivializationAt E (TangentSpace I) p
          (diagExpInv (I := I) g hEnorm p y)).2) V := by
    intro y hy
    have hbranchAt : ContMDiffAt (I.prod I) I.tangent ∞
        (diagExpInv (I := I) g hEnorm p) y :=
      (hUsmooth y hy.1).contMDiffAt (hUopen.mem_nhds hy.1)
    have hbase : (diagExpInv (I := I) g hEnorm p y).proj ∈ e.baseSet := by
      rw [(hU y hy.1).2.1]
      exact hy.2
    have hreadAt : ContMDiffAt (I.prod I) 𝓘(ℝ, E) ∞
        (fun w : M × M =>
          (trivializationAt E (TangentSpace I) p
            (diagExpInv (I := I) g hEnorm p w)).2) y :=
      (((trivializationAt E (TangentSpace I) p).contMDiffAt_iff
        ((trivializationAt E (TangentSpace I) p).mem_source.2 hbase)).mp hbranchAt).2
    exact hreadAt.contMDiffWithinAt
  refine ⟨V, hVopen, hpV, hVsmooth, ?_⟩
  intro y hy
  exact hU y hy.1

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] in
theorem exists_trivialized_diagExpInv_smooth_eball
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ⊤ ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞
        (fun y : M × M =>
          (trivializationAt E (TangentSpace I) p
            (diagExpInv (I := I) g hEnorm p y)).2)
        {y : M × M |
          max (riemannianEDist I y.1 p) (riemannianEDist I y.2 p) < δ} ∧
      ∀ y : M × M,
        max (riemannianEDist I y.1 p) (riemannianEDist I y.2 p) < δ →
        Exponential.Variation.Smoothness.diagExp (I := I) g hEnorm (diagExpInv (I := I) g hEnorm p y) = y ∧
        (diagExpInv (I := I) g hEnorm p y).proj = y.1 ∧
        Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm y.1
          (diagExpInv (I := I) g hEnorm p y).snd = y.2 := by
  obtain ⟨U, hUopen, hpU, hUsmooth, hU⟩ :=
    exists_trivialized_diagExpInv_contMDiffOn_neighborhood (I := I) g hEnorm p
  have hextract : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ⊤ ∧
      {y : M × M |
        max (riemannianEDist I y.1 p) (riemannianEDist I y.2 p) < δ} ⊆ U := by
    have : LocallyCompactSpace M :=
      Manifold.locallyCompact_of_finiteDimensional (M := M) I
    have : RegularSpace M := inferInstance
    let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
    obtain ⟨ε, hεpos, hεball⟩ := EMetric.isOpen_iff.mp hUopen (p, p) hpU
    let δ : ℝ≥0∞ := min ε 1
    have hδpos : 0 < δ := lt_min hεpos (by norm_num)
    have hδtop : δ < (⊤ : ℝ≥0∞) :=
      lt_of_le_of_lt (min_le_right ε 1) (by simp)
    have hball : Metric.eball (p, p) δ ⊆ U :=
      (Metric.eball_subset_eball (min_le_left ε 1)).trans hεball
    refine ⟨δ, hδpos, hδtop, ?_⟩
    intro y hy
    apply hball
    rw [Metric.mem_eball, Prod.edist_eq]
    exact hy
  obtain ⟨δ, hδpos, hδtop, hball⟩ := hextract
  refine ⟨δ, hδpos, hδtop, hUsmooth.mono hball, ?_⟩
  intro y hy
  exact hU y (hball hy)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem centerPairs_lt_of
    (g : SmoothRiemannianMetric I M) {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (points : ι → M) (join : M → M → ℝ → M) (p : M) (r : ℝ)
    (h : CenterOfMassConditions (I := I) g μ points join p r) (q : M) {δ : ℝ≥0∞}
    (hδ :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      ENNReal.ofReal (dist p q + 2 * r) < δ) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    ∀ i : ι,
      max
        (riemannianEDist I (centerOfMass (I := I) g μ points join p r h) q)
        (riemannianEDist I (points i) q) < δ := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hriem (x y : M) :
      riemannianEDist I x y = ENNReal.ofReal (dist x y) := by
    rw [HopfRinow.riemMetric_dist_eq (I := I) x y]
    exact (ENNReal.ofReal_toReal (Exponential.riemannianEDist_ne_top (I := I) x y)).symm
  have hcm :
      dist (centerOfMass (I := I) g μ points join p r h) p ≤ 2 * r := by
    simpa [Metric.mem_closedBall, dist_comm] using
      (centerOfMass.mem (I := I) (g := g) (μ := μ) (points := points)
        (join := join) (p := p) (r := r) h)
  intro i
  apply max_lt
  · rw [hriem]
    apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hδ
    calc
      dist (centerOfMass (I := I) g μ points join p r h) q
          ≤ dist (centerOfMass (I := I) g μ points join p r h) p + dist p q :=
        dist_triangle _ _ _
      _ ≤ 2 * r + dist p q := add_le_add_left hcm _
      _ = dist p q + 2 * r := add_comm _ _
  · rw [hriem]
    apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hδ
    calc
      dist (points i) q ≤ dist (points i) p + dist p q := dist_triangle _ _ _
      _ ≤ r + dist p q := by
        apply add_le_add_left
        simpa [dist_comm] using (h.points_mem i).le
      _ ≤ 2 * r + dist p q := by linarith [h.r_pos]
      _ = dist p q + 2 * r := add_comm _ _

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem centerPairs_lt_le
    (g : SmoothRiemannianMetric I M) {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (points : ι → M) (join : M → M → ℝ → M) (p : M) (r : ℝ)
    (h : CenterOfMassConditions (I := I) g μ points join p r) (q : M) (R : ℝ) {δ : ℝ≥0∞}
    (hpq :
      letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
      dist p q ≤ R)
    (hδ : ENNReal.ofReal (R + 2 * r) < δ) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    ∀ i : ι,
      max
        (riemannianEDist I (centerOfMass (I := I) g μ points join p r h) q)
        (riemannianEDist I (points i) q) < δ := by
  apply centerPairs_lt_of (I := I) g μ points join p r h q
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (add_le_add_left hpq _)) hδ

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem centerPairs_lt
    (g : SmoothRiemannianMetric I M) {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (points : ι → M) (join : M → M → ℝ → M) (p : M) (r : ℝ)
    (h : CenterOfMassConditions (I := I) g μ points join p r) {δ : ℝ≥0∞}
    (hδ : ENNReal.ofReal (2 * r) < δ) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    ∀ i : ι,
      max
        (riemannianEDist I (centerOfMass (I := I) g μ points join p r h) p)
        (riemannianEDist I (points i) p) < δ := by
  simpa using
    (centerPairs_lt_of (I := I) g μ points join p r h p (by simpa using hδ))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
noncomputable def normalChartCenterOfMassEquationWithBranch
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z : E) (params : (ι → ℝ) × (ι → E)) : E :=
  ∑ i : ι, params.1 i •
    B.diagonalInverseCoordinates
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
noncomputable def normalChartCenterOfMassEquationStandard
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z : E) (params : (ι → ℝ) × (ι → E)) : E :=
  ∑ i : ι, params.1 i •
    (trivializationAt E (TangentSpace I) p
      (diagExpInv (I := I) g hEnorm p
        ((NormalCoordinates.normalChartAt (I := I) g p).symm z,
          (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)))).2

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationWithBranch_standard
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z : E) (params : (ι → ℝ) × (ι → E)) :
    normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p (standardDiagonalInverseBranch (I := I) g hEnorm p) z params =
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params := by
  unfold normalChartCenterOfMassEquationWithBranch normalChartCenterOfMassEquationStandard DiagonalInverseBranch.diagonalInverseCoordinates
  rw [standardDiagonalInverseBranch_inv (I := I) g hEnorm p]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationWithBranch_cdAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (n : ℕ∞)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I n
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I n
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) n
      (fun yq : M × M => B.diagonalInverseCoordinates yq)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i))) :
    ContDiffAt ℝ n
      (fun w : E × ((ι → ℝ) × (ι → E)) =>
        normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B w.1 w.2) (z₀, params₀) := by
  unfold normalChartCenterOfMassEquationWithBranch
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.smul
  · fun_prop
  · rw [← contMDiffAt_iff_contDiffAt]
    have hfst : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) 𝓘(ℝ, E) n
        (fun w : E × ((ι → ℝ) × (ι → E)) => w.1) (z₀, params₀) := by
      rw [contMDiffAt_iff_contDiffAt]
      fun_prop
    have hproj : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) 𝓘(ℝ, E) n
        (fun w : E × ((ι → ℝ) × (ι → E)) => w.2.2 i) (z₀, params₀) := by
      rw [contMDiffAt_iff_contDiffAt]
      fun_prop
    have hinner : ContMDiffAt
        𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) (I.prod I) n
        (fun w : E × ((ι → ℝ) × (ι → E)) =>
          ((NormalCoordinates.normalChartAt (I := I) g p).symm w.1,
            (NormalCoordinates.normalChartAt (I := I) g p).symm (w.2.2 i))) (z₀, params₀) :=
      ContMDiffAt.prodMk (ContMDiffAt.comp (z₀, params₀) hchz hfst)
        (ContMDiffAt.comp (z₀, params₀) (hchξ i) hproj)
    have hcomp : ContMDiffAt
        𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) 𝓘(ℝ, E) n
        (fun w : E × ((ι → ℝ) × (ι → E)) =>
          B.diagonalInverseCoordinates
            ((NormalCoordinates.normalChartAt (I := I) g p).symm w.1,
              (NormalCoordinates.normalChartAt (I := I) g p).symm (w.2.2 i)))
        (z₀, params₀) :=
      ContMDiffAt.comp
        (I := 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))))
        (I' := I.prod I) (I'' := 𝓘(ℝ, E))
        (f := fun w : E × ((ι → ℝ) × (ι → E)) =>
          ((NormalCoordinates.normalChartAt (I := I) g p).symm w.1,
            (NormalCoordinates.normalChartAt (I := I) g p).symm (w.2.2 i)))
        (g := fun yq : M × M => B.diagonalInverseCoordinates yq)
        (z₀, params₀) (hsm i) hinner
    exact hcomp

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem weighted_diagonalInverseCoordinates_sum_eq
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (μ : ι → ℝ) (y : M) (qs : ι → M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hpt : ∀ i, B.inv (y, qs i) =
      (⟨y, (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
        (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)⟩ : TangentBundle I M)) :
    (∑ i, μ i • B.diagonalInverseCoordinates (y, qs i)) =
      (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ y hy
        ((tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
          (∑ i, μ i • (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E))) := by
  have hterm : ∀ i, B.diagonalInverseCoordinates (y, qs i) =
      (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ y hy
        ((tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
          (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)) := by
    intro i
    unfold DiagonalInverseBranch.diagonalInverseCoordinates
    rw [hpt i]
    exact congrArg Prod.snd
      ((trivializationAt E (TangentSpace I) p).apply_eq_prod_continuousLinearEquivAt ℝ y hy _)
  simp_rw [hterm]
  rw [map_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [map_smul, map_smul])

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem weighted_diagonalInverseCoordinates_sum_eq_zero_iff
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (μ : ι → ℝ) (y : M) (qs : ι → M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hpt : ∀ i, B.inv (y, qs i) =
      (⟨y, (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
        (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)⟩ : TangentBundle I M)) :
    (∑ i, μ i • B.diagonalInverseCoordinates (y, qs i)) = 0 ↔
      (∑ i, μ i • (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)) = 0 := by
  rw [weighted_diagonalInverseCoordinates_sum_eq (I := I) g hEnorm p B μ y qs hy hpt]
  rw [(trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ y hy |>.map_eq_zero_iff]
  exact (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm.map_eq_zero_iff

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationWithBranch_implicitFunction_hasStrictFDerivAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (hchz : ContMDiffAt 𝓘(ℝ, E) I 1
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I 1
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) 1
      (fun yq : M × M => B.diagonalInverseCoordinates yq)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z params₀)
        (L : E →L[ℝ] E) z₀)
    (hzero : normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z₀ params₀ = 0) :
    ∃ (f : ((ι → ℝ) × (ι → E)) → E)
      (Df : ((ι → ℝ) × (ι → E)) →L[ℝ] E),
      f params₀ = z₀ ∧ HasStrictFDerivAt f Df params₀ ∧
        (∀ᶠ params in nhds params₀,
          normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B zp.1 zp.2 = 0 → zp.1 = f zp.2) := by
  have hjoint : HasStrictFDerivAt
      (fun w : E × ((ι → ℝ) × (ι → E)) =>
        normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B w.1 w.2)
      (fderiv ℝ (fun w : E × ((ι → ℝ) × (ι → E)) =>
        normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B w.1 w.2) (z₀, params₀))
      (z₀, params₀) :=
    (normalChartCenterOfMassEquationWithBranch_cdAt (I := I) g hEnorm p B z₀ params₀ 1 hchz hchξ hsm).hasStrictFDerivAt_fderiv
      one_ne_zero
  exact implicitSolution_hasStrictFDerivAt
    (fun z params => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z params)
    z₀ params₀ _ hjoint hinv hzero

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationWithBranch_implicitFunction_contDiffAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (n : ℕ) (hn : 1 ≤ n)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M × M => B.diagonalInverseCoordinates yq)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z params₀)
        (L : E →L[ℝ] E) z₀)
    (hzero : normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z₀ params₀ = 0) :
    ∃ f : ((ι → ℝ) × (ι → E)) → E,
      f params₀ = z₀ ∧ ContDiffAt ℝ (n : ℕ∞) f params₀ ∧
        (∀ᶠ params in nhds params₀,
          normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B zp.1 zp.2 = 0 → zp.1 = f zp.2) := by
  have hjoint : ContDiffAt ℝ (n : ℕ∞)
      (fun w : E × ((ι → ℝ) × (ι → E)) =>
        normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B w.1 w.2) (z₀, params₀) :=
    normalChartCenterOfMassEquationWithBranch_cdAt (I := I) g hEnorm p B z₀ params₀ n hchz hchξ hsm
  exact implicitSolution_contDiffAt
    (fun z params => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z params)
    z₀ params₀ n hn hjoint hinv hzero

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem weighted_trivialized_diagExpInv_sum_eq
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (μ : ι → ℝ) (y : M) (qs : ι → M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hpt : ∀ i, diagExpInv (I := I) g hEnorm p (y, qs i)
      = (⟨y, (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
          (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)⟩ : TangentBundle I M)) :
    (∑ i, μ i • (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p (y, qs i))).2)
      = (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ y hy
          ((tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
            (∑ i, μ i • (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E))) := by
  have hterm : ∀ i, (trivializationAt E (TangentSpace I) p
      (diagExpInv (I := I) g hEnorm p (y, qs i))).2
      = (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ y hy
          ((tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
            (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)) := by
    intro i
    rw [hpt i]
    exact congrArg Prod.snd
      ((trivializationAt E (TangentSpace I) p).apply_eq_prod_continuousLinearEquivAt ℝ y hy _)
  simp_rw [hterm]
  rw [map_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [map_smul, map_smul])

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem weighted_trivialized_diagExpInv_sum_eq_zero_iff
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (μ : ι → ℝ) (y : M) (qs : ι → M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hpt : ∀ i, diagExpInv (I := I) g hEnorm p (y, qs i)
      = (⟨y, (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
          (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)⟩ : TangentBundle I M)) :
    (∑ i, μ i • (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p (y, qs i))).2) = 0
      ↔ (∑ i, μ i • (NormalCoordinates.normalChartAt (I := I) g y (qs i) : E)) = 0 := by
  rw [weighted_trivialized_diagExpInv_sum_eq (I := I) g hEnorm p μ y qs hy hpt]
  rw [(trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ y hy |>.map_eq_zero_iff]
  exact (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm.map_eq_zero_iff

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationStandard_contDiffAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (hchz : ContMDiffAt 𝓘(ℝ, E) I 1
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I 1
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) 1
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i))) :
    ContDiffAt ℝ 1
      (fun w : E × ((ι → ℝ) × (ι → E)) => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.1 w.2)
        (z₀, params₀) := by
  unfold normalChartCenterOfMassEquationStandard
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.smul
  · fun_prop
  · rw [← contMDiffAt_iff_contDiffAt]
    have hfst : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) 𝓘(ℝ, E) 1
        (fun w : E × ((ι → ℝ) × (ι → E)) => w.1) (z₀, params₀) := by
      rw [contMDiffAt_iff_contDiffAt]; fun_prop
    have hproj : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) 𝓘(ℝ, E) 1
        (fun w : E × ((ι → ℝ) × (ι → E)) => w.2.2 i) (z₀, params₀) := by
      rw [contMDiffAt_iff_contDiffAt]; fun_prop
    have hinner : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) (I.prod I) 1
        (fun w : E × ((ι → ℝ) × (ι → E)) =>
          ((NormalCoordinates.normalChartAt (I := I) g p).symm w.1,
            (NormalCoordinates.normalChartAt (I := I) g p).symm (w.2.2 i))) (z₀, params₀) :=
      ContMDiffAt.prodMk (ContMDiffAt.comp (z₀, params₀) hchz hfst)
        (ContMDiffAt.comp (z₀, params₀) (hchξ i) hproj)
    have hcomp := (hsm i).comp (z₀, params₀) hinner
    exact hcomp

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationStandard_contDiffAt_order
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E)) (n : ℕ)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i))) :
    ContDiffAt ℝ (n : ℕ∞)
      (fun w : E × ((ι → ℝ) × (ι → E)) => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.1 w.2)
      (z₀, params₀) := by
  unfold normalChartCenterOfMassEquationStandard
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.smul
  · fun_prop
  · rw [← contMDiffAt_iff_contDiffAt]
    have hfst : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) 𝓘(ℝ, E) (n : ℕ∞)
        (fun w : E × ((ι → ℝ) × (ι → E)) => w.1) (z₀, params₀) := by
      rw [contMDiffAt_iff_contDiffAt]; fun_prop
    have hproj : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) 𝓘(ℝ, E) (n : ℕ∞)
        (fun w : E × ((ι → ℝ) × (ι → E)) => w.2.2 i) (z₀, params₀) := by
      rw [contMDiffAt_iff_contDiffAt]; fun_prop
    have hinner : ContMDiffAt 𝓘(ℝ, E × ((ι → ℝ) × (ι → E))) (I.prod I) (n : ℕ∞)
        (fun w : E × ((ι → ℝ) × (ι → E)) =>
          ((NormalCoordinates.normalChartAt (I := I) g p).symm w.1,
            (NormalCoordinates.normalChartAt (I := I) g p).symm (w.2.2 i))) (z₀, params₀) :=
      ContMDiffAt.prodMk (ContMDiffAt.comp (z₀, params₀) hchz hfst)
        (ContMDiffAt.comp (z₀, params₀) (hchξ i) hproj)
    have hcomp := (hsm i).comp (z₀, params₀) hinner
    exact hcomp

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationStandard_implicitFunction_hasStrictFDerivAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (hchz : ContMDiffAt 𝓘(ℝ, E) I 1
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I 1
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) 1
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv' : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀' : normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z₀ params₀ = 0) :
    ∃ (f : ((ι → ℝ) × (ι → E)) → E) (Df : ((ι → ℝ) × (ι → E)) →L[ℝ] E),
      f params₀ = z₀ ∧ HasStrictFDerivAt f Df params₀ ∧
        (∀ᶠ params in nhds params₀, normalChartCenterOfMassEquationStandard (I := I) g hEnorm p (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          normalChartCenterOfMassEquationStandard (I := I) g hEnorm p zp.1 zp.2 = 0 → zp.1 = f zp.2) := by
  have hjoint' : HasStrictFDerivAt
      (fun w : E × ((ι → ℝ) × (ι → E)) => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.1 w.2)
      (fderiv ℝ (fun w : E × ((ι → ℝ) × (ι → E)) => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.1 w.2)
        (z₀, params₀)) (z₀, params₀) :=
    (normalChartCenterOfMassEquationStandard_contDiffAt (I := I) g hEnorm p z₀ params₀ hchz hchξ hsm).hasStrictFDerivAt_fderiv
      one_ne_zero
  exact implicitSolution_hasStrictFDerivAt
    (fun z params => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params) z₀ params₀ _ hjoint' hinv' hz₀'

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem normalChartCenterOfMassEquationStandard_implicitFunction_contDiffAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E)) (n : ℕ) (hn : 1 ≤ n)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv' : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀' : normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z₀ params₀ = 0) :
    ∃ f : ((ι → ℝ) × (ι → E)) → E,
      f params₀ = z₀ ∧ ContDiffAt ℝ (n : ℕ∞) f params₀ ∧
        (∀ᶠ params in nhds params₀, normalChartCenterOfMassEquationStandard (I := I) g hEnorm p (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z₀, params₀),
          normalChartCenterOfMassEquationStandard (I := I) g hEnorm p zp.1 zp.2 = 0 → zp.1 = f zp.2) := by
  have hjoint_cd : ContDiffAt ℝ (n : ℕ∞)
      (fun w : E × ((ι → ℝ) × (ι → E)) => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p w.1 w.2) (z₀, params₀) :=
    normalChartCenterOfMassEquationStandard_contDiffAt_order (I := I) g hEnorm p z₀ params₀ n hchz hchξ hsm
  exact implicitSolution_contDiffAt
    (fun z params => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params) z₀ params₀ n hn hjoint_cd hinv' hz₀'

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem centerB_hasStrict
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (hchz : ContMDiffAt 𝓘(ℝ, E) I 1
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I 1
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) 1
      (fun yq : M × M => B.diagonalInverseCoordinates yq)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z params₀)
        (L : E →L[ℝ] E) z₀)
    (hzero : normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z₀ params₀ = 0)
    (c : ((ι → ℝ) × (ι → E)) → M)
    (hc_solves : ∀ᶠ params in nhds params₀,
      normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B
        (NormalCoordinates.normalChartAt (I := I) g p (c params)) params = 0)
    (hc_cont : Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      (nhds params₀) (nhds z₀)) :
    ∃ Df : ((ι → ℝ) × (ι → E)) →L[ℝ] E,
      HasStrictFDerivAt
        (fun params => (NormalCoordinates.normalChartAt (I := I) g p
          (c params) : E)) Df params₀ := by
  obtain ⟨f, Df, hf0, hfderiv, hsolves, huniq⟩ :=
    normalChartCenterOfMassEquationWithBranch_implicitFunction_hasStrictFDerivAt (I := I) g hEnorm p B z₀ params₀ hchz hchξ hsm hinv hzero
  refine ⟨Df, ?_⟩
  have huniq' := (hc_cont.prodMk_nhds Filter.tendsto_id).eventually huniq
  have hid : (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      =ᶠ[nhds params₀] f := by
    filter_upwards [huniq', hc_solves] with params hu hs
    exact hu hs
  exact hfderiv.congr_of_eventuallyEq hid.symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem centerB_contDiff
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (n : ℕ) (hn : 1 ≤ n)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M × M => B.diagonalInverseCoordinates yq)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z params₀)
        (L : E →L[ℝ] E) z₀)
    (hzero : normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B z₀ params₀ = 0)
    (c : ((ι → ℝ) × (ι → E)) → M)
    (hc_solves : ∀ᶠ params in nhds params₀,
      normalChartCenterOfMassEquationWithBranch (I := I) g hEnorm p B
        (NormalCoordinates.normalChartAt (I := I) g p (c params)) params = 0)
    (hc_cont : Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      (nhds params₀) (nhds z₀)) :
    ContDiffAt ℝ (n : ℕ∞)
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E)) params₀ := by
  obtain ⟨f, hf0, hfcd, hsolves, huniq⟩ :=
    normalChartCenterOfMassEquationWithBranch_implicitFunction_contDiffAt (I := I) g hEnorm p B z₀ params₀ n hn hchz hchξ hsm hinv hzero
  have huniq' := (hc_cont.prodMk_nhds Filter.tendsto_id).eventually huniq
  have hid : (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      =ᶠ[nhds params₀] f := by
    filter_upwards [huniq', hc_solves] with params hu hs
    exact hu hs
  exact hfcd.congr_of_eventuallyEq hid

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem center_hasStrictFDerivAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (hchz : ContMDiffAt 𝓘(ℝ, E) I 1
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I 1
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) 1
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv' : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀' : normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z₀ params₀ = 0)
    (c : ((ι → ℝ) × (ι → E)) → M)
    (hc_solves : ∀ᶠ params in nhds params₀,
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p
        (NormalCoordinates.normalChartAt (I := I) g p (c params)) params = 0)
    (hc_cont : Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      (nhds params₀) (nhds z₀)) :
    ∃ Df : ((ι → ℝ) × (ι → E)) →L[ℝ] E,
      HasStrictFDerivAt
        (fun params => (NormalCoordinates.normalChartAt (I := I) g p
          (c params) : E)) Df params₀ := by
  obtain ⟨f, Df, hf0, hfderiv, hsolves, huniq⟩ :=
    normalChartCenterOfMassEquationStandard_implicitFunction_hasStrictFDerivAt (I := I) g hEnorm p z₀ params₀ hchz hchξ hsm hinv' hz₀'
  refine ⟨Df, ?_⟩
  have huniq' := (hc_cont.prodMk_nhds Filter.tendsto_id).eventually huniq
  have hid : (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      =ᶠ[nhds params₀] f := by
    filter_upwards [huniq', hc_solves] with params hu hs
    exact hu hs
  exact hfderiv.congr_of_eventuallyEq hid.symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T3Space M] in
omit [ConnectedSpace M] in
theorem center_contDiffAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E)) (n : ℕ) (hn : 1 ≤ n)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv' : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀' : normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z₀ params₀ = 0)
    (c : ((ι → ℝ) × (ι → E)) → M)
    (hc_solves : ∀ᶠ params in nhds params₀,
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p
        (NormalCoordinates.normalChartAt (I := I) g p (c params)) params = 0)
    (hc_cont : Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      (nhds params₀) (nhds z₀)) :
    ContDiffAt ℝ (n : ℕ∞)
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E)) params₀ := by
  obtain ⟨f, hf0, hfcd, hsolves, huniq⟩ :=
    normalChartCenterOfMassEquationStandard_implicitFunction_contDiffAt (I := I) g hEnorm p z₀ params₀ n hn hchz hchξ hsm hinv' hz₀'
  have huniq' := (hc_cont.prodMk_nhds Filter.tendsto_id).eventually huniq
  have hid : (fun params => (NormalCoordinates.normalChartAt (I := I) g p (c params) : E))
      =ᶠ[nhds params₀] f := by
    filter_upwards [huniq', hc_solves] with params hu hs
    exact hu hs
  exact hfcd.congr_of_eventuallyEq hid

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem centerOfMass_hasStrictFDerivAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E))
    (join : M → M → ℝ → M) (r : ℝ)
    (H : ∀ params : (ι → ℝ) × (ι → E),
      CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) join p r)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I 1
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I 1
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) 1
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv' : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀' : normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z₀ params₀ = 0)
    (hc_solves : ∀ᶠ params in nhds params₀,
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p
        (NormalCoordinates.normalChartAt (I := I) g p
          (centerOfMass (I := I) g params.1
            (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
            join p r (H params))) params = 0)
    (hc_cont : Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g params.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
          join p r (H params)) : E))
      (nhds params₀) (nhds z₀)) :
    ∃ Df : ((ι → ℝ) × (ι → E)) →L[ℝ] E,
      HasStrictFDerivAt
        (fun params => (NormalCoordinates.normalChartAt (I := I) g p
          (centerOfMass (I := I) g params.1
            (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
            join p r (H params)) : E)) Df params₀ :=
  center_hasStrictFDerivAt (I := I) g hEnorm p z₀ params₀ hchz hchξ hsm hinv' hz₀'
    (fun params => centerOfMass (I := I) g params.1
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) join p r
        (H params))
    hc_solves hc_cont

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem centerOfMass_contDiffAt
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ι : Type} [Fintype ι] (z₀ : E) (params₀ : (ι → ℝ) × (ι → E)) (n : ℕ) (hn : 1 ≤ n)
    (join : M → M → ℝ → M) (r : ℝ)
    (H : ∀ params : (ι → ℝ) × (ι → E),
      CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) join p r)
    (hchz : ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun z : E => (NormalCoordinates.normalChartAt (I := I) g p).symm z) z₀)
    (hchξ : ∀ i, ContMDiffAt 𝓘(ℝ, E) I (n : ℕ∞)
      (fun ξ : E => (NormalCoordinates.normalChartAt (I := I) g p).symm ξ) (params₀.2 i))
    (hsm : ∀ i, ContMDiffAt (I.prod I) 𝓘(ℝ, E) (n : ℕ∞)
      (fun yq : M × M => (trivializationAt E (TangentSpace I) p
        (diagExpInv (I := I) g hEnorm p yq)).2)
      ((NormalCoordinates.normalChartAt (I := I) g p).symm z₀,
        (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)))
    (hinv' : ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun z : E => normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z params₀) (L : E →L[ℝ] E) z₀)
    (hz₀' : normalChartCenterOfMassEquationStandard (I := I) g hEnorm p z₀ params₀ = 0)
    (hc_solves : ∀ᶠ params in nhds params₀,
      normalChartCenterOfMassEquationStandard (I := I) g hEnorm p
        (NormalCoordinates.normalChartAt (I := I) g p
          (centerOfMass (I := I) g params.1
            (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
            join p r (H params))) params = 0)
    (hc_cont : Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g params.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
          join p r (H params)) : E))
      (nhds params₀) (nhds z₀)) :
    ContDiffAt ℝ (n : ℕ∞)
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g params.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
          join p r (H params)) : E)) params₀ :=
  center_contDiffAt (I := I) g hEnorm p z₀ params₀ n hn hchz hchξ hsm hinv' hz₀'
    (fun params => centerOfMass (I := I) g params.1
      (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) join p r
        (H params))
    hc_solves hc_cont

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem centerOfMassChart_cont
    (g : SmoothRiemannianMetric I M)
    (p : M) {ι : Type} [Fintype ι] (params₀ : (ι → ℝ) × (ι → E))
    (join : M → M → ℝ → M) (r : ℝ)
    (H : ∀ params : (ι → ℝ) × (ι → E),
      CenterOfMassConditions (I := I) g params.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) join p r)
    (hpts : Continuous (fun params : (ι → ℝ) × (ι → E) =>
      fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)))
    (hsrc : centerOfMass (I := I) g params₀.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)) join p r
        (H params₀) ∈ (NormalCoordinates.normalChartAt (I := I) g p).source) :
    Filter.Tendsto
      (fun params => (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g params.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i)) join p r
          (H params)) : E))
      (nhds params₀)
      (nhds (NormalCoordinates.normalChartAt (I := I) g p
        (centerOfMass (I := I) g params₀.1
          (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)) join p r
          (H params₀)))) := by
  have hcm := centerOfMass_cont (I := I) g (fun params : (ι → ℝ) × (ι → E) => params.1)
    (fun params => fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params.2 i))
    join p r params₀ H continuous_fst hpts
  have hchart : ContinuousAt (fun q : M => (NormalCoordinates.normalChartAt (I := I) g p q : E))
      (centerOfMass (I := I) g params₀.1
        (fun i => (NormalCoordinates.normalChartAt (I := I) g p).symm (params₀.2 i)) join p r
        (H params₀)) :=
    ((NormalCoordinates.normalChartAt (I := I) g p).contMDiffOn_toFun).continuousOn.continuousAt
      ((NormalCoordinates.normalChartAt (I := I) g p).open_source.mem_nhds hsrc)
  exact hchart.tendsto.comp hcm

end DiagExpIdentification


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass
