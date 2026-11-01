import Mathlib
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.LocalExtension
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.IteratedComponents
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.GoodFrame
import DifferentialGeometry.Geometry.Metric.Restriction
import DifferentialGeometry.Geometry.Metric.DerivativeScaleENorm
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Geometry.Metric.CurveVariation.WeakLength
import DifferentialGeometry.Geometry.Metric.CurveVariation.Comparison
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.Paths

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I 1 M] [IsManifold I 2 M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [IsManifold I 2 M] in
private theorem normSq_continuous_in_frame {Q : Type*} [TopologicalSpace Q] {d r : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (p : M)
    (x : Q → M) (g : Q → SmoothRiemannianMetric I M)
    (A : (q : Q) → Tensor0SSpace r I (x q))
    (hx : ∀ q, x q ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hg : ∀ i j, Continuous (fun q => (g q).inner (x q)
      ((trivializationAt E (TangentSpace I) p).localFrame b i (x q))
      ((trivializationAt E (TangentSpace I) p).localFrame b j (x q))))
    (hA : ∀ n : Fin r → Fin d, Continuous (fun q => A q (fun k =>
      (trivializationAt E (TangentSpace I) p).localFrame b (n k) (x q)))) :
    Continuous (fun q => normSq0S (g q) (x q) r (A q)) := by
  classical
  let e := trivializationAt E (TangentSpace I) p
  let G : Q → Matrix (Fin d) (Fin d) ℝ := fun q => gramE e (g q) b (x q)
  have hG : Continuous G := continuous_pi fun i => continuous_pi fun j => hg i j
  have hd : ∀ q, (G q).det ≠ 0 := fun q => (gramE_posDef e (g q) b (hx q)).det_pos.ne'
  have hInv : Continuous (fun q => (G q)⁻¹) := by
    have h := (hG.matrix_det.inv₀ hd).smul hG.matrix_adjugate
    change Continuous (fun q => (G q).det⁻¹ • (G q).adjugate) at h
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv] using h
  have hEntry : ∀ i j, Continuous (fun q => (G q)⁻¹ i j) :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp hInv)
  let F : Q → ℝ := fun q =>
    ∑ n : Fin r → Fin d, ∑ m : Fin r → Fin d,
      (∏ k : Fin r, (G q)⁻¹ (n k) (m k)) *
        A q (fun k => e.localFrame b (n k) (x q)) *
        A q (fun k => e.localFrame b (m k) (x q))
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro n _
    apply continuous_finsetSum
    intro m _
    exact ((continuous_finsetProd _ fun k _ => hEntry (n k) (m k)).mul (hA n)).mul (hA m)
  have heq : (fun q => normSq0S (g q) (x q) r (A q)) = F := by
    funext q
    rw [normSq0S_eq_coord (g q) (x q) r
      ((e.isLocalFrameOn_localFrame_baseSet I 1 b).toBasisAt (hx q))
      (fun i j => (G q)⁻¹ i j) (gramInv_inverse e (g q) b (hx q)) (A q)]
    simp only [coordInner0S, tensor0SComponent_apply, IsLocalFrameOn.toBasisAt_coe]
    rfl
  rw [heq]
  exact hF

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private theorem tensorFamily_frame_continuousOn {d r : ℕ} {J : Set ℝ}
    {A : (t : ℝ) → (x : M) → Tensor0SSpace r I x}
    (hA : tensor0SFamilyContinuousOnSet r J A) (p : M)
    (b : Module.Basis (Fin d) ℝ E) (n : Fin r → Fin d) :
    ContinuousOn (fun q : ℝ × M => A q.1 q.2 (fun k =>
      (trivializationAt E (TangentSpace I) p).localFrame b (n k) q.2))
      (J ×ˢ (trivializationAt E (TangentSpace I) p).baseSet) := by
  let e := trivializationAt E (TangentSpace I) p
  let Q := ↥(J ×ˢ e.baseSet)
  rw [continuousOn_iff_continuous_domRestrict]
  apply hA.eval_continuous
    (continuous_fst.comp continuous_subtype_val) (fun q : Q => q.2.1)
    (continuous_snd.comp continuous_subtype_val)
  intro k
  exact ((e.isLocalFrameOn_localFrame_baseSet I ∞ b).contMDiffOn (n k)).continuousOn
    |>.comp_continuous (continuous_snd.comp continuous_subtype_val) (fun q : Q => q.2.2)

omit [I.Boundaryless] [SigmaCompactSpace M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private theorem metricCovDeriv_frame_eq {d : ℕ}
    (g gRef : SmoothRiemannianMetric I M) (a : ℕ)
    (frame : Fin d → (x : M) → TangentSpace I x)
    {U : Set M} (hframe : IsLocalFrameOn I E 1 frame U)
    (hU : IsOpen U) {x : M} (hx : x ∈ U) (n : Fin (a + 2) → Fin d) :
    metricCovDeriv g gRef a x (fun k => frame (n k) x) =
      iterCovComp (I := I) frame
        (fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric gRef) frame hframe y)
        (frameComp0S (metricTensorField g) frame) a x (fun k => n (acEquiv a k)) := by
  rw [metricCovDeriv_eq_covDerivOfField, covDerivOfField_eq_iterCov,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  exact (iterCovComp_eq_iterCov gRef (metricTensorField g) frame hframe hU a hx _).symm

omit [I.Boundaryless] [SigmaCompactSpace M] [IsManifold I 2 M] in
private theorem metricDerivNorm_continuousOn_of_frame_components {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E)
    {g : ℝ → SmoothRiemannianMetric I M} (gInf gRef : SmoothRiemannianMetric I M)
    (a : ℕ) (x₀ : M) {T : Set ℝ} {U : Set M}
    (hUb : U ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hComp : ∀ n : Fin (a + 2) → Fin d,
      ContinuousOn (fun z : ℝ × M =>
        metricDiffCovDerivAt a (g z.1) gInf gRef z.2
          (fun k => (trivializationAt E (TangentSpace I) x₀).localFrame b (n k) z.2)) (T ×ˢ U)) :
    ContinuousOn (fun z : ℝ × M => metricDerivNorm a (g z.1) gInf gRef z.2)
      (T ×ˢ U) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hRef : tensor0SFamilyContinuousOnSet 2 T
      (fun _ x => metricTensorField gRef x) :=
    (metricTensorField gRef).contMDiff.continuous.comp continuous_snd
  have hc : Continuous (fun z : ↥(T ×ˢ U) =>
      normSq0S gRef z.1.2 (a + 2) (metricDiffCovDerivAt a (g z.1.1) gInf gRef z.1.2)) := by
    refine normSq_continuous_in_frame (I := I) (Q := ↥(T ×ˢ U)) b x₀
      (fun z => z.1.2) (fun _ => gRef) (fun z => metricDiffCovDerivAt a (g z.1.1) gInf gRef z.1.2)
      (fun z => hUb z.2.2) ?_ ?_
    · intro i j
      have h := continuousOn_iff_continuous_domRestrict.mp
        ((tensorFamily_frame_continuousOn (I := I) hRef x₀ b ![i, j]).mono
          (show T ×ˢ U ⊆ T ×ˢ e.baseSet from fun _ hz => ⟨hz.1, hUb hz.2⟩))
      simp only [metricTensorField_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact h
    · intro n
      exact continuousOn_iff_continuous_domRestrict.mp (hComp n)
  exact continuousOn_iff_continuous_domRestrict.mpr hc.sqrt

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem continuousOn_metricDerivNorm_of_smoothMetricFamily {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E)
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : SmoothMetricFamilyUpTo b g J) (gInf gRef : SmoothRiemannianMetric I M) (a : ℕ) :
    ContinuousOn (fun q : ℝ × M => metricDerivNorm a (g q.1) gInf gRef q.2)
      (J ×ˢ univ) := by
  intro q hq
  let e := trivializationAt E (TangentSpace I) q.2
  let frame := e.localFrame b
  obtain ⟨U, hU, hqU, hUb, V, hV, hqV, A, hA, hEq⟩ :=
    SmoothMetricFamily.exists_covariantComponent_extension (I := I) b hg gRef q.2 hq.1 a
  have hInf : tensor0SFamilyContinuousOnSet (a + 2) (V ∩ J)
      (fun _ x => metricCovDeriv gInf gRef a x) :=
    (metricCovDeriv gInf gRef a).contMDiff.continuous.comp continuous_snd
  have hlocal : ContinuousOn
      (fun z : ℝ × M => metricDerivNorm a (g z.1) gInf gRef z.2)
      ((V ∩ J) ×ˢ U) := by
    refine metricDerivNorm_continuousOn_of_frame_components (I := I) b gInf gRef a q.2 hUb ?_
    intro n
    have hFirst := (hA (fun k => n (acEquiv a k))).continuousOn.mono
      (show (V ∩ J) ×ˢ U ⊆ V ×ˢ U from fun _ hz => ⟨hz.1.1, hz.2⟩)
    have hSecond := (tensorFamily_frame_continuousOn (I := I) hInf q.2 b n).mono
      (show (V ∩ J) ×ˢ U ⊆ (V ∩ J) ×ˢ e.baseSet from fun _ hz => ⟨hz.1, hUb hz.2⟩)
    apply (hFirst.sub hSecond).congr
    intro z hz
    change metricCovDeriv (g z.1) gRef a z.2 (fun k => frame (n k) z.2) -
      metricCovDeriv gInf gRef a z.2 (fun k => frame (n k) z.2) = _
    rw [metricCovDeriv_frame_eq (I := I) (g z.1) gRef a frame
      (e.isLocalFrameOn_localFrame_baseSet I 1 b) e.open_baseSet (hUb hz.2)]
    exact congrArg (fun c => c - metricCovDeriv gInf gRef a z.2
      (fun k => frame (n k) z.2)) (hEq z.1 hz.1 z.2 hz.2 _).symm
  have hn : (V ∩ J) ×ˢ U ∈ 𝓝[J ×ˢ (univ : Set M)] q := by
    rw [mem_nhdsWithin]
    refine ⟨V ×ˢ U, hV.prod hU, ⟨hqV, hqU⟩, ?_⟩
    intro z hz
    exact ⟨⟨hz.1.1, hz.2.1⟩, hz.1.2⟩
  exact (hlocal q ⟨⟨hqV, hq.1⟩, hqU⟩).mono_of_mem_nhdsWithin hn

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem tendstoUniformlyOn_metricDerivNorm_of_smoothMetricFamily {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E)
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : SmoothMetricFamilyUpTo b g J) (a : ℕ)
    {u v : ℝ} (huv : u < v) (hJ : Icc u v ⊆ J)
    {K : Set M} (hK : IsCompact K) :
    TendstoUniformlyOn (fun t x => metricDerivNorm a (g t) (g v) (g v) x) (fun _ => 0)
      (𝓝[<] v) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have he (x : M) :
      {q : ℝ × M | metricDerivNorm a (g q.1) (g v) (g v) q.2 < ε} ∈
        𝓝[J] v ×ˢ 𝓝 x := by
    have h := (continuousOn_metricDerivNorm_of_smoothMetricFamily (I := I) b hg (g v) (g v) a
      (v, x) ⟨hJ (by constructor <;> linarith), mem_univ x⟩).eventually_lt_const
        (by simpa only [metricDerivNorm_self] using hε)
    simp only [nhdsWithin_prod_eq, nhdsWithin_univ] at h
    exact h
  have hprod : ∀ᶠ q in 𝓝[J] v ×ˢ 𝓝ˢ K,
      metricDerivNorm a (g q.1) (g v) (g v) q.2 < ε :=
    hK.mem_prod_nhdsSet_of_forall (fun x _ => he x)
  have htime : ∀ᶠ t in 𝓝[J] v, ∀ x ∈ K,
      metricDerivNorm a (g t) (g v) (g v) x < ε :=
    hprod.curry.mono (fun _ ht => ht.self_of_nhdsSet)
  have hleft : ∀ᶠ t in 𝓝[<] v, ∀ x ∈ K,
      metricDerivNorm a (g t) (g v) (g v) x < ε := by
    have h := htime.filter_mono (nhdsWithin_mono v ((Ico_subset_Icc_self).trans hJ))
    simpa only [nhdsWithin_Ico_eq_nhdsLT huv] using h
  filter_upwards [hleft] with t ht
  intro x hx
  have hnn : 0 ≤ metricDerivNorm a (g t) (g v) (g v) x := by
    rw [metricDerivNorm]
    positivity
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnn]
  exact ht x hx

end DifferentialGeometry.CheegerGromovCompactness
