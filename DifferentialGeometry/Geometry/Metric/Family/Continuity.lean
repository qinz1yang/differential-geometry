module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartMetric
public import DifferentialGeometry.Geometry.Metric.Family.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import DifferentialGeometry.Geometry.Metric.LinearAlgebra.MetricForm
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
public import DifferentialGeometry.Geometry.TensorField.Coordinates.BasisEvaluation
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.Metric.Distance.Basic

public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Coordinates
namespace DifferentialGeometry.Geometry.Metric.Family

open _root_.Bundle DifferentialGeometry.Geometry.TensorField
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]

theorem tensor0SFamilyContinuousOnSet.of_locally
    {s : Nat} {K : Set ℝ}
    {A : (t : ℝ) -> (x : M) -> Tensor0SSpace s I x}
    (hA : ∀ t ∈ K, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      tensor0SFamilyContinuousOnSet (I := I) (M := M) s (K ∩ U) A) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A := by
  unfold tensor0SFamilyContinuousOnSet
  rw [continuous_iff_continuousAt]
  intro q
  rcases hA q.1.1 q.1.2 with ⟨U, hU, hqt, hcont⟩
  let V : Set ({t : ℝ // t ∈ K} × M) := {q' | (q'.1 : ℝ) ∈ U}
  have hVopen : IsOpen V := hU.preimage (continuous_subtype_val.comp continuous_fst)
  have hVcont : ContinuousOn
      (fun q' : {t : ℝ // t ∈ K} × M =>
        TotalSpace.mk' (Tensor0SModel s ℝ E) q'.2 (A q'.1.1 q'.2)) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hcont.comp (f := fun w : V =>
      ((⟨w.1.1.1, ⟨w.1.1.2, w.2⟩⟩ : {t : ℝ // t ∈ K ∩ U}), w.1.2)) ?_
    exact (((continuous_subtype_val.comp continuous_fst).comp
      continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
  exact hVcont.continuousAt (hVopen.mem_nhds hqt)

theorem tensor0SFamilyContinuousOnSet_of_chartComp
    {s : Nat} {K : Set Real}
    (A : (t : Real) → (x : M) →
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (N : M → Set M) (hN : ∀ x₀ : M, N x₀ ∈ nhds x₀)
    (hcomp : ∀ (x₀ : M) (idx : Fin s → Fin (Module.finrank Real E)),
      ContinuousOn
        (fun q : {t : Real // t ∈ K} × M =>
          A q.1.1 q.2
            (fun k : Fin s =>
              (trivializationAt E (TangentSpace I) x₀).symmL Real q.2
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (idx k))))
        {q : {t : Real // t ∈ K} × M | q.2 ∈ N x₀}) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A := by
  unfold tensor0SFamilyContinuousOnSet
  rw [continuous_iff_continuousAt]
  intro q₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuous_snd.continuousAt, ?_⟩
  change ContinuousAt
      (fun q : {t : Real // t ∈ K} × M =>
        (trivializationAt (Tensor0SModel s Real E)
          (fun x : M => Tensor0SSpace s I x) q₀.2
            ⟨q.2, A q.1.1 q.2⟩).2) q₀
  have hopen : {q : {t : Real // t ∈ K} × M | q.2 ∈ N q₀.2} ∈ nhds q₀ :=
    continuous_snd.continuousAt.preimage_mem_nhds (hN q₀.2)
  have key : ContinuousAt
      (fun q : {t : Real // t ∈ K} × M =>
        DifferentialGeometry.Geometry.TensorField.Coordinates.eval0SContinuousLinearEquiv (E := E) s
          ((trivializationAt (Tensor0SModel s Real E)
            (fun x : M => Tensor0SSpace s I x) q₀.2
              ⟨q.2, A q.1.1 q.2⟩).2)) q₀ := by
    rw [continuousAt_pi]
    intro idx
    have hpt :
        (fun q : {t : Real // t ∈ K} × M =>
          DifferentialGeometry.Geometry.TensorField.Coordinates.eval0SContinuousLinearEquiv (E := E) s
            ((trivializationAt (Tensor0SModel s Real E)
              (fun x : M => Tensor0SSpace s I x) q₀.2
                ⟨q.2, A q.1.1 q.2⟩).2) idx)
          = fun q : {t : Real // t ∈ K} × M =>
              A q.1.1 q.2
                (fun k : Fin s =>
                  (trivializationAt E (TangentSpace I) q₀.2).symmL Real q.2
                    (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (idx k))) := by
      funext q
      rw [DifferentialGeometry.Geometry.TensorField.Coordinates.eval0SContinuousLinearEquiv_apply]
      rw [show ((trivializationAt (Tensor0SModel s Real E)
              (fun x : M => Tensor0SSpace s I x) q₀.2 ⟨q.2, A q.1.1 q.2⟩).2)
            = (A q.1.1 q.2).compContinuousLinearMap
                (fun _ : Fin s =>
                  (trivializationAt E (TangentSpace I) q₀.2).symmL Real q.2) from rfl]
      rfl
    rw [hpt]
    exact (hcomp q₀.2 idx).continuousAt hopen
  have hsymm :=
    (DifferentialGeometry.Geometry.TensorField.Coordinates.eval0SContinuousLinearEquiv (E := E) s).symm.continuous
  have hcongr : (fun q : {t : Real // t ∈ K} × M =>
      (trivializationAt (Tensor0SModel s Real E)
        (fun x : M => Tensor0SSpace s I x) q₀.2 ⟨q.2, A q.1.1 q.2⟩).2)
      = fun q : {t : Real // t ∈ K} × M =>
          (DifferentialGeometry.Geometry.TensorField.Coordinates.eval0SContinuousLinearEquiv (E := E) s).symm
            (DifferentialGeometry.Geometry.TensorField.Coordinates.eval0SContinuousLinearEquiv (E := E) s
              ((trivializationAt (Tensor0SModel s Real E)
                (fun x : M => Tensor0SSpace s I x) q₀.2 ⟨q.2, A q.1.1 q.2⟩).2)) := by
    funext q
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [hcongr]
  exact hsymm.continuousAt.comp key

theorem tensor0SFamilyContinuousOnSet_of_chartBasisComp
    {s : Nat} {K : Set Real}
    (A : (t : Real) → (x : M) →
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (N : M → Set M) (hN : ∀ x₀ : M, N x₀ ∈ nhds x₀)
    (hcomp : ∀ (x₀ : M) (idx : Fin s → Fin (Module.finrank Real E)),
      ContinuousOn
        (fun q : {t : Real // t ∈ K} × M =>
          A q.1.1 q.2
            (fun k : Fin s =>
              DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber
                (I := I) x₀ (idx k) q.2))
        {q : {t : Real // t ∈ K} × M | q.2 ∈ N x₀}) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A := by
  apply tensor0SFamilyContinuousOnSet_of_chartComp A N hN
  intro x₀ idx
  have heq :
      (fun q : {t : Real // t ∈ K} × M =>
        A q.1.1 q.2
          (fun k : Fin s =>
            (trivializationAt E (TangentSpace I) x₀).symmL Real q.2
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (idx k))))
        = fun q : {t : Real // t ∈ K} × M =>
            A q.1.1 q.2
              (fun k : Fin s =>
                DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber
                  (I := I) x₀ (idx k) q.2) := by
    funext q
    congr 1
  rw [heq]
  exact hcomp x₀ idx

theorem metricTensorCont_of_chartGram
    {K : Set Real} (g : Real → SmoothRiemannianMetric I M)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun q : {t : Real // t ∈ K} × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
            (g q.1.1) x₀ q.2 i j)
        {q : {t : Real // t ∈ K} × M |
          q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet}) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K
      (fun t x => MetricCompatibility.Tensor.metricTensorField (I := I) (g t) x) := by
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp
    (N := fun x₀ => (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hN := fun x₀ => (Trivialization.open_baseSet _).mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀))
  intro x₀ idx
  have heq :
      (fun q : {t : Real // t ∈ K} × M =>
        MetricCompatibility.Tensor.metricTensorField (I := I) (g q.1.1) q.2
          (fun k : Fin 2 =>
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber
              (I := I) x₀ (idx k) q.2))
        = fun q : {t : Real // t ∈ K} × M =>
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
              (g q.1.1) x₀ q.2 (idx 0) (idx 1) := by
    funext q
    rw [MetricCompatibility.Tensor.metricTensorField_apply,
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
  rw [heq]
  exact hgram x₀ (idx 0) (idx 1)

section MetricCLMSection

variable [NeZero (Module.finrank ℝ E)]

section

omit [NeZero (Module.finrank ℝ E)] in
private lemma inCoordinates_metric_eq_chartGram_sum
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) (v w : E) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
        (fun y : M => TangentSpace I y →L[ℝ] ℝ) α x α x (g.inner x) v w =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α x i j := by
  classical
  have hxR : x ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) α).baseSet := Set.mem_univ x
  rw [inCoordinates_apply_eq₂ (𝕜 := ℝ)
    (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
    (x₀ := α) (x := x) (ϕ := g.inner x) (v := v) (w := w) hx hx hxR]
  rw [(trivializationAt ℝ (Bundle.Trivial M ℝ) α).coe_linearMapAt_of_mem hxR]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply,
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
  set e := trivializationAt E (TangentSpace I) α with he
  rw [← Bundle.Trivialization.symmL_apply (R := ℝ) e hx v,
    ← Bundle.Trivialization.symmL_apply (R := ℝ) e hx w]
  set b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E with hb
  have hvdec : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
  have hwdec : w = ∑ j, b.repr w j • b j := (b.sum_repr w).symm
  have hsymm_v : e.symmL ℝ x v = ∑ i, b.repr v i • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x := by
    conv_lhs => rw [hvdec]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul]; rfl
  have hsymm_w : e.symmL ℝ x w = ∑ j, b.repr w j • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x := by
    conv_lhs => rw [hwdec]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul]; rfl
  rw [hsymm_v, hsymm_w]
  have hL :
      g.inner x (∑ i, b.repr v i • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
        = ∑ i, b.repr v i • g.inner x (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul]
  rw [hL, sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_apply, smul_eq_mul]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, smul_eq_mul, g_inner_eq_chartGramMatrix_basis]
  ring

end

omit [NeZero (Module.finrank ℝ E)] in
theorem metricCLMSection_jointContMDiffOn_of_chartGram_on
    (g : ℝ → SmoothRiemannianMetric I M) (A : Set ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (A ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (A ×ˢ (Set.univ : Set M)) := by
  classical
  intro q₀ hq₀
  set α : M := q₀.2
  have hbase0 : α ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  apply contMDiffWithinAt_clm_of_pointwise (IB := 𝓘(ℝ, ℝ).prod I) (X := ℝ × M)
  intro v
  apply contMDiffWithinAt_clm_of_pointwise (IB := 𝓘(ℝ, ℝ).prod I) (X := ℝ × M)
  intro w
  have hpre : (fun p : ℝ × M => p.2) ⁻¹'
      (trivializationAt E (TangentSpace I) α).baseSet ∈ nhds q₀ :=
    continuous_snd.continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hbase0)
  have hgram_at (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g p.1) α p.2 i j)
        (A ×ˢ Set.univ) q₀ := by
    have h := hgram α i j q₀ ⟨hq₀.1, hbase0⟩
    apply h.mono_of_mem_nhdsWithin
    filter_upwards [nhdsWithin_le_nhds hpre, self_mem_nhdsWithin] with p hp hq
    exact ⟨hq.1, hp⟩
  have hs : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          chartGramMatrix (I := I) (g p.1) α p.2 i j)
      (A ×ˢ Set.univ) q₀ := by
    refine ContMDiffWithinAt.sum (fun i _ => ContMDiffWithinAt.sum (fun j _ => ?_))
    exact contMDiffWithinAt_const.mul (hgram_at i j)
  apply hs.congr_of_eventuallyEq
  · filter_upwards [nhdsWithin_le_nhds hpre] with p hp
    exact Family.inCoordinates_metric_eq_chartGram_sum
      (g p.1) α hp v w
  · exact Family.inCoordinates_metric_eq_chartGram_sum
      (g q₀.1) α hbase0 v w

namespace MetricFamilySmoothOn

omit [NeZero (Module.finrank ℝ E)] in
theorem metricCLMSection_contMDiffOn {D : Analysis.TimeInterval.RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    {J : Set ℝ} (hJ : J ⊆ D.regular) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)) := by
  refine metricCLMSection_jointContMDiffOn_of_chartGram_on (I := I) g J ?_
  intro x₀ i j
  let e := trivializationAt E (TangentSpace I) x₀
  let b := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
  have hframe : IsLocalFrameOn I E (∞ : ℕ∞ω) (e.localFrame b) e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet I (∞ : ℕ∞ω) b
  have hsm := (hG.frameCompSmooth (e.localFrame b) hframe i j).mono
    (Set.prod_mono hJ (subset_refl _))
  refine hsm.congr ?_
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  rw [e.localFrame_apply_of_mem_baseSet b hy, e.localFrame_apply_of_mem_baseSet b hy]
  simp only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix, Matrix.of_apply,
    DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber, Trivialization.basisAt,
    Module.Basis.map_apply, e, b, Trivialization.linearEquivAt_symm_apply]
  rw [Trivialization.symmL_apply _ hy, Trivialization.symmL_apply _ hy]

end MetricFamilySmoothOn

omit [NeZero (Module.finrank ℝ E)] in
theorem metricCLMSection_jointContMDiffOn_of_chartGram
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (hgram_DT : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
        (Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2
        ((g_DT q.1).inner q.2)))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) := by
  classical
  intro q₀ hq₀
  refine (?_ : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M => (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2
      ((g_DT q.1).inner q.2))) q₀).contMDiffWithinAt
  set α : M := q₀.2 with hα
  have hbase0 : α ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [hα]; exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_snd, ?_⟩
  apply contMDiffAt_clm_of_pointwise (IB := 𝓘(ℝ, ℝ).prod I) (X := ℝ × M)
  intro v
  apply contMDiffAt_clm_of_pointwise (IB := 𝓘(ℝ, ℝ).prod I) (X := ℝ × M)
  intro w
  have hgram_sum : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α p.2 i j) q₀ := by
    intro i j
    have hmem : q₀ ∈ Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet := by
      refine ⟨hq₀.1, ?_⟩
      rw [hα]; exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
    have hopen : IsOpen (Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
      isOpen_Ioo.prod (trivializationAt E (TangentSpace I) α).open_baseSet
    exact ((hgram_DT α i j) q₀ hmem).contMDiffAt (hopen.mem_nhds hmem)
  have hscalar : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α p.2 i j) q₀ := by
    refine ContMDiffAt.sum (fun i _ => ?_)
    refine ContMDiffAt.sum (fun j _ => ?_)
    exact (contMDiffAt_const (c := ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v i *
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w j : ℝ))).mul (hgram_sum i j)
  refine hscalar.congr_of_eventuallyEq ?_
  have hnhds : (trivializationAt E (TangentSpace I) α).baseSet ∈ nhds q₀.2 :=
    (trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hbase0
  have hpre : (fun q : ℝ × M => q.2) ⁻¹' (trivializationAt E (TangentSpace I) α).baseSet ∈ nhds
    q₀ :=
    (continuous_snd.continuousAt (x := q₀)).preimage_mem_nhds hnhds
  filter_upwards [hpre] with p hp
  change ((ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
      (fun y : M => TangentSpace I y →L[ℝ] ℝ) α p.2 α p.2 ((g_DT p.1).inner p.2)) v) w = _
  exact inCoordinates_metric_eq_chartGram_sum (I := I) (g_DT p.1) α hp v w

end MetricCLMSection

namespace tensor0SFamilyContinuousOnSet

section Pullback

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F]
variable {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners Real F H'}
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [IsManifold I 1 M] in
theorem pullback_of_contMDiff
    {s : Nat} {K : Set Real}
    (A : (t : Real) → (x : N) →
      Tensor0SSpace (𝕜 := Real) (E := F) (H := H') (I := J) (M := N) s x)
    (hA : tensor0SFamilyContinuousOnSet (I := J) (M := N) s K A)
    (Φ : M → N) (hΦ : ContMDiff I J 1 Φ) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) s K
      (fun t x => (A t (Φ x)).compContinuousLinearMap
        (fun _ : Fin s => mfderiv I J (Φ : M → N) x)) := by
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp
    (N := fun x₀ => (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hN := fun x₀ => (Trivialization.open_baseSet _).mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀))
  intro x₀ idx
  rw [continuousOn_iff_continuous_domRestrict]
  have hslot : ∀ k : Fin s, Continuous
      (fun p : {q : {t : Real // t ∈ K} × M //
            q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet} =>
        TotalSpace.mk' F (E := fun y : N => TangentSpace J y) (Φ p.1.2)
          (mfderiv I J (Φ : M → N) p.1.2
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx k)
              p.1.2))) := by
    intro k
    have hcomp :
        (fun p : {q : {t : Real // t ∈ K} × M //
              q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet} =>
          TotalSpace.mk' F (E := fun y : N => TangentSpace J y) (Φ p.1.2)
            (mfderiv I J (Φ : M → N) p.1.2
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx k) p.1.2)))
          = (tangentMap I J (Φ : M → N)) ∘
              (fun p => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec (I := I) x₀ (idx k)
                p.1.2) := by
      funext p; rfl
    rw [hcomp]
    refine (hΦ.continuous_tangentMap (by simp)).comp ?_
    exact (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec_contMDiffOn
        (I := I) x₀ (idx k)).continuousOn.comp_continuous
      (continuous_snd.comp continuous_subtype_val) (fun p => p.2)
  have hev := hA.eval_continuous
      (P := {q : {t : Real // t ∈ K} × M //
        q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet})
      (τ := fun p => p.1.1.1) (b := fun p => Φ p.1.2)
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
      (fun p => p.1.1.2)
      (hΦ.continuous.comp (continuous_snd.comp continuous_subtype_val))
      hslot
  refine hev.congr ?_
  intro p
  rfl

omit [IsManifold I 1 M] in
theorem pullback
    {s : Nat} {K : Set Real}
    (A : (t : Real) → (x : N) →
      Tensor0SSpace (𝕜 := Real) (E := F) (H := H') (I := J) (M := N) s x)
    (hA : tensor0SFamilyContinuousOnSet (I := J) (M := N) s K A)
    (Φ : M ≃ₘ⟮I, J⟯ N) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) s K
      (fun t x => (A t (Φ x)).compContinuousLinearMap
        (fun _ : Fin s => mfderiv I J (Φ : M → N) x)) :=
  hA.pullback_of_contMDiff A Φ (Φ.contMDiff.of_le (by norm_num))

end Pullback

theorem restrictOpen
    {s : Nat} {K : Set Real}
    (A : (t : Real) → (x : M) →
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A)
    (U : TopologicalSpace.Opens M)
    [IsManifold I 1 U] :
    tensor0SFamilyContinuousOnSet (I := I) (M := U) s K
      (fun t (x : U) => (A t (x : M)).compContinuousLinearMap
        (fun _ : Fin s => mfderiv I I (Subtype.val : U → M) x)) := by
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp (M := U)
    (N := fun x₀ => (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hN := fun x₀ => (Trivialization.open_baseSet _).mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀))
  intro x₀ idx
  rw [continuousOn_iff_continuous_domRestrict]
  have hslot : ∀ k : Fin s, Continuous
      (fun p : {q : {t : Real // t ∈ K} × U //
            q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet} =>
        TotalSpace.mk' E (E := fun y : M => TangentSpace I y) ((p.1.2 : M))
          (mfderiv I I (Subtype.val : U → M) p.1.2
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx k)
              p.1.2))) := by
    intro k
    have hcomp :
        (fun p : {q : {t : Real // t ∈ K} × U //
              q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet} =>
          TotalSpace.mk' E (E := fun y : M => TangentSpace I y) ((p.1.2 : M))
            (mfderiv I I (Subtype.val : U → M) p.1.2
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (idx k) p.1.2)))
          = (tangentMap I I (Subtype.val : U → M)) ∘
              (fun p => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec (I := I) x₀ (idx k)
                p.1.2) := by
      funext p; rfl
    rw [hcomp]
    refine ((contMDiff_subtype_val (I := I) (U := U) (n := ∞)).continuous_tangentMap
      (by simp)).comp ?_
    exact (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec_contMDiffOn
        (I := I) x₀ (idx k)).continuousOn.comp_continuous
      (continuous_snd.comp continuous_subtype_val) (fun p => p.2)
  have hev := hA.eval_continuous
      (P := {q : {t : Real // t ∈ K} × U //
        q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet})
      (τ := fun p => p.1.1.1) (b := fun p => (p.1.2 : M))
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
      (fun p => p.1.1.2)
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      hslot
  refine hev.congr ?_
  intro p
  simp only [Set.domRestrict_apply]
  rfl

end tensor0SFamilyContinuousOnSet

end DifferentialGeometry.Geometry.Metric.Family

namespace DifferentialGeometry.Geometry.Metric.Family

open _root_.Bundle Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem MetricFamilySmoothOn.chartGramMatrix_continuousOn_carrier
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
      (D.carrier ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let Q := D.carrier ×ˢ (trivializationAt E (TangentSpace I) α).baseSet
  change Continuous (fun p : Q =>
    (g p.val.1).inner p.val.2 (Coordinates.Frame.chartBasisVecFiber (I := I) α i p.val.2)
      (Coordinates.Frame.chartBasisVecFiber (I := I) α j p.val.2))
  have hb : Continuous (fun p : Q => p.1.2) := continuous_snd.comp continuous_subtype_val
  have hv (k : Fin (Module.finrank ℝ E)) :
      Continuous (fun p : Q =>
        TotalSpace.mk' E (p.1.2) (Coordinates.Frame.chartBasisVecFiber (I := I) α k p.1.2)) :=
    (Coordinates.Frame.chartBasisVec_contMDiffOn α k).continuousOn.comp_continuous hb (fun p => p.property.2)
  have heval := hg.metricTensor_cont.eval_continuous
    (continuous_fst.comp continuous_subtype_val : Continuous (fun p : Q => p.1.1))
    (fun p : Q => p.property.1) hb
    (v := fun k p => ![Coordinates.Frame.chartBasisVecFiber (I := I) α i p.1.2,
      Coordinates.Frame.chartBasisVecFiber (I := I) α j p.1.2] k)
    (fun k => Fin.cases (hv i) (fun k => Fin.cases (hv j) (fun k => Fin.elim0 k) k) k)
  simpa only [DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply, chartGramMatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, Set.domRestrict_apply, Q] using heval

theorem metricCLMSection_continuousOn_of_chartGram
    {P : Type*} [TopologicalSpace P]
    (g : P → SmoothRiemannianMetric I M) (A : Set P)
    (hgram : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun p : P × M => chartGramMatrix (g p.1) α p.2 i j)
        (A ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)) :
    ContinuousOn (fun p : P × M => (⟨p.2, (g p.1).inner p.2⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (A ×ˢ (univ : Set M)) := by
  classical
  intro q hq
  have hbase : q.2 ∈ (trivializationAt E (TangentSpace I) q.2).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) q.2
  rw [continuousWithinAt_hom_bundle]
  refine ⟨continuousWithinAt_snd, ?_⟩
  apply continuousWithinAt_clm_apply.mpr
  intro v
  apply continuousWithinAt_clm_apply.mpr
  intro w
  have hpre : (fun p : P × M => p.2) ⁻¹'
      (trivializationAt E (TangentSpace I) q.2).baseSet ∈ 𝓝 q :=
    continuous_snd.continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) q.2).open_baseSet.mem_nhds hbase)
  have hgram_at (i j : Fin (Module.finrank ℝ E)) :
      ContinuousWithinAt (fun p : P × M => chartGramMatrix (g p.1) q.2 p.2 i j)
        (A ×ˢ univ) q := by
    apply (hgram q.2 i j q ⟨hq.1, hbase⟩).mono_of_mem_nhdsWithin
    filter_upwards [nhdsWithin_le_nhds hpre, self_mem_nhdsWithin] with p hp hA
    exact ⟨hA.1, hp⟩
  have hs : ContinuousWithinAt
      (fun p : P × M => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i * ((Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) j *
          chartGramMatrix (g p.1) q.2 p.2 i j) (A ×ˢ univ) q :=
    tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => continuousWithinAt_const.mul (hgram_at i j)
  apply hs.congr_of_eventuallyEq
  · filter_upwards [nhdsWithin_le_nhds hpre] with p hp
    exact Family.inCoordinates_metric_eq_chartGram_sum (g p.1) q.2 hp v w
  · exact Family.inCoordinates_metric_eq_chartGram_sum (g q.1) q.2 hbase v w

theorem MetricFamilySmoothOn.metricCLMSection_continuousOn_carrier
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) :
    ContinuousOn (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (D.carrier ×ˢ (univ : Set M)) :=
  metricCLMSection_continuousOn_of_chartGram g D.carrier hg.chartGramMatrix_continuousOn_carrier

end DifferentialGeometry.Geometry.Metric.Family


namespace DifferentialGeometry

open Set Filter

open scoped _root_.Topology ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem continuousOn_min_riemannianEDist_of_uniform_equiv
    (g : ℝ → SmoothRiemannianMetric I M) {a b c R : ℝ} {p : M}
    (hlo : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x : M,
      min (riemannianEDistOf (g t) p x) (ENNReal.ofReal R) ≤
        ENNReal.ofReal (Real.exp (c * |s - t|)) *
          min (riemannianEDistOf (g s) p x) (ENNReal.ofReal R))
    (hhi : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x : M,
      min (riemannianEDistOf (g s) p x) (ENNReal.ofReal R) ≤
        ENNReal.ofReal (Real.exp (c * |s - t|)) *
          min (riemannianEDistOf (g t) p x) (ENNReal.ofReal R)) :
    ContinuousOn
      (fun q : ℝ × M =>
        min (riemannianEDistOf (g q.1) p q.2) (ENNReal.ofReal R))
      (Icc a b ×ˢ (univ : Set M)) := by
  intro q hq
  let C : ℝ := max c 0
  have hC : 0 ≤ C := le_max_right c 0
  have hcle : c ≤ C := le_max_left c 0
  have hlo' : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x : M,
      min (riemannianEDistOf (g t) p x) (ENNReal.ofReal R) ≤
        ENNReal.ofReal (Real.exp (C * |s - t|)) *
          min (riemannianEDistOf (g s) p x) (ENNReal.ofReal R) := by
    intro s hs t ht x
    exact (hlo s hs t ht x).trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hcle (abs_nonneg _)))) le_rfl)
  have hhi' : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x : M,
      min (riemannianEDistOf (g s) p x) (ENNReal.ofReal R) ≤
        ENNReal.ofReal (Real.exp (C * |s - t|)) *
          min (riemannianEDistOf (g t) p x) (ENNReal.ofReal R) := by
    intro s hs t ht x
    exact (hhi s hs t ht x).trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hcle (abs_nonneg _)))) le_rfl)
  let A : ℝ × M → ℝ := fun z => C * |z.1 - q.1|
  let d : ℝ → M → ℝ≥0∞ := fun t x =>
    min (riemannianEDistOf (g t) p x) (ENNReal.ofReal R)
  let d₀ : ℝ × M → ℝ≥0∞ := fun z => d q.1 z.2
  have hA : Continuous A :=
    continuous_const.mul (continuous_fst.sub continuous_const).abs
  have hd₀ : Continuous d₀ :=
    ((DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist
      (g q.1) p).comp continuous_snd).min continuous_const
  have hlow (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : M) :
      ENNReal.ofReal (Real.exp (-(C * |s - t|))) * d t x ≤ d s x := by
    have hh := hhi' t ht s hs x
    rw [abs_sub_comm t s] at hh
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-(C * |s - t|))) *
          (ENNReal.ofReal (Real.exp (C * |s - t|)) * d s x) :=
        mul_le_mul' le_rfl hh
      _ = d s x := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  have hhigh (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : M) :
      d s x ≤ ENNReal.ofReal (Real.exp (C * |s - t|)) * d t x := by
    have hh := hlo' t ht s hs x
    rw [abs_sub_comm t s] at hh
    exact hh
  have hloc : Continuous (fun z => ENNReal.ofReal (Real.exp (-A z)) * d₀ z) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hA.neg)).ennreal_mul hd₀
      (fun _ => Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
      (fun _ => Or.inr ENNReal.ofReal_ne_top)
  have hhic : Continuous (fun z => ENNReal.ofReal (Real.exp (A z)) * d₀ z) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hA)).ennreal_mul hd₀
      (fun _ => Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
      (fun _ => Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun z => ENNReal.ofReal (Real.exp (-A z)) * d₀ z)
    (h := fun z => ENNReal.ofReal (Real.exp (A z)) * d₀ z) ?_ ?_ ?_ ?_
  · change Tendsto _ (𝓝 q ⊓ principal (Icc a b ×ˢ univ)) _
    simpa only [A, d, d₀, sub_self, abs_zero, mul_zero, neg_zero,
      Real.exp_zero, ENNReal.ofReal_one, one_mul] using
      (hloc.tendsto q).mono_left inf_le_left
  · change Tendsto _ (𝓝 q ⊓ principal (Icc a b ×ˢ univ)) _
    simpa only [A, d, d₀, sub_self, abs_zero, mul_zero,
      Real.exp_zero, ENNReal.ofReal_one, one_mul] using
      (hhic.tendsto q).mono_left inf_le_left
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact hlow z.1 q.1 hz.1 hq.1 z.2
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact hhigh z.1 q.1 hz.1 hq.1 z.2

namespace Geometry.Metric.Family

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.Coordinates
open DifferentialGeometry.Geometry.Connection

section Ricci

variable [BoundarylessManifold I M]

theorem ricciSharp_basis_continuousWithinAt {n : ℕ} {x : M}
    (g : Real → SmoothRiemannianMetric I M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    {J : Set Real} {t : Real}
    (hg : ∀ i j, ContinuousWithinAt (fun s => (g s).inner x (basis i) (basis j)) J t)
    (hRic : ∀ i j, ContinuousWithinAt
      (fun s => ricciTensor (I := I) (g s) x (basis i) (basis j)) J t)
    (i j : Fin n) :
    ContinuousWithinAt (fun s => basis.repr (ricciSharp (g s) x (basis i)) j) J t := by
  have heq : (fun s => basis.repr (ricciSharp (g s) x (basis i)) j) =
      (fun s => ∑ k : Fin n, TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) (g s) x basis j k *
        ricciTensor (I := I) (g s) x (basis i) (basis k)) := by
    funext s
    simpa only [inner_ricciSharp] using
      (DifferentialGeometry.Geometry.Metric.basis_repr_eq_sum_inverse_inner
        (g s) basis (ricciSharp (g s) x (basis i)) j)
  rw [heq]
  exact tendsto_finsetSum Finset.univ fun k _ =>
    (TensorInner.Cotangent.basisInvMetric_continuousWithinAt g basis hg j k).mul (hRic i k)

theorem covariantEndomorphismAction0S_ricciSharp_continuousWithinAt {n r : ℕ} {x : M}
    (g : Real → SmoothRiemannianMetric I M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    {A : Real → Tensor0SSpace r I x} {J : Set Real} {t : Real}
    (hA : ContinuousWithinAt A J t)
    (hg : ∀ i j, ContinuousWithinAt (fun s => (g s).inner x (basis i) (basis j)) J t)
    (hRic : ∀ i j, ContinuousWithinAt
      (fun s => ricciTensor (I := I) (g s) x (basis i) (basis j)) J t) :
    ContinuousWithinAt
      (fun s => TensorInner.FiberMetric.covariantEndomorphismAction0S (A s) (ricciSharp (g s) x)) J t := by
  apply TensorInner.Tensor0S.Coordinates.tensor0S_continuousWithinAt_of_components basis
  intro slots
  have hc (slots' : Fin r → Fin n) :
      ContinuousWithinAt (fun s => Coordinates.component0S (I := I) basis (A s) slots') J t :=
    (tensor0SEvalCLM (I := I) (fun k => basis (slots' k))).continuous.continuousAt.comp_continuousWithinAt hA
  have heq : (fun s => Coordinates.component0S (I := I) basis
        (TensorInner.FiberMetric.covariantEndomorphismAction0S (A s) (ricciSharp (g s) x)) slots) =
      (fun s => ∑ k : Fin r, ∑ e : Fin n,
        basis.repr (ricciSharp (g s) x (basis (slots k))) e *
          Coordinates.component0S (I := I) basis (A s) (Function.update slots k e)) := by
    funext s
    exact TensorInner.FiberMetric.tensor0SComponent_covariantEndomorphismAction0S basis (A s) (ricciSharp (g s) x) slots
  rw [heq]
  exact tendsto_finsetSum Finset.univ fun k _ => tendsto_finsetSum Finset.univ fun e _ =>
    (ricciSharp_basis_continuousWithinAt g basis hg hRic (slots k) e).mul
      (hc (Function.update slots k e))

end Ricci

end Geometry.Metric.Family

end DifferentialGeometry
