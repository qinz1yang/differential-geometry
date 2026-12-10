module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalExponential
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowGluing
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulRadialField
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulSubmanifold
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Filter Function Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

section ModelCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def extendedChartDiffeomorph (p : M) :
    PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ where
  toPartialEquiv := extChartAt I p
  open_source := isOpen_extChartAt_source p
  open_target := isOpen_extChartAt_target p
  contMDiffOn_toFun := by
    simpa only [extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := p)
  contMDiffOn_invFun := contMDiffOn_extChartAt_symm p

private def boundarylessModelInverse : PartialDiffeomorph 𝓘(ℝ, E) I E H ∞ where
  toPartialEquiv := I.toHomeomorph.symm.toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := by
    change ContMDiffOn 𝓘(ℝ, E) I ∞ I.symm univ
    simpa only [I.range_eq_univ] using I.contMDiffOn_symm (n := ∞)
  contMDiffOn_invFun := I.contMDiff.contMDiffOn

end ModelCharts

section NormalBundle

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
  {S : Set M}

local notation "FB" => (Fin (maxSliceDim I S) → ℝ)
local notation "FN" => (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
local notation "IB" => 𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)
local notation "IN" => ModelWithCorners.prod
  (modelWithCornersSelf ℝ (Fin (maxSliceDim I S) → ℝ))
  (modelWithCornersSelf ℝ (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ))
local notation "NB" => TotalSpace FN (normalBundleFiber (I := I) g S)

theorem embeddedSlice_inclusion_isSmoothEmbedding
    (hconv : SoulConvexCore.IsTotallyConvex (I := I) g S) (hB : relBoundary I S = ∅) :
    let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hS
    IsSmoothEmbedding IB I ∞ (Subtype.val : S → M) := by
  classical
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  change IsSmoothEmbedding IB I ∞ (Subtype.val : S → M)
  have himm : IsImmersionOfComplement FN IB I ∞ (Subtype.val : S → M) := by
    intro p
    let Z : S → NB := fun q => ⟨q, 0⟩
    let z₀ : NB := Z p
    have hZsmooth : ContMDiff IB IN ∞ Z :=
      Bundle.contMDiff_zeroSection ℝ (F := FN) (normalBundleFiber g S)
    have hZ : Continuous Z := hZsmooth.continuous
    obtain ⟨Φ, hpΦ, hΦ⟩ := normalExp_isLocalDiffeomorphAt_zero g hEnorm hconv hB p
    let α₀ := chartAt FB p
    let β : PartialDiffeomorph IN 𝓘(ℝ, FB × FN) NB (FB × FN) ∞ :=
      extendedChartDiffeomorph (I := IN) z₀
    let e := trivializationAt FN (normalBundleFiber g S) p
    have hpβ : Z p ∈ β.source := mem_extChartAt_source z₀
    have hpe : p ∈ e.baseSet := mem_baseSet_trivializationAt FN (normalBundleFiber g S) p
    have hdim : Module.finrank ℝ (FB × FN) = Module.finrank ℝ E := by
      have hd := hS.dim_le (show S.Nonempty from ⟨p.1, p.2⟩)
      simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
      omega
    let L : (FB × FN) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hdim
    let χ := Φ.symm.trans β
    let κ := χ.trans L.toDiffeomorph.toPartialDiffeomorph
    let ψD := κ.trans (boundarylessModelInverse (I := I))
    let ψ : OpenPartialHomeomorph M H := ψD.toOpenPartialHomeomorph
    let V : Set S := ((Z ⁻¹' Φ.source) ∩ (Z ⁻¹' β.source)) ∩ e.baseSet
    have hV : IsOpen V :=
      ((Φ.open_source.preimage hZ).inter (β.open_source.preimage hZ)).inter e.open_baseSet
    have hpV : p ∈ V := ⟨⟨hpΦ, hpβ⟩, hpe⟩
    let α : OpenPartialHomeomorph S FB := α₀.restr V
    have hαsource : α.source = α₀.source ∩ V := α₀.restr_source' V hV
    have hpα : p ∈ α.source := by
      rw [hαsource]
      exact ⟨mem_chart_source FB p, hpV⟩
    have hαmax : α ∈ IsManifold.maximalAtlas IB ∞ S :=
      restr_mem_maximalAtlas (contDiffGroupoid ∞ IB)
        (IsManifold.chart_mem_maximalAtlas p) hV
    have hψmax : ψ ∈ IsManifold.maximalAtlas I ∞ M :=
      ψ.mem_maximalAtlas_of_contMDiffOn ψD.contMDiffOn_toFun ψD.contMDiffOn_invFun
    have hΦzero (q : S) (hq : Z q ∈ Φ.source) : Φ (Z q) = q.1 :=
      (hΦ hq).symm.trans (normalExp_zero g hEnorm q)
    have hΦinv (q : S) (hq : Z q ∈ Φ.source) : Φ.symm q.1 = Z q := by
      calc
        Φ.symm q.1 = Φ.symm (Φ (Z q)) := congrArg (fun y : M => Φ.symm y) (hΦzero q hq).symm
        _ = Z q := Φ.toPartialEquiv.left_inv hq
    have hβzero (q : S) (hq : q ∈ e.baseSet) : β (Z q) = (α₀ q, 0) := by
      change extChartAt IN z₀ (Z q) = (α₀ q, 0)
      rw [FiberBundle.extChartAt]
      change (extChartAt IB p (e (Z q)).1, (e (Z q)).2) = (α₀ q, 0)
      rw [show e (Z q) = (q, 0) from e.zeroSection ℝ hq]
      rfl
    have hψsource (q : S) (hq : q ∈ V) : q.1 ∈ ψ.source := by
      change ((q.1 ∈ Φ.target ∧ Φ.symm q.1 ∈ β.source) ∧ True) ∧ True
      refine ⟨⟨⟨?_, ?_⟩, trivial⟩, trivial⟩
      · rw [← hΦzero q hq.1.1]
        exact Φ.map_source hq.1.1
      · rw [hΦinv q hq.1.1]
        exact hq.1.2
    have hψzero (q : S) (hq : q ∈ V) : (ψ.extend I) q.1 = L (α₀ q, 0) := by
      change I (I.symm (L (β (Φ.symm q.1)))) = L (α₀ q, 0)
      rw [I.right_inv (by rw [I.range_eq_univ]; trivial), hΦinv q hq.1.1, hβzero q hq.2]
    refine IsImmersionAtOfComplement.mk_of_charts (f := (Subtype.val : S → M)) L α ψ
      hpα (hψsource p hpV) hαmax hψmax ?_ ?_
    · intro q hq
      apply hψsource q
      rw [hαsource] at hq
      exact hq.2
    · intro u hu
      have huα : u ∈ α.target := by
        simpa only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
          preimage_id_eq, modelWithCornersSelf_coe, range_id, inter_univ, id_eq] using hu
      let q : S := α.symm u
      have hqa : q ∈ α.source := α.map_target huα
      have hqV : q ∈ V := by
        rw [hαsource] at hqa
        exact hqa.2
      have hαq : α₀ q = u := α.right_inv huα
      change (ψ.extend I) (((α.extend IB).symm u).1) = L (u, 0)
      have hsymm : (α.extend IB).symm u = q := rfl
      rw [hsymm, hψzero q hqV, hαq]
  exact ⟨himm.isImmersion, _root_.Topology.IsEmbedding.subtypeVal⟩

end NormalBundle

end DifferentialGeometry.Geometry.Comparison.Soul
section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem exists_soul_normal_diffeomorph
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ (S : Set M) (hconv : SoulConvexCore.IsTotallyConvex g S) (hB : relBoundary I S = ∅),
      S.Nonempty ∧ IsCompact S ∧ PathConnectedSpace S ∧
      maxSliceDim I S < Module.finrank ℝ E ∧
      (∀ (x : M), x ∈ S → ∀ v : TangentSpace I x, v ∈ sliceTangent I S x →
        ∀ t : ℝ, intrinsicGeodesic g hEnorm x v t ∈ S) ∧
      let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
      let _ := embeddedSliceChartedSpace hS
      IsSmoothEmbedding 𝓘(ℝ, Fin (maxSliceDim I S) → ℝ) I ∞ (Subtype.val : S → M) ∧
      let a := normalBundlePrebundle g hEnorm hconv hB
      let _ := a.totalSpaceTopology
      let _ := a.toFiberBundle
      let _ := a.toVectorBundle
      ∃ e : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
          (normalBundleFiber g S) ≃ₘ⟮
            (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
              𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), I⟯ M,
        ∀ q : S, e ⟨q, 0⟩ = q.1 := by
  classical
  obtain ⟨S, hSne, hScomp, hconv, hB, hdim, r₀, hr₀, hd, hradial, hfields⟩ :=
    exists_soul_set_with_radial_escape_flow g hEnorm hsec p
  have hconnected := SoulConvexCore.IsTotallyConvex.pathConnectedSpace g hEnorm hconv hSne
  have hgeodesic : ∀ (x : M), x ∈ S → ∀ v : TangentSpace I x,
      v ∈ sliceTangent I S x → ∀ t : ℝ, intrinsicGeodesic g hEnorm x v t ∈ S :=
    fun _ hx _ hv t => intrinsicGeodesic_mem_of_relBoundary_eq_empty g hEnorm
      hconv hScomp.isClosed hB hx hv t
  refine ⟨S, hconv, hB, hSne, hScomp, hconnected, hdim, hgeodesic, ?_⟩
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  refine ⟨embeddedSlice_inclusion_isSmoothEmbedding g hEnorm hconv hB, ?_⟩
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  let FN := Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ
  let NB := TotalSpace FN (normalBundleFiber g S)
  obtain ⟨ε, hε, Φ, hsource, htarget, hΦ, _, hradius⟩ :=
    exists_normal_tube g hEnorm hsec hSne hScomp hconv hB
  let r := min r₀ ε
  have hr : 0 < r := lt_min hr₀ hε
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrε : r ≤ ε := min_le_right _ _
  obtain ⟨V, hVrad, hout, ϕ, hϕsmooth, hIntegral, _, _⟩ := hfields r hr hrr₀
  let ℓ := 3 * r / 8
  let δ := r / 16
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδℓ : δ < ℓ := by dsimp only [δ, ℓ]; linarith
  have hℓδε : ℓ + δ < ε := by dsimp only [δ, ℓ]; linarith
  have hℓmem : ℓ ∈ Ioo (r / 4) (r / 2) := by
    dsimp only [ℓ]
    constructor <;> linarith
  have hdAnn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun q => Metric.infDist q S)
      {q | r / 4 < Metric.infDist q S ∧ Metric.infDist q S < r / 2} :=
    hd.mono (fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩)
  have hVAnn (q : M) (hqlo : r / 4 < Metric.infDist q S)
      (hqhi : Metric.infDist q S < r / 2) :
      V q = gradientFun g (fun x => Metric.infDist x S) q :=
    hVrad.self_of_nhdsSet q ⟨hqlo.le, hqhi.le⟩
  have houtℓ (q : M) (hq : ℓ ≤ Metric.infDist q S) (u : TangentSpace I q)
      (hu : g.inner q u u = 1)
      (hend : intrinsicGeodesic g hEnorm q u (Metric.infDist q S) ∈ S) :
      g.inner q (V q) u < 0 :=
    hout q (by dsimp only [ℓ] at hq; linarith) u hu hend
  obtain ⟨e, _, hezero⟩ := exists_normalFlow_diffeomorph g hEnorm hSne hScomp hconv hB
    hℓ hδ hδℓ hℓδε V V.contMDiff.continuous ϕ hϕsmooth hIntegral houtℓ
    Φ hsource htarget hΦ hradius (by
      intro z hzlo hzhi
      let R := Real.sqrt (g.inner z.proj.1 z.snd.1 z.snd.1)
      have hRmem : R ∈ Ioo (r / 4) (r / 2) := by
        change ℓ - δ < R at hzlo
        change R < ℓ + δ at hzhi
        dsimp only [ℓ, δ] at hzlo hzhi
        constructor <;> linarith
      have hR : 0 < R := by linarith [hRmem.1]
      let v : normalSpace g S z.proj.1 := R⁻¹ • z.snd
      have hR2 : R ^ 2 = g.inner z.proj.1 z.snd.1 z.snd.1 :=
        Real.sq_sqrt (metric_inner_self_nonneg g z.proj.1 z.snd.1)
      have hv : g.inner z.proj.1 v.1 v.1 = 1 := by
        change g.inner z.proj.1 (R⁻¹ • z.snd.1) (R⁻¹ • z.snd.1) = 1
        rw [SmoothRiemannianMetric.metric_inner_smul_self, ← hR2]
        field_simp [hR.ne']
      have hcal : ∀ t ∈ Ioo (r / 4) (r / 2),
          Metric.infDist (intrinsicGeodesic g hEnorm z.proj.1 v.1 t) S = t := by
        intro t ht
        exact hradial z.proj v hv t (by linarith [ht.1]) (by linarith [ht.2])
      have hflow := flow_eq_intrinsicGeodesic_on_annulus g hEnorm hScomp hSne
        z.proj.1 v.1 hv (by positivity : 0 ≤ r / 4) hdAnn hcal V hVAnn ϕ hIntegral hℓmem hRmem
      have hparam (t : ℝ) : intrinsicGeodesic g hEnorm z.proj.1 v.1 t =
          normalExp g hEnorm S (⟨z.proj, (t / R) • z.snd⟩ : NB) := by
        rw [← expMapIntrinsic_smul_eq_intrinsicGeodesic]
        change expMapIntrinsic g hEnorm z.proj.1 (t • (R⁻¹ • z.snd.1)) =
          expMapIntrinsic g hEnorm z.proj.1 ((t / R) • z.snd.1)
        rw [smul_smul, div_eq_mul_inv]
      have hparamR : intrinsicGeodesic g hEnorm z.proj.1 v.1 R = normalExp g hEnorm S z := by
        simpa only [div_self hR.ne', one_smul] using hparam R
      change ϕ (R - ℓ) (normalExp g hEnorm S ⟨z.proj, (ℓ / R) • z.snd⟩) =
        normalExp g hEnorm S z
      rw [← hparam ℓ, ← hparamR]
      exact hflow)
  exact ⟨e, hezero⟩

theorem soul_openDisk_bundle_onto_manifold
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ (S : Set M) (hconv : SoulConvexCore.IsTotallyConvex g S) (hB : relBoundary I S = ∅),
      S.Nonempty ∧ IsCompact S ∧
      let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
      let _ := embeddedSliceChartedSpace hS
      let a := normalBundlePrebundle g hEnorm hconv hB
      let _ := a.totalSpaceTopology
      let _ := a.toFiberBundle
      let _ := a.toVectorBundle
      ∃ Ψ : PartialDiffeomorph
          ((𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
            𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ))
          ((𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
            𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ))
          (TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ) (normalBundleFiber g S))
          (TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ) (normalBundleFiber g S)) ∞,
        ∃ Θ : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
            (normalBundleFiber g S) ≃ₘ⟮
              (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
                𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), I⟯ M,
          Ψ.source = {z | g.inner z.proj.1 z.snd.1 z.snd.1 < 1} ∧ Ψ.target = univ ∧
          ∀ q : S, Θ (Ψ ⟨q, 0⟩) = q.1 := by
  obtain ⟨S, hconv, hB, hSne, hScomp, -, -, -, -, Θ, hΘ⟩ :=
    exists_soul_normal_diffeomorph (I := I) g hEnorm hsec p
  refine ⟨S, hconv, hB, hSne, hScomp, ?_⟩
  obtain ⟨Ψ, hs, ht, hΨ⟩ := Comparison.Soul.exists_soul_normal_openDisk_partialDiffeomorph (I := I) g hEnorm hconv hB
  refine ⟨Ψ, Θ, hs, ht, fun q => ?_⟩
  rw [hΨ]
  simp only [smul_zero]
  exact hΘ q

end DifferentialGeometry.Geometry.Comparison.Soul
end
end
