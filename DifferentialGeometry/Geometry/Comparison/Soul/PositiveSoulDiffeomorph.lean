module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Geometry.Comparison.CompactGeodesicCarrier
public import DifferentialGeometry.Geometry.Comparison.Soul.EmbeddedSliceEmbedding
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowGluing
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulRadialField
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulSubmanifold
public import DifferentialGeometry.Geometry.Geodesic.Germs
public import DifferentialGeometry.Geometry.Metric.CompletenessOfMetricNorm

public section

section PointNormalBundle

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

namespace DifferentialGeometry.Geometry.Comparison.Soul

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

theorem normalSpace_eq_top_of_maxSliceDim_eq_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {S : Set M} (hconv : SoulConvexCore.IsTotallyConvex (I := I) g S)
    (hB : relBoundary I S = ∅) (hdim : maxSliceDim I S = 0)
    {x : M} (hx : x ∈ S) : normalSpace (I := I) g S x = ⊤ := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  have ht : sliceTangent I S x = ⊥ :=
    Submodule.finrank_eq_zero.mp (by
      rw [finrank_sliceTangent
        (isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB) hx, hdim])
  apply top_unique
  intro v _
  rw [mem_normalSpace_iff]
  intro w hw
  have hw0 : w = 0 := by simpa only [ht, Submodule.mem_bot] using hw
  simp only [hw0, map_zero]

theorem exists_point_normalBundle_diffeomorph
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {S : Set M} (hne : S.Nonempty) (hconv : SoulConvexCore.IsTotallyConvex (I := I) g S)
    (hB : relBoundary I S = ∅) (hdim : maxSliceDim I S = 0) :
    let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hS
    let a := normalBundlePrebundle g hEnorm hconv hB
    let _ := a.totalSpaceTopology
    let _ := a.toFiberBundle
    let _ := a.toVectorBundle
    ∃ Ψ : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
        (normalBundleFiber (I := I) g S) ≃ₘ⟮
          (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
            𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), 𝓘(ℝ, E)⟯ E,
      ∀ q : S, Ψ ⟨q, 0⟩ = 0 := by
  classical
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  let FN := Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ
  let IB := 𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)
  let IN := IB.prod 𝓘(ℝ, FN)
  let ν := TotalSpace FN (normalBundleFiber (I := I) g S)
  change ∃ Ψ : ν ≃ₘ⟮IN, 𝓘(ℝ, E)⟯ E, ∀ q : S, Ψ ⟨q, 0⟩ = 0
  obtain ⟨x, hSx⟩ := eq_singleton_of_maxSliceDim_eq_zero g hEnorm hconv hne hB hdim
  have hsub : S.Subsingleton := by
    rw [hSx]
    exact subsingleton_singleton
  let _ : Subsingleton S := hsub.coe_sort
  let p : S := ⟨hne.choose, hne.choose_spec⟩
  let e := trivializationAt FN (normalBundleFiber (I := I) g S) p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt FN (normalBundleFiber g S) p
  have hb (q : S) : q ∈ e.baseSet := by
    have hq : q = p := Subsingleton.elim q p
    rwa [hq]
  have hsource (z : ν) : z ∈ e.source := e.mem_source.mpr (hb z.proj)
  have hforward : ContMDiff IN 𝓘(ℝ, FN) ∞ (fun z : ν => (e z).2) :=
    ((e.contMDiff_iff (IB := IB) (IM := IN) (n := ∞) hsource).mp contMDiff_id).2
  have hinverse : ContMDiff 𝓘(ℝ, FN) IN ∞
      (fun v : FN => (⟨p, e.symm p v⟩ : ν)) := by
    apply (e.contMDiff_iff (IB := IB) (IM := 𝓘(ℝ, FN))
      (fun v => hsource ⟨p, e.symm p v⟩)).mpr
    refine ⟨contMDiff_const, ?_⟩
    exact contMDiff_id.congr (fun v => congrArg Prod.snd (e.apply_mk_symm hp v))
  let d : ν ≃ₘ⟮IN, 𝓘(ℝ, FN)⟯ FN :=
    { toEquiv :=
        { toFun := fun z => (e z).2
          invFun := fun v => ⟨p, e.symm p v⟩
          left_inv := by
            rintro ⟨q, v⟩
            have hq : q = p := Subsingleton.elim q p
            subst q
            exact congrArg (TotalSpace.mk p) (e.symm_apply_apply_mk hp v)
          right_inv := fun v => congrArg Prod.snd (e.apply_mk_symm hp v) }
      contMDiff_toFun := hforward
      contMDiff_invFun := hinverse }
  let L : FN ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by
    change Module.finrank ℝ (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ) =
      Module.finrank ℝ E
    simp only [Module.finrank_fin_fun, hdim, Nat.sub_zero])
  refine ⟨d.trans L.toDiffeomorph, ?_⟩
  intro q
  have hzero : d ⟨q, 0⟩ = 0 := by
    change (e (⟨q, 0⟩ : ν)).2 = 0
    exact congrArg Prod.snd (e.zeroSection ℝ (hb q))
  change L (d ⟨q, 0⟩) = 0
  rw [hzero, map_zero]

end DifferentialGeometry.Geometry.Comparison.Soul

end

end PointNormalBundle

section SoulGeodesicCarrier

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation

namespace DifferentialGeometry.Geometry.Comparison.Soul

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

theorem exists_unit_geodesic_in_soul_of_pos_dim
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {S : Set M} (hconv : SoulConvexCore.IsTotallyConvex (I := I) g S) (hclosed : IsClosed S)
    (hB : relBoundary I S = ∅) (hdim : 0 < maxSliceDim I S)
    {x : M} (hx : x ∈ S) :
    ∃ γ : ℝ → M, γ 0 = x ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
      IsGeodesic (I := I) g γ ∧ (∀ t : ℝ, IsGeodesicAt (I := I) g γ t) ∧
      (∀ t : ℝ, g.inner (γ t)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 1) ∧
      ∀ t : ℝ, γ t ∈ S := by
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  have hdimT : 0 < Module.finrank ℝ (sliceTangent I S x) := by
    rw [finrank_sliceTangent hS hx]
    exact hdim
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdimT
  have hv0 : (v : TangentSpace I x) ≠ 0 := by
    intro hvzero
    exact hv (Subtype.ext hvzero)
  let L := Real.sqrt (g.inner x v.1 v.1)
  have hL : 0 < L := Real.sqrt_pos.mpr (g.pos x v.1 hv0)
  let u : sliceTangent I S x := L⁻¹ • v
  have hu : g.inner x u.1 u.1 = 1 := by
    change g.inner x (L⁻¹ • v.1) (L⁻¹ • v.1) = 1
    rw [SmoothRiemannianMetric.metric_inner_smul_self]
    have hsq : g.inner x v.1 v.1 = L ^ 2 :=
      (Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g x v.1)).symm
    rw [hsq, ← mul_pow, inv_mul_cancel₀ hL.ne', one_pow]
  let γ := intrinsicGeodesic g hEnorm x u.1
  have hγsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    intrinsicGeodesic_contMDiff g hEnorm x u.1
  have hγgeo : IsGeodesic (I := I) g γ :=
    intrinsicGeodesic_isGeodesic g hEnorm x u.1
  refine ⟨γ, intrinsicGeodesic_zero g hEnorm x u.1, hγsmooth, hγgeo, ?_, ?_, ?_⟩
  · intro t
    exact Geodesic.isGeodesicAt_of_eventually_hasGeodesicEquationAt g
      (Filter.Eventually.of_forall hγgeo)
      (Filter.Eventually.of_forall (fun _ => hγsmooth.continuous.continuousAt))
  · intro t
    exact (Exponential.intrinsicGeodesic_speedSq_eq g hEnorm x u.1 t).trans hu
  · intro t
    exact intrinsicGeodesic_mem_of_relBoundary_eq_empty g hEnorm hconv hclosed hB hx u.2 t

end DifferentialGeometry.Geometry.Comparison.Soul

end

end SoulGeodesicCarrier

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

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

theorem maxSliceDim_eq_zero_of_positiveSectionalCurvature
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) g)
    (hdim : 2 ≤ Module.finrank ℝ E)
    {S : Set M} (hne : S.Nonempty) (hcompact : IsCompact S)
    (hconv : SoulConvexCore.IsTotallyConvex (I := I) g S) (hB : relBoundary I S = ∅) :
    maxSliceDim I S = 0 := by
  by_contra hzero
  have hpos : 0 < maxSliceDim I S := Nat.pos_of_ne_zero hzero
  apply DifferentialGeometry.Geometry.no_compact_geodesic_carrier (I := I) g
    (DifferentialGeometry.Geometry.Metric.riemannianMetricComplete_of_isMetricNorm g hEnorm) hsec hdim S hne hcompact
  intro x hx
  obtain ⟨γ, hγzero, hγsmooth, hγgeo, hγgerm, hγunit, hγmem⟩ :=
    exists_unit_geodesic_in_soul_of_pos_dim g hEnorm hconv hcompact.isClosed hB hpos hx
  refine ⟨γ, hγzero, 1, zero_lt_one, hγgerm 0, hγsmooth.contMDiffOn, ?_, ?_, ?_⟩
  · intro t _ht
    exact hγgeo t
  · intro t _ht
    exact hγunit t
  · intro t _ht
    exact hγmem t

theorem exists_point_soul_diffeomorph
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) g) (p : M) :
    ∃ (S : Set M) (s : M), S = {s} ∧ S.Nonempty ∧ IsCompact S ∧
      SoulConvexCore.IsTotallyConvex (I := I) g S ∧ relBoundary I S = ∅ ∧ maxSliceDim I S = 0 ∧
      ∃ e : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E, e s = 0 := by
  classical
  obtain ⟨S, hconv, hB, hne, hcompact, _hconnected, hcodim, _hgeodesic, hbundle⟩ :=
    exists_soul_normal_diffeomorph g hEnorm hsec.toNonnegative p
  have hzero : maxSliceDim I S = 0 := by
    by_cases hdim : 2 ≤ Module.finrank ℝ E
    · exact maxSliceDim_eq_zero_of_positiveSectionalCurvature g hEnorm hsec hdim
        hne hcompact hconv hB
    · omega
  obtain ⟨s, hsingleton⟩ :=
    eq_singleton_of_maxSliceDim_eq_zero g hEnorm hconv hne hB hzero
  refine ⟨S, s, hsingleton, hne, hcompact, hconv, hB, hzero, ?_⟩
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  obtain ⟨_hembedding, Φ, hΦzero⟩ := hbundle
  obtain ⟨Ψ, hΨzero⟩ :=
    exists_point_normalBundle_diffeomorph g hEnorm hne hconv hB hzero
  let q : S := ⟨s, by rw [hsingleton]; exact mem_singleton s⟩
  refine ⟨Φ.symm.trans Ψ, ?_⟩
  change Ψ (Φ.symm s) = 0
  have hΦq : Φ ⟨q, 0⟩ = s := hΦzero q
  rw [← hΦq, Φ.symm_apply_apply]
  exact hΨzero q

end DifferentialGeometry.Geometry.Comparison.Soul

end
