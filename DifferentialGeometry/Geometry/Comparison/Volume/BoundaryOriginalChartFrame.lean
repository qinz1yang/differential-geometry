module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorChartMetric
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossDifferential
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.LocalIsometry
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Existence
public import DifferentialGeometry.Topology.VectorField.PartialDiffeomorphLinearization
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryOriginalChartParallelAlign

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] in
theorem boundaryOriginal_chart_partial_isometry
    (g : SmoothRiemannianMetric I M) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (O : Opens E)
    (hG : ∀ y ∈ (O : Set E) ∩ range I, ∀ v w : E,
      G.inner y v w = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
        g p y v w) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    let F := fun x : U => extChartAt I p (x : M)
    let S := {x : U | (x : M) ∈
        (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧ F x ∈ O}
    (∃ x : U, x ∈ S) →
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) U E ∞,
        Φ.source = S ∧ (∀ x ∈ S, Φ x = F x) ∧
        ∀ x ∈ S, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
          k.inner x v w = G.inner (Φ x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  let F := fun x : U => extChartAt I p (x : M)
  let S := {x : U | (x : M) ∈
      (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧ F x ∈ O}
  dsimp only
  intro hSnonempty
  obtain ⟨hSopen, hlocal, hmetric⟩ := boundaryInteriorChart_metric_isometry g p G O hG
  have hinj : Set.InjOn F S := by
    intro x hx y hy hxy
    apply Subtype.ext
    have hxsource : (x : M) ∈ (DifferentialGeometry.Manifold.interiorChart I ∞ p).source :=
      hx.1
    have hysource : (y : M) ∈ (DifferentialGeometry.Manifold.interiorChart I ∞ p).source :=
      hy.1
    have hxleft : (DifferentialGeometry.Manifold.interiorChart I ∞ p).symm (F x) = (x : M) := by
      convert (DifferentialGeometry.Manifold.interiorChart I ∞ p).left_inv hxsource using 1
      rfl
    have hyleft : (DifferentialGeometry.Manifold.interiorChart I ∞ p).symm (F y) = (y : M) := by
      convert (DifferentialGeometry.Manifold.interiorChart I ∞ p).left_inv hysource using 1
      rfl
    calc
      (x : M) = (DifferentialGeometry.Manifold.interiorChart I ∞ p).symm (F x) := hxleft.symm
      _ = (DifferentialGeometry.Manifold.interiorChart I ∞ p).symm (F y) := by rw [hxy]
      _ = (y : M) := hyleft
  obtain ⟨Φ, hsource, _htarget, hfun⟩ :=
    DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
      hlocal hSopen hSnonempty hinj
  refine ⟨Φ, ?_, ?_, ?_⟩
  · exact hsource
  · intro x hx
    rw [hfun]
  · intro x hx v w
    have hFx : Φ x = F x := by
      rw [hfun]
    rw [hFx, hfun]
    exact hmetric x hx v w

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₂ H₁}
  [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] [T2Space M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
  [IsManifold 𝓘(ℝ, E₂) ∞ M₂] [T2Space M₂]

omit [I₁.Boundaryless] in
theorem partialIsometry_inverse_inner_on_opens
    (g : SmoothRiemannianMetric I₁ M₁)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E₂) M₂)
    (Φ : PartialDiffeomorph I₁ 𝓘(ℝ, E₂) M₁ M₂ ∞)
    (hmet : ∀ x ∈ Φ.source, ∀ v w : TangentSpace I₁ x,
      h.inner (Φ x) (mfderiv I₁ 𝓘(ℝ, E₂) Φ x v)
        (mfderiv I₁ 𝓘(ℝ, E₂) Φ x w) =
        g.inner x v w) :
    let U : Opens M₁ := ⟨Φ.source, Φ.open_source⟩
    let V : Opens M₂ := ⟨(Φ : M₁ → M₂) '' (U : Set M₁),
      DifferentialGeometry.image_opens_isOpen Φ (by intro x hx; exact hx)⟩
    let Ψ : U ≃ₘ⟮I₁, 𝓘(ℝ, E₂)⟯ V := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo
      Φ (by intro x hx; exact hx)
    ∀ y : V, ∀ v w : TangentSpace (𝓘(ℝ, E₂)) y,
      (h.restrictOpen V).inner y v w =
        (g.restrictOpen U).inner (Ψ.symm y)
          (mfderiv 𝓘(ℝ, E₂) I₁ (Ψ.symm : V → U) y v)
          (mfderiv 𝓘(ℝ, E₂) I₁ (Ψ.symm : V → U) y w) := by
  let U : Opens M₁ := ⟨Φ.source, Φ.open_source⟩
  have hU : (U : Set M₁) ⊆ Φ.source := fun _ hx => hx
  let V : Opens M₂ := ⟨(Φ : M₁ → M₂) '' (U : Set M₁),
    DifferentialGeometry.image_opens_isOpen Φ hU⟩
  let Ψ : U ≃ₘ⟮I₁, 𝓘(ℝ, E₂)⟯ V := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hU
  dsimp only
  intro y v w
  have hforward (x : U) (a b : TangentSpace I₁ x) :
      (h.restrictOpen V).inner (Ψ x)
          (mfderiv I₁ 𝓘(ℝ, E₂) Ψ x a) (mfderiv I₁ 𝓘(ℝ, E₂) Ψ x b) =
        (g.restrictOpen U).inner x a b := by
    have hda : mfderiv I₁ 𝓘(ℝ, E₂) Ψ x a =
        mfderiv I₁ 𝓘(ℝ, E₂) Φ (x : M₁) a :=
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ hU x a
    have hdb : mfderiv I₁ 𝓘(ℝ, E₂) Ψ x b =
        mfderiv I₁ 𝓘(ℝ, E₂) Φ (x : M₁) b :=
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ hU x b
    change h.inner (Φ (x : M₁)) (mfderiv I₁ 𝓘(ℝ, E₂) Ψ x a)
      (mfderiv I₁ 𝓘(ℝ, E₂) Ψ x b) = g.inner (x : M₁) a b
    rw [hda, hdb]
    exact hmet (x : M₁) x.property a b
  have hinv (q : TangentSpace (𝓘(ℝ, E₂)) y) :
      mfderiv I₁ 𝓘(ℝ, E₂) Ψ (Ψ.symm y)
          (mfderiv 𝓘(ℝ, E₂) I₁ (Ψ.symm : V → U) y q) = q :=
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.mfderiv_apply_mfderiv_symm_apply
      (I := I₁) (E := E₂) (Φ := Ψ) y q
  have h := hforward (Ψ.symm y)
    (mfderiv 𝓘(ℝ, E₂) I₁ (Ψ.symm : V → U) y v)
    (mfderiv 𝓘(ℝ, E₂) I₁ (Ψ.symm : V → U) y w)
  simp only [hinv v, hinv w] at h
  have hy : Ψ (Ψ.symm y) = y := Ψ.apply_symm_apply y
  rw [hy] at h
  exact h

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] [T2Space M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] [T2Space M₂]

theorem partialIsometry_preserves_parallel
    (g : SmoothRiemannianMetric I₁ M₁) (h : SmoothRiemannianMetric I₂ M₂)
    (Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞)
    (hmet : ∀ x ∈ Φ.source, ∀ v w : TangentSpace I₁ x,
      h.inner (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) =
        g.inner x v w)
    (γ : ℝ → M₁) (V : ∀ s, TangentSpace I₁ (γ s)) {t : ℝ}
    (ht : γ t ∈ Φ.source)
    (hγ : MDifferentiableAt 𝓘(ℝ) I₁ γ t)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I₁) γ V t) t)
    (hpar : covDerivAlong g γ V t = 0) :
    covDerivAlong h (fun s => Φ (γ s))
      (fun s => mfderiv I₁ I₂ Φ (γ s) (V s)) t = 0 := by
  exact (DifferentialGeometry.Geometry.Connection.covDerivAlong_eq_zero_iff_of_is_local_isometry
    g h Φ hmet γ V ht hγ hV).mp hpar

end DifferentialGeometry.Geometry.Comparison.Volume

section

set_option autoImplicit false

noncomputable section

open Bundle Filter
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] [T2Space M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] [T2Space M₂]

theorem partialIsometry_reflects_parallel
    (g : SmoothRiemannianMetric I₁ M₁) (h : SmoothRiemannianMetric I₂ M₂)
    (Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞)
    (hmet : ∀ x ∈ Φ.source, ∀ v w : TangentSpace I₁ x,
      h.inner (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) =
        g.inner x v w)
    (γ : ℝ → M₁) (V : ∀ s, TangentSpace I₁ (γ s)) {t : ℝ}
    (ht : γ t ∈ Φ.source)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ t)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I₁) γ V t) t)
    (hparallel : covDerivAlong h (fun s => Φ (γ s))
      (fun s => mfderiv I₁ I₂ Φ (γ s) (V s)) t = 0) :
    covDerivAlong g γ V t = 0 := by
  exact (DifferentialGeometry.Geometry.Connection.covDerivAlong_eq_zero_iff_of_is_local_isometry
    g h Φ hmet γ V ht hγ hV).mpr hparallel

end DifferentialGeometry.Geometry.Comparison.Volume

end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
open DifferentialGeometry.VectorField
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] [IsManifold I₁ 1 M₁] [T2Space M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] [IsManifold I₂ 1 M₂] [T2Space M₂]

theorem partialIsometry_pullback_parallel_bundle
    (g : SmoothRiemannianMetric I₁ M₁) (h : SmoothRiemannianMetric I₂ M₂)
    (Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞)
    (hmet : ∀ x ∈ Φ.source, ∀ v w : TangentSpace I₁ x,
      h.inner (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) =
        g.inner x v w)
    (γ : ℝ → M₁) (W : ∀ s, TangentSpace I₂ (Φ (γ s))) {t : ℝ}
    (hsource : γ t ∈ Φ.source)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ t)
    (hW : ContMDiffAt 𝓘(ℝ, ℝ) I₂.tangent 2
      (fun s => (⟨Φ (γ s), W s⟩ : TangentBundle I₂ M₂)) t)
    (hparallel : covDerivAlong h (fun s => Φ (γ s)) W t = 0) :
    covDerivAlong g γ
      (fun s => mfderiv I₂ I₁ (Φ.symm : M₂ → M₁) (Φ (γ s)) (W s)) t = 0 := by
  let V : ∀ s, TangentSpace I₁ (γ s) := fun s =>
    mfderiv I₂ I₁ (Φ.symm : M₂ → M₁) (Φ (γ s)) (W s)
  let q : ℝ → TangentBundle I₂ M₂ := fun s => ⟨Φ (γ s), W s⟩
  let TM := tangentMap I₂ I₁ (Φ.symm : M₂ → M₁)
  have htarget : Φ (γ t) ∈ Φ.target := Φ.map_source' hsource
  have hsymm : ContMDiffAt I₂ I₁ ∞ (Φ.symm : M₂ → M₁) (Φ (γ t)) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds htarget)
  have hTM : ContMDiffAt I₂.tangent I₁.tangent 2 TM (q t) :=
    DifferentialGeometry.VectorField.contMDiffAt_tangentMap hsymm (by norm_num)
  have hT : ContMDiffAt 𝓘(ℝ, ℝ) I₁.tangent 2 (fun s => TM (q s)) t :=
    hTM.comp t hW
  have hsourceNhd : ∀ᶠ s in 𝓝 t, γ s ∈ Φ.source :=
    hγ.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hsource)
  have hEq : (fun s => TM (q s)) =ᶠ[𝓝 t]
      (fun s => (⟨γ s, V s⟩ : TangentBundle I₁ M₁)) := by
    filter_upwards [hsourceNhd] with s hs
    have hbase : Φ.symm (Φ (γ s)) = γ s := Φ.left_inv' hs
    apply Bundle.TotalSpace.ext hbase
    exact heq_of_eq rfl
  have hVbundle : ContMDiffAt 𝓘(ℝ, ℝ) I₁.tangent 2
      (fun s => (⟨γ s, V s⟩ : TangentBundle I₁ M₁)) t :=
    hT.congr_of_eventuallyEq hEq.symm
  have hV : DifferentiableAt ℝ (chartRepAt (I := I₁) γ V t) t :=
    Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two hVbundle
  have hfieldEq : (fun s => mfderiv I₁ I₂ Φ (γ s) (V s)) =ᶠ[𝓝 t] W := by
    filter_upwards [hsourceNhd] with s hs
    have hinv := inverse_mfderiv_partialDiffeomorph Φ
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) hs
    change mfderiv I₁ I₂ Φ (γ s)
      (mfderiv I₂ I₁ (Φ.symm : M₂ → M₁) (Φ (γ s)) (W s)) = W s
    rw [← hinv]
    exact (isInvertible_mfderiv_partialDiffeomorph Φ
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) hs).self_apply_inverse (W s)
  have hparallel' := covDerivAlong_congr_of_eventuallyEq h
    (fun s => Φ (γ s)) hfieldEq
  exact (DifferentialGeometry.Geometry.Connection.covDerivAlong_eq_zero_iff_of_is_local_isometry
    g h Φ hmet γ V hsource hγ hV).mpr (hparallel'.trans hparallel)

end DifferentialGeometry.Geometry.Comparison.Volume

end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] in
theorem originalCorner_extension_parallel_pullback
    (g : SmoothRiemannianMetric I M) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (O : Opens E)
    (hG : ∀ y ∈ (O : Set E) ∩ range I, ∀ v w : E,
      G.inner y v w = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
        g p y v w)
    {t : ℝ} (δ : ℝ → E) (W : ∀ s, TangentSpace 𝓘(ℝ, E) (δ s))
    (hδ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) δ t)
    (hW : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent 2
      (fun s => (⟨δ s, W s⟩ : TangentBundle (𝓘(ℝ, E)) E)) t)
    (hparallel : covDerivAlong G δ W t = 0)
    (x : DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M))
    (hxchart : (x : M) ∈ (DifferentialGeometry.Manifold.interiorChart I ∞ p).source)
    (hxcoord : extChartAt I p (x : M) = δ t)
    (hxO : extChartAt I p (x : M) ∈ O) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    let F := fun z : U => extChartAt I p (z : M)
    let S := {z : U | (z : M) ∈
        (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧ F z ∈ O}
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) U E ∞,
      Φ.source = S ∧ (∀ z ∈ S, Φ z = F z) ∧
      (∀ z ∈ S, ∀ v w : TangentSpace 𝓘(ℝ, E) z,
        k.inner z v w = G.inner (Φ z)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w)) ∧
      Φ.symm (δ t) = x ∧
      covDerivAlong k (fun s => Φ.symm (δ s))
        (fun s => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U) (δ s) (W s)) t = 0 := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  let F := fun z : U => extChartAt I p (z : M)
  let S := {z : U | (z : M) ∈
      (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧ F z ∈ O}
  dsimp only
  have hxS : x ∈ S := ⟨hxchart, hxO⟩
  obtain ⟨Φ, hsource, hmap, hmetric⟩ :=
    boundaryOriginal_chart_partial_isometry g p G O hG ⟨x, hxS⟩
  have hxΦ : x ∈ Φ.source := hsource.symm ▸ hxS
  have hxmap : Φ x = δ t := (hmap x hxS).trans hxcoord
  have htarget : δ t ∈ Φ.target := by
    exact hxmap ▸ Φ.map_source hxΦ
  have hinv : Φ.symm (δ t) = x :=
    (congrArg Φ.symm hxmap.symm).trans (Φ.left_inv' hxΦ)
  have hmetric' : ∀ z ∈ Φ.source, ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      G.inner (Φ z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w) = k.inner z v w := by
    intro z hz v w
    rw [hsource] at hz
    exact (hmetric z hz v w).symm
  have hpull := partialIsometry_pullback_parallel_on_target k G Φ hmetric'
    δ W htarget hδ hW hparallel
  exact ⟨Φ, hsource, hmap, hmetric, hinv, hpull⟩

end DifferentialGeometry.Geometry.Comparison.Volume

end
end

end
