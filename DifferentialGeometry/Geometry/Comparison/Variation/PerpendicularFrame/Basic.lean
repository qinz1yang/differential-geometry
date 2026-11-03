module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Algebra.Order.Field.Pi
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Smoothness
public import DifferentialGeometry.Analysis.InnerProductSpace.GramSchmidt
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Interval
public import DifferentialGeometry.Geometry.Geodesic.ParallelField

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace PerpendicularFrameConstruction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def bilinLinear
    (B : F →L[ℝ] F →L[ℝ] ℝ) : LinearMap.BilinForm ℝ F :=
  LinearMap.mk₂ ℝ (fun x y => B x y)
    (fun x y z => by simp [map_add, add_apply])
    (fun c x y => by simp [map_smul, smul_apply])
    (fun x y z => by simp [map_add])
    (fun c x y => by simp [map_smul])

private noncomputable def bGramSchmidt
    (B : F →L[ℝ] F →L[ℝ] ℝ) {m : ℕ} (v : Fin m → F) (i : Fin m) : F :=
  GramSchmidt.gramSchmidt (bilinLinear B) v i

private theorem bGramSchmidt_orthonormal
    (B : F →L[ℝ] F →L[ℝ] ℝ)
    (Bsymm : ∀ x y : F, B x y = B y x)
    (Bpos : ∀ x : F, x ≠ 0 → 0 < B x x)
    {m : ℕ} (v : Fin m → F) (hLI : LinearIndependent ℝ v) (i j : Fin m) :
    B (bGramSchmidt B v i) (bGramSchmidt B v j) = if i = j then 1 else 0 := by
  simpa [bGramSchmidt, bilinLinear] using
    GramSchmidt.orthonormal (B := bilinLinear B) Bsymm Bpos v hLI i j

private theorem bGramSchmidt_mem
    (B : F →L[ℝ] F →L[ℝ] ℝ) {m : ℕ} (v : Fin m → F)
    (W : Submodule ℝ F) (hv : ∀ k, v k ∈ W) (i : Fin m) :
    bGramSchmidt B v i ∈ W := by
  simpa [bGramSchmidt] using
    GramSchmidt.mem_span (B := bilinLinear B) v W hv i

end PerpendicularFrameConstruction

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_perp_pos
    (g : SmoothRiemannianMetric I M) (x : M) (u : TangentSpace I x)
    (hu : 0 < g.inner x u u) :
    ∃ e : Fin (Module.finrank ℝ E - 1) → TangentSpace I x,
      (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i, g.inner x (e i) u = 0) := by
  classical
  set B : E →L[ℝ] E →L[ℝ] ℝ := g.inner x
  have hBsymm : ∀ y z : E, B y z = B z y := fun y z => g.symm x y z
  have hBpos : ∀ y : E, y ≠ 0 → 0 < B y y := fun y hy => g.pos x y hy
  let φ : E →ₗ[ℝ] ℝ := (B u).toLinearMap
  let W : Submodule ℝ E := LinearMap.ker φ
  have hφu : 0 < φ u := hu
  have hφsurj : Function.Surjective φ := by
    intro c
    refine ⟨(c / φ u) • u, ?_⟩
    calc
      φ ((c / φ u) • u) = (c / φ u) • φ u := φ.map_smul (c / φ u) u
      _ = c := by
        rw [smul_eq_mul]
        exact div_mul_cancel₀ c hφu.ne'
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφsurj
  have hfrange : Module.finrank ℝ ↥(LinearMap.range φ) = 1 := by
    rw [hrange]
    simp
  have hfinrank : Module.finrank ℝ ↥W = Module.finrank ℝ E - 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    rw [hfrange] at hsum
    have : Module.finrank ℝ ↥W = Module.finrank ℝ ↥(LinearMap.ker φ) := rfl
    rw [this]
    omega
  let : Module.Finite ℝ ↥W := inferInstance
  let bW : Module.Basis (Fin (Module.finrank ℝ E - 1)) ℝ ↥W :=
    Module.finBasisOfFinrankEq ℝ ↥W hfinrank
  let v : Fin (Module.finrank ℝ E - 1) → E := fun i => (bW i : E)
  have hv_mem : ∀ i, v i ∈ W := fun i => (bW i).2
  have hv_li : LinearIndependent ℝ v := by
    have hb_li : LinearIndependent ℝ (fun i => bW i) := bW.linearIndependent
    exact hb_li.map' W.subtype (Submodule.ker_subtype W)
  let e : Fin (Module.finrank ℝ E - 1) → E :=
    fun i => PerpendicularFrameConstruction.bGramSchmidt B v i
  have he_on : ∀ i j, B (e i) (e j) = if i = j then 1 else 0 :=
    fun i j => PerpendicularFrameConstruction.bGramSchmidt_orthonormal B hBsymm hBpos v hv_li i j
  have he_mem : ∀ i, e i ∈ W :=
    fun i => PerpendicularFrameConstruction.bGramSchmidt_mem B v W hv_mem i
  have he_perp : ∀ i, B (e i) u = 0 := by
    intro i
    have hker : φ (e i) = 0 := (LinearMap.mem_ker).mp (he_mem i)
    have hzero : B u (e i) = 0 := hker
    rw [hBsymm (e i) u]
    exact hzero
  exact ⟨e, he_on, he_perp⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_ortho_perp
    (g : SmoothRiemannianMetric I M) (x : M) (u : TangentSpace I x)
    (hu : g.inner x u u = 1) :
    ∃ e : Fin (Module.finrank ℝ E - 1) → TangentSpace I x,
      (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i, g.inner x (e i) u = 0) :=
  exists_perp_pos (I := I) g x u (by rw [hu]; norm_num)

section PerpFrame

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem perp_to_velocity_preserved_of_parallel
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hgeo : IsGeodesic (I := I) g γ)
    {L : ℝ} (V : ∀ t, TangentSpace I (γ t))
    (hVdiff : ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t)
    (hVpar : ∀ t ∈ Set.Icc (0 : ℝ) L, covDerivAlong (I := I) g γ V t = 0)
    (hPerp0 : g.inner (γ 0) (V 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t) (V t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E) = 0 := by
  exact inner_velocity_eq_zero_of_parallel_of_geodesic (I := I) g γ hγ
    (fun t _ => hgeo t) V hVdiff hVpar hPerp0

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
    [T2Space (TangentBundle I M)] in
theorem exists_parallel_orthonormal_perp_frame_along_geodesic
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hgeo : IsGeodesic (I := I) g γ)
    {L : ℝ} (hL : 0 < L)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E) = 1) :
    ∃ e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve I M γ,
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
        DifferentiableAt ℝ (chartRepAt (I := I) γ (e i).toFun t) t) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
        covDerivAlong (I := I) g γ (e i).toFun t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i j,
        g.inner (γ t) ((e i).toFun t) ((e j).toFun t) =
          if i = j then 1 else 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i,
        g.inner (γ t) ((e i).toFun t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E) = 0) := by
  classical
  set u₀ : E := (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) with hu₀_def
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) L := ⟨le_refl _, hL.le⟩
  obtain ⟨seed, hseed_ON, hseed_perp⟩ :=
    exists_ortho_perp (I := I) g (γ 0) u₀ (hUnit 0 h0mem)
  have htransport : ∀ i, ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 = seed i ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, covDerivAlong (I := I) g γ V t = 0) := by
    intro i
    exact DifferentialGeometry.Geometry.Riemannian.Variation.exists_parallel_transport_on_Icc
      (I := I) g γ (N := 2) le_rfl (hγ.of_le (by exact_mod_cast le_top)) hL (seed i)
  choose Vfun hV0 hVdiff hVpar using htransport
  refine ⟨fun i => ⟨fun t => Vfun i t⟩, ?_, ?_, ?_, ?_⟩
  · intro i t ht; exact hVdiff i t ht
  · intro i t ht; exact hVpar i t ht
  · intro t ht i j
    have hconst :=
      DifferentialGeometry.Geometry.Riemannian.Variation.parallel_transport_preserves_inner_product
        (I := I) g γ (N := 2) le_rfl (hγ.of_le (by exact_mod_cast le_top))
        (Vfun i) (Vfun j)
        (hVdiff i) (hVdiff j) (hVpar i) (hVpar j) t ht
    rw [show ((fun i => (⟨fun t => Vfun i t⟩ : SectionAlongCurve I M γ)) i).toFun t = Vfun i t
        from rfl,
      show ((fun i => (⟨fun t => Vfun i t⟩ : SectionAlongCurve I M γ)) j).toFun t = Vfun j t
        from rfl]
    rw [hconst, hV0 i, hV0 j]
    exact hseed_ON i j
  · intro t ht i
    have hperp :=
      perp_to_velocity_preserved_of_parallel (I := I) g γ hγ hgeo (Vfun i)
        (hVdiff i) (hVpar i)
        (by
          rw [hV0 i]
          exact hseed_perp i)
        t ht
    rw [show ((fun i => (⟨fun t => Vfun i t⟩ : SectionAlongCurve I M γ)) i).toFun t = Vfun i t
        from rfl]
    exact hperp

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
    [T2Space (TangentBundle I M)] in
theorem parallel_on_frame_perp_to_geodesic
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hgeo : IsGeodesic (I := I) g γ) {L : ℝ} (hL : 0 < L)
    (uPrime : ℝ → E)
    (huPrimeEq : ∀ t ∈ Set.Icc (0 : ℝ) L,
      (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ) : E) = uPrime t)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t) (uPrime t) (uPrime t) = 1) :
    ∃ e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve I M γ,
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
        DifferentiableAt ℝ (chartRepAt (I := I) γ (e i).toFun t) t) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
        covDerivAlong (I := I) g γ (e i).toFun t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i j,
        g.inner (γ t) ((e i).toFun t) ((e j).toFun t) =
          if i = j then 1 else 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i,
        g.inner (γ t) ((e i).toFun t) (uPrime t) = 0) := by
  have hUnit' : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E) = 1 := by
    intro t ht
    rw [huPrimeEq t ht]; exact hUnit t ht
  obtain ⟨e, hdiff, hpar, hON, hperp⟩ :=
    exists_parallel_orthonormal_perp_frame_along_geodesic (I := I) g γ hγ hgeo hL hUnit'
  refine ⟨e, hdiff, hpar, hON, ?_⟩
  intro t ht i
  have := hperp t ht i
  rwa [huPrimeEq t ht] at this

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
    [T2Space (TangentBundle I M)] in
theorem chartCovDerivAlong_movingFoot_eq_zero_of_isParallelChart_centered
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) {X : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hX : IsParallelChart (I := I) g (γ t) γ
      (fun τ => deriv (AlongCurve.chartCurve (I := I) (γ t) γ) τ) X s)
    (ht : t ∈ s) :
    chartCovDerivAlong (I := I) g (γ t) γ X t = 0 := by
  have hd := hX.hasDerivAt ht
  have hderiv := hd.deriv
  rw [chartCovDerivAlong_def, hderiv]
  abel

end PerpFrame

section SmoothPerpFrame

variable [I.Boundaryless]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem contMDiff_smul_bundleField_perp
    {γ : ℝ → M} {V : ℝ → E} {χ : ℝ → ℝ} {n : WithTop ℕ∞}
    (hγ : ContMDiff (𝓘(ℝ, ℝ)) I n γ) (hχ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n χ)
    (hVbundle : ContMDiff 𝓘(ℝ, ℝ) I.tangent n
      (fun t : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (V t)))) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent n
      (fun t : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (γ t) (χ t • V t))) := by
  intro t₀
  rw [contMDiffAt_totalSpace]
  refine ⟨hγ t₀, ?_⟩
  have hVfib := ((contMDiffAt_totalSpace (f := fun t : ℝ =>
    (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (V t)))).1 (hVbundle t₀)).2
  have hsmul := (hχ t₀).smul hVfib
  refine hsmul.congr_of_eventuallyEq ?_
  have hbase : ∀ᶠ t in 𝓝 t₀, γ t ∈ (trivializationAt E (TangentSpace I) (γ t₀)).baseSet := by
    have hmem : (γ t₀) ∈ (trivializationAt E (TangentSpace I) (γ t₀)).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' (γ t₀)
    exact (hγ t₀).continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) (γ t₀)).open_baseSet.mem_nhds hmem)
  filter_upwards [hbase] with t ht
  simp only [TotalSpace.mk']
  have hscaled := congrArg Prod.snd
    ((trivializationAt E (TangentSpace I) (γ t₀)).apply_eq_prod_continuousLinearEquivAt
      ℝ (γ t) ht (χ t • V t))
  have hplain := congrArg Prod.snd
    ((trivializationAt E (TangentSpace I) (γ t₀)).apply_eq_prod_continuousLinearEquivAt
      ℝ (γ t) ht (V t))
  rw [hscaled]
  change _ = χ t •
    (((trivializationAt E (TangentSpace I) (γ t₀)) ⟨γ t, V t⟩).2 : E)
  rw [hplain]
  exact map_smul _ _ _

theorem exists_cutoff_one_on_Icc_supported_Ioo {L δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) χ ∧ Set.EqOn χ 1 (Set.Icc 0 L) ∧
      tsupport χ ⊆ Set.Ioo (-δ : ℝ) (L + δ) ∧ ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := by
  exact DifferentialGeometry.Analysis.exists_contDiff_eqOn_one_tsupport_subset_Ioo
    (a := 0) (b := L) (a' := -δ) (b' := L + δ) (by linarith) (by linarith)

theorem exists_time_window_clip {a b lam : ℝ}
    (ellipticity_pos : 0 < lam) (ha : -lam < a) (hb : b < lam) :
    ∃ tau : ℝ → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) tau ∧
      Set.EqOn tau id (Set.Icc a b) ∧ ∀ t, |tau t| ≤ lam := by
  exact DifferentialGeometry.Analysis.exists_contDiff_eq_on_id_abs_le
    (a := a) (b := b) (lam := lam) ellipticity_pos ha hb

theorem exists_time_clip {L lam : ℝ} (hL : 0 ≤ L) (hlam : L < lam) :
    ∃ tau : ℝ → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) tau ∧
      Set.EqOn tau id (Set.Icc 0 L) ∧ ∀ t, |tau t| ≤ lam := by
  exact DifferentialGeometry.Analysis.exists_contDiff_eq_on_id_abs_le
    (a := 0) (b := L) (lam := lam) (by linarith) (by linarith) hlam

omit [NeZero (Module.finrank ℝ E)] in
theorem perp_to_velocity_preserved_on
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {L : ℝ}
    (hgeo : IsGeodesicOn (I := I) g γ (Set.Icc 0 L))
    (V : ∀ t, TangentSpace I (γ t))
    (hVdiff : ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t)
    (hVpar : ∀ t ∈ Set.Icc (0 : ℝ) L, covDerivAlong (I := I) g γ V t = 0)
    (hPerp0 : g.inner (γ 0) (V 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t) (V t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E) = 0 := by
  exact inner_velocity_eq_zero_of_parallel_of_geodesic (I := I) g γ hγ hgeo
    V hVdiff hVpar hPerp0

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem velocity_chartRepAt_differentiableAt
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t : ℝ) :
    DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) : E)) t) t := by
  exact differentiableAt_chartRepAt_curveVelocity
    (hγ.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_perp_par_pos
    [hriemannian : RiemannianBundle (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {L : ℝ} (hL : 0 < L)
    (hgeo : IsGeodesicOn (I := I) g γ (Set.Icc 0 L))
    (hVelocity0 : 0 < g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))) :
    ∃ e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve I M γ,
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
        DifferentiableAt ℝ (chartRepAt (I := I) γ (e i).toFun t) t) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
        covDerivAlong (I := I) g γ (e i).toFun t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i j,
        g.inner (γ t) ((e i).toFun t) ((e j).toFun t) =
          if i = j then 1 else 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i,
        g.inner (γ t) ((e i).toFun t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (γ t) ((e i).toFun t))) := by
  let _ := hriemannian
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set u₀ : E := (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) with hu₀_def
  obtain ⟨seed, hseed_ON, hseed_perp⟩ :=
    exists_perp_pos (I := I) g (γ 0) u₀ hVelocity0
  have htransport : ∀ i, ∃ (δ : ℝ) (_ : 0 < δ) (V : ∀ t, TangentSpace I (γ t)),
      V 0 = seed i ∧
      (∀ t ∈ Set.Ioo (-δ) (L + δ), DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) ∧
      (∀ t ∈ Set.Ioo (-δ) (L + δ), covDerivAlong (I := I) g γ V t = 0) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (V t))
        (Set.Ioo (-δ) (L + δ)) :=
    fun i => parallelTransport_section_contMDiffOn_Ioo (I := I) g γ hγ hL (seed i)
  choose δ hδ_pos Vfun hV0 hVdiff_Ioo hVpar_Ioo hVbundle_Ioo using htransport
  have hcutoff : ∀ i, ∃ χ : ℝ → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) χ ∧
      Set.EqOn χ 1 (Set.Icc 0 L) ∧
      tsupport χ ⊆ Set.Ioo (-(δ i)) (L + δ i) ∧ ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 :=
    fun i => exists_cutoff_one_on_Icc_supported_Ioo (hδ_pos i)
  choose χ hχ_cd hχ_one hχ_tsupp hχ_Icc using hcutoff
  have he_eq_on : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L, χ i t • Vfun i t = Vfun i t := by
    intro i t ht
    rw [hχ_one i ht]; simp
  have hsub : ∀ i, Set.Icc (0 : ℝ) L ⊆ Set.Ioo (-(δ i)) (L + δ i) := by
    intro i t ht
    exact ⟨by linarith [ht.1, hδ_pos i], by linarith [ht.2, hδ_pos i]⟩
  have hVdiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (Vfun i) t) t :=
    fun i t ht => hVdiff_Ioo i t (hsub i ht)
  have hVpar : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g γ (Vfun i) t = 0 :=
    fun i t ht => hVpar_Ioo i t (hsub i ht)
  have hchartRep_smul : ∀ i (t : ℝ),
      chartRepAt (I := I) γ (fun s => χ i s • Vfun i s) t =
        fun s => χ i s • chartRepAt (I := I) γ (Vfun i) t s := by
    intro i t
    funext s
    rw [chartRepAt_apply, chartRepAt_apply, map_smul]
  have hχ_deriv_zero : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L, deriv (χ i) t = 0 := by
    intro i t ht
    have hmax : IsLocalMax (χ i) t := by
      have hle : ∀ s, χ i s ≤ χ i t := by
        intro s
        rw [hχ_one i ht]
        exact (hχ_Icc i s).2
      exact Filter.Eventually.of_forall hle
    exact hmax.deriv_eq_zero
  have hvel_par : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g γ
        (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) : E)) t = 0 := by
    intro t ht
    exact (covDerivAlong_velocity_eq_zero_iff_hasGeodesicEquationAt (I := I) g γ t hγ).mpr
      (hgeo.hasGeodesicEquationAt ht)
  have hvel_diff : ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ
        (chartRepAt (I := I) γ (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) : E)) t) t :=
    fun t _ => velocity_chartRepAt_differentiableAt (I := I) γ hγ t
  have hVelocity : ∀ t ∈ Set.Icc (0 : ℝ) L,
      0 < g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E) := by
    intro t ht
    have hconst :=
      parallel_transport_preserves_inner_product (I := I) g γ (N := 2) le_rfl
        (hγ.of_le (by exact_mod_cast le_top))
        (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) : E))
        (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) : E))
        hvel_diff hvel_diff hvel_par hvel_par t ht
    rw [hconst]; exact hVelocity0
  refine ⟨fun i => ⟨fun t => χ i t • Vfun i t⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t ht
    change DifferentiableAt ℝ (chartRepAt (I := I) γ (fun s => χ i s • Vfun i s) t) t
    rw [hchartRep_smul i t]
    exact (((hχ_cd i).differentiable (by simp)).differentiableAt).smul (hVdiff i t ht)
  · intro i t ht
    change covDerivAlong (I := I) g γ (fun s => χ i s • Vfun i s) t = 0
    rw [covDerivAlong_smulFun (I := I) g γ (χ i) (Vfun i) t
      (((hχ_cd i).differentiable (by simp)).differentiableAt) (hVdiff i t ht)]
    rw [hχ_deriv_zero i t ht, hχ_one i ht, hVpar i t ht]
    simp
  · intro t ht i j
    change g.inner (γ t) (χ i t • Vfun i t) (χ j t • Vfun j t) = if i = j then 1 else 0
    have hχi : χ i t = 1 := by have := hχ_one i ht; simpa using this
    have hχj : χ j t = 1 := by have := hχ_one j ht; simpa using this
    rw [hχi, hχj, one_smul, one_smul]
    have hconst :=
      parallel_transport_preserves_inner_product (I := I) g γ (N := 2) le_rfl
        (hγ.of_le (by exact_mod_cast le_top))
        (Vfun i) (Vfun j) (hVdiff i) (hVdiff j) (hVpar i) (hVpar j) t ht
    rw [hconst, hV0 i, hV0 j]
    exact hseed_ON i j
  · intro t ht i
    change g.inner (γ t) (χ i t • Vfun i t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E) = 0
    have hχi : χ i t = 1 := by have := hχ_one i ht; simpa using this
    rw [hχi, one_smul]
    have hperp :=
      perp_to_velocity_preserved_on (I := I) g γ hγ hgeo (Vfun i)
        (hVdiff i) (hVpar i)
        (by rw [hV0 i]; exact hseed_perp i)
        t ht
    exact hperp
  · intro i
    set Ω : Set ℝ := Set.Ioo (-(δ i)) (L + δ i) with hΩ_def
    have hΩ_open : IsOpen Ω := isOpen_Ioo
    have hsupp_sub : tsupport (χ i) ⊆ Ω := hχ_tsupp i
    intro t₀
    by_cases ht₀ : t₀ ∈ Ω
    · have hχ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) (χ i) := by
        rw [contMDiff_iff_contDiff]; exact hχ_cd i
      have hbundleAt : ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (γ t) (χ i t • Vfun i t)) Ω t₀ := by
        have htransportAt : ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent ∞
            (fun t => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
              (γ t) (Vfun i t)) Ω t₀ := hVbundle_Ioo i t₀ ht₀
        rw [Bundle.contMDiffWithinAt_totalSpace] at htransportAt ⊢
        refine ⟨htransportAt.1, ?_⟩
        have hVfib := htransportAt.2
        have hsmul := (hχ_smooth t₀).contMDiffWithinAt.smul hVfib
        refine hsmul.congr_of_eventuallyEq ?_ ?_
        · have hbase : ∀ᶠ t in 𝓝[Ω] t₀,
              γ t ∈ (trivializationAt E (TangentSpace I) (γ t₀)).baseSet := by
            have hmem : (γ t₀) ∈ (trivializationAt E (TangentSpace I) (γ t₀)).baseSet :=
              FiberBundle.mem_baseSet_trivializationAt' (γ t₀)
            have hfull : γ ⁻¹' (trivializationAt E (TangentSpace I) (γ t₀)).baseSet ∈ 𝓝 t₀ :=
              (hγ t₀).continuousAt.preimage_mem_nhds
                ((trivializationAt E (TangentSpace I) (γ t₀)).open_baseSet.mem_nhds hmem)
            exact mem_nhdsWithin_of_mem_nhds hfull
          filter_upwards [hbase] with t ht
          simp only [TotalSpace.mk']
          have hscaled := congrArg Prod.snd
            ((trivializationAt E (TangentSpace I) (γ t₀)).apply_eq_prod_continuousLinearEquivAt
              ℝ (γ t) ht (χ i t • Vfun i t))
          have hplain := congrArg Prod.snd
            ((trivializationAt E (TangentSpace I) (γ t₀)).apply_eq_prod_continuousLinearEquivAt
              ℝ (γ t) ht (Vfun i t))
          rw [hscaled]
          change _ = χ i t •
            (((trivializationAt E (TangentSpace I) (γ t₀))
              ⟨γ t, Vfun i t⟩).2 : E)
          rw [hplain]
          exact map_smul _ _ _
        · have hmem : (γ t₀) ∈ (trivializationAt E (TangentSpace I) (γ t₀)).baseSet :=
            FiberBundle.mem_baseSet_trivializationAt' (γ t₀)
          simp only [TotalSpace.mk']
          have hscaled := congrArg Prod.snd
            ((trivializationAt E (TangentSpace I) (γ t₀)).apply_eq_prod_continuousLinearEquivAt
              ℝ (γ t₀) hmem (χ i t₀ • Vfun i t₀))
          have hplain := congrArg Prod.snd
            ((trivializationAt E (TangentSpace I) (γ t₀)).apply_eq_prod_continuousLinearEquivAt
              ℝ (γ t₀) hmem (Vfun i t₀))
          rw [hscaled]
          change _ = χ i t₀ •
            (((trivializationAt E (TangentSpace I) (γ t₀))
              ⟨γ t₀, Vfun i t₀⟩).2 : E)
          rw [hplain]
          exact map_smul _ _ _
      exact (hbundleAt.contMDiffAt (hΩ_open.mem_nhds ht₀))
    · have ht₀_notsupp : t₀ ∉ tsupport (χ i) := fun h => ht₀ (hsupp_sub h)
      have hcompl_open : IsOpen (tsupport (χ i))ᶜ := (isClosed_tsupport (χ i)).isOpen_compl
      have hcompl_nhds : (tsupport (χ i))ᶜ ∈ 𝓝 t₀ := hcompl_open.mem_nhds ht₀_notsupp
      have hzero_eq : (fun t => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (γ t) (χ i t • Vfun i t))
          =ᶠ[𝓝 t₀]
          (fun t => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) 0) := by
        filter_upwards [hcompl_nhds] with t ht
        have hχt : χ i t = 0 := image_eq_zero_of_notMem_tsupport ht
        rw [hχt, zero_smul]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hzero_eq
      have hzs : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t => TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) 0) t₀ := by
        have := (Bundle.contMDiffAt_zeroSection (F := E) ℝ
          (E := (TangentSpace I : M → Type _)) (n := ∞) (x := γ t₀)).comp t₀ (hγ t₀)
        exact this
      exact hzs

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_parallel_perp_frame [RiemannianBundle (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {L : ℝ} (hL : 0 < L)
    (hgeo : IsGeodesicOn (I := I) g γ (Set.Icc 0 L))
    (hUnit0 : g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) = 1) :
    ∃ e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve I M γ,
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
        DifferentiableAt ℝ (chartRepAt (I := I) γ (e i).toFun t) t) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
        covDerivAlong (I := I) g γ (e i).toFun t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i j,
        g.inner (γ t) ((e i).toFun t) ((e j).toFun t) =
          if i = j then 1 else 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i,
        g.inner (γ t) ((e i).toFun t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (γ t) ((e i).toFun t))) := by
  apply exists_perp_par_pos (I := I) g γ hγ hL hgeo
  rw [hUnit0]
  norm_num

end SmoothPerpFrame

end DifferentialGeometry.Geometry.Riemannian

end
