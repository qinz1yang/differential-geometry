module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFinitePatch
public import DifferentialGeometry.Topology.Ehresmann.Interval
public import DifferentialGeometry.Topology.Embedding.CrossModelInstances
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.RegularLevel.BoundarySublevelProduct
public import DifferentialGeometry.Topology.Manifold.RegularLevel.BoundarySublevelProductEmbedding

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem CuspEmbedding.boundary_param {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) :
    ContMDiff torusModel W.model (K + 1) (fun t : Topology.Torus => e.toFun (t, halfZero)) ∧
      Injective (fun t : Topology.Torus => e.toFun (t, halfZero)) ∧
      (∀ t, Injective (mfderiv torusModel W.model (fun t : Topology.Torus => e.toFun (t, halfZero)) t)) ∧
      ∀ t : Topology.Torus, W.model.IsBoundaryPoint (e.toFun (t, halfZero)) := by
  have hz : ∀ t : Topology.Torus, ((t, halfZero) : CuspHalfSpace) ∈ cuspDomain := fun t => by
    change (0 : ℝ) < 100
    norm_num
  have hι : ∀ t : Topology.Torus, HasMFDerivAt torusModel halfCollarModel
      (fun t : Topology.Torus => ((t, halfZero) : CuspHalfSpace)) t
      ((ContinuousLinearMap.id ℝ (TangentSpace torusModel t)).prod
        (0 : TangentSpace torusModel t →L[ℝ] TangentSpace (𝓡∂ 1) halfZero)) :=
    fun t => (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const halfZero t)
  have he : ∀ t : Topology.Torus, ContMDiffAt halfCollarModel W.model (K + 1) e.toFun (t, halfZero) :=
    fun t => e.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds (hz t))
  refine ⟨fun t => (he t).comp t (contMDiff_id.prodMk contMDiff_const).contMDiffAt,
    fun t₁ t₂ h => ?_, fun t => ?_, fun t => (e.boundary_preimage (hz t)).mpr rfl⟩
  · have h' : (⟨(t₁, halfZero), hz t₁⟩ : cuspDomain) = ⟨(t₂, halfZero), hz t₂⟩ :=
      e.isEmbedding.injective h
    exact congrArg (fun p : cuspDomain => p.1.1) h'
  · have hed : MDifferentiableAt halfCollarModel W.model e.toFun (t, halfZero) :=
      (he t).mdifferentiableAt (by simp)
    have hcomp := (hed.hasMFDerivAt.comp t (hι t)).mfderiv
    change mfderiv torusModel W.model (e.toFun ∘ fun t : Topology.Torus => ((t, halfZero) : CuspHalfSpace))
      t = _ at hcomp
    change Injective (mfderiv torusModel W.model
      (e.toFun ∘ fun t : Topology.Torus => ((t, halfZero) : CuspHalfSpace)) t)
    rw [hcomp]
    intro v w hvw
    have h := e.immersion _ (hz t) hvw
    exact congrArg Prod.fst h

theorem CuspEmbedding.exists_sublevel_diffeomorph_torus_Icc {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) {F : W.Carrier → ℝ} {a r : ℝ} (har : a < r)
    (hF : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ F)
    (hreg : ∀ x, F x ≤ r → mfderiv W.model 𝓘(ℝ, ℝ) F x ≠ 0) (hr : ∃ x, F x = r)
    (hXa : ∀ x ∈ X, F x = a) (hbd : ∀ x, W.model.IsBoundaryPoint x → F x ≤ r → x ∈ X) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) {x : W.Carrier // F x ≤ r},
      letI := cs
      IsManifold (𝓡∂ 3) ∞ {x : W.Carrier // F x ≤ r} ∧
      ContMDiff (𝓡∂ 3) W.model ∞ (fun x : {x : W.Carrier // F x ≤ r} => x.1) ∧
      (∀ y : {x : W.Carrier // F x ≤ r}, (𝓡∂ 3).IsBoundaryPoint y ↔ (y.1 ∈ X ∨ F y.1 = r)) ∧
      haveI : Fact (a < r) := ⟨har⟩
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Topology.Torus × Icc a r)
          {x : W.Carrier // F x ≤ r} ∞,
        (∀ p, F (D p).1 = p.2.1) ∧ ∀ p, (D p).1 ∈ X ↔ p.2.1 = a := by
  obtain ⟨hj, hjinj, hjd, hjbd⟩ := e.boundary_param
  have hmem : ∀ x, x ∈ range (fun t : Topology.Torus => e.toFun (t, halfZero)) ↔ x ∈ X :=
    fun x => Set.ext_iff.mp e.boundary_image x
  have hja : ∀ t : Topology.Torus, F (e.toFun (t, halfZero)) = a := fun t =>
    hXa _ ((hmem _).mp (mem_range_self t))
  have hjrange : ∀ x, W.model.IsBoundaryPoint x → F x ≤ r →
      x ∈ range (fun t : Topology.Torus => e.toFun (t, halfZero)) := fun x hx hxr =>
    (hmem x).mpr (hbd x hx hxr)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]
  cases W with
  | mk k M orientation =>
    cases k with
    | closed =>
      obtain ⟨t₀⟩ := (inferInstance : Nonempty Topology.Torus)
      have hh := ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 3) (M := M)
      have hb : e.toFun (t₀, halfZero) ∈ (𝓡 3).boundary M := hjbd t₀
      rw [hh] at hb
      exact hb.elim
    | withBoundary =>
      obtain ⟨cs, hm, hval, hiff, D, hDF, hDX⟩ :=
        exists_boundarySublevel_diffeomorph_of_boundary_param (m := 2) (J := torusModel)
          (T := Topology.Torus) hdim har hF hreg hr (k := K + 1) (by omega) hj hjinj hjd hjbd hja
          hjrange
      exact ⟨cs, hm, hval, fun y => (hiff y).trans (or_congr_left (hmem y.1)), D, hDF,
        fun p => (hmem _).symm.trans (hDX p)⟩

end DifferentialGeometry.Geometry.Collapse

open Set Function Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem CuspEmbedding.exists_sublevel_embedding_torus_Icc {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) {F : W.Carrier → ℝ} {a r : ℝ} (har : a < r)
    (hF : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ F)
    (hreg : ∀ x, F x ≤ r → mfderiv W.model 𝓘(ℝ, ℝ) F x ≠ 0) (hr : ∃ x, F x = r)
    (hXa : ∀ x ∈ X, F x = a) (hbd : ∀ x, W.model.IsBoundaryPoint x → F x ≤ r → x ∈ X) :
    haveI : Fact (a < r) := ⟨har⟩
    ∃ Φ : Topology.Torus × Icc a r → W.Carrier,
      IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ Φ ∧ range Φ = {x | F x ≤ r} ∧
        (∀ p, F (Φ p) = p.2.1) ∧ ∀ p, Φ p ∈ X ↔ p.2.1 = a := by
  obtain ⟨hj, hjinj, hjd, hjbd⟩ := e.boundary_param
  have hmem : ∀ x, x ∈ range (fun t : Topology.Torus => e.toFun (t, halfZero)) ↔ x ∈ X :=
    fun x => Set.ext_iff.mp e.boundary_image x
  have hja : ∀ t : Topology.Torus, F (e.toFun (t, halfZero)) = a := fun t =>
    hXa _ ((hmem _).mp (mem_range_self t))
  have hjrange : ∀ x, W.model.IsBoundaryPoint x → F x ≤ r →
      x ∈ range (fun t : Topology.Torus => e.toFun (t, halfZero)) := fun x hx hxr =>
    (hmem x).mpr (hbd x hx hxr)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 1 + 1 := by
    rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]
  cases W with
  | mk k M orientation =>
    cases k with
    | closed =>
      obtain ⟨t₀⟩ := (inferInstance : Nonempty Topology.Torus)
      have hh := ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 3) (M := M)
      have hb : e.toFun (t₀, halfZero) ∈ (𝓡 3).boundary M := hjbd t₀
      rw [hh] at hb
      exact hb.elim
    | withBoundary =>
      obtain ⟨Φ, hΦ, hrange, hΦF, hΦX⟩ :=
        exists_boundarySublevel_embedding_of_boundary_param (m := 1) (J := torusModel)
          (T := Topology.Torus) hdim halfCollarLinearEquiv (fun _ => halfCollarLinearEquiv_range)
          har hF hreg hr (k := K + 1) (by omega) hj hjinj hjd hjbd hja hjrange
      exact ⟨Φ, hΦ, hrange, hΦF, fun p => (hmem _).symm.trans (hΦX p)⟩

theorem CuspEmbedding.exists_sublevel_embedding_torus_unitIcc {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) {F : W.Carrier → ℝ} {a r : ℝ} (har : a < r)
    (hF : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ F)
    (hreg : ∀ x, F x ≤ r → mfderiv W.model 𝓘(ℝ, ℝ) F x ≠ 0) (hr : ∃ x, F x = r)
    (hXa : ∀ x ∈ X, F x = a) (hbd : ∀ x, W.model.IsBoundaryPoint x → F x ≤ r → x ∈ X) :
    ∃ Φ : Topology.Torus × Icc (0 : ℝ) 1 → W.Carrier,
      IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ Φ ∧ range Φ = {x | F x ≤ r} ∧
        (∀ p, F (Φ p) = (r - a) * (p.2 : ℝ) + a) ∧ ∀ p, Φ p ∈ X ↔ (p.2 : ℝ) = 0 := by
  have : Fact (a < r) := ⟨har⟩
  obtain ⟨Φ, hΦ, hrange, hΦF, hΦX⟩ :=
    e.exists_sublevel_embedding_torus_Icc har hF hreg hr hXa hbd
  let R : Diffeomorph (torusModel.prod (𝓡∂ 1)) (torusModel.prod (𝓡∂ 1))
      (Topology.Torus × Icc (0 : ℝ) 1) (Topology.Torus × Icc a r) ∞ :=
    (Diffeomorph.refl torusModel Topology.Torus ∞).prodCongr
      (DifferentialGeometry.Topology.Ehresmann.affineIntervalDiffeomorph a r)
  have hR : ∀ p, ((R p).2 : ℝ) = (r - a) * (p.2 : ℝ) + a := fun p =>
    iccHomeoI_symm_apply_coe a r (Fact.out : a < r) p.2
  refine ⟨Φ ∘ R, hΦ.comp_diffeomorph R, ?_, fun p => ?_, fun p => ?_⟩
  · have hRs : range R = univ := R.toEquiv.surjective.range_eq
    rw [range_comp, hRs, image_univ]
    exact hrange
  · change F (Φ (R p)) = _
    rw [hΦF, hR]
  · change Φ (R p) ∈ X ↔ _
    rw [hΦX, hR]
    constructor
    · intro h
      have h1 : (r - a) * (p.2 : ℝ) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · exact h2
    · intro h
      rw [h]
      ring

theorem CuspEmbedding.exists_sublevel_diffeomorph_torus_Icc_embedding
    {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) {F : W.Carrier → ℝ} {a r : ℝ} (har : a < r)
    (hF : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ F)
    (hreg : ∀ x, F x ≤ r → mfderiv W.model 𝓘(ℝ, ℝ) F x ≠ 0) (hr : ∃ x, F x = r)
    (hXa : ∀ x ∈ X, F x = a) (hbd : ∀ x, W.model.IsBoundaryPoint x → F x ≤ r → x ∈ X) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) {x : W.Carrier // F x ≤ r},
      letI := cs
      IsManifold (𝓡∂ 3) ∞ {x : W.Carrier // F x ≤ r} ∧
      ContMDiff (𝓡∂ 3) W.model ∞ (fun x : {x : W.Carrier // F x ≤ r} => x.1) ∧
      (∀ y : {x : W.Carrier // F x ≤ r}, (𝓡∂ 3).IsBoundaryPoint y ↔ (y.1 ∈ X ∨ F y.1 = r)) ∧
      haveI : Fact (a < r) := ⟨har⟩
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Topology.Torus × Icc a r)
          {x : W.Carrier // F x ≤ r} ∞,
        (∀ p, F (D p).1 = p.2.1) ∧ (∀ p, (D p).1 ∈ X ↔ p.2.1 = a) ∧
        IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ (fun p => (D p).1) := by
  obtain ⟨hj, hjinj, hjd, hjbd⟩ := e.boundary_param
  have hmem : ∀ x, x ∈ range (fun t : Topology.Torus => e.toFun (t, halfZero)) ↔ x ∈ X :=
    fun x => Set.ext_iff.mp e.boundary_image x
  have hja : ∀ t : Topology.Torus, F (e.toFun (t, halfZero)) = a := fun t =>
    hXa _ ((hmem _).mp (mem_range_self t))
  have hjrange : ∀ x, W.model.IsBoundaryPoint x → F x ≤ r →
      x ∈ range (fun t : Topology.Torus => e.toFun (t, halfZero)) := fun x hx hxr =>
    (hmem x).mpr (hbd x hx hxr)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 1 + 1 := by
    rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]
  cases W with
  | mk k M orientation =>
    cases k with
    | closed =>
      obtain ⟨t₀⟩ := (inferInstance : Nonempty Topology.Torus)
      have hh := ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 3) (M := M)
      have hb : e.toFun (t₀, halfZero) ∈ (𝓡 3).boundary M := hjbd t₀
      rw [hh] at hb
      exact hb.elim
    | withBoundary =>
      obtain ⟨cs, hm, hval, hiff, D, hDF, hDX, hemb⟩ :=
        exists_boundarySublevel_product_embedding_full (m := 1) (J := torusModel)
          (T := Topology.Torus) hdim halfCollarLinearEquiv (fun _ => halfCollarLinearEquiv_range)
          har hF hreg hr (k := K + 1) (by omega) hj hjinj hjd hjbd hja hjrange
      exact ⟨cs, hm, hval, fun y => (hiff y).trans (or_congr_left (hmem y.1)), D, hDF,
        fun p => (hmem _).symm.trans (hDX p), hemb⟩

end DifferentialGeometry.Geometry.Collapse
