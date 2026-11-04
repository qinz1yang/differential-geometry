module

public import DifferentialGeometry.Geometry.Collapse.CuspBoundary
public import DifferentialGeometry.Geometry.Metric.Pullback.FinitePatchCurvature
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.FiniteInteriorPatch
public import DifferentialGeometry.Topology.Manifold.InvarianceOfDomain

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic Filter DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem isOpen_cuspDomain : IsOpen cuspDomain := by
  change IsOpen ((fun p : CuspHalfSpace => p.2.val 0) ⁻¹' Iio cuspDepth)
  apply isOpen_Iio.preimage
  fun_prop

theorem cusp_isInteriorPoint_of_height_pos {p : CuspHalfSpace} (hp : 0 < p.2.val 0) :
    halfCollarModel.IsInteriorPoint p := by
  change p ∈ halfCollarModel.interior CuspHalfSpace
  rw [ModelWithCorners.interior_prod]
  refine ⟨BoundarylessManifold.isInteriorPoint, ?_⟩
  change extChartAt (𝓡∂ 1) p.2 p.2 ∈ interior (Set.range (𝓡∂ 1))
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  simpa using hp

theorem CuspEmbedding.exists_finiteInteriorPatch {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    {X : Set W.Carrier} (e : CuspEmbedding W g K δ X) {p : CuspHalfSpace}
    (hp : p ∈ cuspDomain) (hz : 0 < p.2.val 0) :
    ∃ Φ : PartialDiffeomorph halfCollarModel W.model CuspHalfSpace W.Carrier (K + 1),
      p ∈ Φ.source ∧ Φ.source ⊆ cuspDomain ∧ EqOn e.toFun Φ Φ.source ∧
      Φ.source ⊆ halfCollarModel.interior CuspHalfSpace ∧ Φ.target ⊆ W.interior := by
  have heI : W.model.IsInteriorPoint (e.toFun p) := by
    apply (W.model.isInteriorPoint_iff_not_isBoundaryPoint (e.toFun p)).mpr
    intro hb
    have hez := (CuspEmbedding.boundary_preimage e (p := p) hp).mp hb
    exact hz.ne' hez
  exact DifferentialGeometry.Topology.Manifold.exists_finiteInteriorPatch (n := K + 1) (by omega)
    isOpen_cuspDomain e.contMDiffOn hp (cusp_isInteriorPoint_of_height_pos hz) heI
    (by simp) (e.immersion p hp)

theorem cusp_isInteriorPoint_iff_height_pos {p : CuspHalfSpace} :
    halfCollarModel.IsInteriorPoint p ↔ 0 < p.2.val 0 := by
  refine ⟨fun hp => ?_, cusp_isInteriorPoint_of_height_pos⟩
  change p ∈ halfCollarModel.interior CuspHalfSpace at hp
  rw [ModelWithCorners.interior_prod] at hp
  have hhalf := hp.2
  change extChartAt (𝓡∂ 1) p.2 p.2 ∈ interior (Set.range (𝓡∂ 1)) at hhalf
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at hhalf
  simpa using hhalf

theorem CuspEmbedding.isOpen_image_positive_cuspDomain {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    {X : Set W.Carrier} (e : CuspEmbedding W g K δ X) :
    IsOpen (e.toFun '' {p | p ∈ cuspDomain ∧ 0 < p.2.val 0}) := by
  let U : Set CuspHalfSpace := {p | p ∈ cuspDomain ∧ 0 < p.2.val 0}
  have hU : IsOpen U := by
    change IsOpen ((fun p : CuspHalfSpace => p.2.val 0) ⁻¹' Iio cuspDepth ∩
      (fun p : CuspHalfSpace => p.2.val 0) ⁻¹' Ioi 0)
    exact (isOpen_Iio.preimage (by fun_prop)).inter (isOpen_Ioi.preimage (by fun_prop))
  have hUint : U ⊆ halfCollarModel.interior CuspHalfSpace := by
    intro p hp
    exact cusp_isInteriorPoint_of_height_pos hp.2
  have hf : ContMDiffOn halfCollarModel W.model 1 e.toFun U := by
    refine (e.contMDiffOn.of_le ?_).mono ?_
    · exact_mod_cast Nat.le_add_left 1 K
    · intro p hp
      exact hp.1
  have hinj : InjOn e.toFun U := by
    intro p hp q hq hpq
    have hsub : (⟨p, hp.1⟩ : cuspDomain) = ⟨q, hq.1⟩ :=
      e.isEmbedding.injective (a₁ := ⟨p, hp.1⟩) (a₂ := ⟨q, hq.1⟩) hpq
    exact congrArg Subtype.val hsub
  have himm : ∀ p ∈ U, Function.Injective (mfderiv halfCollarModel W.model e.toFun p) :=
    fun p hp => e.immersion p hp.1
  have hint : ∀ p ∈ U, W.model.IsInteriorPoint (e.toFun p) := by
    intro p hp
    rw [W.model.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    exact hp.2.ne' ((e.boundary_preimage hp.1).mp hb)
  have hdim : Module.finrank ℝ
      ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Module.finrank_prod]
  exact DifferentialGeometry.Topology.Manifold.IsOpenMapOn.image_of_injective_immersion
    hU hUint hf hinj himm hdim

theorem CuspEmbedding.exists_finitePullbackPatch {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    {X : Set W.Carrier} (e : CuspEmbedding W g K δ X) {p : CuspHalfSpace}
    (hp : p ∈ cuspDomain) (hz : 0 < p.2.val 0) :
    ∃ Φ : PartialDiffeomorph halfCollarModel W.model CuspHalfSpace W.Carrier (K + 1),
      p ∈ Φ.source ∧ Φ.source ⊆ cuspDomain ∧ EqOn e.toFun Φ Φ.source ∧
      Φ.source ⊆ halfCollarModel.interior CuspHalfSpace ∧ Φ.target ⊆ W.interior ∧
      ∃ h : Bundle.ContMDiffRiemannianMetric halfCollarModel K
          ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
            EuclideanSpace ℝ (Fin 1))
          (TangentSpace halfCollarModel :
            (⟨Φ.source, Φ.open_source⟩ : TopologicalSpace.Opens CuspHalfSpace) → Type _),
        ∀ x v w, h.inner x v w = g.inner (e.toFun x)
          (mfderiv halfCollarModel W.model e.toFun (x : CuspHalfSpace) v)
          (mfderiv halfCollarModel W.model e.toFun (x : CuspHalfSpace) w) := by
  obtain ⟨Φ, hpΦ, hΦU, heq, hΦI, hΦT⟩ := e.exists_finiteInteriorPatch hp hz
  refine ⟨Φ, hpΦ, hΦU, heq, hΦI, hΦT,
    finitePatchPullbackMetric g Φ (m := K) le_rfl, ?_⟩
  intro x v w
  have heqx : e.toFun =ᶠ[nhds (x : CuspHalfSpace)] Φ :=
    Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds x.property) fun y hy => heq hy
  rw [finitePatchPullbackMetric_inner]
  have hdv : mfderiv halfCollarModel W.model e.toFun (x : CuspHalfSpace) v =
      mfderiv halfCollarModel W.model Φ (x : CuspHalfSpace) v :=
    congrArg (fun L : TangentSpace halfCollarModel (x : CuspHalfSpace) →L[ℝ]
      TangentSpace W.model (e.toFun x) => L v)
      (heqx.mfderiv_eq (I := halfCollarModel) (I' := W.model))
  have hdw : mfderiv halfCollarModel W.model e.toFun (x : CuspHalfSpace) w =
      mfderiv halfCollarModel W.model Φ (x : CuspHalfSpace) w :=
    congrArg (fun L : TangentSpace halfCollarModel (x : CuspHalfSpace) →L[ℝ]
      TangentSpace W.model (e.toFun x) => L w)
      (heqx.mfderiv_eq (I := halfCollarModel) (I' := W.model))
  exact (congrArg (fun y : W.Carrier => g.inner y
    (mfderiv halfCollarModel W.model Φ (x : CuspHalfSpace) v)
    (mfderiv halfCollarModel W.model Φ (x : CuspHalfSpace) w))
    heqx.self_of_nhds.symm).trans
    (congrArg₂ (fun a b : TangentSpace W.model (e.toFun x) =>
      g.inner (e.toFun x) a b) hdv.symm hdw.symm)

end DifferentialGeometry.Geometry.Collapse
