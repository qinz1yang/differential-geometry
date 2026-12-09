module

public import DifferentialGeometry.Geometry.Collapse.CuspEmbeddingOpenImage
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.InverseRegularity
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.FiniteJetRealization

@[expose] public section

set_option autoImplicit false

noncomputable section

section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {δ : ℝ} {X : Set W.Carrier}

theorem CuspEmbedding.isInvertible_mfderiv
    (e : CuspEmbedding W g K δ X) {p : CuspHalfSpace} (hp : p ∈ cuspDomain) :
    (mfderiv halfCollarModel W.model e.toFun p).IsInvertible := by
  let A := mfderiv halfCollarModel W.model e.toFun p
  have hdim : Module.finrank ℝ (TangentSpace halfCollarModel p) =
      Module.finrank ℝ (TangentSpace W.model (e.toFun p)) := by
    change Module.finrank ℝ
      ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
    simp
  let L := (A.toLinearMap.linearEquivOfInjective (e.immersion p hp) hdim).toContinuousLinearEquiv
  exact ⟨L, rfl⟩

def CuspEmbedding.toPartialDiffeomorph
    (e : CuspEmbedding W g K δ X) :
    PartialDiffeomorph halfCollarModel W.model CuspHalfSpace W.Carrier (K + 1) := by
  have hinj : InjOn e.toFun cuspDomain := by
    intro p hp q hq hpq
    exact congrArg Subtype.val (e.isEmbedding.injective
      (show (fun z : cuspDomain => e.toFun z) ⟨p, hp⟩ =
        (fun z : cuspDomain => e.toFun z) ⟨q, hq⟩ from hpq))
  have hopen : _root_.Topology.IsOpenEmbedding (cuspDomain.domRestrict e.toFun) :=
    ⟨e.isEmbedding, by simpa only [range_domRestrict] using e.isOpen_image_openness⟩
  have hdomain : IsOpen cuspDomain :=
    isOpen_lt (by fun_prop) continuous_const
  let d := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hinj.toPartialEquiv e.toFun cuspDomain) e.contMDiffOn.continuousOn
    hopen.isOpenMap hdomain
  exact DifferentialGeometry.Topology.OpenPartialHomeomorph.toPartialDiffeomorphOfIsInvertibleMFDeriv
    (K + 1) (by omega) d e.contMDiffOn (fun _ hp => e.isInvertible_mfderiv hp)

@[simp] theorem CuspEmbedding.toPartialDiffeomorph_source
    (e : CuspEmbedding W g K δ X) : e.toPartialDiffeomorph.source = cuspDomain := rfl

@[simp] theorem CuspEmbedding.toPartialDiffeomorph_target
    (e : CuspEmbedding W g K δ X) :
    e.toPartialDiffeomorph.target = e.toFun '' cuspDomain := rfl

@[simp] theorem CuspEmbedding.coe_toPartialDiffeomorph
    (e : CuspEmbedding W g K δ X) :
    (e.toPartialDiffeomorph : CuspHalfSpace → W.Carrier) = e.toFun := rfl

end DifferentialGeometry.Geometry.Collapse

end

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {δ : ℝ} {X : Set W.Carrier}

theorem CuspEmbedding.exists_partialDiffeomorph_eq_finiteJet
    (e : CuspEmbedding W g K δ X) {p : CuspHalfSpace}
    (hp : p ∈ cuspDomain) (hpos : 0 < p.2.val 0) :
    ∃ Φ : PartialDiffeomorph halfCollarModel W.model CuspHalfSpace W.Carrier ∞,
      p ∈ Φ.source ∧ Φ.source ⊆ cuspDomain ∧
      Φ.target ⊆ e.toFun '' cuspDomain ∧
      Φ p = e.toFun p ∧
      mfderiv halfCollarModel W.model Φ p = mfderiv halfCollarModel W.model e.toFun p ∧
      ∀ k ≤ K + 1,
        iteratedFDeriv ℝ k
            (extChartAt W.model (e.toFun p) ∘ Φ ∘ (extChartAt halfCollarModel p).symm)
            (extChartAt halfCollarModel p p) =
          iteratedFDeriv ℝ k
            (extChartAt W.model (e.toFun p) ∘ e.toFun ∘ (extChartAt halfCollarModel p).symm)
            (extChartAt halfCollarModel p p) := by
  have hpint : halfCollarModel.IsInteriorPoint p := by
    change p ∈ (torusModel.prod (𝓡∂ 1)).interior (Topology.Torus × EuclideanHalfSpace 1)
    rw [ModelWithCorners.interior_prod]
    refine ⟨BoundarylessManifold.isInteriorPoint, ?_⟩
    change (𝓡∂ 1).IsInteriorPoint p.2
    simpa only [ModelWithCorners.IsInteriorPoint, extChartAt_self_apply,
      interior_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq,
      modelWithCornersEuclideanHalfSpace_apply] using hpos
  have hfpint : W.model.IsInteriorPoint (e.toFun p) := by
    rw [W.model.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    exact (ne_of_gt hpos) ((e.boundary_preimage hp).mp hb)
  have hdomain : IsOpen cuspDomain :=
    isOpen_lt (by fun_prop) continuous_const
  exact DifferentialGeometry.Manifold.exists_partialDiffeomorph_eq_finiteJet
    (e.contMDiffOn.contMDiffAt (hdomain.mem_nhds hp)) (by change 1 ≤ K + 1; omega)
    (e.isInvertible_mfderiv hp) hpint hfpint hdomain hp
    e.isOpen_image_openness ⟨p, hp, rfl⟩

end DifferentialGeometry.Geometry.Collapse
