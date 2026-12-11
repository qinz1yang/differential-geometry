module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapLocalInsertion
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapFullInsertion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticOpenRetained
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapPositiveOverlap
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.ThreeManifold.Surgery DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

abbrev FiniteCapE3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCapCylinderModel := (𝓡 2).prod 𝓘(ℝ)
local instance finiteCapStaticChartedSpace {B : ℝ} {hB : 0 < B} : ChartedSpace FiniteCapE3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance finiteCapStaticIsManifold {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB

private theorem pullbackCross_inverse_inner {P S : Type*}
    [TopologicalSpace P] [ChartedSpace FiniteCapE3 P] [IsManifold (𝓡 3) ∞ P] [T2Space P]
    [TopologicalSpace S] [ChartedSpace FiniteCapE3 S] [IsManifold (𝓡 3) ∞ S]
    (g : SmoothRiemannianMetric (𝓡 3) S) (D : P ≃ₘ⟮𝓡 3, 𝓡 3⟯ S)
    (q : S) (v z : TangentSpace (𝓡 3) q) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g D).inner (D.symm q)
      (mfderiv (𝓡 3) (𝓡 3) D.symm q v) (mfderiv (𝓡 3) (𝓡 3) D.symm q z) = g.inner q v z := by
  have he : (D : P → S) ∘ D.symm = id :=
    funext D.apply_symm_apply
  have hcomp := mfderiv_comp q (D.contMDiff.mdifferentiable (by simp) (D.symm q))
    (D.symm.contMDiff.mdifferentiable (by simp) q)
  have hd : (mfderiv (𝓡 3) (𝓡 3) D (D.symm q)).comp (mfderiv (𝓡 3) (𝓡 3) D.symm q) =
      ContinuousLinearMap.id ℝ FiniteCapE3 :=
    hcomp.symm.trans ((mfderiv_congr he).trans (by rw [mfderiv_id]; rfl))
  have hv := congrArg (fun F => F v) hd
  have hz := congrArg (fun F => F z) hd
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  change g.inner (D (D.symm q))
    (mfderiv (𝓡 3) (𝓡 3) D (D.symm q) (mfderiv (𝓡 3) (𝓡 3) D.symm q v))
    (mfderiv (𝓡 3) (𝓡 3) D (D.symm q) (mfderiv (𝓡 3) (𝓡 3) D.symm q z)) = _
  dsimp only [TangentSpace] at hv hz ⊢
  erw [hv, hz, D.apply_symm_apply]
  rfl

theorem positiveCuttingCylinder_subset_insertion {A B r : ℝ} (hA : 0 < A) (hstatic : r ≤ B) :
    positiveCuttingCylinder r ≤ insertionCylinder A B := by
  intro q hq
  change 0 < q.2 ∧ q.2 < r at hq
  change -2 * A < q.2 ∧ q.2 < B
  exact ⟨by linarith [hq.1], hq.2.trans_le hstatic⟩

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph FiniteCapCylinderModel I ∞ (f i))
variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable [Fact (Module.finrank ℝ F = 3)] [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
variable [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
variable {g : SmoothRiemannianMetric J N} {x₀ : N} {δ : ℝ} {k : ℕ}
variable (d : normalizedDatum g x₀ δ k) {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : CanonicalStaticInsertionWitness d A hA D m ε)
variable (b : ι × Bool) (r : ℝ) (hfit : r ≤ cuttingCollarWidth (precision b.1)) (hstatic : r ≤ δ⁻¹)
local notation "FiniteCapQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "FiniteCapPatch" => finiteCapRestrictedNeighborhood transitionEnd_pos hδ f hf hdisj b r


def finiteCapWitnessMetric :
    let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ FiniteCapQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
    SmoothRiemannianMetric (𝓡 3) FiniteCapPatch := by
  let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ FiniteCapQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
  let : T2Space FiniteCapQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  exact pullbackMetricOfInjectiveLocalDiffeomorph w.data.outMetric
    (finiteCapInsertionMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit (inv_pos.mpr d.precision_pos) hstatic)
    (isLocalDiffeomorph_finiteCapInsertionMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit (inv_pos.mpr d.precision_pos) hstatic)
    (injective_finiteCapInsertionMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit (inv_pos.mpr d.precision_pos) hstatic)

theorem finiteCapWitnessMetric_inner :
    let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ FiniteCapQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
    ∀ (q : FiniteCapPatch) (v z : TangentSpace (𝓡 3) q),
      (finiteCapWitnessMetric I hdim hδ f hf hdisj hs d w b r hfit hstatic).inner q v z =
        w.data.outMetric.inner
          (finiteCapInsertionMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit (inv_pos.mpr d.precision_pos) hstatic q)
          (mfderiv (𝓡 3) (𝓡 3)
            (finiteCapInsertionMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit (inv_pos.mpr d.precision_pos) hstatic) q v)
          (mfderiv (𝓡 3) (𝓡 3)
            (finiteCapInsertionMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit (inv_pos.mpr d.precision_pos) hstatic) q z) := by
  let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ FiniteCapQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
  let : T2Space FiniteCapQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  dsimp only
  intro q v z
  exact pullbackMetricOfInjectiveLocalDiffeomorph_inner w.data.outMetric _ _ _ q v z

theorem finiteCapWitnessMap_cap (hr : 0 < r) (x : {v : FiniteCapE3 // ‖v‖ ≤ transitionEnd}) :
    let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
    finiteCapInsertionMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit (inv_pos.mpr d.precision_pos) hstatic
      ⟨finiteCapInclusion transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩,
        finiteCapInclusion_mem_restrictedNeighborhood transitionEnd_pos hδ f hf hdisj b hr x⟩ =
          w.data.capInclusion x := by
  let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
  exact (finiteCapInsertionMap_cap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit
    (inv_pos.mpr d.precision_pos) hstatic hr x).trans (congrFun w.properties.capInclusion_eq x).symm

theorem finiteCapWitnessMap_collar
    (q : Metric.sphere (0 : FiniteCapE3) 1 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) (hq : q.2.val < r) :
    let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
    finiteCapInsertionMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit (inv_pos.mpr d.precision_pos) hstatic
      ⟨finiteCoreInclusion transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj
        (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q),
        (finiteCapRestrictedNeighborhood_collar_iff transitionEnd_pos hδ f hf hdisj b r q).mpr hq⟩ =
          w.data.retainedInclusion (q.1, ⟨q.2.val, q.2.property.1, hq.trans_le hstatic⟩) := by
  let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
  exact (finiteCapInsertionMap_collar I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit
    (inv_pos.mpr d.precision_pos) hstatic q hq).trans (congrFun w.properties.retainedInclusion_eq _).symm
end

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph FiniteCapCylinderModel I ∞ (f i))
variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable [Fact (Module.finrank ℝ F = 3)] [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
variable [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
variable {g : SmoothRiemannianMetric J N} {x₀ : N} {δ : ℝ} {k : ℕ}
variable (d : normalizedDatum g x₀ δ k) {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : CanonicalStaticInsertionWitness d A hA D m ε)
variable (b : ι × Bool) (hfit : δ⁻¹ ≤ cuttingCollarWidth (precision b.1))
local notation "FiniteCapQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "FullMetricPatch" => finiteCapRestrictedNeighborhood transitionEnd_pos hδ f hf hdisj b δ⁻¹


theorem finiteCapFullWitnessMetric_eq :
    let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ FiniteCapQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
    let : T2Space FiniteCapQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    finiteCapWitnessMetric I hdim hδ f hf hdisj hs d w b δ⁻¹ hfit le_rfl =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross w.data.outMetric (finiteCapFullInsertionDiffeomorph I hdim transitionEnd_pos hδ f hf hdisj hs b hfit (inv_pos.mpr d.precision_pos)) := by
  let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ FiniteCapQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
  let : T2Space FiniteCapQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  apply SmoothRiemannianMetric.ext_inner
  intro q v z
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  exact finiteCapWitnessMetric_inner I hdim hδ f hf hdisj hs d w b δ⁻¹ hfit le_rfl q v z

theorem finiteCapFullWitnessMetric_inverse_inner :
    let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ FiniteCapQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
    let : T2Space FiniteCapQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let D := finiteCapFullInsertionDiffeomorph I hdim transitionEnd_pos hδ f hf hdisj hs b hfit (inv_pos.mpr d.precision_pos)
    ∀ (q : InsertionQuotient (inv_pos.mpr d.precision_pos)) (v z : TangentSpace (𝓡 3) q),
      (finiteCapWitnessMetric I hdim hδ f hf hdisj hs d w b δ⁻¹ hfit le_rfl).inner (D.symm q)
        (mfderiv (𝓡 3) (𝓡 3) D.symm q v) (mfderiv (𝓡 3) (𝓡 3) D.symm q z) =
          w.data.outMetric.inner q v z := by
  let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ FiniteCapQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
  let : T2Space FiniteCapQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let D := finiteCapFullInsertionDiffeomorph I hdim transitionEnd_pos hδ f hf hdisj hs b hfit (inv_pos.mpr d.precision_pos)
  dsimp only
  intro q v z
  rw [finiteCapFullWitnessMetric_eq]
  exact pullbackCross_inverse_inner w.data.outMetric D q v z

end

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph FiniteCapCylinderModel I ∞ (f i))
variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable [Fact (Module.finrank ℝ F = 3)] [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
variable [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
variable {g : SmoothRiemannianMetric J N} {x₀ : N} {δ : ℝ} {k : ℕ}
variable (d : normalizedDatum g x₀ δ k) {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : CanonicalStaticInsertionWitness d A hA D m ε)
variable (b : ι × Bool) (r : ℝ) (hfit : r ≤ cuttingCollarWidth (precision b.1)) (hstatic : r ≤ δ⁻¹)
local notation "FiniteCapQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "FiniteCapPatch" => finiteCapRestrictedNeighborhood transitionEnd_pos hδ f hf hdisj b r


theorem finiteCapPositiveMap_toStatic (q : positiveCuttingCylinder r) :
    let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
    finiteCapInsertionMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit (inv_pos.mpr d.precision_pos) hstatic
      (finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit q) =
        insertionQuotientCollarMap hA w.properties.cut_fit (inv_pos.mpr d.precision_pos)
          (Opens.inclusion (positiveCuttingCylinder_subset_insertion hA hstatic) q) := by
  let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
  let c : Metric.sphere (0 : FiniteCapE3) 1 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)) := (q.val.1, ⟨q.val.2, q.property.1.le, q.property.2.trans_le hfit⟩)
  have hc : finiteCoreInclusion transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj
      (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b c) ∈ FiniteCapPatch :=
    (finiteCapRestrictedNeighborhood_collar_iff transitionEnd_pos hδ f hf hdisj b r c).mpr q.property.2
  have hp : finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit q =
      ⟨finiteCoreInclusion transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj
        (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b c), hc⟩ :=
    Subtype.ext (finiteCapPositiveMap_original I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit q)
  exact (congrArg (finiteCapInsertionMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit
    (inv_pos.mpr d.precision_pos) hstatic) hp).trans
    ((finiteCapInsertionMap_collar I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit
      (inv_pos.mpr d.precision_pos) hstatic c q.property.2).trans
        (insertionQuotientCollarMap_retained hA w.properties.cut_fit (inv_pos.mpr d.precision_pos)
          (Opens.inclusion (positiveCuttingCylinder_subset_insertion hA hstatic) q) q.property.1.le).symm)

theorem finiteCapWitnessMetric_positive_inner :
    let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ FiniteCapQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
    ∀ (q : positiveCuttingCylinder r) (v z : TangentSpace FiniteCapCylinderModel q),
      (finiteCapWitnessMetric I hdim hδ f hf hdisj hs d w b r hfit hstatic).inner
        (finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit q)
        (mfderiv FiniteCapCylinderModel (𝓡 3) (finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit) q v)
        (mfderiv FiniteCapCylinderModel (𝓡 3) (finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit) q z) =
      g.inner (d.oriented.controlledMap
        (Opens.inclusion (insertionCylinder_le_original w.properties.cut_fit)
          (Opens.inclusion (positiveCuttingCylinder_subset_insertion hA hstatic) q)))
        (mfderiv FiniteCapCylinderModel J d.oriented.controlledMap
          (Opens.inclusion (insertionCylinder_le_original w.properties.cut_fit)
            (Opens.inclusion (positiveCuttingCylinder_subset_insertion hA hstatic) q)) v)
        (mfderiv FiniteCapCylinderModel J d.oriented.controlledMap
          (Opens.inclusion (insertionCylinder_le_original w.properties.cut_fit)
            (Opens.inclusion (positiveCuttingCylinder_subset_insertion hA hstatic) q)) z) := by
  let : ChartedSpace FiniteCapE3 FiniteCapQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ FiniteCapQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
  let beta := finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit
  let F := finiteCapInsertionMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit (inv_pos.mpr d.precision_pos) hstatic
  let C := insertionQuotientCollarMap hA w.properties.cut_fit (inv_pos.mpr d.precision_pos)
  let i := Opens.inclusion (positiveCuttingCylinder_subset_insertion hA hstatic)
  have hb : ContMDiff FiniteCapCylinderModel (𝓡 3) ∞ beta := contMDiff_finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit
  have hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F := contMDiff_finiteCapInsertionMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit (inv_pos.mpr d.precision_pos) hstatic
  have hC : ContMDiff FiniteCapCylinderModel (𝓡 3) ∞ C := contMDiff_insertionQuotientCollarMap hA w.properties.cut_fit (inv_pos.mpr d.precision_pos)
  have hi : ContMDiff FiniteCapCylinderModel FiniteCapCylinderModel ∞ i := contMDiff_inclusion (positiveCuttingCylinder_subset_insertion hA hstatic)
  have he : F ∘ beta = C ∘ i := funext (finiteCapPositiveMap_toStatic I hdim hδ f hf hdisj hs d w b r hfit hstatic)
  dsimp only
  intro q v z
  have hd : (mfderiv (𝓡 3) (𝓡 3) F (beta q)).comp (mfderiv FiniteCapCylinderModel (𝓡 3) beta q) =
      mfderiv FiniteCapCylinderModel (𝓡 3) C (i q) := by
    have hl := mfderiv_comp q (hF.mdifferentiable (by simp) (beta q)) (hb.mdifferentiable (by simp) q)
    have hr : mfderiv FiniteCapCylinderModel (𝓡 3) (C ∘ i) q = mfderiv FiniteCapCylinderModel (𝓡 3) C (i q) := by
      rw [mfderiv_comp q (hC.mdifferentiable (by simp) (i q)) (hi.mdifferentiable (by simp) q), mfderiv_opens_incl]
      rfl
    exact hl.symm.trans ((mfderiv_congr he).trans hr)
  have hv := congrArg (fun D => D v) hd
  have hz := congrArg (fun D => D z) hd
  have ht := finiteCapWitnessMetric_inner I hdim hδ f hf hdisj hs d w b r hfit hstatic
    (beta q) (mfderiv FiniteCapCylinderModel (𝓡 3) beta q v) (mfderiv FiniteCapCylinderModel (𝓡 3) beta q z)
  refine ht.trans ?_
  change w.data.outMetric.inner (F (beta q))
    (mfderiv (𝓡 3) (𝓡 3) F (beta q) (mfderiv FiniteCapCylinderModel (𝓡 3) beta q v))
    (mfderiv (𝓡 3) (𝓡 3) F (beta q) (mfderiv FiniteCapCylinderModel (𝓡 3) beta q z)) = _
  have hpoint : F (beta q) = C (i q) := congrFun he q
  dsimp only [TangentSpace] at hv hz ⊢
  erw [hv, hz, hpoint]
  exact staticWitness_openRetained d w (i q) q.property.1.le v z
end
end DifferentialGeometry.RicciFlow.Surgery.StandardCap
