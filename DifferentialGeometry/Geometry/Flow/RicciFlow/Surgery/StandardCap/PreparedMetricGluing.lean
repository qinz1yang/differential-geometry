module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FiniteCapMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FiniteOldMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.PreparedCollarCorrespondence
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteRetainedPositiveMap
public import DifferentialGeometry.Geometry.Metric.FamilyGluing
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteFullWitnessMap
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.ThreeManifold.Surgery DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

abbrev PreparedMetricE3 := EuclideanSpace ℝ (Fin 3)
abbrev PreparedMetricCylinderModel := (𝓡 2).prod 𝓘(ℝ)
local instance preparedMetricStaticChartedSpace {B : ℝ} {hB : 0 < B} : ChartedSpace PreparedMetricE3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance preparedMetricStaticIsManifold {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB

def controlledInclusion {A B r : ℝ} (hA : 0 < A) (hAB : 2 * A < B) (hstatic : r ≤ B) :
    positiveCuttingCylinder r → openCylinder B :=
  Opens.inclusion (le_trans (positiveCuttingCylinder_subset_insertion hA hstatic)
    (insertionCylinder_le_original hAB))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph PreparedMetricCylinderModel I ∞ (f i))
variable (U : Opens M) (g : SmoothRiemannianMetric I U)
variable (R : Set (ConnectedComponents (cutCore f)))
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
local notation "PreparedMetricQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "PreparedMetricOld" => finiteRetainedInteriorOpens transitionEnd_pos hδ f hf hdisj R

section
variable (b : ι × Bool) (hb : cuttingSphereComponent hδ f hf hdisj b ∈ R)
variable (r : ℝ) (hfit : r ≤ cuttingCollarWidth (precision b.1))
variable {x₀ : U} {δ : ℝ} {k : ℕ} (d : normalizedDatum g x₀ δ k)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ} (w : CanonicalStaticInsertionWitness d A hA D m ε)
variable (hstatic : r ≤ δ⁻¹)
local notation "PreparedMetricPatch" => finiteCapRestrictedNeighborhood transitionEnd_pos hδ f hf hdisj b r

def oldOverlapPoint (q : PreparedMetricPatch)
    (hq : q.val ∈ finiteCoreInterior transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    PreparedMetricOld := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  exact ⟨q.val, finiteCapRestrictedNeighborhood_subset_retained transitionEnd_pos hδ f hf hdisj R b hb r q.property, hq⟩

private theorem positive_inner
    (hmap : ∀ q : positiveCuttingCylinder r,
      (d.oriented.controlledMap (controlledInclusion hA w.properties.cut_fit hstatic q)).val =
        (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b
          (q.val.1, ⟨q.val.2, q.property.1.le, q.property.2.trans_le hfit⟩)).val)
    :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
    ∀ (p : positiveCuttingCylinder r) (a c : TangentSpace PreparedMetricCylinderModel p),
      (finiteOldMetric I hdim transitionEnd_pos hδ f hf hdisj hs U g R hRet).inner
        (finiteRetainedPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs R b hb r hfit p)
        (mfderiv PreparedMetricCylinderModel (𝓡 3) (finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit) p a)
        (mfderiv PreparedMetricCylinderModel (𝓡 3) (finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit) p c) =
      (finiteCapWitnessMetric I hdim hδ f hf hdisj hs d w b r hfit hstatic).inner
        (finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit p)
        (mfderiv PreparedMetricCylinderModel (𝓡 3) (finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit) p a)
        (mfderiv PreparedMetricCylinderModel (𝓡 3) (finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit) p c) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
  dsimp only
  intro p a c
  let alpha := finiteRetainedPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs R b hb r hfit
  let beta := finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit
  let G := finiteRetainedInteriorOriginalMap transitionEnd_pos hδ f hf hdisj U R hRet
  let C := d.oriented.controlledMap
  let rho := controlledInclusion hA w.properties.cut_fit hstatic
  have ha : ContMDiff PreparedMetricCylinderModel (𝓡 3) ∞ alpha :=
    contMDiff_finiteRetainedPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs R b hb r hfit
  have hG : ContMDiff (𝓡 3) I ∞ G :=
    contMDiff_finiteRetainedInteriorOriginalMap transitionEnd_pos hδ f hf hdisj I hdim hs U R hRet
  have hC : ContMDiff PreparedMetricCylinderModel I ∞ C := d.oriented.controlledMap_smooth
  have hrho : ContMDiff PreparedMetricCylinderModel PreparedMetricCylinderModel ∞ rho := contMDiff_inclusion
    (le_trans (positiveCuttingCylinder_subset_insertion hA hstatic) (insertionCylinder_le_original w.properties.cut_fit))
  have he : G ∘ alpha = C ∘ rho := by
    funext p
    apply Subtype.ext
    exact (finiteRetainedPositiveMap_original_point I hdim transitionEnd_pos hδ f hf hdisj hs R b hb r hfit U hRet p).trans (hmap p).symm
  have hab : mfderiv PreparedMetricCylinderModel (𝓡 3) alpha p = mfderiv PreparedMetricCylinderModel (𝓡 3) beta p :=
    finiteRetainedPositiveMap_mfderiv I hdim transitionEnd_pos hδ f hf hdisj hs R b hb r hfit p
  have hl := mfderiv_comp p (hG.mdifferentiable (by simp) (alpha p)) (ha.mdifferentiable (by simp) p)
  have hr : mfderiv PreparedMetricCylinderModel I (C ∘ rho) p = mfderiv PreparedMetricCylinderModel I C (rho p) := by
    rw [mfderiv_comp p (hC.mdifferentiable (by simp) (rho p)) (hrho.mdifferentiable (by simp) p)]
    dsimp only [rho, controlledInclusion]
    rw [mfderiv_opens_incl]
    rfl
  have hd : (mfderiv (𝓡 3) I G (alpha p)).comp (mfderiv PreparedMetricCylinderModel (𝓡 3) beta p) =
      mfderiv PreparedMetricCylinderModel I C (rho p) := by
    have h := hl.symm.trans ((mfderiv_congr he).trans hr)
    rw [hab] at h
    exact h
  have hva := congrArg (fun D => D a) hd
  have hvc := congrArg (fun D => D c) hd
  have ht := finiteOldMetric_inner I hdim transitionEnd_pos hδ f hf hdisj hs U g R hRet
    (alpha p) (mfderiv PreparedMetricCylinderModel (𝓡 3) beta p a) (mfderiv PreparedMetricCylinderModel (𝓡 3) beta p c)
  refine ht.trans ?_
  change g.inner (G (alpha p))
    (mfderiv (𝓡 3) I G (alpha p) (mfderiv PreparedMetricCylinderModel (𝓡 3) beta p a))
    (mfderiv (𝓡 3) I G (alpha p) (mfderiv PreparedMetricCylinderModel (𝓡 3) beta p c)) = _
  have hp : G (alpha p) = C (rho p) := congrFun he p
  dsimp only [TangentSpace] at hva hvc ⊢
  erw [hva, hvc, hp]
  exact (finiteCapWitnessMetric_positive_inner I hdim hδ f hf hdisj hs d w b r hfit hstatic p a c).symm

theorem finiteMetricOverlap_inner
    (hmap : ∀ q : positiveCuttingCylinder r,
      (d.oriented.controlledMap (controlledInclusion hA w.properties.cut_fit hstatic q)).val =
        (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b
          (q.val.1, ⟨q.val.2, q.property.1.le, q.property.2.trans_le hfit⟩)).val)
    :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
    ∀ (q : PreparedMetricPatch)
      (hq : q.val ∈ finiteCoreInterior transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj)
      (v z : TangentSpace (𝓡 3) q),
    (finiteOldMetric I hdim transitionEnd_pos hδ f hf hdisj hs U g R hRet).inner
      (oldOverlapPoint I hdim hδ f hf hdisj R b hb r q hq) v z =
        (finiteCapWitnessMetric I hdim hδ f hf hdisj hs d w b r hfit hstatic).inner q v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
  dsimp only
  intro q hq v z
  let alpha := finiteRetainedPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs R b hb r hfit
  let beta := finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit
  have heq := positive_inner I hdim hδ f hf hdisj hs U g R hRet b hb r hfit d w hstatic hmap
  have hrange : range beta = {q : PreparedMetricPatch | q.val ∈ finiteCoreInterior transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj} :=
    range_finiteCapPositiveMap I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit
  have hq' : q ∈ range beta := hrange.symm ▸ hq
  obtain ⟨p, hp⟩ := hq'
  have hsurj := finiteCapPositiveMap_mfderiv_surjective I hdim transitionEnd_pos hδ f hf hdisj hs b r hfit p
  obtain ⟨a, ha'⟩ := hsurj v
  obtain ⟨c, hc'⟩ := hsurj z
  have halpha : alpha p = oldOverlapPoint I hdim hδ f hf hdisj R b hb r q hq :=
    Subtype.ext (congrArg (fun x : PreparedMetricPatch => x.val) hp)
  have ht := heq p a c
  dsimp only [beta] at hp
  dsimp only [alpha] at halpha
  dsimp only [TangentSpace] at ha' hc' ht ⊢
  erw [ha', hc', hp, halpha] at ht
  exact ht
end

section
variable (b : ι × Bool) (hb : cuttingSphereComponent hδ f hf hdisj b ∈ R)
variable (r : ℝ) (hfit : r ≤ cuttingCollarWidth (precision b.1))
variable {x₀ : U} {k₀ k : ℕ} {δ : ℝ}
variable (d₀ : normalizedDatum g x₀ (precision b.1) k₀)
variable (hOriginal : f b.1 = neckAmbientMap U d₀)
variable (hrec : δ⁻¹ + 1 ≤ (precision b.1)⁻¹)
variable (d : normalizedDatum g (d₀.offsetPoint (cuttingSign_sq b.2)) δ k)
variable (hmap : d.map = d₀.recenteringMap (cuttingSign_sq b.2) hrec) (hside : d.retainedSide = true)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ} (w : CanonicalStaticInsertionWitness d A hA D m ε)
variable (hstatic : r ≤ δ⁻¹)
local notation "PreparedMetricPatch" => finiteCapRestrictedNeighborhood transitionEnd_pos hδ f hf hdisj b r

include hOriginal hmap hside in
theorem finitePreparedMetricOverlap_inner :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
    ∀ (q : PreparedMetricPatch)
      (hq : q.val ∈ finiteCoreInterior transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj)
      (v z : TangentSpace (𝓡 3) q),
      (finiteOldMetric I hdim transitionEnd_pos hδ f hf hdisj hs U g R hRet).inner
        ⟨q.val, finiteCapRestrictedNeighborhood_subset_retained transitionEnd_pos hδ f hf hdisj R b hb r q.property, hq⟩ v z =
          (finiteCapWitnessMetric I hdim hδ f hf hdisj hs d w b r hfit hstatic).inner q v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I hdim transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold hdim transitionEnd_pos hδ f hf hdisj hs
  apply finiteMetricOverlap_inner I hdim hδ f hf hdisj hs U g R hRet b hb r hfit d w hstatic
  intro p
  have h := preparedDatum_positive_collar d₀ b.2 hrec d hmap hside hfit hstatic p
  have hv := congrArg (fun x : U => x.val) h
  refine hv.trans ?_
  change (neckAmbientMap U d₀) (cuttingCollarCylinderMap (hδ b.1) b.2
    (p.val.1, ⟨p.val.2, p.property.1.le, p.property.2.trans_le hfit⟩)) =
      f b.1 (cuttingCollarCylinderMap (hδ b.1) b.2
        (p.val.1, ⟨p.val.2, p.property.1.le, p.property.2.trans_le hfit⟩))
  rw [hOriginal]
end

section
variable (r : ι × Bool → ℝ) (hr : ∀ b, 0 < r b)
local notation "PreparedMetricRetained" => finiteCapRetained transitionEnd_pos hδ f hf hdisj R
local notation "PreparedMetricBoundary" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
local notation "PreparedMetricPatch" b => finiteCapRestrictedNeighborhood transitionEnd_pos hδ f hf hdisj b (r b)
variable (x₀ : ι → U) (order : ι → ℕ)
variable (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
variable (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
variable {δ' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℝ} {k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ}
variable (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (δ' b)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
variable (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, normalizedDatum g
  ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (δ' b) (k' b))
variable (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
variable (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).retainedSide = true)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, CanonicalStaticInsertionWitness (d b) A hA D m ε)
variable (hfit : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, r b.val ≤ cuttingCollarWidth (precision b.val.1))
variable (hstatic : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, r b.val ≤ (δ' b)⁻¹)

def gluingDomain (i : Option PreparedMetricBoundary) : Opens PreparedMetricQ := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  exact match i with
  | none => PreparedMetricOld
  | some b => PreparedMetricPatch b.val

omit [IsManifold I ∞ M] in
theorem gluingDomain_subset_retained (i : Option PreparedMetricBoundary) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    gluingDomain I hδ f hf hdisj R r i ≤ PreparedMetricRetained := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  cases i with
  | none => exact inf_le_left
  | some b => exact finiteCapRestrictedNeighborhood_subset_retained transitionEnd_pos hδ f hf hdisj R b.val b.property (r b.val)

include hr in
omit [IsManifold I ∞ M] in
theorem gluingDomain_cover :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    ∀ x : PreparedMetricRetained, ∃ i : Option PreparedMetricBoundary, x.val ∈ gluingDomain I hδ f hf hdisj R r i := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  dsimp only
  intro x
  have he := Set.ext_iff.mp (finiteCapRetained_restricted_cover transitionEnd_pos hδ f hf hdisj R r hr) x.val
  rcases he.mpr x.property with ho | hc
  · exact ⟨none, ho⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.mp hc
    exact ⟨some b, hb⟩

def localMetrics :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    ∀ i : Option PreparedMetricBoundary, SmoothRiemannianMetric (𝓡 3) (gluingDomain I hδ f hf hdisj R r i) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  dsimp only
  intro i
  cases i with
  | none => exact finiteOldMetric I Fact.out transitionEnd_pos hδ f hf hdisj hs U g R hRet
  | some b => exact finiteCapWitnessMetric I Fact.out hδ f hf hdisj hs (d b) (w b) b.val (r b.val) (hfit b) (hstatic b)

include hOriginal hmap hside in
theorem localMetrics_compatible :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    ∀ (i j : Option PreparedMetricBoundary) (x : PreparedMetricQ)
      (hi : x ∈ gluingDomain I hδ f hf hdisj R r i)
      (hj : x ∈ gluingDomain I hδ f hf hdisj R r j) (v z : TangentSpace (𝓡 3) x),
      (localMetrics I hδ f hf hdisj hs U g R hRet r x₀ order d₀ d w hfit hstatic i).inner ⟨x, hi⟩ v z =
        (localMetrics I hδ f hf hdisj hs U g R hRet r x₀ order d₀ d w hfit hstatic j).inner ⟨x, hj⟩ v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  dsimp only
  have hOverlap (b : PreparedMetricBoundary) :=
    finitePreparedMetricOverlap_inner I Fact.out hδ f hf hdisj hs U g R hRet
      b.val b.property (r b.val) (hfit b) (d₀ b.val.1) (hOriginal b.val.1)
      (hrec b) (d b) (hmap b) (hside b) (w b) (hstatic b)
  rintro (_ | b) (_ | c) x hi hj v z
  · rfl
  · exact hOverlap c ⟨x, hj⟩ hi.2 v z
  · exact (hOverlap b ⟨x, hi⟩ hj.2 v z).symm
  · by_cases he : b = c
    · subst c
      rfl
    · have hbc : b.val ≠ c.val := fun he' => he (Subtype.ext he')
      exact (Set.disjoint_left.mp (pairwise_disjoint_finiteCapRestrictedNeighborhoods
        transitionEnd_pos hδ f hf hdisj r hbc) hi hj).elim

def finiteGluedMetric :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    SmoothRiemannianMetric (𝓡 3) PreparedMetricRetained := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space PreparedMetricQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  exact glueMetricFamilyOn (gluingDomain I hδ f hf hdisj R r)
    (localMetrics I hδ f hf hdisj hs U g R hRet r x₀ order d₀ d w hfit hstatic)
    PreparedMetricRetained (gluingDomain_subset_retained I hδ f hf hdisj R r)
    (gluingDomain_cover I hδ f hf hdisj R r hr)
    (localMetrics_compatible I hδ f hf hdisj hs U g R hRet r x₀ order d₀ hOriginal hrec d hmap hside w hfit hstatic)

theorem finiteGluedMetric_inner_old :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    ∀ (q : PreparedMetricOld) (v z : TangentSpace (𝓡 3) q),
      (finiteGluedMetric I hδ f hf hdisj hs U g R hRet r hr x₀ order d₀ hOriginal hrec d hmap hside w hfit hstatic).inner
        (Opens.inclusion inf_le_left q) v z =
          (finiteOldMetric I Fact.out transitionEnd_pos hδ f hf hdisj hs U g R hRet).inner q v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space PreparedMetricQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  dsimp only
  intro q v z
  exact glueMetricFamilyOn_inner (gluingDomain I hδ f hf hdisj R r)
    (localMetrics I hδ f hf hdisj hs U g R hRet r x₀ order d₀ d w hfit hstatic)
    PreparedMetricRetained (gluingDomain_subset_retained I hδ f hf hdisj R r)
    (gluingDomain_cover I hδ f hf hdisj R r hr)
    (localMetrics_compatible I hδ f hf hdisj hs U g R hRet r x₀ order d₀ hOriginal hrec d hmap hside w hfit hstatic) none q v z

theorem finiteGluedMetric_inner_cap (b : PreparedMetricBoundary) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    ∀ (q : PreparedMetricPatch b.val) (v z : TangentSpace (𝓡 3) q),
      (finiteGluedMetric I hδ f hf hdisj hs U g R hRet r hr x₀ order d₀ hOriginal hrec d hmap hside w hfit hstatic).inner
        (Opens.inclusion (finiteCapRestrictedNeighborhood_subset_retained transitionEnd_pos
          hδ f hf hdisj R b.val b.property (r b.val)) q) v z =
            (finiteCapWitnessMetric I Fact.out hδ f hf hdisj hs (d b) (w b) b.val (r b.val) (hfit b) (hstatic b)).inner q v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space PreparedMetricQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  dsimp only
  intro q v z
  exact glueMetricFamilyOn_inner (gluingDomain I hδ f hf hdisj R r)
    (localMetrics I hδ f hf hdisj hs U g R hRet r x₀ order d₀ d w hfit hstatic)
    PreparedMetricRetained (gluingDomain_subset_retained I hδ f hf hdisj R r)
    (gluingDomain_cover I hδ f hf hdisj R r hr)
    (localMetrics_compatible I hδ f hf hdisj hs U g R hRet r x₀ order d₀ hOriginal hrec d hmap hside w hfit hstatic) (some b) q v z

theorem finiteGluedMetric_original_inner (p : coreInteriorDomain f)
    (hp : (⟨p.val, interior_subset p.property⟩ : cutCore f) ∈ retainedCore f R)
    (v z : TangentSpace I p) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    (finiteGluedMetric I hδ f hf hdisj hs U g R hRet r hr x₀ order d₀ hOriginal hrec d hmap hside w hfit hstatic).inner
      (Opens.inclusion inf_le_left (finiteRetainedInteriorImage transitionEnd_pos hδ f hf hdisj R p hp))
      (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p v)
      (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p z) =
        g.inner ⟨p.val, hRet hp⟩ v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace PreparedMetricE3 PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  exact (finiteGluedMetric_inner_old I hδ f hf hdisj hs U g R hRet r hr x₀ order d₀ hOriginal hrec d hmap hside w hfit hstatic
    (finiteRetainedInteriorImage transitionEnd_pos hδ f hf hdisj R p hp)
    (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p v)
    (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p z)).trans
      (finiteOldMetric_original_inner I Fact.out transitionEnd_pos hδ f hf hdisj hs U g R hRet p hp v z)

end

section
variable (c : ℝ) (hc : 4 ≤ c)
local notation "PreparedMetricRetained" => finiteCapRetained transitionEnd_pos hδ f hf hdisj R
local notation "PreparedMetricBoundary" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
variable (x₀ : ι → U) (order : ι → ℕ)
variable (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
variable (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
variable {k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ}
variable (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
variable (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, normalizedDatum g
  ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
variable (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
variable (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).retainedSide = true)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, CanonicalStaticInsertionWitness (d b) A hA D m ε)

def finiteFullPreparedMetric :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    SmoothRiemannianMetric (𝓡 3) PreparedMetricRetained := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  exact finiteGluedMetric I hδ f hf hdisj hs U g R hRet
    (fun b => (c * precision b.1)⁻¹) (fun b => (preparedFullCapWidth_bounds c (precision b.1) hc (hδ b.1)).1)
    x₀ order d₀ hOriginal hrec d hmap hside w
    (fun b => (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le) (fun _ => le_rfl)

theorem finiteFullPreparedMetric_witness_inner (b : PreparedMetricBoundary) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    ∀ (q : InsertionQuotient (inv_pos.mpr (d b).precision_pos)) (v z : TangentSpace (𝓡 3) q),
      (finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w).inner
        (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b q)
        (mfderiv (𝓡 3) (𝓡 3) (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b) q v)
        (mfderiv (𝓡 3) (𝓡 3) (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b) q z) =
          (w b).data.outMetric.inner q v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space PreparedMetricQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  dsimp only
  intro q v z
  rw [finiteFullWitnessMap_mfderiv]
  let F := finiteCapFullInsertionDiffeomorph I Fact.out transitionEnd_pos hδ f hf hdisj hs b.val (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le (inv_pos.mpr (d b).precision_pos)
  exact (finiteGluedMetric_inner_cap I hδ f hf hdisj hs U g R hRet
    (fun b => (c * precision b.1)⁻¹) (fun b => (preparedFullCapWidth_bounds c (precision b.1) hc (hδ b.1)).1)
    x₀ order d₀ hOriginal hrec d hmap hside w
    (fun b => (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le) (fun _ => le_rfl) b (F.symm q)
    (mfderiv (𝓡 3) (𝓡 3) F.symm q v) (mfderiv (𝓡 3) (𝓡 3) F.symm q z)).trans
      (finiteCapFullWitnessMetric_inverse_inner I Fact.out hδ f hf hdisj hs (d b) (w b) b.val
        (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le q v z)

theorem finiteFullPreparedMetric_original_inner (p : coreInteriorDomain f)
    (hp : (⟨p.val, interior_subset p.property⟩ : cutCore f) ∈ retainedCore f R)
    (v z : TangentSpace I p) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    (finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w).inner
      (Opens.inclusion inf_le_left (finiteRetainedInteriorImage transitionEnd_pos hδ f hf hdisj R p hp))
      (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p v)
      (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p z) =
        g.inner ⟨p.val, hRet hp⟩ v z := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) PreparedMetricQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ PreparedMetricQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  exact finiteGluedMetric_original_inner I hδ f hf hdisj hs U g R hRet
    (fun b => (c * precision b.1)⁻¹) (fun b => (preparedFullCapWidth_bounds c (precision b.1) hc (hδ b.1)).1)
    x₀ order d₀ hOriginal hrec d hmap hside w
    (fun b => (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le) (fun _ => le_rfl) p hp v z
end
end DifferentialGeometry.RicciFlow.Surgery.StandardCap
