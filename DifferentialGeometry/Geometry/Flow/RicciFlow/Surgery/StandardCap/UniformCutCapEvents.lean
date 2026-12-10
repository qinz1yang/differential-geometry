module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricCutCapEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricConclusions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.PreparedMetricGluing
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSmoothManifold
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSelectedManifolds
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.OrientedFiniteCutCapGeometry
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricConclusions
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.ThreeManifold.Surgery DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap
universe u v w z
local instance uniformCutCapStaticChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace StaticWitness.E3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance uniformCutCapStaticIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB

theorem exists_uniform_finite_full_metric :
    ∃ (c : ℝ) (hc : 4 ≤ c), ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧
      ∀ {E : Type u} {H : Type v} {M : Type w}
        [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
      ∀ (U : Opens M) (g : SmoothRiemannianMetric I U)
        {ι : Type z} [Finite ι] (precision : ι → ℝ) (hδ : ∀ i, 0 < precision i),
        (∀ i, precision i ≤ δ₀) → ∀ (x₀ : ι → U)
        (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (m + 6)),
      let f := fun i => neckAmbientMap U (d₀ i)
      let hf := fun i => isOpenEmbedding_neckAmbientMap U (d₀ i)
      let hs := fun i => DifferentialGeometry.Topology.ThreeManifold.Surgery.isLocalDiffeomorph_neckAmbientMap U (d₀ i)
      ∀ (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
        (R : Set (ConnectedComponents (cutCore f)))
        (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U),
      let B := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
      let Q := FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj
      let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
      let : ChartedSpace StaticWitness.E3 Q := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
      let : IsManifold (𝓡 3) ∞ Q := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
      ∃ hrec : ∀ b : B, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹,
        ∃ d : ∀ b : B, normalizedDatum g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
          (c * precision b.val.1) (m + 4),
        ∃ hmap : ∀ b : B, (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b),
        ∃ hside : ∀ b : B, (d b).retainedSide = true,
        ∃ w : ∀ b : B, CanonicalStaticInsertionWitness (d b) A hA D m ε,
          (∀ b : B, |metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) /
            metricScalarAt g (x₀ b.val.1) - 1| ≤ c * precision b.val.1) ∧
          (∀ b : B, DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticInsertionAdditionalProperties C (w b)) ∧
        ∃ gRet : SmoothRiemannianMetric (𝓡 3) (finiteCapRetained transitionEnd_pos hδ f hf hdisj R),
          gRet = finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc
            x₀ (fun _ => m + 6) d₀ (fun _ => rfl) hrec d hmap hside w ∧
          (∀ (b : B) (q : InsertionQuotient (inv_pos.mpr (d b).precision_pos))
            (v t : TangentSpace (𝓡 3) q),
            gRet.inner (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b q)
              (mfderiv (𝓡 3) (𝓡 3) (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b) q v)
              (mfderiv (𝓡 3) (𝓡 3) (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b) q t) =
                (w b).data.outMetric.inner q v t) ∧
          (∀ (p : coreInteriorDomain f)
            (hp : (⟨p.val, interior_subset p.property⟩ : cutCore f) ∈ retainedCore f R)
            (v t : TangentSpace I p),
            gRet.inner (Opens.inclusion inf_le_left (finiteRetainedInteriorImage transitionEnd_pos hδ f hf hdisj R p hp))
              (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p v)
              (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p t) =
                g.inner ⟨p.val, hRet hp⟩ v t) ∧
          (∀ b : B, Injective (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b) ∧
            IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b)) ∧
          Pairwise (fun b d : B => Disjoint
            (range (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b))
            (range (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc d))) := by
  obtain ⟨c, hc, C, hC, A, hA, hsmall, hmod⟩ := exists_uniform_prepared_collar_correspondence.{u, v, w}
  refine ⟨c, hc, C, hC, A, hA, hsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δ₀, hδ₀, hquarter, hprep⟩ := hmod D hD m ε hε
  refine ⟨δ₀, hδ₀, hquarter, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ U g ι _ precision hδ hle x₀ d₀
  dsimp only
  intro hdisj R hRet
  let f := fun i => neckAmbientMap U (d₀ i)
  let hf := fun i => isOpenEmbedding_neckAmbientMap U (d₀ i)
  let hs := fun i => DifferentialGeometry.Topology.ThreeManifold.Surgery.isLocalDiffeomorph_neckAmbientMap U (d₀ i)
  let B := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
  let Q := FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace StaticWitness.E3 Q := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ Q := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  have hp (b : B) := hprep (precision b.val.1) (hδ b.val.1) (hle b.val.1) g (x₀ b.val.1) (d₀ b.val.1) b.val.2
  choose hrec d hmap hside hratio w hw hcorr using hp
  refine ⟨hrec, d, hmap, hside, w, hratio, hw,
    finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc
      x₀ (fun _ => m + 6) d₀ (fun _ => rfl) hrec d hmap hside w, rfl, ?_, ?_, ?_, ?_⟩
  · exact finiteFullPreparedMetric_witness_inner I hδ f hf hdisj hs U g R hRet c hc
      x₀ (fun _ => m + 6) d₀ (fun _ => rfl) hrec d hmap hside w
  · exact finiteFullPreparedMetric_original_inner I hδ f hf hdisj hs U g R hRet c hc
      x₀ (fun _ => m + 6) d₀ (fun _ => rfl) hrec d hmap hside w
  · intro b
    exact ⟨injective_finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b,
      isLocalDiffeomorph_finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b⟩
  · exact pairwise_disjoint_finiteFullWitnessMaps I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc

section OriginalMaps
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.CylinderModel I ∞ (f i))
variable (R : Set (ConnectedComponents (cutCore f))) (c : ℝ) (hc : 4 ≤ c)
local notation "OriginalQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
variable (U : Opens M) (g : SmoothRiemannianMetric I U)
variable (b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R})
variable {x : U} {k : ℕ} (d : normalizedDatum g x (c * precision b.val.1) k)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ} (w : CanonicalStaticInsertionWitness d A hA D m ε)

private theorem placedCap :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace StaticWitness.E3 OriginalQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    ∀ x : StaticWitness.Cap,
      finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b (w.data.capMap x) =
        (⟨finiteCapInclusion transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj ⟨b.val, x⟩, b.property⟩ : finiteCapRetained transitionEnd_pos hδ f hf hdisj R) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace StaticWitness.E3 OriginalQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  dsimp only
  intro x
  rw [w.properties.capMap_eq, w.properties.capInclusion_eq]
  apply Subtype.ext
  exact congrArg (fun p : finiteCapRestrictedNeighborhood transitionEnd_pos hδ f hf hdisj b.val ((c * precision b.val.1)⁻¹) => p.val) (finiteCapFullInsertionDiffeomorph_symm_cap I Fact.out transitionEnd_pos hδ f hf hdisj hs b.val
    (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le
    (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).1 x)

private theorem placedCollar :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace StaticWitness.E3 OriginalQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    ∀ q : StaticWitness.S2 × Ico (0 : ℝ) (c * precision b.val.1)⁻¹,
      finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b (w.data.retainedInclusion q) =
        finiteRetainedCoreInclusion transitionEnd_pos hδ f hf hdisj R
          (finiteRetainedCollarCoreMap transitionEnd_pos hδ f hf hdisj R b
            (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le q) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace StaticWitness.E3 OriginalQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  dsimp only
  intro q
  rw [w.properties.retainedInclusion_eq]
  apply Subtype.ext
  exact congrArg (fun p : finiteCapRestrictedNeighborhood transitionEnd_pos hδ f hf hdisj b.val ((c * precision b.val.1)⁻¹) => p.val) (finiteCapFullInsertionDiffeomorph_symm_collar I Fact.out transitionEnd_pos hδ f hf hdisj hs b.val
    (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le
    (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).1 q)
end OriginalMaps

theorem exists_uniform_disjoint_static_caps :
    ∃ (c : ℝ) (hc : 4 ≤ c), ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧
      ∀ {E : Type u} {H : Type v} {M : Type w}
        [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [Nonempty M],
      ∀ (o : SmoothOrientation I M) (U : Opens M) (g : SmoothRiemannianMetric I U)
        {ι : Type z} [Finite ι] (precision : ι → ℝ) (hδ : ∀ i, 0 < precision i),
        (∀ i, precision i ≤ δ₀) → ∀ (x₀ : ι → U)
        (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (m + 6)),
      let f := fun i => neckAmbientMap U (d₀ i)
      let hf := fun i => isOpenEmbedding_neckAmbientMap U (d₀ i)
      let hs := fun i => DifferentialGeometry.Topology.ThreeManifold.Surgery.isLocalDiffeomorph_neckAmbientMap U (d₀ i)
      ∀ (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
        (R : Set (ConnectedComponents (cutCore f)))
        (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U),
      (Nonempty ι ∨ Nonempty (retainedCore f Rᶜ)) →
      let B := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
      let Q := FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj
      let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
      let : ChartedSpace StaticWitness.E3 Q := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
      let : IsManifold (𝓡 3) ∞ Q := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
      ∃ hrec : ∀ b : B, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹,
        ∃ d : ∀ b : B, normalizedDatum g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
          (c * precision b.val.1) (m + 4),
        ∃ hmap : ∀ b : B, (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b),
        ∃ hside : ∀ b : B, (d b).retainedSide = true,
        ∃ w : ∀ b : B, CanonicalStaticInsertionWitness (d b) A hA D m ε,
          (∀ b : B, |metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) /
            metricScalarAt g (x₀ b.val.1) - 1| ≤ c * precision b.val.1) ∧
          (∀ b : B, DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticInsertionAdditionalProperties C (w b)) ∧
        ∃ gRet : SmoothRiemannianMetric (𝓡 3) (finiteCapRetained transitionEnd_pos hδ f hf hdisj R),
          (gRet = finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc
            x₀ (fun _ => m + 6) d₀ (fun _ => rfl) hrec d hmap hside w ∧
          (∀ (b : B) (q : InsertionQuotient (inv_pos.mpr (d b).precision_pos))
            (v t : TangentSpace (𝓡 3) q),
            gRet.inner (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b q)
              (mfderiv (𝓡 3) (𝓡 3) (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b) q v)
              (mfderiv (𝓡 3) (𝓡 3) (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b) q t) =
                (w b).data.outMetric.inner q v t) ∧
          (∀ (p : coreInteriorDomain f)
            (hp : (⟨p.val, interior_subset p.property⟩ : cutCore f) ∈ retainedCore f R)
            (v t : TangentSpace I p),
            gRet.inner (Opens.inclusion inf_le_left (finiteRetainedInteriorImage transitionEnd_pos hδ f hf hdisj R p hp))
              (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p v)
              (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p t) =
                g.inner ⟨p.val, hRet hp⟩ v t) ∧
          (∀ b : B, Injective (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b) ∧
            IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b)) ∧
          Pairwise (fun b d : B => Disjoint
            (range (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b))
            (range (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc d)))) ∧
          OrientedFiniteCutCapGeometry I Fact.out transitionEnd_pos hδ f hf hdisj hs
            (fun i => (d₀ i).precision_lt_one) R o ∧
          FullMetricConclusions I hδ f hf hdisj hs U g R hRet c hc
            x₀ (fun _ => m + 6) d₀ d w C gRet ∧
          (∀ (b : B) (x : StaticWitness.Cap),
            finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b ((w b).data.capMap x) =
              (⟨finiteCapInclusion transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj ⟨b.val, x⟩, b.property⟩ : finiteCapRetained transitionEnd_pos hδ f hf hdisj R)) ∧
          (∀ (b : B) (q : StaticWitness.S2 × Ico (0 : ℝ) (c * precision b.val.1)⁻¹),
            finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b ((w b).data.retainedInclusion q) =
              finiteRetainedCoreInclusion transitionEnd_pos hδ f hf hdisj R
                (finiteRetainedCollarCoreMap transitionEnd_pos hδ f hf hdisj R b
                  (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le q)) := by
  obtain ⟨c, hc, C, hC, A, hA, hsmall, hmod⟩ := exists_uniform_finite_full_metric.{u, v, w, z}
  refine ⟨c, hc, C, hC, A, hA, hsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δ₀, hδ₀, hquarter, hprep⟩ := hmod D hD m ε hε
  refine ⟨δ₀, hδ₀, hquarter, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ _ _ o U g ι _ precision hδ hle x₀ d₀
  dsimp only
  intro hdisj R hRet hnontrivial
  let f := fun i => neckAmbientMap U (d₀ i)
  let hf := fun i => isOpenEmbedding_neckAmbientMap U (d₀ i)
  let hs := fun i => DifferentialGeometry.Topology.ThreeManifold.Surgery.isLocalDiffeomorph_neckAmbientMap U (d₀ i)
  let B := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
  let Q := FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace StaticWitness.E3 Q := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ Q := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  have h := hprep U g precision hδ hle x₀ d₀ hdisj R hRet
  dsimp only at h
  obtain ⟨hrec, d, hmap, hside, w, hratio, hw, gRet, hEq, hInner, hOld, hMaps, hDisjoint⟩ := h
  refine ⟨hrec, d, hmap, hside, w, hratio, hw, gRet,
    ⟨hEq, hInner, hOld, hMaps, hDisjoint⟩, ?_, ?_, ?_, ?_⟩
  · exact orientedFiniteCutCapGeometry I Fact.out transitionEnd_pos hδ f hf hdisj hs
      (fun i => (d₀ i).precision_lt_one) R o hnontrivial
  · rw [hEq]
    exact fullMetricConclusions I hδ f hf hdisj hs U g R hRet c hc
      x₀ (fun _ => m + 6) d₀ (fun _ => rfl) hrec d hmap hside w hw
  · exact fun b => placedCap I hδ f hf hdisj hs R c hc U g b (d b) (w b)
  · exact fun b => placedCollar I hδ f hf hdisj hs R c hc U g b (d b) (w b)

theorem exists_uniform_terminal_cut_cap_events :
    ∃ (c : ℝ) (hc : 4 ≤ c), ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧
      ∀ {E : Type u} {H : Type v} {M : Type w}
        [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [Nonempty M],
      ∀ (a s : ℝ) (has : a < s)
        (incoming : SolutionBasic.SolutionFamily (I := I) (M := M)),
        IsSolutionOn incoming (Analysis.TimeInterval.RealTimeInterval.closedOpen a s has) → ∀ (o : SmoothOrientation I M)
        (g : SmoothRiemannianMetric I (terminalRegularRegion incoming.metric a s)),
        IsTerminalLimitMetric incoming.metric a s g →
      ∀ {ι : Type z} [Finite ι] (precision : ι → ℝ) (hδ : ∀ i, 0 < precision i),
        (∀ i, precision i ≤ δ₀) → ∀ (x₀ : ι → (terminalRegularRegion incoming.metric a s))
        (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (m + 6)),
      let f := fun i => neckAmbientMap (terminalRegularRegion incoming.metric a s) (d₀ i)
      let hf := fun i => isOpenEmbedding_neckAmbientMap (terminalRegularRegion incoming.metric a s) (d₀ i)
      let hs := fun i => DifferentialGeometry.Topology.ThreeManifold.Surgery.isLocalDiffeomorph_neckAmbientMap (terminalRegularRegion incoming.metric a s) (d₀ i)
      ∀ (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
        (R : Set (ConnectedComponents (cutCore f)))
        (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) (terminalRegularRegion incoming.metric a s)),
      (Nonempty ι ∨ Nonempty (retainedCore f Rᶜ)) →
      let B := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
      let Q := FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj
      let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
      let : ChartedSpace StaticWitness.E3 Q := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
      let : IsManifold (𝓡 3) ∞ Q := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
      ∃ hrec : ∀ b : B, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹,
        ∃ d : ∀ b : B, normalizedDatum g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
          (c * precision b.val.1) (m + 4),
        ∃ hmap : ∀ b : B, (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b),
        ∃ hside : ∀ b : B, (d b).retainedSide = true,
        ∃ w : ∀ b : B, CanonicalStaticInsertionWitness (d b) A hA D m ε,
          (∀ b : B, |metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) /
            metricScalarAt g (x₀ b.val.1) - 1| ≤ c * precision b.val.1) ∧
          (∀ b : B, DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticInsertionAdditionalProperties C (w b)) ∧
        ∃ gRet : SmoothRiemannianMetric (𝓡 3) (finiteCapRetained transitionEnd_pos hδ f hf hdisj R),
          (gRet = finiteFullPreparedMetric I hδ f hf hdisj hs (terminalRegularRegion incoming.metric a s) g R hRet c hc
            x₀ (fun _ => m + 6) d₀ (fun _ => rfl) hrec d hmap hside w ∧
          (∀ (b : B) (q : InsertionQuotient (inv_pos.mpr (d b).precision_pos))
            (v t : TangentSpace (𝓡 3) q),
            gRet.inner (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b q)
              (mfderiv (𝓡 3) (𝓡 3) (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b) q v)
              (mfderiv (𝓡 3) (𝓡 3) (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b) q t) =
                (w b).data.outMetric.inner q v t) ∧
          (∀ (p : coreInteriorDomain f)
            (hp : (⟨p.val, interior_subset p.property⟩ : cutCore f) ∈ retainedCore f R)
            (v t : TangentSpace I p),
            gRet.inner (Opens.inclusion inf_le_left (finiteRetainedInteriorImage transitionEnd_pos hδ f hf hdisj R p hp))
              (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p v)
              (mfderiv I (𝓡 3) (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) p t) =
                g.inner ⟨p.val, hRet hp⟩ v t) ∧
          (∀ b : B, Injective (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b) ∧
            IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b)) ∧
          Pairwise (fun b d : B => Disjoint
            (range (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b))
            (range (finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc d)))) ∧
          OrientedFiniteCutCapGeometry I Fact.out transitionEnd_pos hδ f hf hdisj hs
            (fun i => (d₀ i).precision_lt_one) R o ∧
          FullMetricConclusions I hδ f hf hdisj hs (terminalRegularRegion incoming.metric a s) g R hRet c hc
            x₀ (fun _ => m + 6) d₀ d w C gRet ∧
          (∀ (b : B) (x : StaticWitness.Cap),
            finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b ((w b).data.capMap x) =
              (⟨finiteCapInclusion transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj ⟨b.val, x⟩, b.property⟩ : finiteCapRetained transitionEnd_pos hδ f hf hdisj R)) ∧
          (∀ (b : B) (q : StaticWitness.S2 × Ico (0 : ℝ) (c * precision b.val.1)⁻¹),
            finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b ((w b).data.retainedInclusion q) =
              finiteRetainedCoreInclusion transitionEnd_pos hδ f hf hdisj R
                (finiteRetainedCollarCoreMap transitionEnd_pos hδ f hf hdisj R b
                  (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le q)) ∧
          MetricCutCapEventOn I a s has incoming g Fact.out transitionEnd_pos hδ f hf hdisj hs
            (fun i => (d₀ i).precision_lt_one) R hRet o gRet := by
  obtain ⟨c, hc, C, hC, A, hA, hsmall, hmod⟩ := exists_uniform_disjoint_static_caps.{u, v, w, z}
  refine ⟨c, hc, C, hC, A, hA, hsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δ₀, hδ₀, hquarter, hprep⟩ := hmod D hD m ε hε
  refine ⟨δ₀, hδ₀, hquarter, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ _ _ a s has incoming hIncoming o g hTerminal
    ι _ precision hδ hle x₀ d₀
  dsimp only
  intro hdisj R hRet hnontrivial
  let f := fun i => neckAmbientMap (terminalRegularRegion incoming.metric a s) (d₀ i)
  let hf := fun i => isOpenEmbedding_neckAmbientMap (terminalRegularRegion incoming.metric a s) (d₀ i)
  let hs := fun i => DifferentialGeometry.Topology.ThreeManifold.Surgery.isLocalDiffeomorph_neckAmbientMap (terminalRegularRegion incoming.metric a s) (d₀ i)
  let Q := FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace StaticWitness.E3 Q := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ Q := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  have h := hprep o (terminalRegularRegion incoming.metric a s) g precision hδ hle x₀ d₀
    hdisj R hRet hnontrivial
  dsimp only at h
  obtain ⟨hrec, d, hmap, hside, w, hratio, hw, gRet, hOld, hG, hMetric, hCap, hCollar⟩ := h
  refine ⟨hrec, d, hmap, hside, w, hratio, hw, gRet, hOld, hG, hMetric, hCap, hCollar, ?_⟩
  exact metricCutCapEventOn_of_retained_identity I a s has incoming g Fact.out transitionEnd_pos
    hδ f hf hdisj hs (fun i => (d₀ i).precision_lt_one) R hRet o
    hIncoming hTerminal hG gRet (fun p v z => (hMetric.1 p v z).symm)
end DifferentialGeometry.RicciFlow.Surgery.StandardCap
