module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts
public import DifferentialGeometry.Topology.Manifold.RegularLevel.NormalCrossing
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Manifold.RegularLevel
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {W : CompactCarrier.{u}} (R : CircleRegion W) (i : Fin R.definingCount)

def CircleRegion.traceSet : Set R.Base :=
  {c | c ∈ R.cornerBase ∧ R.defining i c = 0}

def CircleRegion.traceBd (c : R.Base) : Prop :=
  ∃ l, l ≠ i ∧ R.defining l c = 0

theorem CircleRegion.defining_continuous (l : Fin R.definingCount) :
    Continuous (R.defining l) :=
  (R.defining_smooth l).continuous

theorem CircleRegion.isClosed_cornerBase : IsClosed R.cornerBase :=
  R.cornerBase_compact.isClosed

theorem CircleRegion.isCompact_traceSet : IsCompact (R.traceSet i) := by
  refine R.cornerBase_compact.of_isClosed_subset ?_ (fun c hc => hc.1)
  exact R.isClosed_cornerBase.inter
    (isClosed_eq (R.defining_continuous i) continuous_const)

theorem CircleRegion.defining_nonpos {c : R.Base} (hc : c ∈ R.cornerBase)
    (l : Fin R.definingCount) : R.defining l c ≤ 0 := by
  rw [R.cornerBase_eq] at hc
  exact hc l

theorem surjective_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (L : V →L[ℝ] ℝ) (h : L ≠ 0) : Surjective L := by
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra hc
    exact h (ContinuousLinearMap.ext fun v => not_not.mp fun hn => hc ⟨v, hn⟩)
  intro t
  refine ⟨(t / L v) • v, ?_⟩
  rw [map_smul, smul_eq_mul]
  field_simp

theorem CircleRegion.defining_mfderiv_surjective {l : Fin R.definingCount} {c : R.Base}
    (hc : R.defining l c = 0) :
    Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (R.defining l) c) :=
  surjective_of_ne_zero _ (R.defining_regular l c hc)

theorem exists_restrict_sliceChart_pos {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (Φ : PartialDiffeomorph (𝓡 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) M (EuclideanHalfSpace 1 × ℝ) ∞)
    (U : Set M) (hU : IsOpen U) {x : M} (hxΦ : x ∈ Φ.source) (hxU : x ∈ U)
    (hx0 : 0 < (Φ x).1.1 0) :
    ∃ Ψ : PartialDiffeomorph (𝓡 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) M (EuclideanHalfSpace 1 × ℝ) ∞,
      x ∈ Ψ.source ∧ Ψ.source ⊆ Φ.source ∩ U ∧ (∀ y, Ψ y = Φ y) ∧
      ∀ y ∈ Ψ.source, 0 < (Ψ y).1.1 0 := by
  have hcont : Continuous fun q : EuclideanHalfSpace 1 × ℝ => q.1.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp (continuous_subtype_val.comp continuous_fst)
  have hV : IsOpen (Φ.source ∩ Φ ⁻¹' {q | 0 < q.1.1 0}) :=
    Φ.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage Φ.open_source
      (isOpen_lt continuous_const hcont)
  refine ⟨DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ _ (hV.inter hU),
    ⟨hxΦ, ⟨hxΦ, hx0⟩, hxU⟩, fun y hy => ⟨hy.1, hy.2.2⟩, fun y => rfl, fun y hy => hy.2.1.2⟩

theorem CircleRegion.isOpen_others_neg (S : Finset (Fin R.definingCount)) :
    IsOpen {y : R.Base | ∀ l, l ∉ S → R.defining l y < 0} := by
  have : {y : R.Base | ∀ l, l ∉ S → R.defining l y < 0} =
      ⋂ l ∈ (Finset.univ.filter fun l => l ∉ S), {y | R.defining l y < 0} := by
    ext y
    simp
  rw [this]
  exact isOpen_biInter_finset fun l _ =>
    isOpen_lt (R.defining_continuous l) continuous_const

theorem CircleRegion.exists_traceChart (x : R.Base) (hx : x ∈ R.traceSet i) :
    ∃ p : PartialDiffeomorph (𝓡 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) R.Base
        (EuclideanHalfSpace 1 × ℝ) ∞ × ℝ,
      0 ≤ p.2 ∧ x ∈ p.1.source ∧
      (∀ y ∈ p.1.source, y ∈ R.traceSet i ↔ ((p.1 y).2 = 0 ∧ p.2 ≤ (p.1 y).1.1 0)) ∧
      ((p.1 x).1.1 0 = p.2 ↔ R.traceBd i x) ∧ ∀ y ∈ p.1.source, 0 < (p.1 y).1.1 0 := by
  classical
  have hint : (𝓡 2).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 0 + 1 + Module.finrank ℝ ℝ := by
    simp
  by_cases hbd : R.traceBd i x
  · obtain ⟨l, hli, hlx⟩ := hbd
    have hreg : Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (R.defining i y, -R.defining l y)) x) := by
      have hdi : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (R.defining i) x :=
        ((R.defining_smooth i) x).mdifferentiableAt (by simp)
      have hdl : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (R.defining l) x :=
        ((R.defining_smooth l) x).mdifferentiableAt (by simp)
      have hF : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (fun y => (R.defining i y, -R.defining l y)) x
          ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (R.defining i) x).prod
            (-mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (R.defining l) x)) :=
        ⟨hdi.continuousAt.prodMk hdl.continuousAt.neg,
          hdi.hasMFDerivAt.2.prodMk hdl.hasMFDerivAt.neg.2⟩
      rw [hF.mfderiv]
      intro w
      obtain ⟨w1, w2⟩ := w
      obtain ⟨v, hv⟩ := R.defining_independent x i l hli.symm hx.2 hlx (w1, -w2)
      obtain ⟨hv1, hv2⟩ := Prod.ext_iff.mp hv
      refine ⟨v, Prod.ext hv1 ?_⟩
      have h2 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (R.defining l) x v = -w2 := hv2
      change -(mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (R.defining l) x v) = w2
      rw [h2]
      exact neg_neg w2
    obtain ⟨Φ, hxΦ, hΦx, hΦ⟩ := exists_sliceChart_of_zero (d := 0) hdim (R.defining_smooth i)
      ((R.defining_smooth l).neg) hint (by rw [hlx, neg_zero]) hreg
    let U : Set R.Base := {y | ∀ l', l' ∉ ({i, l} : Finset _) → R.defining l' y < 0}
    have hxU : x ∈ U := by
      intro l' hl'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl'
      refine lt_of_le_of_ne (R.defining_nonpos hx.1 l') fun h0 => ?_
      have hcard := R.depth_le_two x
      have hsub : ({i, l, l'} : Finset (Fin R.definingCount)) ⊆
          Finset.univ.filter fun l => R.defining l x = 0 := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> simp [hx.2, hlx, h0]
      have h3 : ({i, l, l'} : Finset (Fin R.definingCount)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hl'.2)]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hli.symm, Ne.symm hl'.1⟩
      have := Finset.card_le_card hsub
      omega
    obtain ⟨Ψ, hxΨ, hΨsub, hΨeq, hΨpos⟩ := exists_restrict_sliceChart_pos Φ U
      (R.isOpen_others_neg {i, l}) hxΦ hxU (by rw [hΦx]; norm_num)
    refine ⟨(Ψ, 1), zero_le_one, hxΨ, fun y hy => ?_, ?_, hΨpos⟩
    · have hyU := (hΨsub hy).2
      change y ∈ R.traceSet i ↔ (Ψ y).2 = 0 ∧ 1 ≤ (Ψ y).1.1 0
      rw [hΨeq, ← hΦ y (hΨsub hy).1]
      constructor
      · rintro ⟨hyc, hyi⟩
        exact ⟨hyi, by rw [neg_nonneg]; exact R.defining_nonpos hyc l⟩
      · rintro ⟨hyi, hyl⟩
        refine ⟨?_, hyi⟩
        rw [R.cornerBase_eq]
        intro m
        by_cases hm : m ∈ ({i, l} : Finset _)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · rw [hyi]
          · linarith
        · exact (hyU m hm).le
    · change (Ψ x).1.1 0 = 1 ↔ _
      rw [hΨeq, hΦx]
      exact iff_of_true rfl ⟨l, hli, hlx⟩
  · obtain ⟨Φ, hxΦ, hΦpos, hΦ⟩ := exists_sliceChart_of_pos (d := 0) hdim (R.defining_smooth i)
      (contMDiff_const (c := (1 : ℝ))) hint one_pos (R.defining_mfderiv_surjective hx.2)
    let U : Set R.Base := {y | ∀ l', l' ∉ ({i} : Finset _) → R.defining l' y < 0}
    have hxU : x ∈ U := by
      intro l' hl'
      rw [Finset.mem_singleton] at hl'
      exact lt_of_le_of_ne (R.defining_nonpos hx.1 l') fun h0 => hbd ⟨l', hl', h0⟩
    obtain ⟨Ψ, hxΨ, hΨsub, hΨeq, hΨpos⟩ := exists_restrict_sliceChart_pos Φ U
      (R.isOpen_others_neg {i}) hxΦ hxU (hΦpos x hxΦ)
    refine ⟨(Ψ, 0), le_rfl, hxΨ, fun y hy => ?_, ?_, hΨpos⟩
    · have hyU := (hΨsub hy).2
      change y ∈ R.traceSet i ↔ (Ψ y).2 = 0 ∧ 0 ≤ (Ψ y).1.1 0
      rw [hΨeq, ← hΦ y (hΨsub hy).1]
      constructor
      · rintro ⟨-, hyi⟩
        exact ⟨hyi, zero_le_one⟩
      · rintro ⟨hyi, -⟩
        refine ⟨?_, hyi⟩
        rw [R.cornerBase_eq]
        intro m
        by_cases hm : m = i
        · rw [hm, hyi]
        · exact (hyU m (by rw [Finset.mem_singleton]; exact hm)).le
    · change (Ψ x).1.1 0 = 0 ↔ _
      exact iff_of_false (hΨpos x hxΨ).ne' hbd

theorem CircleRegion.traceHP :
    ∀ x, x ∈ R.traceSet i →
      ∃ p : PartialDiffeomorph (𝓡 2) ((𝓡∂ (0 + 1)).prod 𝓘(ℝ, ℝ)) R.Base
          (EuclideanHalfSpace (0 + 1) × ℝ) ∞ × ℝ,
        0 ≤ p.2 ∧ x ∈ p.1.source ∧
        (∀ y ∈ p.1.source, y ∈ R.traceSet i ↔ ((p.1 y).2 = 0 ∧ p.2 ≤ (p.1 y).1.1 0)) ∧
        ((p.1 x).1.1 0 = p.2 ↔ R.traceBd i x) := fun x hx =>
  (R.exists_traceChart i x hx).imp fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩

instance CircleRegion.traceChartedSpace :
    ChartedSpace (EuclideanHalfSpace 1) (R.traceSet i) :=
  DifferentialGeometry.Topology.Manifold.normalCrossingTraceChartedSpace (C := R.cornerBase)
    R.defining i R.defining_smooth R.defining_regular R.depth_le_two R.defining_independent
    R.cornerBase_eq

instance CircleRegion.traceIsManifold : IsManifold (𝓡∂ 1) ∞ (R.traceSet i) :=
  DifferentialGeometry.Topology.Manifold.normalCrossingTrace_isManifold (C := R.cornerBase)
    R.defining i R.defining_smooth R.defining_regular R.depth_le_two R.defining_independent
    R.cornerBase_eq

instance CircleRegion.traceCompactSpace : CompactSpace (R.traceSet i) :=
  DifferentialGeometry.Topology.Manifold.normalCrossingTrace_compactSpace (C := R.cornerBase)
    R.defining i R.defining_smooth R.cornerBase_eq (isCompact_iff_compactSpace.mp R.cornerBase_compact)

theorem CircleRegion.trace_isBoundaryPoint_iff {R : CircleRegion W} {i : Fin R.definingCount}
    {x : R.traceSet i} :
    (𝓡∂ 1).IsBoundaryPoint x ↔ R.traceBd i x.1 :=
  (DifferentialGeometry.Topology.Manifold.isManifold_trace_of_normalCrossing
    (C := R.cornerBase) R.defining i R.defining_smooth R.defining_regular R.depth_le_two
    R.defining_independent R.cornerBase_eq).2.2.2 x

theorem CircleRegion.trace_val_isSmoothEmbedding :
    IsSmoothEmbedding (𝓡∂ 1) (𝓡 2) ∞ (Subtype.val : R.traceSet i → R.Base) :=
  (DifferentialGeometry.Topology.Manifold.isManifold_trace_of_normalCrossing
    (C := R.cornerBase) R.defining i R.defining_smooth R.defining_regular R.depth_le_two
    R.defining_independent R.cornerBase_eq).2.1

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
