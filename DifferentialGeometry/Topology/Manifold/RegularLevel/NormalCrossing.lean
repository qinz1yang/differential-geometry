module

public import DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSliceImmersion
public import Mathlib.Geometry.Manifold.SmoothEmbedding

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold Topology
open DifferentialGeometry.Manifold.RegularLevel
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
variable {ι : Type*}
variable {C : Set M}

def normalCrossingCorner (f : ι → M → ℝ) : Set M :=
  {x | ∀ j, f j x ≤ 0}

def normalCrossingTraceSet (C : Set M) (f : ι → M → ℝ) (i : ι) : Set M :=
  {x | x ∈ C ∧ f i x = 0}

def normalCrossingTraceBoundary (f : ι → M → ℝ) (i : ι) (x : M) : Prop :=
  ∃ l, l ≠ i ∧ f l x = 0

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
theorem normalCrossing_corner_nonpos {f : ι → M → ℝ} {x : M}
    (hx : x ∈ normalCrossingCorner f) (l : ι) : f l x ≤ 0 :=
  hx l

theorem isClosed_normalCrossingCorner {f : ι → M → ℝ}
    (hsm : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f j)) :
    IsClosed (normalCrossingCorner f) := by
  rw [show normalCrossingCorner f = ⋂ j, {x | f j x ≤ 0} by
    ext x
    simp [normalCrossingCorner]]
  exact isClosed_iInter fun j => isClosed_le (hsm j).continuous continuous_const

theorem isCompact_normalCrossingTraceSet {f : ι → M → ℝ} {i : ι}
    (hC : C = normalCrossingCorner f)
    (hsm : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f j))
    (hcompact : CompactSpace C) :
    IsCompact (normalCrossingTraceSet C f i) := by
  subst C
  have hc : IsCompact (normalCrossingCorner f) := by
    have h := (isCompact_univ_iff.mpr hcompact)
    simpa [normalCrossingCorner] using h.image continuous_subtype_val
  refine hc.of_isClosed_subset ?_ ?_
  · exact (isClosed_normalCrossingCorner hsm).inter
      (isClosed_eq (hsm i).continuous continuous_const)
  · intro x hx
    exact hx.1

theorem surjective_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (L : V →L[ℝ] ℝ) (h : L ≠ 0) : Surjective L := by
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra hc
    exact h (ContinuousLinearMap.ext fun v => not_not.mp fun hn => hc ⟨v, hn⟩)
  intro t
  refine ⟨(t / L v) • v, ?_⟩
  rw [map_smul, smul_eq_mul]
  field_simp

theorem normalCrossing_defining_mfderiv_surjective {f : ι → M → ℝ} {i : ι}
    (hreg : ∀ j x, f j x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x ≠ 0)
    {x : M} (hx : f i x = 0) :
    Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f i) x) :=
  surjective_of_ne_zero _ (hreg i x hx)

theorem exists_restrict_sliceChart_pos
    (Phi : PartialDiffeomorph (𝓡 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      M (EuclideanHalfSpace 1 × ℝ) ∞)
    (U : Set M) (hU : IsOpen U) {x : M} (hxPhi : x ∈ Phi.source) (hxU : x ∈ U)
    (hx0 : 0 < (Phi x).1.1 0) :
    ∃ Psi : PartialDiffeomorph (𝓡 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) M (EuclideanHalfSpace 1 × ℝ) ∞,
      x ∈ Psi.source ∧ Psi.source ⊆ Phi.source ∩ U ∧ (∀ y, Psi y = Phi y) ∧
      ∀ y ∈ Psi.source, 0 < (Psi y).1.1 0 := by
  have hcont : Continuous fun q : EuclideanHalfSpace 1 × ℝ => q.1.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp (continuous_subtype_val.comp continuous_fst)
  have hV : IsOpen (Phi.source ∩ Phi ⁻¹' {q | 0 < q.1.1 0}) :=
    Phi.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage Phi.open_source
      (isOpen_lt continuous_const hcont)
  refine ⟨DifferentialGeometry.Topology.PartialDiffeomorph.restrict Phi _ (hV.inter hU),
    ⟨hxPhi, ⟨hxPhi, hx0⟩, hxU⟩, fun y hy => ⟨hy.1, hy.2.2⟩, fun y => rfl, fun y hy => hy.2.1.2⟩

variable [IsManifold (𝓡 2) ∞ M]

theorem exists_normalCrossing_traceChart [Fintype ι]
    (f : ι → M → ℝ) (i : ι)
    (hsm : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f j))
    (hreg : ∀ j x, f j x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x ≠ 0)
    (hdepth : ∀ x, (Finset.univ.filter fun j => f j x = 0).card ≤ 2)
    (hind : ∀ x j j', j ≠ j' → f j x = 0 → f j' x = 0 →
      Surjective fun v : TangentSpace (𝓡 2) x =>
        (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x v, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j') x v))
    (hC : C = normalCrossingCorner f) (x : M) (hx : x ∈ normalCrossingTraceSet C f i) :
    ∃ p : PartialDiffeomorph (𝓡 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) M
        (EuclideanHalfSpace 1 × ℝ) ∞ × ℝ,
      0 ≤ p.2 ∧ x ∈ p.1.source ∧
      (∀ y ∈ p.1.source, y ∈ normalCrossingTraceSet C f i ↔
        ((p.1 y).2 = 0 ∧ p.2 ≤ (p.1 y).1.1 0)) ∧
      ((p.1 x).1.1 0 = p.2 ↔ normalCrossingTraceBoundary f i x) ∧
      ∀ y ∈ p.1.source, 0 < (p.1 y).1.1 0 := by
  classical
  have isOpen_others_neg : ∀ S : Finset ι, IsOpen {y : M | ∀ l, l ∉ S → f l y < 0} := by
    intro S
    have hset : {y : M | ∀ l, l ∉ S → f l y < 0} =
        ⋂ l ∈ (Finset.univ.filter fun l => l ∉ S), {y | f l y < 0} := by
      ext y
      simp
    rw [hset]
    exact isOpen_biInter_finset fun l _ => isOpen_lt (hsm l).continuous continuous_const
  subst C
  have hint : (𝓡 2).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 0 + 1 + Module.finrank ℝ ℝ := by
    simp
  by_cases hbd : normalCrossingTraceBoundary f i x
  · obtain ⟨l, hli, hlx⟩ := hbd
    have hreg' : Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (f i y, -f l y)) x) := by
      have hdi : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (f i) x :=
        ((hsm i) x).mdifferentiableAt (by simp)
      have hdl : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (f l) x :=
        ((hsm l) x).mdifferentiableAt (by simp)
      have hF : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (fun y => (f i y, -f l y)) x
          ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f i) x).prod
            (-mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f l) x)) :=
        ⟨hdi.continuousAt.prodMk hdl.continuousAt.neg,
          hdi.hasMFDerivAt.2.prodMk hdl.hasMFDerivAt.neg.2⟩
      rw [hF.mfderiv]
      intro w
      obtain ⟨w1, w2⟩ := w
      obtain ⟨v, hv⟩ := hind x i l hli.symm hx.2 hlx (w1, -w2)
      obtain ⟨hv1, hv2⟩ := Prod.ext_iff.mp hv
      refine ⟨v, Prod.ext hv1 ?_⟩
      have h2 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f l) x v = -w2 := hv2
      change -(mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f l) x v) = w2
      rw [h2]
      exact neg_neg w2
    have hnegsm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => -f l y) :=
      (contDiff_id.neg.contMDiff).comp (hsm l)
    obtain ⟨Phi, hxPhi, hPhiX, hPhi⟩ := exists_sliceChart_of_zero (d := 0) hdim (hsm i)
      hnegsm hint (by rw [hlx, neg_zero]) hreg'
    let U : Set M := {y | ∀ l', l' ∉ ({i, l} : Finset ι) → f l' y < 0}
    have hxU : x ∈ U := by
      intro l' hl'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl'
      refine lt_of_le_of_ne (normalCrossing_corner_nonpos hx.1 l') fun h0 => ?_
      have hcard := hdepth x
      have hsub : ({i, l, l'} : Finset ι) ⊆ Finset.univ.filter fun j => f j x = 0 := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> simp [hx.2, hlx, h0]
      have h3 : ({i, l, l'} : Finset ι).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hl'.2)]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hli.symm, Ne.symm hl'.1⟩
      have := Finset.card_le_card hsub
      omega
    obtain ⟨Psi, hxPsi, hPsiSub, hPsiEq, hPsiPos⟩ := exists_restrict_sliceChart_pos Phi U
      (isOpen_others_neg {i, l}) hxPhi hxU (by rw [hPhiX]; norm_num)
    refine ⟨(Psi, 1), zero_le_one, hxPsi, fun y hy => ?_, ?_, hPsiPos⟩
    · have hyU := (hPsiSub hy).2
      change y ∈ normalCrossingTraceSet (normalCrossingCorner f) f i ↔ (Psi y).2 = 0 ∧ 1 ≤ (Psi y).1.1 0
      rw [hPsiEq, ← hPhi y (hPsiSub hy).1]
      constructor
      · rintro ⟨hyc, hyi⟩
        exact ⟨hyi, by rw [neg_nonneg]; exact normalCrossing_corner_nonpos hyc l⟩
      · rintro ⟨hyi, hyl⟩
        refine ⟨?_, hyi⟩
        intro m
        by_cases hm : m ∈ ({i, l} : Finset ι)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · rw [hyi]
          · linarith
        · exact (hyU m hm).le
    · change (Psi x).1.1 0 = 1 ↔ _
      rw [hPsiEq, hPhiX]
      exact iff_of_true rfl ⟨l, hli, hlx⟩
  · obtain ⟨Phi, hxPhi, hPhiPos, hPhi⟩ := exists_sliceChart_of_pos (d := 0) hdim (hsm i)
      (contMDiff_const (c := (1 : ℝ))) hint one_pos (normalCrossing_defining_mfderiv_surjective hreg hx.2)
    let U : Set M := {y | ∀ l', l' ∉ ({i} : Finset ι) → f l' y < 0}
    have hxU : x ∈ U := by
      intro l' hl'
      rw [Finset.mem_singleton] at hl'
      exact lt_of_le_of_ne (normalCrossing_corner_nonpos hx.1 l') fun h0 => hbd ⟨l', hl', h0⟩
    obtain ⟨Psi, hxPsi, hPsiSub, hPsiEq, hPsiPos⟩ := exists_restrict_sliceChart_pos Phi U
      (isOpen_others_neg {i}) hxPhi hxU (hPhiPos x hxPhi)
    refine ⟨(Psi, 0), le_rfl, hxPsi, fun y hy => ?_, ?_, hPsiPos⟩
    · have hyU := (hPsiSub hy).2
      change y ∈ normalCrossingTraceSet (normalCrossingCorner f) f i ↔ (Psi y).2 = 0 ∧ 0 ≤ (Psi y).1.1 0
      rw [hPsiEq, ← hPhi y (hPsiSub hy).1]
      constructor
      · rintro ⟨-, hyi⟩
        exact ⟨hyi, zero_le_one⟩
      · rintro ⟨hyi, -⟩
        refine ⟨?_, hyi⟩
        intro m
        by_cases hm : m = i
        · rw [hm, hyi]
        · exact (hyU m (by rw [Finset.mem_singleton]; exact hm)).le
    · change (Psi x).1.1 0 = 0 ↔ _
      exact iff_of_false (hPsiPos x hxPsi).ne' hbd

theorem normalCrossingTraceHP [Fintype ι] (f : ι → M → ℝ) (i : ι)
    (hsm : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f j))
    (hreg : ∀ j x, f j x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x ≠ 0)
    (hdepth : ∀ x, (Finset.univ.filter fun j => f j x = 0).card ≤ 2)
    (hind : ∀ x j j', j ≠ j' → f j x = 0 → f j' x = 0 →
      Surjective fun v : TangentSpace (𝓡 2) x =>
        (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x v, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j') x v))
    (hC : C = normalCrossingCorner f) :
    ∀ x, x ∈ normalCrossingTraceSet C f i →
      ∃ p : PartialDiffeomorph (𝓡 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) M
          (EuclideanHalfSpace 1 × ℝ) ∞ × ℝ,
        0 ≤ p.2 ∧ x ∈ p.1.source ∧
        (∀ y ∈ p.1.source, y ∈ normalCrossingTraceSet C f i ↔
          ((p.1 y).2 = 0 ∧ p.2 ≤ (p.1 y).1.1 0)) ∧
        ((p.1 x).1.1 0 = p.2 ↔ normalCrossingTraceBoundary f i x) := fun x hx =>
  (exists_normalCrossing_traceChart f i hsm hreg hdepth hind hC x hx).imp fun _ hp =>
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩

@[instance_reducible]
def normalCrossingTraceChartedSpace [Fintype ι] (f : ι → M → ℝ) (i : ι)
    (hsm : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f j))
    (hreg : ∀ j x, f j x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x ≠ 0)
    (hdepth : ∀ x, (Finset.univ.filter fun j => f j x = 0).card ≤ 2)
    (hind : ∀ x j j', j ≠ j' → f j x = 0 → f j' x = 0 →
      Surjective fun v : TangentSpace (𝓡 2) x =>
        (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x v, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j') x v))
    (hC : C = normalCrossingCorner f) :
    ChartedSpace (EuclideanHalfSpace 1) (normalCrossingTraceSet C f i) :=
  sliceChartedSpace (fun c => c ∈ normalCrossingTraceSet C f i)
    (normalCrossingTraceBoundary f i)
    (normalCrossingTraceHP f i hsm hreg hdepth hind hC)

theorem isManifold_trace_of_normalCrossing [Fintype ι] (f : ι → M → ℝ) (i : ι)
    (hsm : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f j))
    (hreg : ∀ j x, f j x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x ≠ 0)
    (hdepth : ∀ x, (Finset.univ.filter fun j => f j x = 0).card ≤ 2)
    (hind : ∀ x j j', j ≠ j' → f j x = 0 → f j' x = 0 →
      Surjective fun v : TangentSpace (𝓡 2) x =>
        (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x v, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j') x v))
    (hC : C = normalCrossingCorner f) :
    letI := normalCrossingTraceChartedSpace f i hsm hreg hdepth hind hC
    IsManifold (𝓡∂ 1) ∞ (normalCrossingTraceSet C f i) ∧
    _root_.Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡 2) ∞
      (Subtype.val : normalCrossingTraceSet C f i → M) ∧
    (CompactSpace C → CompactSpace (normalCrossingTraceSet C f i)) ∧
    (∀ x : normalCrossingTraceSet C f i,
      (𝓡∂ 1).IsBoundaryPoint x ↔ normalCrossingTraceBoundary f i x.1) := by
  let _ := normalCrossingTraceChartedSpace f i hsm hreg hdepth hind hC
  refine ⟨slice_isManifold _ _ (normalCrossingTraceHP f i hsm hreg hdepth hind hC),
    ?_, ?_, ?_⟩
  · have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (0 + 1)) × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      simp
    let L : (EuclideanSpace ℝ (Fin (0 + 1)) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearEquiv.ofFinrankEq hrank
    have himm := slice_isImmersionOfComplement_val (fun c => c ∈ normalCrossingTraceSet C f i)
      (normalCrossingTraceBoundary f i) (normalCrossingTraceHP f i hsm hreg hdepth hind hC) L
      (fun x hx => (exists_normalCrossing_traceChart f i hsm hreg hdepth hind hC x hx).imp fun _ hp =>
        ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩)
    let _ := normalCrossingTraceChartedSpace f i hsm hreg hdepth hind hC
    exact ⟨himm.isImmersion, IsEmbedding.subtypeVal⟩
  · intro hcompact
    exact isCompact_iff_compactSpace.mp (isCompact_normalCrossingTraceSet hC hsm hcompact)
  · intro x
    exact slice_isBoundaryPoint_iff (normalCrossingTraceHP f i hsm hreg hdepth hind hC)

theorem normalCrossingTrace_isManifold [Fintype ι] (f : ι → M → ℝ) (i : ι)
    (hsm : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f j))
    (hreg : ∀ j x, f j x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x ≠ 0)
    (hdepth : ∀ x, (Finset.univ.filter fun j => f j x = 0).card ≤ 2)
    (hind : ∀ x j j', j ≠ j' → f j x = 0 → f j' x = 0 →
      Surjective fun v : TangentSpace (𝓡 2) x =>
        (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x v, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j') x v))
    (hC : C = normalCrossingCorner f) :
    letI := normalCrossingTraceChartedSpace f i hsm hreg hdepth hind hC
    IsManifold (𝓡∂ 1) ∞ (normalCrossingTraceSet C f i) :=
  (isManifold_trace_of_normalCrossing f i hsm hreg hdepth hind hC).1

theorem normalCrossingTrace_isBoundaryPoint_iff [Fintype ι] (f : ι → M → ℝ) (i : ι)
    (hsm : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f j))
    (hreg : ∀ j x, f j x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x ≠ 0)
    (hdepth : ∀ x, (Finset.univ.filter fun j => f j x = 0).card ≤ 2)
    (hind : ∀ x j j', j ≠ j' → f j x = 0 → f j' x = 0 →
      Surjective fun v : TangentSpace (𝓡 2) x =>
        (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x v, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j') x v))
    (hC : C = normalCrossingCorner f) {x : normalCrossingTraceSet C f i} :
    letI := normalCrossingTraceChartedSpace f i hsm hreg hdepth hind hC
    (𝓡∂ 1).IsBoundaryPoint x ↔ normalCrossingTraceBoundary f i x.1 :=
  (isManifold_trace_of_normalCrossing f i hsm hreg hdepth hind hC).2.2.2 x

omit [IsManifold (𝓡 2) ∞ M] in
theorem normalCrossingTrace_compactSpace (f : ι → M → ℝ) (i : ι)
    (hsm : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f j))
    (hC : C = normalCrossingCorner f) (hcompact : CompactSpace C) :
    CompactSpace (normalCrossingTraceSet C f i) :=
  isCompact_iff_compactSpace.mp (isCompact_normalCrossingTraceSet hC hsm hcompact)

theorem normalCrossingTrace_val_isSmoothEmbedding [Fintype ι] (f : ι → M → ℝ) (i : ι)
    (hsm : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f j))
    (hreg : ∀ j x, f j x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x ≠ 0)
    (hdepth : ∀ x, (Finset.univ.filter fun j => f j x = 0).card ≤ 2)
    (hind : ∀ x j j', j ≠ j' → f j x = 0 → f j' x = 0 →
      Surjective fun v : TangentSpace (𝓡 2) x =>
        (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j) x v, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f j') x v))
    (hC : C = normalCrossingCorner f) :
    letI := normalCrossingTraceChartedSpace f i hsm hreg hdepth hind hC
    _root_.Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡 2) ∞
      (Subtype.val : normalCrossingTraceSet C f i → M) :=
  (isManifold_trace_of_normalCrossing f i hsm hreg hdepth hind hC).2.1

end DifferentialGeometry.Topology.Manifold
