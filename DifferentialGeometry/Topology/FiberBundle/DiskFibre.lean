module

public import DifferentialGeometry.Topology.Ehresmann.BandMargin
public import DifferentialGeometry.Topology.Ehresmann.FaceTransportField
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.LevelInvariance

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.FiberBundle

variable {E F H Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

private theorem exists_compact_faceTrace_rankNeighborhoods_exact
    (h : Y × ℝ → F) (T : Y × ℝ → ℝ)
    (hh : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ h)
    (hT : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ T) (a : F) (c : ℝ)
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ c →
      Surjective (mfderiv I 𝓘(ℝ, F) (fun z => h (z, τ)) y))
    (hface : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) = c →
      Surjective (mfderiv I 𝓘(ℝ, F × ℝ) (fun z => (h (z, τ), T (z, τ))) y))
    {Q : Set Y} (hQ : IsCompact Q)
    (hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ c → y ∈ Q) :
    ∃ SA SB K : Set (Y × ℝ), IsCompact SA ∧ IsCompact SB ∧ IsCompact K ∧
      {x | x.2 ∈ Icc (0 : ℝ) 1 ∧ h x = a ∧ T x ≤ c} ⊆ interior SA ∧
      {x | x.2 ∈ Icc (0 : ℝ) 1 ∧ h x = a ∧ T x = c} ⊆ interior SB ∧
      SA ⊆ {x | Surjective (mfderiv I 𝓘(ℝ, F) (fun z => h (z, x.2)) x.1)} ∧
      SB ⊆ {x | Surjective (mfderiv I 𝓘(ℝ, F × ℝ)
        (fun z => (h (z, x.2), T (z, x.2))) x.1)} ∧ SA ∪ SB ⊆ interior K := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace H Y
  let A : Set (Y × ℝ) := {x | x.2 ∈ Icc (0 : ℝ) 1 ∧ h x = a ∧ T x ≤ c}
  let B : Set (Y × ℝ) := {x | x.2 ∈ Icc (0 : ℝ) 1 ∧ h x = a ∧ T x = c}
  have hAclosed : IsClosed A :=
    (isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_eq hh.continuous continuous_const).inter
        (isClosed_le hT.continuous continuous_const))
  have hBclosed : IsClosed B :=
    (isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_eq hh.continuous continuous_const).inter
        (isClosed_eq hT.continuous continuous_const))
  have hAc : IsCompact A := (hQ.prod isCompact_Icc).of_isClosed_subset hAclosed
    (fun x hx => ⟨hloc x.2 hx.1 x.1 hx.2.1 hx.2.2, hx.1⟩)
  have hBc : IsCompact B := hAc.of_isClosed_subset hBclosed
    (fun x hx => ⟨hx.1, hx.2.1, le_of_eq hx.2.2⟩)
  obtain ⟨SA, hSA, hASA, hSAR⟩ := exists_compact_between hAc
    (Ehresmann.isOpen_spatial_surjective_mfderiv h hh)
    (fun x hx => hreg x.2 hx.1 x.1 hx.2.1 hx.2.2)
  obtain ⟨SB, hSB, hBSB, hSBR⟩ := exists_compact_between hBc
    (Ehresmann.isOpen_spatial_surjective_mfderiv (fun x => (h x, T x)) (hh.prodMk_space hT))
    (fun x hx => hface x.2 hx.1 x.1 hx.2.1 hx.2.2)
  obtain ⟨K, hK, hSK, _hKU⟩ := exists_compact_between (hSA.union hSB) isOpen_univ
    (subset_univ (SA ∪ SB))
  exact ⟨SA, SB, K, hSA, hSB, hK, hASA, hBSB, hSAR, hSBR, hSK⟩

variable [I.Boundaryless] [T2Space Y] [SigmaCompactSpace Y]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold I ∞ Y] [I.Boundaryless] [T2Space Y] [SigmaCompactSpace Y] in
theorem hasFDerivAt_time_comp_of_total_zero
    (g : Y × ℝ → F) (hg : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ g)
    (γ : ℝ → Y) (t : ℝ) (v : TangentSpace I (γ t))
    (hγ : HasMFDerivAt 𝓘(ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hz : mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) g (γ t, t) (v, 1) = 0) :
    HasFDerivAt (fun u => g (γ u, u)) (0 : ℝ →L[ℝ] F) t := by
  have hq : HasMFDerivAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (γ u, u)) t
      (((1 : ℝ →L[ℝ] ℝ).smulRight v).prod (1 : ℝ →L[ℝ] ℝ)) :=
    hγ.prodMk (hasMFDerivAt_id (I := 𝓘(ℝ)) (x := t))
  have hdg : HasMFDerivAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) g (γ t, t)
      (mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) g (γ t, t)) :=
    ((hg (γ t, t)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc := hdg.comp (f := fun u => (γ u, u)) t hq
  let L : E × ℝ →L[ℝ] F := mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) g (γ t, t)
  let w : E := v
  have hz' : L (w, 1) = (0 : F) := hz
  have heq : L.comp (((1 : ℝ →L[ℝ] ℝ).smulRight w).prod (1 : ℝ →L[ℝ] ℝ)) = 0 := by
    apply ContinuousLinearMap.ext
    intro r
    change L (r • w, r) = 0
    have hp : (r • w, r) = r • (w, (1 : ℝ)) := by
      apply Prod.ext
      · rfl
      · change r = r * 1
        exact (mul_one r).symm
    rw [hp, map_smul]
    rw [hz', smul_zero]
  have hc' : HasFDerivAt (fun u => g (γ u, u))
      (L.comp (((1 : ℝ →L[ℝ] ℝ).smulRight w).prod (1 : ℝ →L[ℝ] ℝ))) t := hc.hasFDerivAt
  rw [heq] at hc'
  exact hc'

private theorem exists_diffeomorph_face_of_compact_trace_core
    (h : Y × ℝ → F) (T : Y × ℝ → ℝ)
    (hh : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ h)
    (hT : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ T) (a : F) (c : ℝ)
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ c →
      Surjective (mfderiv I 𝓘(ℝ, F) (fun z => h (z, τ)) y))
    (hface : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) = c →
      Surjective (mfderiv I 𝓘(ℝ, F × ℝ) (fun z => (h (z, τ), T (z, τ))) y))
    {Q : Set Y} (hQ : IsCompact Q)
    (hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ c → y ∈ Q) :
    ∃ Ψ : Y ≃ₘ⟮I, I⟯ Y,
      (∃ K : Set Y, IsCompact K ∧ ∀ y ∉ K, Ψ y = y) ∧
      Ψ '' {y | h (y, 0) = a ∧ T (y, 0) ≤ c} = {y | h (y, 1) = a ∧ T (y, 1) ≤ c} ∧
      Ψ '' {y | h (y, 0) = a ∧ T (y, 0) = c} = {y | h (y, 1) = a ∧ T (y, 1) = c} := by
  obtain ⟨SA, SB, K, hSA, hSB, hK, hASA, hBSB, hRA, hRB, hSK⟩ :=
    exists_compact_faceTrace_rankNeighborhoods_exact h T hh hT a c hreg hface hQ hloc
  obtain ⟨X, hX, hzero, hXA, hXB⟩ :=
    Ehresmann.exists_compactSupport_faceTransportField h T hh hT hSA hSB hK hSK hRA hRB
  have hsp : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  obtain ⟨Ψ, hself, hcomp, hout, hflow⟩ :=
    Ehresmann.exists_compactSupport_ambientTransport X hX hsp hzero
  have hpres : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
      (h (y, s) = a ∧ T (y, s) ≤ c → ∀ t ∈ Icc (0 : ℝ) 1,
        h (Ψ s t y, t) = a ∧ T (Ψ s t y, t) ≤ c) ∧
      (h (y, s) = a ∧ T (y, s) = c → ∀ t ∈ Icc (0 : ℝ) 1,
        h (Ψ s t y, t) = a ∧ T (Ψ s t y, t) = c) := by
    intro s hs y
    let γ : ℝ → Y := fun t => Ψ s t y
    let q : ℝ → Y × ℝ := fun t => (γ t, t)
    have hγc : Continuous γ := continuous_iff_continuousAt.mpr
      (fun t => (hflow s t y).continuousAt)
    have hqc : Continuous q := hγc.prodMk continuous_id
    have hInv := Analysis.sublevel_level_invariant_on_Icc_of_neighborhood_derivatives
      (fun t => h (q t)) (fun t => T (q t)) (hh.continuous.comp hqc) (hT.continuous.comp hqc)
      a c (isOpen_interior.preimage hqc) (isOpen_interior.preimage hqc)
      (fun t ht hta htc => hASA ⟨ht, hta, htc⟩)
      (fun t ht hta htc => hBSB ⟨ht, hta, htc⟩)
      (fun t _ht htu => hasFDerivAt_time_comp_of_total_zero h hh γ t
        (X t (γ t)) (hflow s t y) (hXA (q t) (interior_subset htu)))
      (fun t _ht htv => by
        have hd := hasFDerivAt_time_comp_of_total_zero T hT γ t
          (X t (γ t)) (hflow s t y) (hXB (q t) (interior_subset htv)).2
        simpa only [zero_apply] using hd.hasDerivAt) hs
    simpa only [q, γ, hself] using hInv
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Ψ 0 1, ⟨Prod.fst '' K, hsp, fun y hy => hout 0 1 y hy⟩, ?_, ?_⟩
  · apply subset_antisymm
    · rintro _z ⟨y, hy, rfl⟩
      exact (hpres 0 h0 y).1 hy 1 h1
    · intro z hz
      refine ⟨Ψ 1 0 z, (hpres 1 h1 z).1 hz 0 h0, ?_⟩
      exact (hcomp 1 0 1 z).trans (hself 1 z)
  · apply subset_antisymm
    · rintro _z ⟨y, hy, rfl⟩
      exact (hpres 0 h0 y).2 hy 1 h1
    · intro z hz
      refine ⟨Ψ 1 0 z, (hpres 1 h1 z).2 hz 0 h0, ?_⟩
      exact (hcomp 1 0 1 z).trans (hself 1 z)

end DifferentialGeometry.Topology.FiberBundle

namespace DifferentialGeometry.Topology

open Set Function _root_.Manifold

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem exists_ambient_diffeomorph_image_diskFibre {E F H Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ Y]
    [T2Space Y] [SigmaCompactSpace Y]
    (h : Y × ℝ → F) (T : Y × ℝ → ℝ)
    (hh : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ h)
    (hT : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ T) (a : F) (c : ℝ)
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ c →
      Surjective (mfderiv I 𝓘(ℝ, F) (fun z => h (z, τ)) y))
    (hface : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) = c →
      Surjective (mfderiv I 𝓘(ℝ, F × ℝ) (fun z => (h (z, τ), T (z, τ))) y))
    {Q : Set Y} (hQ : IsCompact Q)
    (hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ c → y ∈ Q) :
    ∃ Ψ : Y ≃ₘ⟮I, I⟯ Y,
      (∃ K, IsCompact K ∧ ∀ y ∉ K, Ψ y = y) ∧
      Ψ '' {y | h (y, 0) = a ∧ T (y, 0) ≤ c} =
        {y | h (y, 1) = a ∧ T (y, 1) ≤ c} ∧
      Ψ '' {y | h (y, 0) = a ∧ T (y, 0) = c} =
        {y | h (y, 1) = a ∧ T (y, 1) = c} ∧
      ∀ {m : ℕ} {φ₀ : ClosedCell (m + 1) → Y},
        IsSmoothEmbedding (𝓡∂ (m + 1)) I ∞ φ₀ →
        range φ₀ = {y | h (y, 0) = a ∧ T (y, 0) ≤ c} →
        IsSmoothEmbedding (𝓡∂ (m + 1)) I ∞ (Ψ ∘ φ₀) ∧
        range (Ψ ∘ φ₀) = {y | h (y, 1) = a ∧ T (y, 1) ≤ c} ∧
        (range (φ₀ ∘ cellBoundaryInclusion (m + 1)) =
          {y | h (y, 0) = a ∧ T (y, 0) = c} →
        range ((Ψ ∘ φ₀) ∘ cellBoundaryInclusion (m + 1)) =
          {y | h (y, 1) = a ∧ T (y, 1) = c}) := by
  obtain ⟨Ψ, hK, himage, hboundary⟩ :=
    DifferentialGeometry.Topology.FiberBundle.exists_diffeomorph_face_of_compact_trace_core h T hh hT a c hreg hface hQ hloc
  refine ⟨Ψ, hK, himage, hboundary, ?_⟩
  intro m φ₀ hφ₀ hr
  refine ⟨hφ₀.diffeomorph_comp Ψ, ?_, ?_⟩
  · rw [range_comp, hr, himage]
  · intro hb
    rw [comp_assoc, range_comp, hb, hboundary]

end DifferentialGeometry.Topology
