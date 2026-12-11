module

public import DifferentialGeometry.Geometry.Measure.Area.OpenTarget
public import DifferentialGeometry.Geometry.MinimalSurface.MorreyLeastArea

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology Set
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def morreyLeastAreaS (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (W : Set M) (γ : freeLoop M) : ℝ :=
  sInf ((fun v : C(closedDisk, M) => riemannianDiskArea g v) ''
    {v | DiskSmoothUpToBoundary (E := E) v ∧ DiskWeakJordanTrace γ v ∧ Set.range v ⊆ W})

omit [FiniteDimensional ℝ E] in
theorem morreyLeastAreaS_nonneg (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (W : Set M)
    (γ : freeLoop M) : 0 ≤ morreyLeastAreaS g W γ := by
  apply Real.sInf_nonneg
  rintro _ ⟨v, _, rfl⟩
  exact riemannianDiskArea_nonneg g v

omit [FiniteDimensional ℝ E] in
theorem morreyLeastAreaS_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {W : Set M}
    {γ : freeLoop M} {v : C(closedDisk, M)} (hv : DiskSmoothUpToBoundary (E := E) v)
    (hw : DiskWeakJordanTrace γ v) (hW : Set.range v ⊆ W) :
    morreyLeastAreaS g W γ ≤ riemannianDiskArea g v := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    exact riemannianDiskArea_nonneg g w
  · exact ⟨v, ⟨hv, hw, hW⟩, rfl⟩

theorem IsMorreyDisk.area_eq_morreyLeastAreaS [T3Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {W : Set M} (hd : Module.finrank ℝ E = 3)
    {γ : freeLoop M} (hγ : IsSmoothEmbeddedLoop (E := E) γ) {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u) (hW : Set.range u ⊆ W) :
    riemannianDiskArea g u = morreyLeastAreaS g W γ := by
  obtain ⟨U, hU⟩ := hu.exists_smooth_extension g hd hγ
  have hS : morreyLeastAreaS g W γ ≤ riemannianDiskArea g u :=
    morreyLeastAreaS_le g hU.smoothUpToBoundary hu.trace hW
  have hL : morreyLeastArea g W γ ≤ morreyLeastAreaS g W γ := by
    refine le_csInf ⟨riemannianDiskArea g u, u,
      ⟨hU.smoothUpToBoundary, hu.trace, hW⟩, rfl⟩ ?_
    rintro _ ⟨v, ⟨hv, hw, hWv⟩, rfl⟩
    exact morreyLeastArea_le g hw hWv (hv.exists_lipschitz g)
  exact le_antisymm ((hu.area_eq_morreyLeastArea_of_lipschitz hW (hU.lipschitz g)).trans_le hL) hS

theorem morreyLeastAreaS_eq_morreyLeastArea [T3Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {W : Set M} (hd : Module.finrank ℝ E = 3)
    {γ : freeLoop M} (hγ : IsSmoothEmbeddedLoop (E := E) γ) {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u) (hW : Set.range u ⊆ W) :
    morreyLeastAreaS g W γ = morreyLeastArea g W γ :=
  (hu.area_eq_morreyLeastAreaS hd hγ hW).symm.trans (hu.area_eq_morreyLeastArea hd hγ hW)

section OpenTarget

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

omit [FiniteDimensional ℝ E] in
theorem riemannianDiskArea_congr_inner {G G' : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {u : closedDisk → M} (h : ∀ z : closedDisk, G.inner (u z) = G'.inner (u z)) :
    riemannianDiskArea G u = riemannianDiskArea G' u := by
  unfold riemannianDiskArea riemannianArea
  congr 1
  funext z
  have h' : G.inner (diskExtension u z) = G'.inner (diskExtension u z) := h (diskRetraction z)
  unfold riemannianAreaDensity tangentTwoJacobian
  rw [h']

def liftToOpen {U : TopologicalSpace.Opens N} (v : C(closedDisk, N))
    (hU : Set.range v ⊆ U) : C(closedDisk, U) :=
  ⟨fun z => ⟨v z, hU (mem_range_self z)⟩, v.continuous.subtype_mk _⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] in
theorem diskSmoothUpToBoundary_liftToOpen {U : TopologicalSpace.Opens N}
    {v : C(closedDisk, N)} (hv : DiskSmoothUpToBoundary (E := E) v) (hU : Set.range v ⊆ U) :
    DiskSmoothUpToBoundary (E := E) (liftToOpen v hU) := by
  intro z hz
  have h := hv z hz
  exact (contMDiffWithinAt_subtypeVal_comp_iff (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, E)) U
    (diskExtension (liftToOpen v hU)) (Metric.closedBall (0 : ℂ) 1) z).mp h

theorem diskWeakJordanTrace_liftToOpen {U : TopologicalSpace.Opens N}
    {γU : freeLoop U} {γ : freeLoop N} (hγγ : ∀ θ, (γU θ : N) = γ θ)
    {v : C(closedDisk, N)} (hw : DiskWeakJordanTrace γ v) (hU : Set.range v ⊆ U) :
    DiskWeakJordanTrace γU (liftToOpen v hU) := by
  obtain ⟨σ, hσ, htr⟩ := hw
  refine ⟨σ, hσ, ?_⟩
  ext θ
  have h := congrArg (fun f : freeLoop N => f θ) htr
  change v (diskBoundary θ) = γ (σ θ) at h
  change v (diskBoundary θ) = (γU (σ θ) : N)
  rw [h, hγγ]

theorem diskWeakJordanTrace_comp_val {U : TopologicalSpace.Opens N}
    {γU : freeLoop U} {γ : freeLoop N} (hγγ : ∀ θ, (γU θ : N) = γ θ)
    {q : C(closedDisk, U)} (hw : DiskWeakJordanTrace γU q) :
    DiskWeakJordanTrace γ
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, N)).comp q) := by
  obtain ⟨σ, hσ, htr⟩ := hw
  refine ⟨σ, hσ, ?_⟩
  ext θ
  have h := congrArg (fun f : freeLoop U => f θ) htr
  change q (diskBoundary θ) = γU (σ θ) at h
  change (q (diskBoundary θ) : N) = γ (σ θ)
  rw [h, hγγ]

theorem morreyLeastAreaS_eq_area_open [T3Space N]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (U : TopologicalSpace.Opens N)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) U) {W : Set N} (hWU : W ⊆ U)
    (hG : ∀ x : U, (x : N) ∈ W → G.inner x = (g.restrictOpen U).inner x)
    (hd : Module.finrank ℝ E = 3) {γU : freeLoop U} {γ : freeLoop N}
    (hγγ : ∀ θ, (γU θ : N) = γ θ) (hγ : IsSmoothEmbeddedLoop (E := E) γU)
    {q : C(closedDisk, U)} (hq : IsMorreyDisk G γU q)
    (hqW : Set.range ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, N)).comp q) ⊆ W) :
    riemannianDiskArea g ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, N)).comp q) =
      morreyLeastAreaS g W γ := by
  let ι : C(U, N) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨Q, hQ⟩ := hq.exists_smooth_extension G hd hγ
  have hQι : SmoothDiskExtension (E := E) (ι.comp q) (ι ∘ Q) := hQ.comp ι contMDiff_subtype_val
  have hqS := hQι.smoothUpToBoundary
  have hweak : DiskWeakJordanTrace γ (ι.comp q) := diskWeakJordanTrace_comp_val hγγ hq.trace
  have hareaq : riemannianDiskArea g (ι.comp q) = riemannianDiskArea G q := by
    have h1 : riemannianDiskArea G q = riemannianDiskArea (g.restrictOpen U) q :=
      riemannianDiskArea_congr_inner (fun z => hG (q z) (hqW ⟨z, rfl⟩))
    rw [h1, riemannianDiskArea_restrictOpen]
    rfl
  apply le_antisymm
  · refine le_csInf ⟨_, ι.comp q, ⟨hqS, hweak, hqW⟩, rfl⟩ ?_
    rintro _ ⟨v, ⟨hv, hw, hWv⟩, rfl⟩
    have hvU : Set.range v ⊆ U := fun x hx => hWU (hWv hx)
    have hvS := diskSmoothUpToBoundary_liftToOpen hv hvU
    have hwU := diskWeakJordanTrace_liftToOpen hγγ hw hvU
    have h1 : riemannianDiskArea G q ≤ riemannianDiskArea G (liftToOpen v hvU) :=
      hq.minimizesLipschitz _ hwU (hvS.exists_lipschitz G)
    have h2 : riemannianDiskArea G (liftToOpen v hvU) = riemannianDiskArea g v := by
      have h3 : riemannianDiskArea G (liftToOpen v hvU) =
          riemannianDiskArea (g.restrictOpen U) (liftToOpen v hvU) :=
        riemannianDiskArea_congr_inner
          (fun z => hG (liftToOpen v hvU z) (hWv ⟨z, rfl⟩))
      rw [h3, riemannianDiskArea_restrictOpen]
      rfl
    rw [hareaq]
    exact h1.trans h2.le
  · exact morreyLeastAreaS_le g hqS hweak hqW

theorem exists_attained_morreyLeastAreaS_open [T3Space N]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (U : TopologicalSpace.Opens N)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) U) {W : Set N} (hWU : W ⊆ U)
    (hG : ∀ x : U, (x : N) ∈ W → G.inner x = (g.restrictOpen U).inner x)
    (hd : Module.finrank ℝ E = 3) {γU : freeLoop U} {γ : freeLoop N}
    (hγγ : ∀ θ, (γU θ : N) = γ θ) (hγ : IsSmoothEmbeddedLoop (E := E) γU)
    {q : C(closedDisk, U)} (hq : IsMorreyDisk G γU q)
    (hqW : Set.range ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, N)).comp q) ⊆ W) :
    ∃ v : C(closedDisk, N), DiskSmoothUpToBoundary (E := E) v ∧ DiskWeakJordanTrace γ v ∧
      Set.range v ⊆ W ∧ riemannianDiskArea g v = morreyLeastAreaS g W γ := by
  obtain ⟨Q, hQ⟩ := hq.exists_smooth_extension G hd hγ
  have hQι := hQ.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(U, N)) contMDiff_subtype_val
  exact ⟨_, hQι.smoothUpToBoundary, diskWeakJordanTrace_comp_val hγγ hq.trace, hqW,
    morreyLeastAreaS_eq_area_open g U G hWU hG hd hγγ hγ hq hqW⟩

end OpenTarget

end DifferentialGeometry.Geometry
