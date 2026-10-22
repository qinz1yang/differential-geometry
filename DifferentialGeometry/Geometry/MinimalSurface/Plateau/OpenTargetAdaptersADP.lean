import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ConvexContainerR6A
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenTargetDifferential
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenTargetExtension
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDiskCriterion
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDiskExtension
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.NoTransverseTransportR15T
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Restriction
import DifferentialGeometry.Geometry.MinimalSurface.MorreyLeastAreaSmoothAT
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Operator.Restriction
import DifferentialGeometry.Topology.Manifold.OpenTarget
import DifferentialGeometry.Topology.Embedding.TransverseIntersectionLimit

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem smoothDiskExtension_liftToOpen_ADP {O : Opens M} {v : C(closedDisk, M)} {V₀ : ℂ → M}
    (hV : SmoothDiskExtension (E := E) v V₀) (hO : Set.range v ⊆ O) :
    ∃ V : ℂ → O, SmoothDiskExtension (E := E) (liftToOpen_AT v hO) V ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (Subtype.val ∘ V) =ᶠ[𝓝 z] V₀ :=
  SmoothDiskExtension.exists_open_corestriction O (u := liftToOpen_AT v hO) (U := V₀) hV

theorem smoothDiskExtension_trimmed_liftToOpen_ADP
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M} {q : C(closedDisk, M)}
    (hq : IsMorreyDisk g γ q) {O : Opens M} {r₂ : ℝ}
    (hr₀ : 0 ≤ r₂) (hr₁ : r₂ < 1) (hO : Set.range (affineSubdisk q 0 r₂) ⊆ O) :
    ∃ V : ℂ → O, SmoothDiskExtension (E := E) (liftToOpen_AT (affineSubdisk q 0 r₂) hO) V :=
  (smoothDiskExtension_liftToOpen_ADP
    (hq.smoothDiskExtension_affineSubdisk 0 r₂ hr₀ (by simpa using hr₁)) hO).imp
      fun _ h => h.1

section Glue

variable [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem diskWeakJordanTrace_of_comp_val_ADP {O : Opens M} {Γ : freeLoop O} {γ : freeLoop M}
    (hγγ : ∀ θ, (Γ θ : M) = γ θ) {q : C(closedDisk, O)}
    (hw : DiskWeakJordanTrace γ ((⟨Subtype.val, continuous_subtype_val⟩ : C(O, M)).comp q)) :
    DiskWeakJordanTrace Γ q := by
  obtain ⟨σ, hσ, htr⟩ := hw
  refine ⟨σ, hσ, ?_⟩
  ext θ
  have h := congrArg (fun f : freeLoop M => f θ) htr
  change (q (diskBoundary θ) : M) = γ (σ θ) at h
  change (q (diskBoundary θ) : M) = (Γ (σ θ) : M)
  rw [h, hγγ]

theorem morrey_of_open_inclusion_one_sided_ADP
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (O : Opens M)
    {Γ : freeLoop O} {u : C(closedDisk, O)} (hu : IsMorreyDisk (g.restrictOpen O) Γ u)
    {qO : C(closedDisk, O)} {QO : ℂ → O} (hQO : SmoothDiskExtension (E := E) qO QO)
    (hqOΓ : DiskWeakJordanTrace Γ qO)
    (hq : IsMorreyDisk g ((⟨Subtype.val, continuous_subtype_val⟩ : C(O, M)).comp Γ)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(O, M)).comp qO)) :
    IsMorreyDisk g ((⟨Subtype.val, continuous_subtype_val⟩ : C(O, M)).comp Γ)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(O, M)).comp u) := by
  let ι : C(O, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have harea : ∀ w : C(closedDisk, O),
      riemannianDiskArea (g.restrictOpen O) w = riemannianDiskArea g (ι.comp w) :=
    fun w => riemannianDiskArea_restrictOpen g O w
  refine isMorreyDisk_of_minimizesLipschitz g ?_ ?_ ?_ ?_ ?_ ?_
  · exact (diskSmoothInterior_open_inclusion_iff O u).mpr hu.smoothInterior
  · intro z hz
    exact (diskMapConformalAt_restrictOpen g O (diskExtension u) z).mp (hu.conformal z hz)
  · intro z hz
    have hc : ContinuousAt (diskExtension u) z :=
      (u.continuous.comp diskRetraction_lipschitz.continuous).continuousAt
    exact (diskMapTension_restrictOpen g O (diskExtension u) z hc).symm.trans
      (hu.harmonic z hz)
  · have h := hu.finiteEnergy
    have e : diskMapEnergyDensity (g.restrictOpen O) (diskExtension u) =
        diskMapEnergyDensity g (diskExtension (ι.comp u)) :=
      funext fun z => diskMapEnergyDensity_restrictOpen g O (diskExtension u) z
    rw [e] at h
    exact h
  · exact diskWeakJordanTrace_comp_val_AT (fun _ => rfl) hu.trace
  · intro v hv hvL
    calc riemannianDiskArea g (ι.comp u) = riemannianDiskArea (g.restrictOpen O) u :=
          (harea u).symm
      _ ≤ riemannianDiskArea (g.restrictOpen O) qO :=
          hu.minimizesLipschitz qO hqOΓ (hQO.lipschitz (g.restrictOpen O))
      _ = riemannianDiskArea g (ι.comp qO) := harea qO
      _ ≤ riemannianDiskArea g v := hq.minimizesLipschitz v hv hvL

theorem morrey_restrictOpen_of_range_ADP
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (O : Opens M) {γ : freeLoop M} {Γ : freeLoop O}
    (hγγ : ∀ θ, (Γ θ : M) = γ θ) {q : C(closedDisk, M)} (hq : IsMorreyDisk g γ q)
    (hqO : Set.range q ⊆ O) :
    IsMorreyDisk (g.restrictOpen O) Γ (liftToOpen_AT q hqO) := by
  let ι : C(O, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let u : C(closedDisk, O) := liftToOpen_AT q hqO
  have harea : ∀ w : C(closedDisk, O),
      riemannianDiskArea (g.restrictOpen O) w = riemannianDiskArea g (ι.comp w) :=
    fun w => riemannianDiskArea_restrictOpen g O w
  refine isMorreyDisk_of_minimizesLipschitz (g.restrictOpen O) ?_ ?_ ?_ ?_ ?_ ?_
  · exact (diskSmoothInterior_open_inclusion_iff O u).mp hq.smoothInterior
  · intro z hz
    exact (diskMapConformalAt_restrictOpen g O (diskExtension u) z).mpr (hq.conformal z hz)
  · intro z hz
    have hc : ContinuousAt (diskExtension u) z :=
      (u.continuous.comp diskRetraction_lipschitz.continuous).continuousAt
    exact (diskMapTension_restrictOpen g O (diskExtension u) z hc).trans (hq.harmonic z hz)
  · have h := hq.finiteEnergy
    have e : diskMapEnergyDensity g (diskExtension q) =
        diskMapEnergyDensity (g.restrictOpen O) (diskExtension u) :=
      funext fun z => (diskMapEnergyDensity_restrictOpen g O (diskExtension u) z).symm
    rw [e] at h
    exact h
  · exact diskWeakJordanTrace_liftToOpen_AT hγγ hq.trace hqO
  · intro v hv hvL
    have hvM : DiskWeakJordanTrace γ (ι.comp v) := diskWeakJordanTrace_comp_val_AT hγγ hv
    have hvLM : ∃ L : ℝ≥0, ∀ z w : closedDisk,
        riemannianEDistOf g ((ι.comp v) z) ((ι.comp v) w) ≤ (L : ℝ≥0∞) * edist z w := by
      obtain ⟨L, hL⟩ := hvL
      exact ⟨L, fun z w =>
        (riemannianEDistOf_le_restrictOpen g O (v z) (v w)).trans (hL z w)⟩
    calc riemannianDiskArea (g.restrictOpen O) u = riemannianDiskArea g q := harea u
      _ ≤ riemannianDiskArea g (ι.comp v) := hq.minimizesLipschitz _ hvM hvLM
      _ = riemannianDiskArea (g.restrictOpen O) v := (harea v).symm

theorem morrey_of_open_inclusion_of_smooth_morrey_ADP
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (O : Opens M) {γ : freeLoop M} {Γ : freeLoop O}
    (hγγ : ∀ θ, (Γ θ : M) = γ θ) {q : C(closedDisk, M)} (hq : IsMorreyDisk g γ q)
    {Q : ℂ → M} (hQ : SmoothDiskExtension (E := E) q Q) (hqO : Set.range q ⊆ O)
    {u : C(closedDisk, O)} (hu : IsMorreyDisk (g.restrictOpen O) Γ u) :
    IsMorreyDisk g γ ((⟨Subtype.val, continuous_subtype_val⟩ : C(O, M)).comp u) := by
  obtain ⟨QO, hQO, -⟩ := smoothDiskExtension_liftToOpen_ADP hQ hqO
  have hγ : (⟨Subtype.val, continuous_subtype_val⟩ : C(O, M)).comp Γ = γ :=
    ContinuousMap.ext hγγ
  have hqΓ : DiskWeakJordanTrace Γ (liftToOpen_AT q hqO) :=
    diskWeakJordanTrace_of_comp_val_ADP hγγ hq.trace
  have h := morrey_of_open_inclusion_one_sided_ADP O hu hQO hqΓ (by rw [hγ]; exact hq)
  rwa [hγ] at h

end Glue

section NoTransverse

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem noTransverse_open_inclusion_ADP {O : Opens M} {v : ℂ → O} {x y : ℂ} :
    Function.Surjective
        ((show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v x).coprod
          (-(show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v y))) ↔
      Function.Surjective
        ((show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => (v z : M)) x).coprod
          (-(show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => (v z : M)) y))) := by
  have hx := DifferentialGeometry.Topology.mfderiv_subtypeVal_comp
    (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, E)) O v x
  have hy := DifferentialGeometry.Topology.mfderiv_subtypeVal_comp
    (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, E)) O v y
  have e : (fun z => (v z : M)) = Subtype.val ∘ v := rfl
  rw [e, hx, hy]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem injective_mfderiv_open_inclusion_ADP {O : Opens M} {v : ℂ → O} {x : ℂ} :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => (v z : M)) x) ↔
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v x) := by
  have hx := DifferentialGeometry.Topology.mfderiv_subtypeVal_comp
    (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, E)) O v x
  have e : (fun z => (v z : M)) = Subtype.val ∘ v := rfl
  rw [e, hx]
  exact Iff.rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem noTransverse_pred_open_inclusion_ADP {O : Opens M} {v : ℂ → O} {S : Set ℂ} :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → v x = v y →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v x) →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v y) →
      ¬ Function.Surjective
        ((show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v x).coprod
          (-(show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v y)))) ↔
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (v x : M) = (v y : M) →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => (v z : M)) x) →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => (v z : M)) y) →
      ¬ Function.Surjective
        ((show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => (v z : M)) x).coprod
          (-(show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => (v z : M)) y)))) := by
  constructor
  · intro h x hx y hy hxy hv hix hiy hsurj
    exact h x hx y hy hxy (Subtype.ext hv)
      ((injective_mfderiv_open_inclusion_ADP (O := O) (v := v) (x := x)).mp hix)
      ((injective_mfderiv_open_inclusion_ADP (O := O) (v := v) (x := y)).mp hiy)
      ((noTransverse_open_inclusion_ADP (O := O) (v := v) (x := x) (y := y)).mpr hsurj)
  · intro h x hx y hy hxy hv hix hiy hsurj
    exact h x hx y hy hxy (congrArg Subtype.val hv)
      ((injective_mfderiv_open_inclusion_ADP (O := O) (v := v) (x := x)).mpr hix)
      ((injective_mfderiv_open_inclusion_ADP (O := O) (v := v) (x := y)).mpr hiy)
      ((noTransverse_open_inclusion_ADP (O := O) (v := v) (x := x) (y := y)).mp hsurj)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem noTransverse_of_trimmed_open_ADP {q : C(closedDisk, M)} {ρ₀ r : ℝ}
    (hcol : ∀ z w : closedDisk, ρ₀ < ‖(z : ℂ)‖ → q z = q w → z = w)
    (hr : 0 < r) (hρr : ρ₀ < r) {O : Opens M} {qO : C(closedDisk, O)}
    (hqO : (⟨Subtype.val, continuous_subtype_val⟩ : C(O, M)).comp qO = affineSubdisk q 0 r)
    (hO : ∀ u ∈ Metric.ball (0 : ℂ) 1, ∀ v ∈ Metric.ball (0 : ℂ) 1,
      u ≠ v → diskExtension qO u = diskExtension qO v →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension qO) u) →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension qO) v) →
      ¬ Function.Surjective
        ((show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension qO) u).coprod
          (-(show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension qO) v)))) :
    ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1,
      x ≠ y → diskExtension q x = diskExtension q y →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) x) →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) y) →
      ¬ Function.Surjective
        ((show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) x).coprod
          (-(show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) y))) := by
  have hfun' : ∀ z, ((diskExtension qO z : O) : M) = diskExtension (affineSubdisk q 0 r) z :=
    fun z => by
      rw [← hqO]
      rfl
  have hfun : (fun z => ((diskExtension qO z : O) : M)) = diskExtension (affineSubdisk q 0 r) :=
    funext hfun'
  have h := (noTransverse_pred_open_inclusion_ADP (O := O) (v := diskExtension qO)
    (S := Metric.ball 0 1)).mp hO
  rw [hfun] at h
  refine noTransverse_of_trimmed_R15T hcol hr hρr ?_
  intro u hu v hv huv heq hiu hiv
  exact h u hu v hv huv ((hfun' u).trans (heq.trans (hfun' v).symm)) hiu hiv

theorem noTransverse_of_c1_limit_open_trimmed_ADP {q : C(closedDisk, M)} {ρ₀ r : ℝ}
    (hcol : ∀ z w : closedDisk, ρ₀ < ‖(z : ℂ)‖ → q z = q w → z = w)
    (hr : 0 < r) (hρr : ρ₀ < r) {O : Opens M} {qO : C(closedDisk, O)} {QO : ℂ → O}
    (hQO : SmoothDiskExtension (E := E) qO QO)
    (hqO : (⟨Subtype.val, continuous_subtype_val⟩ : C(O, M)).comp qO = affineSubdisk q 0 r)
    {v : ℕ → ℂ → O}
    (hv : ∀ᶠ n in atTop, MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (v n) (Metric.ball (0 : ℂ) 1))
    (hinj : ∀ᶠ n in atTop, InjOn (v n) (Metric.ball (0 : ℂ) 1))
    (hval : ∀ p : O, ∀ x ∈ Metric.ball (0 : ℂ) 1,
      diskExtension qO x ∈ (extChartAt 𝓘(ℝ, E) p).source →
      Tendsto (fun n => extChartAt 𝓘(ℝ, E) p (v n x)) atTop
        (𝓝 (extChartAt 𝓘(ℝ, E) p (diskExtension qO x))))
    (hchart : ∀ p : O, ∀ K : Set ℂ, IsCompact K →
      K ⊆ Metric.ball (0 : ℂ) 1 ∩ diskExtension qO ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      ∀ᶠ n in atTop, MapsTo (v n) K (extChartAt 𝓘(ℝ, E) p).source)
    (hder : ∀ p : O, ∀ K : Set ℂ, IsCompact K →
      K ⊆ Metric.ball (0 : ℂ) 1 ∩ diskExtension qO ⁻¹' (extChartAt 𝓘(ℝ, E) p).source →
      TendstoUniformlyOn
        (fun n x => fderiv ℝ (fun z => extChartAt 𝓘(ℝ, E) p (v n z)) x)
        (fun x => fderiv ℝ (fun z => extChartAt 𝓘(ℝ, E) p (diskExtension qO z)) x) atTop K) :
    ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1,
      x ≠ y → diskExtension q x = diskExtension q y →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) x) →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) y) →
      ¬ Function.Surjective
        ((show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) x).coprod
          (-(show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) y))) := by
  have hf₀ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension qO) (Metric.ball (0 : ℂ) 1) :=
    (show ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension qO) (Metric.ball (0 : ℂ) 1) from
      hQO.smoothUpToBoundary.interior).of_le (by simp)
  refine noTransverse_of_trimmed_open_ADP hcol hr hρr hqO ?_
  intro u hu w hw huw heq _ _
  exact DifferentialGeometry.Topology.Manifold.not_surjective_coprod_mfderiv_of_injective_c1_limit
    Metric.isOpen_ball hv hf₀ hinj hval hchart hder hu hw huw heq

end NoTransverse

section Carrier

variable [T2Space M]

theorem convex_container_in_carrier_ADP (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {a : ℝ} (ha : 0 < a)
    (hcpt : IsCompact (closure {x | ρ x < a}))
    (hcvx : ∀ x, 0 ≤ ρ x → ρ x < a → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x ≠ 0 ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 → 0 < hessFun g ρ x v v)
    {S : Set M} (hS : IsCompact S) (hSconn : IsPreconnected S) (hneg : ∀ x ∈ S, ρ x < 0) :
    ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ (∀ x ∈ S, ρ x < -b - δ) ∧
      (∀ x, -b - δ ≤ ρ x → ρ x ≤ -b → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x ≠ 0 ∧
        ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 → 0 < hessFun g ρ x v v) ∧
      ∀ x₀ ∈ S, IsCompact (connectedComponentIn {x | ρ x ≤ -b} x₀) ∧
        S ⊆ interior (connectedComponentIn {x | ρ x ≤ -b} x₀) ∧
        frontier (connectedComponentIn {x | ρ x ≤ -b} x₀) ⊆ {x | ρ x = -b} ∧
        connectedComponentIn {x | ρ x ≤ -b} x₀ ⊆ {x | ρ x < a} ∧
        connectedComponentIn {x | ρ x ≤ -b} x₀ ⊆ {x | ρ x ≤ 0} := by
  obtain ⟨b, δ, hb, hδ, hSb, hlayer, hcomp⟩ :=
    strictly_convex_container_R6A g hρ ha hcpt hcvx hS hSconn hneg
  refine ⟨b, δ, hb, hδ, hSb, hlayer, fun x₀ hx₀ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hcomp x₀ hx₀
  have hsub : connectedComponentIn {x | ρ x ≤ -b} x₀ ⊆ {x | ρ x ≤ -b} :=
    connectedComponentIn_subset _ _
  refine ⟨h1, h2, h3, fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : ρ x ≤ -b := hsub hx
    change ρ x < a
    linarith
  · have hx' : ρ x ≤ -b := hsub hx
    change ρ x ≤ 0
    linarith

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem isCompact_preimage_val_of_subset_ADP {U : Opens M} {K : Set M} (hK : IsCompact K)
    (hKU : K ⊆ U) : IsCompact (Subtype.val ⁻¹' K : Set U) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
    Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)]
  exact hK

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem frontier_preimage_val_subset_ADP {U : Opens M} (K : Set M) :
    frontier (Subtype.val ⁻¹' K : Set U) ⊆ Subtype.val ⁻¹' frontier K :=
  continuous_subtype_val.frontier_preimage_subset K

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem preimage_val_interior_subset_ADP {U : Opens M} (K : Set M) :
    Subtype.val ⁻¹' interior K ⊆ interior (Subtype.val ⁻¹' K : Set U) :=
  preimage_interior_subset_interior_preimage continuous_subtype_val

theorem convex_layer_restrictOpen_ADP (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : Opens M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) U) {ρ : M → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {d : ℝ}
    (hG : ∀ x : U, ρ (x : M) < d → G.inner x = (g.restrictOpen U).inner x) {x : U}
    (hx : ρ (x : M) < d)
    (hlayer : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ (x : M) ≠ 0 ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) (x : M), v ≠ 0 → 0 < hessFun g ρ (x : M) v v) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y : U => ρ (y : M)) x ≠ 0 ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 →
        0 < hessFun G (fun y : U => ρ (y : M)) x v v := by
  have hW : IsOpen {y : U | ρ (y : M) < d} :=
    isOpen_lt (hρ.continuous.comp continuous_subtype_val) continuous_const
  refine ⟨fun h0 => hlayer.1 ?_, fun v hv => ?_⟩
  · have hc := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ)) x
      (hρ.mdifferentiable (by simp) (x : M))
      (hasMFDerivAt_subtype_val (I := 𝓘(ℝ, E)) U x).mdifferentiableAt
    rw [mfderiv_subtype_val] at hc
    have h0' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (ρ ∘ (Subtype.val : U → M)) x = 0 := h0
    rw [hc] at h0'
    exact h0'
  · rw [DifferentialGeometry.hessFun_apply_congr_metric (g.restrictOpen U) G hW hG
      (fun y : U => ρ (y : M)) hx v v,
      hessFun_restrictOpen_of_contMDiff g U ρ hρ x v v, mfderiv_subtype_val_apply]
    exact hlayer.2 v hv

theorem convex_container_carrier_U_ADP (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {a : ℝ} (ha : 0 < a)
    (hcpt : IsCompact (closure {x | ρ x < a}))
    (hcvx : ∀ x, 0 ≤ ρ x → ρ x < a → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x ≠ 0 ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 → 0 < hessFun g ρ x v v)
    {U : Opens M} (hU : (U : Set M) = {x | ρ x < a}) (G : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (hG : ∀ x : U, ρ (x : M) ≤ 0 → G.inner x = (g.restrictOpen U).inner x)
    {S : Set M} (hS : IsCompact S) (hSconn : IsPreconnected S) (hneg : ∀ x ∈ S, ρ x < 0) :
    ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ (∀ x ∈ S, ρ x < -b - δ) ∧
      (∀ x : U, -b - δ ≤ ρ (x : M) → ρ (x : M) ≤ -b →
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y : U => ρ (y : M)) x ≠ 0 ∧
          ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 →
            0 < hessFun G (fun y : U => ρ (y : M)) x v v) ∧
      ∀ x₀ ∈ S, IsCompact (Subtype.val ⁻¹' connectedComponentIn {x | ρ x ≤ -b} x₀ : Set U) ∧
        (Subtype.val ⁻¹' S : Set U) ⊆
          interior (Subtype.val ⁻¹' connectedComponentIn {x | ρ x ≤ -b} x₀ : Set U) ∧
        frontier (Subtype.val ⁻¹' connectedComponentIn {x | ρ x ≤ -b} x₀ : Set U) ⊆
          {x : U | ρ (x : M) = -b} ∧
        (Subtype.val ⁻¹' connectedComponentIn {x | ρ x ≤ -b} x₀ : Set U) ⊆
          {x : U | ρ (x : M) ≤ -b} ∧
        ∀ x ∈ (Subtype.val ⁻¹' connectedComponentIn {x | ρ x ≤ -b} x₀ : Set U),
          G.inner x = (g.restrictOpen U).inner x := by
  obtain ⟨b, δ, hb, hδ, hSb, hlayer, hcomp⟩ :=
    convex_container_in_carrier_ADP g hρ ha hcpt hcvx hS hSconn hneg
  refine ⟨b, δ, hb, hδ, hSb, fun x h1 h2 => ?_, fun x₀ hx₀ => ?_⟩
  · exact convex_layer_restrictOpen_ADP g U G hρ (d := 0) (fun y hy => hG y hy.le)
      (by linarith) (hlayer _ h1 h2)
  · obtain ⟨hKc, hSK, hfr, hKa, hK0⟩ := hcomp x₀ hx₀
    have hKU : connectedComponentIn {x | ρ x ≤ -b} x₀ ⊆ U := by
      intro x hx
      rw [hU]
      exact hKa hx
    have hKb : connectedComponentIn {x | ρ x ≤ -b} x₀ ⊆ {x | ρ x ≤ -b} :=
      connectedComponentIn_subset _ _
    refine ⟨isCompact_preimage_val_of_subset_ADP hKc hKU,
      fun x hx => preimage_val_interior_subset_ADP _ (hSK hx),
      fun x hx => frontier_preimage_val_subset_ADP _ hx |> fun h => hfr h, fun x hx => hKb hx,
      fun x hx => hG x (hK0 hx)⟩

end Carrier

end DifferentialGeometry.Geometry
