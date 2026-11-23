module

public import DifferentialGeometry.Analysis.Parabolic.ClosedCell.TimeDerivatives
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Sobolev
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Mixed
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Spacetime
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakPartialTree

@[expose] public section
section

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace EuclideanIteratedEmbedding

open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {d : ℕ} [NeZero d]

local notation "EuN" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem exists_contDiffOn_ae_eq_of_memWkp_two
    {u : EuN → ℝ} {Ω : Set EuN} (hΩ : IsOpen Ω) {m k : ℕ}
    (hkm : (m : ℝ) + (d : ℝ) / 2 < k)
    (hu : MemWkp (d := d) k 2 u Ω) :
    ∃ v : EuN → ℝ, ContDiffOn ℝ m v Ω ∧ u =ᵐ[volume.restrict Ω] v := by
  by_cases hd : d = 0
  · subst d
    have heq : u = fun _ => u 0 := funext fun x => congrArg u (Subsingleton.elim x 0)
    exact ⟨u, heq ▸ contDiffOn_const, EventuallyEq.rfl⟩
  · let : NeZero d := ⟨hd⟩
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_contDiffOn_ae_eq_of_memWkp
      (d := d) hΩ (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num) hkm hu

omit [NeZero d] in
theorem contDiffOn_of_continuousOn_of_memWkp_two
    {u : EuN → ℝ} {Ω : Set EuN} (hΩ : IsOpen Ω) {m k : ℕ}
    (hkm : (m : ℝ) + (d : ℝ) / 2 < k) (hu_cont : ContinuousOn u Ω)
    (hu : MemWkp (d := d) k 2 u Ω) :
    ContDiffOn ℝ m u Ω := by
  obtain ⟨v, hv, huv⟩ := exists_contDiffOn_ae_eq_of_memWkp_two hΩ hkm hu
  exact hv.congr (Measure.eqOn_open_of_ae_eq huv hΩ hu_cont hv.continuousOn)

end EuclideanIteratedEmbedding
end Sobolev
end Analysis
end DifferentialGeometry

end
end

section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem contDiffOn_of_continuousOn_mixed_weak_partial_tree
    {a b : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {m K : ℕ}
    (hKm : (m : ℝ) + (d + 1 : ℝ) / 2 < K)
    (u : ℝ × E → ℝ) (hu : ContinuousOn u (Ioo a b ×ˢ Ω))
    (Y : ∀ n : ℕ, (Fin n → Fin (d + 1)) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hroot : Y 0 (fun i => Fin.elim0 i)
      =ᵐ[(volume.restrict (Icc a b)).prod (volume.restrict Ω)] u)
    (hweak : ∀ n < K, ∀ α i (φ : ℝ × E → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, Y n α q * fderiv ℝ φ q
        (Fin.cases (1, 0) (fun l => (0, EuclideanSpace.single l 1)) i)
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        -∫ q, Y (n + 1) (Fin.cons i α) q * φ q
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) :
    ContDiffOn ℝ m u (Ioo a b ×ˢ Ω) := by
  let e := EuclideanSpace.finSuccEquivProd d
  let Ω₁ := e ⁻¹' (Ioo a b ×ˢ Ω)
  have hΩ₁ : IsOpen Ω₁ := (isOpen_Ioo.prod hΩ).preimage e.continuous
  obtain ⟨Z, hZ, hZweak⟩ := exists_lp_spacetime_weak_partial_tree K Y hweak
  have hmem : MemWkp K 2 (Z 0 (fun i => Fin.elim0 i)) Ω₁ :=
    memWkp_of_finite_weak_partial_tree (by norm_num) hΩ₁ K
      (fun n α x => Z n α x) (fun n _ α => Lp.memLp (Z n α)) hZweak
  have hν : (volume : Measure (ℝ × E)).restrict (Ioo a b ×ˢ Ω) =
      (volume.restrict (Icc a b)).prod (volume.restrict Ω) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have he : MeasurePreserving e (volume.restrict Ω₁)
      ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) := by
    have h := (EuclideanSpace.measurePreserving_finSuccEquivProd d).restrict_preimage_emb
      e.toHomeomorph.measurableEmbedding (Ioo a b ×ˢ Ω)
    simpa only [hν] using h
  have hzu : Z 0 (fun i => Fin.elim0 i) =ᵐ[volume.restrict Ω₁] u ∘ e :=
    (hZ 0 (fun i => Fin.elim0 i)).trans (he.quasiMeasurePreserving.ae hroot)
  have huMem : MemWkp K 2 (u ∘ e) Ω₁ :=
    (MemWkp_congr_ae (by norm_num) hΩ₁ hzu).mp hmem
  have huCont : ContinuousOn (u ∘ e) Ω₁ :=
    hu.comp e.continuous.continuousOn (fun _ hx => hx)
  have huDiff : ContDiffOn ℝ m (u ∘ e) Ω₁ :=
    EuclideanIteratedEmbedding.contDiffOn_of_continuousOn_of_memWkp_two
      hΩ₁ (by simpa only [Nat.cast_add, Nat.cast_one] using hKm) huCont huMem
  have hcomp := huDiff.comp e.symm.contDiff.contDiffOn
    (show MapsTo e.symm (Ioo a b ×ˢ Ω) Ω₁ from fun p hp => by
      simpa only [Ω₁, mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hp)
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using hcomp

theorem contDiffOn_of_continuousOn_finite_time_weak_partial_trees
    {a b : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {m K : ℕ}
    (hKm : (m : ℝ) + (d + 1 : ℝ) / 2 < K)
    (u : ℝ × E → ℝ) (hu : ContinuousOn u (Ioo a b ×ˢ Ω))
    (U : Fin (K + 1) → ∀ n : ℕ, (Fin n → Fin d) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hroot : U 0 0 (fun i => Fin.elim0 i)
      =ᵐ[(volume.restrict (Icc a b)).prod (volume.restrict Ω)] u)
    (hspace : ∀ j n, j.val + n < K → ∀ α i, ∀ᵐ t ∂volume.restrict (Icc a b),
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => U j (n + 1) (Fin.cons i α) (t, x)) (fun x => U j n α (t, x)) Ω)
    (htime : ∀ (j : Fin K) n, j.val + n < K → ∀ α (φ : ℝ × E → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, U j.castSucc n α q * fderiv ℝ φ q (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        -∫ q, U j.succ n α q * φ q
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) :
    ContDiffOn ℝ m u (Ioo a b ×ˢ Ω) := by
  obtain ⟨Y, hYroot, hYweak⟩ := exists_lp_mixed_weak_partial_tree_of_finite_time_trees
    (by norm_num) K U hspace htime
  apply contDiffOn_of_continuousOn_mixed_weak_partial_tree hΩ hKm u hu Y _ hYweak
  simpa only [hYroot] using hroot

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Analysis.Sobolev.Euclidean
  (contDiffOn_of_continuousOn_finite_time_weak_partial_trees)

local instance Regularity.instChartedSpaceEuclideanHalfSpaceHAddNatOfNatClosedCell (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m

private local instance (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  closedCellIsManifold m

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "V" => EuclideanSpace ℝ (Fin (m + 1))
local notation "W" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

attribute [local instance] DifferentialGeometry.Analysis.Laplacian.MetricExtension.ClosedCellCoefficients.instT2SpaceEuclideanSpaceRealFinHAddNatOfNat_differentialGeometry

local instance Regularity.instMeasurableSpaceEuclideanSpaceRealFinFinrankHAddNatOfNat_differentialGeometry : MeasurableSpace W :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ V)) → ℝ)

theorem contDiffOn_of_continuousOn_weighted_weak_equation
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn D g)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (Ω : Set W) (hΩ : IsOpen Ω) :
    let z : W := (toEuclidean (E := V)) c -
      r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)
    let Ψ : W → M := fun y => Φ ((toEuclidean (E := V)).symm y)
    let Q : ℝ × W → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      fun q => Matrix.of (fun i j => pullbackMetricCoefficients (g q.1) Ψ q.2
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    let Ωh := (fun x => z + r • x) ⁻¹' Ω
    IsCompact (closure Ωh) →
    closure Ωh ⊆ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target →
    ∀ (U : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
      (K : Fin (Module.finrank ℝ V) →
        Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
      (u : ℝ × W → ℝ),
      (U =ᵐ[(volume.restrict (Icc a b)).prod (volume.restrict Ω)] u) →
      ContinuousOn u (Ioo a b ×ˢ Ω) →
      (∀ i, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv i
        (fun x => K i (t, x)) (fun x => U (t, x)) Ω) →
      (∀ φ : ℝ × W → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ q, Real.sqrt (Q q).det * U q * fderiv ℝ φ q (1, 0)
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
          ∑ j, ∫ q, (∑ i, (Real.sqrt (Q q).det * (Q q)⁻¹ i j) * K i q) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1)
              ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) →
      ∀ {a' b' : ℝ}, a < a' → b' < b → ∀ {Ω₀ : Set W},
        IsOpen Ω₀ → closure Ω₀ ⊆ Ωh →
        ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × W => u (q.1, z + r • q.2))
          (Ioo a' b' ×ˢ Ω₀) := by
  intro z Ψ Q Ωh hΩhc hΩhs U K u hU hu hspatial hweak a' b' haa hbb Ω₀ hΩ₀ hΩ₀Ω
  let ν := (volume.restrict (Icc a' b')).prod (volume.restrict Ω₀)
  let νh := (volume.restrict (Icc a b)).prod (volume.restrict Ωh)
  have hν : ν ≤ νh := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc haa.le hbb.le) le_rfl)
    (Measure.restrict_mono (subset_closure.trans hΩ₀Ω) le_rfl)
  have hmap := quasiMeasurePreserving_prod_add_smul_restrict
    (volume.restrict (Icc a b)) volume z hr.ne' Ω
  have hUlocal : (fun q : ℝ × W => U (q.1, z + r • q.2)) =ᵐ[ν]
      fun q => u (q.1, z + r • q.2) :=
    (hmap.ae hU).filter_mono (ae_mono hν)
  have hulocal : ContinuousOn (fun q : ℝ × W => u (q.1, z + r • q.2))
      (Ioo a' b' ×ˢ Ω₀) := by
    apply hu.comp (by fun_prop)
    intro q hq
    exact ⟨⟨haa.trans hq.1.1, hq.1.2.trans hbb⟩, hΩ₀Ω (subset_closure hq.2)⟩
  rw [contDiffOn_infty]
  intro s
  let L := s + Module.finrank ℝ V + 2
  have hLs : (s : ℝ) + (Module.finrank ℝ V + 1 : ℝ) / 2 < L := by
    dsimp [L]
    push_cast
    have hn : (0 : ℝ) ≤ Module.finrank ℝ V := Nat.cast_nonneg _
    linarith
  obtain ⟨X, hXroot, _, hXspace, _, hXtime⟩ := exists_closedCell_time_weak_partial_trees
    L L D g hg Φ c hr hsource α hα hab hreg Ω hΩ hΩhc hΩhs U K hspatial hweak
    haa hbb hΩ₀ hΩ₀Ω
  let Y : Fin (L + 1) → ∀ n : ℕ, (Fin n → Fin (Module.finrank ℝ V)) → Lp ℝ 2 ν :=
    fun j => X j.castSucc
  apply contDiffOn_of_continuousOn_finite_time_weak_partial_trees
    hΩ₀ hLs (fun q => u (q.1, z + r • q.2)) hulocal Y
  · exact hXroot.trans hUlocal
  · intro j n hjn β i
    exact hXspace j.castSucc n (by dsimp only [L] at hjn ⊢; omega) β i
  · intro j n hjn β φ hφ hφc hφs
    have h := hXtime j.castSucc n (by dsimp only [L] at hjn ⊢; omega) β φ hφ hφc hφs
    exact h

end DifferentialGeometry.Analysis.Parabolic
