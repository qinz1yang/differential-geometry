module

public import DifferentialGeometry.Geometry.Metric.Pullback.DerivativeNorm
public import DifferentialGeometry.Topology.Manifold.ImmersionInterior
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

section

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry Manifold TopologicalSpace DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_smooth_curve_of_injective_partial_mfderiv
    {E H M D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]
    (Θ : ℝ × M → D) (U : Opens (ℝ × M)) (hΘ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ Θ U)
    {σ1 : ℝ} {x1 : M} (hx : (σ1, x1) ∈ U)
    (hinj : Function.Injective (mfderiv I I (fun x => Θ (σ1, x)) x1)) :
    ∃ c : ℝ → M, c σ1 = x1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Ioo (σ1 - δ) (σ1 + δ),
      (σ, c σ) ∈ U ∧ Θ (σ, c σ) = Θ (σ1, x1) ∧ ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c σ := by
  classical
  let Θh : ℝ × M → ℝ × D := fun p => (p.1, Θ p)
  have hΘh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ Θh U :=
    contMDiffOn_fst.prodMk hΘ
  let z0 : U := ⟨(σ1, x1), hx⟩
  have hsm := Geometry.Metric.Pullback.contMDiff_restrict Θh U hΘh
  have hΘd : ∀ p ∈ (U : Set (ℝ × M)), MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I Θ p :=
    fun p hp => (hΘ.contMDiffAt (U.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hder : ∀ p ∈ (U : Set (ℝ × M)), mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) Θh p =
      (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) Prod.fst p).prod
        (mfderiv (𝓘(ℝ, ℝ).prod I) I Θ p) := fun p hp =>
    mfderiv_prodMk mdifferentiableAt_fst (hΘd p hp)
  have hinj' : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
      (fun z : U => Θh z) z0) := by
    have hz0 : (z0 : ℝ × M) ∈ (U : Set (ℝ × M)) := z0.2
    have hT : ∀ v, mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (fun z : U => Θh z) z0 v =
        mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) Θh (z0 : ℝ × M) v :=
      fun v => Geometry.Metric.Pullback.mfderiv_comp_val Θh U hΘh z0 v
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hT, hder _ hz0] at hv
    have hv1 : mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) Prod.fst (z0 : ℝ × M) v = 0 := by
      exact congrArg Prod.fst hv
    have hv2 : mfderiv (𝓘(ℝ, ℝ).prod I) I Θ (z0 : ℝ × M) v = 0 := congrArg Prod.snd hv
    rw [mfderiv_fst] at hv1
    let v' : ℝ × E := v
    have hv1' : v'.1 = 0 := hv1
    have hι : mfderiv I (𝓘(ℝ, ℝ).prod I) (fun x : M => ((σ1 : ℝ), x)) x1 =
        ContinuousLinearMap.inr ℝ ℝ (E) := by
      change mfderiv I (𝓘(ℝ, ℝ).prod I) (fun x : M => ((σ1 : ℝ), id x)) x1 = _
      rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id, mfderiv_const, mfderiv_id]
      ext w
      · rfl
      · rfl
    have hslice : mfderiv I I (fun x => Θ (σ1, x)) x1 v'.2 =
        mfderiv (𝓘(ℝ, ℝ).prod I) I Θ (σ1, x1) v := by
      have hc := mfderiv_comp (I := I) (I' := 𝓘(ℝ, ℝ).prod I) (I'' := I) x1
        (hΘd (σ1, x1) hx) (g := Θ) (f := fun x : M => ((σ1 : ℝ), x)) (by
          exact mdifferentiableAt_const.prodMk mdifferentiableAt_id)
      have hvv : v = (0, v'.2) := Prod.ext hv1' rfl
      change mfderiv I I (Θ ∘ fun x : M => ((σ1 : ℝ), x)) x1 v'.2 = _
      rw [hc, hvv, hι]
      rfl
    have h0 : v'.2 = 0 :=
      hinj (a₂ := (0 : TangentSpace I x1)) (by rw [hslice, hv2, map_zero])
    exact Prod.ext hv1' h0
  have hloc := isLocalDiffeomorphAt_of_isInteriorPoint_of_injective_mfderiv hsm (x := z0)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ).prod I)) (by simp) hinj'
  set L := hloc.localInverse with hL
  have hmem : (Θh z0) ∈ L.source := hloc.localInverse_mem_source
  have hLz : L (Θh z0) = z0 := hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hopen : IsOpen {σ : ℝ | (σ, Θ (σ1, x1)) ∈ L.source} :=
    L.open_source.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen σ1 hmem
  refine ⟨fun σ => (L (σ, Θ (σ1, x1)) : ℝ × M).2, ?_, δ, hδ, fun σ hσ => ?_⟩
  · change ((L (Θh z0) : U) : ℝ × M).2 = x1
    rw [hLz]
  · have hσ' : (σ, Θ (σ1, x1)) ∈ L.source := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hσ.1, hσ.2])
    have hr := hloc.localInverse_right_inv hσ'
    have hr1 : ((L (σ, Θ (σ1, x1)) : U) : ℝ × M).1 = σ := congrArg Prod.fst hr
    have hr2 : Θ ((L (σ, Θ (σ1, x1)) : U) : ℝ × M) = Θ (σ1, x1) := congrArg Prod.snd hr
    have hpt : (σ, ((L (σ, Θ (σ1, x1)) : U) : ℝ × M).2) = ((L (σ, Θ (σ1, x1)) : U) : ℝ × M) :=
      Prod.ext hr1.symm rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hpt]; exact (L (σ, Θ (σ1, x1))).2
    · rw [hpt]; exact hr2
    · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ L (σ, Θ (σ1, x1)) :=
        L.contMDiffOn_toFun.contMDiffAt (L.open_source.mem_nhds hσ')
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞
          (fun σ : ℝ => ((σ, Θ (σ1, x1)) : ℝ × D)) σ :=
        contMDiffAt_id.prodMk contMDiffAt_const
      exact (contMDiffAt_snd.comp _ ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ).prod I) (U := U)).contMDiffAt.comp
        _ (h1.comp σ h2)))


end DifferentialGeometry.Analysis

end

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry Manifold TopologicalSpace DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Calculus
universe u

theorem local_curve {M D : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) D] [IsManifold (𝓡 3) ∞ D]
    (Θ : ℝ × M → D) (U : Opens (ℝ × M)) (hΘ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ Θ U)
    {σ1 : ℝ} {x1 : M} (hx : (σ1, x1) ∈ U)
    (hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun x => Θ (σ1, x)) x1)) :
    ∃ c : ℝ → M, c σ1 = x1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Ioo (σ1 - δ) (σ1 + δ),
      (σ, c σ) ∈ U ∧ Θ (σ, c σ) = Θ (σ1, x1) ∧ ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c σ := by
  exact DifferentialGeometry.Analysis.exists_smooth_curve_of_injective_partial_mfderiv
    (I := 𝓡 3) Θ U hΘ hx hinj

end DifferentialGeometry.Analysis.Calculus
