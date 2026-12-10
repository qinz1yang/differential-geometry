module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import DifferentialGeometry.Topology.UniformConvergence.LocallyUniformConvergence

public section

open Filter Set

namespace DifferentialGeometry.Analysis.Viscosity.HamiltonJacobi

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {l : Filter ι} {U : Set (ℝ × E)}
  {A : ι → (ℝ × E) → κ → κ → ℝ} {a : (ℝ × E) → κ → κ → ℝ}
  {R : ι → (ℝ × E) → ℝ} {r : (ℝ × E) → ℝ}

theorem continuousOn_quadratic_hamiltonian (hU : ∀ z ∈ U, z.1 ≠ 0) (b : κ → E)
    (ha : ∀ k j, ContinuousOn (fun x => a x k j) U) (hr : ContinuousOn r U) :
    ContinuousOn
      (fun z : (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) =>
        z.2.2 (1, 0) + (1 / 2 : ℝ) * ∑ k, ∑ j,
          a z.1 k j * z.2.2 (0, b j) * z.2.2 (0, b k) -
        (1 / 2 : ℝ) * r z.1 + z.2.1 / (2 * z.1.1)) (U ×ˢ univ) := by
  let Z := (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ)
  have haa : ContinuousOn a U := continuousOn_pi.mpr fun k => continuousOn_pi.mpr (ha k)
  let H : ((κ → κ → ℝ) × ℝ) × Z → ℝ := fun w =>
    w.2.2.2 (1, 0) + (1 / 2 : ℝ) * ∑ k, ∑ j,
      w.1.1 k j * w.2.2.2 (0, b j) * w.2.2.2 (0, b k) -
    (1 / 2 : ℝ) * w.1.2 + w.2.2.1 / (2 * w.2.1.1)
  have hcoeff : ContinuousOn (fun z : Z => ((a z.1, r z.1), z)) (U ×ˢ univ) :=
    ((haa.comp continuous_fst.continuousOn Set.mapsTo_fst_prod).prodMk
      (hr.comp continuous_fst.continuousOn Set.mapsTo_fst_prod)).prodMk continuousOn_id
  intro z hz
  have ht : 2 * z.1.1 ≠ 0 := mul_ne_zero two_ne_zero (hU z.1 hz.1)
  have hH : ContinuousAt H ((a z.1, r z.1), z) := by
    dsimp only [H, Z]
    fun_prop (disch := exact ht)
  exact hH.comp_continuousWithinAt (f := fun y : Z => ((a y.1, r y.1), y)) (hcoeff z hz)

theorem tendstoLocallyUniformlyOn_quadratic_hamiltonian (hU : ∀ z ∈ U, z.1 ≠ 0) (b : κ → E)
    (hA : ∀ k j, TendstoLocallyUniformlyOn (fun n x => A n x k j) (fun x => a x k j) l U)
    (hR : TendstoLocallyUniformlyOn R r l U)
    (ha : ∀ k j, ContinuousOn (fun x => a x k j) U) (hr : ContinuousOn r U) :
    TendstoLocallyUniformlyOn
      (fun n (z : (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ)) =>
        z.2.2 (1, 0) + (1 / 2 : ℝ) * ∑ k, ∑ j,
          A n z.1 k j * z.2.2 (0, b j) * z.2.2 (0, b k) -
        (1 / 2 : ℝ) * R n z.1 + z.2.1 / (2 * z.1.1))
      (fun z => z.2.2 (1, 0) + (1 / 2 : ℝ) * ∑ k, ∑ j,
          a z.1 k j * z.2.2 (0, b j) * z.2.2 (0, b k) -
        (1 / 2 : ℝ) * r z.1 + z.2.1 / (2 * z.1.1)) l (U ×ˢ univ) := by
  let Z := (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ)
  have hAA : TendstoLocallyUniformlyOn A a l U :=
    tendstoLocallyUniformlyOn_pi.mpr fun k => tendstoLocallyUniformlyOn_pi.mpr (hA k)
  have haa : ContinuousOn a U := continuousOn_pi.mpr fun k => continuousOn_pi.mpr (ha k)
  have hAZ : TendstoLocallyUniformlyOn (fun n (z : Z) => A n z.1) (fun z => a z.1)
      l (U ×ˢ univ) := hAA.comp Prod.fst (fun _ hz => hz.1) continuous_fst.continuousOn
  have hRZ : TendstoLocallyUniformlyOn (fun n (z : Z) => R n z.1) (fun z => r z.1)
      l (U ×ˢ univ) := hR.comp Prod.fst (fun _ hz => hz.1) continuous_fst.continuousOn
  have hId : TendstoLocallyUniformlyOn (fun _ : ι => (id : Z → Z)) id l (U ×ˢ univ) := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    intro _ hV
    exact Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV
  let H : ((κ → κ → ℝ) × ℝ) × Z → ℝ := fun w =>
    w.2.2.2 (1, 0) + (1 / 2 : ℝ) * ∑ k, ∑ j,
      w.1.1 k j * w.2.2.2 (0, b j) * w.2.2.2 (0, b k) -
    (1 / 2 : ℝ) * w.1.2 + w.2.2.1 / (2 * w.2.1.1)
  have hcoeff : ContinuousOn (fun z : Z => ((a z.1, r z.1), z)) (U ×ˢ univ) :=
    ((haa.comp continuous_fst.continuousOn Set.mapsTo_fst_prod).prodMk
      (hr.comp continuous_fst.continuousOn Set.mapsTo_fst_prod)).prodMk continuousOn_id
  have hH (z : Z) (hz : z ∈ U ×ˢ univ) : ContinuousAt H ((a z.1, r z.1), z) := by
    have ht : 2 * z.1.1 ≠ 0 := mul_ne_zero two_ne_zero (hU z.1 hz.1)
    dsimp only [H, Z]
    fun_prop (disch := exact ht)
  exact ((hAZ.prodMk hRZ).prodMk hId).comp_of_continuousAt hcoeff hH

end DifferentialGeometry.Analysis.Viscosity.HamiltonJacobi
