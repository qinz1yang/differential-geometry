module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Function

namespace ContinuousLinearMap

theorem isOpen_setOf_surjective
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] :
    IsOpen {L : A →L[ℝ] B | Function.Surjective L} := by
  let : CompleteSpace B := FiniteDimensional.complete ℝ B
  apply isOpen_iff_mem_nhds.mpr
  intro L hL
  obtain ⟨r, hr⟩ :=
    L.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  let R : B →L[ℝ] A := r.toContinuousLinearMap
  have hLR : L.comp R = ContinuousLinearMap.id ℝ B := by
    ext x
    exact DFunLike.congr_fun hr x
  have ho : IsOpen {T : A →L[ℝ] B | IsUnit (T.comp R)} :=
    Units.isOpen.preimage (show Continuous (fun T : A →L[ℝ] B => T.comp R) from
      continuous_id.clm_comp continuous_const)
  have hh : {T : A →L[ℝ] B | IsUnit (T.comp R)} ∈ nhds L :=
    ho.mem_nhds (by change IsUnit (L.comp R); rw [hLR]; exact isUnit_one)
  apply Filter.mem_of_superset hh
  intro T hT
  exact Surjective.of_comp (show Surjective (T ∘ R) from
    (ContinuousLinearMap.isUnit_iff_bijective.mp hT).2)

end ContinuousLinearMap

end
