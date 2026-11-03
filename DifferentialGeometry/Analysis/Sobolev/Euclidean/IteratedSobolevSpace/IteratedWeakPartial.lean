module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.WeakPartial
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Locality
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Commutation
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem MemWkp.of_forall_hasWeakPartialDeriv
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemW1p p u Ω)
    {g : Fin d → E → ℝ}
    (hg : ∀ i, MemWkp k p (g i) Ω)
    (hpartial : ∀ i, DeGiorgi.HasWeakPartialDeriv i (g i) u Ω) :
    MemWkp (k + 1) p u Ω :=
  memWkp_succ_of_hasWeakPartialDeriv hp hΩ hu.1 hg hpartial

theorem iterWeakPartial_cons_eq_chosenWeakPartial_ae
    {m : ℕ} {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemWkp (m + 1) 2 u Ω)
    (dirs : Fin m → Fin d) (a : Fin d) :
    iterWeakPartial 2 (m + 1) (Fin.cons a dirs) u Ω
      =ᵐ[volume.restrict Ω]
        chosenWeakPartialOrZero 2 a (iterWeakPartial 2 m dirs u Ω) Ω := by
  classical
  induction m generalizing u a with
  | zero =>
      simp [iterWeakPartial_succ]
  | succ n ih =>
      have hdirs : dirs = Fin.cons (dirs 0) (fun i : Fin n => dirs i.succ) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          simp [Fin.cons_succ]
      have h_hu2 : MemWkp 2 2 u Ω := MemWkp.le_of_le (by omega) hu
      have h_hu_chosen : MemWkp (n + 1) 2 (chosenWeakPartialOrZero 2 (dirs 0) u Ω) Ω :=
        hu.chosenWeakPartial_mem (dirs 0)
      have h_comm :
          chosenWeakPartialOrZero 2 (dirs 0) (chosenWeakPartialOrZero 2 a u Ω) Ω
            =ᵐ[volume.restrict Ω]
          chosenWeakPartialOrZero 2 a (chosenWeakPartialOrZero 2 (dirs 0) u Ω) Ω :=
        chosenWeakPartialOrZero_comm (d := d) (p := 2) (by norm_num) hΩ h_hu2
          a (dirs 0)
      have h_congr :
          iterWeakPartial 2 n (fun i : Fin n => dirs i.succ)
              (chosenWeakPartialOrZero 2 (dirs 0)
                (chosenWeakPartialOrZero 2 a u Ω) Ω) Ω
            =ᵐ[volume.restrict Ω]
          iterWeakPartial 2 n (fun i : Fin n => dirs i.succ)
              (chosenWeakPartialOrZero 2 a
                (chosenWeakPartialOrZero 2 (dirs 0) u Ω) Ω) Ω :=
        iterWeakPartial_ae_congr (d := d) (p := 2) (by norm_num) hΩ n
          (fun i : Fin n => dirs i.succ) h_comm
      have h_tail :
          iterWeakPartial 2 (n + 1) dirs (chosenWeakPartialOrZero 2 a u Ω) Ω =
            iterWeakPartial 2 n (fun i : Fin n => dirs i.succ)
              (chosenWeakPartialOrZero 2 (dirs 0)
                (chosenWeakPartialOrZero 2 a u Ω) Ω) Ω := by
        rw [hdirs, iterWeakPartial_succ]
      have h_tail' :
          iterWeakPartial 2 (n + 1) dirs u Ω =
            iterWeakPartial 2 n (fun i : Fin n => dirs i.succ)
              (chosenWeakPartialOrZero 2 (dirs 0) u Ω) Ω := by
        rw [hdirs, iterWeakPartial_succ]
      calc
        iterWeakPartial 2 (Nat.succ n + 1) (Fin.cons a dirs) u Ω
            = iterWeakPartial 2 (n + 1) dirs (chosenWeakPartialOrZero 2 a u Ω) Ω := by
                rw [iterWeakPartial_succ]
                simp [Fin.cons_succ]
        _ = iterWeakPartial 2 n (fun i : Fin n => dirs i.succ)
              (chosenWeakPartialOrZero 2 (dirs 0)
                (chosenWeakPartialOrZero 2 a u Ω) Ω) Ω := h_tail
        _ =ᵐ[volume.restrict Ω]
            iterWeakPartial 2 n (fun i : Fin n => dirs i.succ)
              (chosenWeakPartialOrZero 2 a
                (chosenWeakPartialOrZero 2 (dirs 0) u Ω) Ω) Ω := h_congr
        _ =ᵐ[volume.restrict Ω]
            chosenWeakPartialOrZero 2 a
              (iterWeakPartial 2 n (fun i : Fin n => dirs i.succ)
                (chosenWeakPartialOrZero 2 (dirs 0) u Ω) Ω) Ω :=
                ih (u := chosenWeakPartialOrZero 2 (dirs 0) u Ω) h_hu_chosen
                  (fun i : Fin n => dirs i.succ) a
        _ =ᵐ[volume.restrict Ω]
            chosenWeakPartialOrZero 2 a (iterWeakPartial 2 (Nat.succ n) dirs u Ω) Ω := by
              rw [h_tail']

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem chosenWeakPartialOrZero_ae_zero_off_of_ae_zero
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (_hKΩ : K ⊆ Ω)
    {u : E → ℝ}
    (hu : u =ᵐ[volume.restrict (Ω \ K)] 0) (i : Fin d) :
    chosenWeakPartialOrZero p i u Ω =ᵐ[volume.restrict (Ω \ K)] 0 := by
  classical
  by_cases hW : DeGiorgi.MemW1p p u Ω
  · have hU : IsOpen (Ω \ K) := hΩ.sdiff hK.isClosed
    have hUΩ : Ω \ K ⊆ Ω := fun _ hx => hx.1
    have hloc : LocallyIntegrable (chosenWeakPartialOrZero p i u Ω)
        (volume.restrict (Ω \ K)) :=
      ((chosenWeakPartialOrZero_memLp_of_mem hW i).mono_measure
        (Measure.restrict_mono_set volume hUΩ)).locallyIntegrable hp
    exact DeGiorgi.HasWeakPartialDeriv.ae_eq_zero_on_open hΩ hU hUΩ
      (chosenWeakPartialOrZero_isWeakPartial_of_mem hW i)
      (locallyIntegrableOn_of_locallyIntegrable_restrict hloc) hu
  · rw [chosenWeakPartialOrZero_of_not_mem hW]

theorem memWkp_add_two_of_iterated_partials
    {m : ℕ} {Ω : Set E} (_hΩ : IsOpen Ω) {u : E → ℝ}
    (h1 : ∀ j : ℕ, j ≤ m → ∀ α : Fin j → Fin d,
      MemWkp 1 2 (iterWeakPartial 2 j α u Ω) Ω)
    (h2 : ∀ α : Fin m → Fin d,
      MemWkp 2 2 (iterWeakPartial 2 m α u Ω) Ω) :
    MemWkp (m + 2) 2 u Ω := by
  classical
  induction m generalizing u with
  | zero =>
      simpa [iterWeakPartial_zero] using
        h2 (fun i : Fin 0 => i.elim0)
  | succ m ih =>
      rw [MemWkp_succ]
      refine ⟨?_, ?_⟩
      · have h := h1 0 (by omega) (fun i : Fin 0 => i.elim0)
        rwa [iterWeakPartial_zero, MemWkp.one_iff_memW1p] at h
      · intro a
        apply ih (u := chosenWeakPartialOrZero 2 a u Ω)
        · intro j hj α
          have h := h1 (j + 1) (by omega) (Fin.cons a α)
          simpa [iterWeakPartial_succ] using h
        · intro α
          have h := h2 (Fin.cons a α)
          simpa [iterWeakPartial_succ] using h

def iteratedChosenWeakPartial (p : ℝ≥0∞) (Ω : Set E) (m : ℕ)
    (dirs : Fin m → Fin d) (f : E → ℝ) : E → ℝ :=
  iterWeakPartial p m dirs f Ω

theorem iteratedWeakSobolevNorm_iterWeakPartial_le
    (k m : ℕ) (p : ℝ≥0∞) (Ω : Set E) (f : E → ℝ)
    (dirs : Fin m → Fin d) :
    iteratedWeakSobolevNorm k p (iterWeakPartial p m dirs f Ω) Ω ≤
      iteratedWeakSobolevNorm (k + m) p f Ω := by
  classical
  induction m generalizing f with
  | zero =>
      simp [iterWeakPartial_zero]
  | succ m ih =>
      have hdirs : dirs = Fin.cons (dirs 0) (fun i : Fin m => dirs i.succ) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          simp [Fin.cons_succ]
      have h_unfold :
          iterWeakPartial p (m + 1) dirs f Ω =
            iterWeakPartial p m (fun i : Fin m => dirs i.succ)
              (chosenWeakPartialOrZero p (dirs 0) f Ω) Ω := by
        rw [hdirs, iterWeakPartial_succ]
      rw [h_unfold]
      calc
        iteratedWeakSobolevNorm k p
            (iterWeakPartial p m (fun i : Fin m => dirs i.succ)
              (chosenWeakPartialOrZero p (dirs 0) f Ω) Ω) Ω
            ≤ iteratedWeakSobolevNorm (k + m) p
                (chosenWeakPartialOrZero p (dirs 0) f Ω) Ω :=
                ih (chosenWeakPartialOrZero p (dirs 0) f Ω) (fun i : Fin m => dirs i.succ)
        _ ≤ iteratedWeakSobolevNorm ((k + m) + 1) p f Ω :=
                wkpNorm_chosenWeakPartial_le_wkpNorm_succ (k + m) f (dirs 0)
        _ = iteratedWeakSobolevNorm (k + (m + 1)) p f Ω := by
                congr 1

theorem iteratedChosenWeakPartial_memWkp_and_wkpNorm_le
    {k m : ℕ} {p : ℝ≥0∞} (_hp : 1 ≤ p)
    {Ω : Set E} (_hΩ : IsOpen Ω)
    {f : E → ℝ} (hf : MemWkp (k + m) p f Ω)
    (dirs : Fin m → Fin d) :
    MemWkp k p (iteratedChosenWeakPartial p Ω m dirs f) Ω ∧
      iteratedWeakSobolevNorm k p (iteratedChosenWeakPartial p Ω m dirs f) Ω
        ≤ iteratedWeakSobolevNorm (k + m) p f Ω := by
  constructor
  · simpa [iteratedChosenWeakPartial] using
      (MemWkp.iterWeakPartial_mem (d := d) (k := k) (j := m) hf dirs)
  · simpa [iteratedChosenWeakPartial] using
      iteratedWeakSobolevNorm_iterWeakPartial_le (d := d) k m p Ω f dirs

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem iterWeakPartial_snoc_eq_chosenWeakPartial
    {m : ℕ} {Ω : Set E} (dirs : Fin m → Fin d) (a : Fin d) (u : E → ℝ) :
    iterWeakPartial 2 (m + 1) (Fin.snoc dirs a) u Ω =
      chosenWeakPartialOrZero 2 a (iterWeakPartial 2 m dirs u Ω) Ω := by
  classical
  induction m generalizing u with
  | zero =>
      rw [Fin.snoc_zero]
      simp [iterWeakPartial_succ]
  | succ m ih =>
      let d0 : Fin d := dirs 0
      let tail : Fin m → Fin d := fun i => dirs i.succ
      have h_dirs : dirs = Fin.cons d0 tail := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [d0]
        · intro j
          simp [tail, Fin.cons_succ]
      have h_snoc : Fin.snoc dirs a =
          Fin.cons (α := fun _ : Fin (m + 2) => Fin d) d0
            (Fin.snoc (α := fun _ : Fin (m + 1) => Fin d) tail a) := by
        rw [h_dirs]
        exact (Fin.cons_snoc_eq_snoc_cons d0 tail a).symm
      have h_tail :
          iterWeakPartial 2 (m + 1) dirs u Ω =
            iterWeakPartial 2 m tail (chosenWeakPartialOrZero 2 d0 u Ω) Ω := by
        rw [iterWeakPartial_succ]
      rw [h_snoc, iterWeakPartial_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      change iterWeakPartial 2 (m + 1) (Fin.snoc tail a)
          (chosenWeakPartialOrZero 2 d0 u Ω) Ω =
        chosenWeakPartialOrZero 2 a (iterWeakPartial 2 (m + 1) dirs u Ω) Ω
      rw [h_tail]
      exact ih tail (chosenWeakPartialOrZero 2 d0 u Ω)

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
