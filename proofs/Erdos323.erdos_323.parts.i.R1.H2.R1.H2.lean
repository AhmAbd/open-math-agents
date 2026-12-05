import OMAReductions.R_Erdos323_erdos_323_parts_i_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_i_R1_H2_R1.H2 := by
  intro k x l hk hl
  have h : {v : Fin k → ℕ | (∀ i, 0 < v i) ∧ ∑ i, v i ^ k = l} =
      ((((Fintype.piFinset fun _ : Fin k => Finset.Icc 1 x).filter
        (fun v => ∑ i, v i ^ k ≤ x)).filter
        (fun v => ∑ i, v i ^ k = l) : Finset (Fin k → ℕ)) : Set (Fin k → ℕ)) := by
    ext v
    rw [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_filter,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨hp, hs⟩
      have hb : ∀ i, v i ≤ x := by
        intro i
        have h1 : v i ^ k ≤ ∑ j, v j ^ k :=
          Finset.single_le_sum (f := fun j => v j ^ k) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
        have h2 : v i ≤ v i ^ k := Nat.le_self_pow (by omega) _
        omega
      exact ⟨⟨fun i => Finset.mem_Icc.mpr ⟨hp i, hb i⟩, by omega⟩, hs⟩
    · rintro ⟨⟨hm, _⟩, hs⟩
      exact ⟨fun i => (Finset.mem_Icc.mp (hm i)).1, hs⟩
  rw [h, Set.ncard_coe_finset]
