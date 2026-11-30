import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3.H3 := by
  intro k n p m hp hkn hkp h
  by_cases hex : ∃ i ≤ k, p ∣ n - i
  · obtain ⟨i0, hi0, hd0⟩ := hex
    have hsingle : ∀ j ∈ Finset.range (k + 1), j ≠ i0 → padicValNat p (n - j) = 0 := by
      intro j hj hne
      have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 := Nat.dvd_sub hd hd0
        have e : n - j - (n - i0) = i0 - j := by omega
        rw [e] at h1
        have := Nat.le_of_dvd (by omega) h1
        omega
      · have h1 := Nat.dvd_sub hd0 hd
        have e : n - i0 - (n - j) = j - i0 := by omega
        rw [e] at h1
        have := Nat.le_of_dvd (by omega) h1
        omega
    rw [Finset.sum_eq_single i0 hsingle (by simp; omega)]
    exact h i0 hi0 hd0
  · push_neg at hex
    have : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 := by
      intro i hi
      have : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
      exact padicValNat.eq_zero_of_not_dvd (hex i this)
    rw [Finset.sum_eq_zero this]
    exact Nat.zero_le _
