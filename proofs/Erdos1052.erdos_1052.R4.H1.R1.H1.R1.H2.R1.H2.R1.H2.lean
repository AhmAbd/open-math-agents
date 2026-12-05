import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMAHelp

theorem h2 : ∀ k d : ℕ, 0 < k → 0 < d → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ orderOf (2 : ZMod p) = d ∧ 2 ^ d < p ^ k) → S.card ≤ k := by
  intro k d hk hd S hS
  have hdiv : ∀ p ∈ S, p ∣ 2 ^ d - 1 := by
    intro p hp
    obtain ⟨hpp, hord, _⟩ := hS p hp
    haveI := Fact.mk hpp
    have h1 : (2 : ZMod p) ^ d = 1 := by
      rw [← hord]; exact pow_orderOf_eq_one _
    have hle : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle]
    push_cast
    rw [h1]; simp
  have hprod : ∏ p ∈ S, p ∣ 2 ^ d - 1 :=
    Finset.prod_primes_dvd _ (fun p hp => (hS p hp).1.prime) hdiv
  have hpos : 0 < 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  have hle : ∏ p ∈ S, p ≤ 2 ^ d - 1 := Nat.le_of_dvd hpos hprod
  by_contra hc
  push_neg at hc
  have h3 : (2 ^ d + 1) ^ S.card ≤ ∏ p ∈ S, p ^ k :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (hS p hp).2.2)
  rw [Finset.prod_pow] at h3
  have h4 : (2 ^ d + 1) ^ k ≤ (2 ^ d + 1) ^ S.card :=
    Nat.pow_le_pow_right (by omega) hc.le
  have h5 : (∏ p ∈ S, p) ^ k ≤ (2 ^ d - 1) ^ k := Nat.pow_le_pow_left hle k
  have h6 : (2 ^ d - 1) ^ k < (2 ^ d + 1) ^ k :=
    Nat.pow_lt_pow_left (by omega) hk.ne'
  omega

end OMAHelp

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1.H2
  exact OMAHelp.h2
