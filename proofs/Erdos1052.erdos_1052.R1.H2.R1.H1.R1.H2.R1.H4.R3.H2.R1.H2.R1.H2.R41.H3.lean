import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H2_R1_H2_R41
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H2_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hPd : P ∣ 2 * n := Dvd.dvd.mul_left (Nat.dvd_of_mem_primeFactors hP) 2
  rw [← hprod] at hPd
  obtain ⟨q, hq, hPq⟩ := (Prime.dvd_finset_prod_iff hPp.prime _).mp hPd
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hf : 0 < n.factorization q := hqp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
  have hqP : q ≤ P := hmax q hq
  have hne : q ≠ P := by
    rintro rfl
    have h2 : q ∣ q ^ n.factorization q := dvd_pow_self q hf.ne'
    have : q ∣ 1 := (Nat.dvd_add_left h2).mp hPq
    exact hqp.one_lt.ne' (Nat.dvd_one.mp this)
  by_cases h2 : q = 2
  · subst h2
    left
    have : n.factorization 2 = padicValNat 2 n := by
      rw [Nat.factorization_def _ Nat.prime_two]
    rw [this] at hPq
    rwa [add_comm]
  · by_cases hf2 : 2 ≤ n.factorization q
    · right
      exact ⟨q, hq, h2, hf2, hPq⟩
    · exfalso
      have hf1 : n.factorization q = 1 := by omega
      rw [hf1, pow_one] at hPq
      have hle := Nat.le_of_dvd (by omega) hPq
      have heq : P = 1 + q := by omega
      have hodd : Odd q := hqp.odd_of_ne_two h2
      have hev : Even P := by
        rw [heq, add_comm]; exact hodd.add_one
      have := (Nat.Prime.even_iff hPp).mp hev
      have := hqp.one_lt
      omega
