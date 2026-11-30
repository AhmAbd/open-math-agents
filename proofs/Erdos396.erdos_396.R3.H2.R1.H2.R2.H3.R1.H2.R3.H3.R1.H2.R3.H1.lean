import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3.H1 := by
  intro p n hp
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hj
  refine ⟨⟨h1, ?_⟩, ?_⟩
  · have := Nat.log_le_self p (2 * n)
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h3
    have hm := Nat.mod_pow_succ (b := p) (x := n) (k := i)
    rw [hm, pow_succ]
    have : p ^ i * p ≤ p ^ i * (2 * (n / p ^ i % p)) := Nat.mul_le_mul_left _ h3
    nlinarith [Nat.zero_le (n % p ^ i)]
