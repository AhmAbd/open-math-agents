import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3
import Mathlib
open Finset
theorem sumfac (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m)]
    ring

theorem term (p k a j : ℕ) (hp : p.Prime) (hpk : p ≤ k + 1) (ha : p ^ (k + 1) ∣ a)
    (hj1 : 1 ≤ j) (hj : j ≤ k + 1) (hja : j < a) :
    padicValNat p (a - j) ≤ padicValNat p j := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hjne : j ≠ 0 := by omega
  have hv : padicValNat p j < k + 1 := by
    have h1 : p ^ padicValNat p j ∣ j := pow_padicValNat_dvd
    have h2 : p ^ padicValNat p j ≤ j := Nat.le_of_dvd (by omega) h1
    have h3 : k + 1 < p ^ (k + 1) := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.two_le _)
    by_contra hc
    push_neg at hc
    have : p ^ (k + 1) ≤ p ^ padicValNat p j := Nat.pow_le_pow_right hp.pos hc
    omega
  by_contra hc
  push_neg at hc
  have hne : a - j ≠ 0 := by omega
  have hd : p ^ (padicValNat p j + 1) ∣ a - j :=
    (padicValNat_dvd_iff_le hne).2 (by omega)
  have ha' : p ^ (padicValNat p j + 1) ∣ a :=
    (pow_dvd_pow p (by omega)).trans ha
  have : p ^ (padicValNat p j + 1) ∣ j := by
    have := (Nat.dvd_sub ha' hd)
    rwa [Nat.sub_sub_self hja.le] at this
  have := (padicValNat_dvd_iff_le hjne).1 this
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3.H2 := by
  intro k n p hp hkn hpk hd
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have := term p k (n + 1) (i + 1) hp hpk hd (by omega) (by omega) (by omega)
    have e : n + 1 - (i + 1) = n - i := by omega
    rwa [e] at this
  rw [sumfac] at h1
  have h2 := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
  have h3 : 1 ≤ p - 1 := by have := hp.two_le; omega
  nlinarith [Nat.sub_le (k+1) (p.digits (k+1)).sum]
