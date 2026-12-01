import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2
import Mathlib

theorem aux : ∀ (N s : ℕ) (C : ℝ) (B : ℕ), 2 ≤ C → 0 < B → 0 < s → s ≤ N →
    C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B ≤ Real.log (N : ℝ) →
    48 ≤ N ∧ Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B ≤ Real.log ((N / 3 : ℕ) : ℝ) := by
  intro N s C B hC hB hs hsN h
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hsN' : (s:ℝ) ≤ N := by exact_mod_cast hsN
  have hL : 0 ≤ Real.log ((N:ℝ)/s) := Real.log_nonneg ((one_le_div hs').2 hsN')
  have hpow : 2 ≤ (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := by
    have h1 : (1:ℝ) ≤ 2 + Real.log ((N : ℝ) / (s : ℝ)) := by linarith
    calc (2:ℝ) ≤ 2 + Real.log ((N : ℝ) / (s : ℝ)) := by linarith
      _ = (2 + Real.log ((N : ℝ) / (s : ℝ)))^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 hB
  have hX : 4 ≤ C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := by nlinarith
  have h4 : 4 ≤ Real.log (N:ℝ) := by linarith
  have hN48 : 48 ≤ N := by
    by_contra hlt
    push Not at hlt
    have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have : (N:ℝ) ≤ 47 := by exact_mod_cast (by omega : N ≤ 47)
    have he : Real.exp 4 ≤ N := by
      rw [← Real.exp_log hNpos] ; exact Real.exp_le_exp.2 h4
    have e1 := Real.exp_one_gt_d9
    have : Real.exp 4 = (Real.exp 1)^4 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283) e1.le 4]
  refine ⟨hN48, ?_⟩
  have hq : (N:ℝ) ≤ 4 * ((N/3 : ℕ):ℝ) := by
    have : N ≤ 4 * (N/3) := by omega
    exact_mod_cast this
  have hqpos : (0:ℝ) < ((N/3 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < N/3)
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hl : Real.log (N:ℝ) ≤ Real.log (4 * ((N/3 : ℕ):ℝ)) := Real.log_le_log hNpos hq
  rw [Real.log_mul (by norm_num) hqpos.ne'] at hl
  have h44 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4); linarith
  linarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2.H1 := aux
