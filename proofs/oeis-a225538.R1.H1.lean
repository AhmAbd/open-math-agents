import OMAReductions.R_oeis_a225538_R1
import Mathlib

open OMA.S_oeis_a225538

instance ispalDec (k : ℕ) : Decidable (IsPal k) := by unfold IsPal; infer_instance

def PP (n : ℕ) : Prop := ¬(n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983) →
    ∃ m : Fin 24, 0 < m.val ∧ IsPal (step^[m.val] n)
instance (n : ℕ) : Decidable (PP n) := by unfold PP; infer_instance
theorem cc0 : ∀ i : Fin 64, PP (0 + i.val) := by decide +kernel
theorem cc1 : ∀ i : Fin 64, PP (64 + i.val) := by decide +kernel
theorem cc2 : ∀ i : Fin 64, PP (128 + i.val) := by decide +kernel
theorem cc3 : ∀ i : Fin 64, PP (192 + i.val) := by decide +kernel
theorem cc4 : ∀ i : Fin 64, PP (256 + i.val) := by decide +kernel
theorem cc5 : ∀ i : Fin 64, PP (320 + i.val) := by decide +kernel
theorem cc6 : ∀ i : Fin 64, PP (384 + i.val) := by decide +kernel
theorem cc7 : ∀ i : Fin 64, PP (448 + i.val) := by decide +kernel
theorem cc8 : ∀ i : Fin 64, PP (512 + i.val) := by decide +kernel
theorem cc9 : ∀ i : Fin 64, PP (576 + i.val) := by decide +kernel
theorem cc10 : ∀ i : Fin 64, PP (640 + i.val) := by decide +kernel
theorem cc11 : ∀ i : Fin 64, PP (704 + i.val) := by decide +kernel
theorem cc12 : ∀ i : Fin 64, PP (768 + i.val) := by decide +kernel
theorem cc13 : ∀ i : Fin 64, PP (832 + i.val) := by decide +kernel
theorem cc14 : ∀ i : Fin 64, PP (896 + i.val) := by decide +kernel
theorem cc15 : ∀ i : Fin 64, PP (960 + i.val) := by decide +kernel
theorem cc16 : ∀ i : Fin 64, PP (1024 + i.val) := by decide +kernel
theorem cc17 : ∀ i : Fin 64, PP (1088 + i.val) := by decide +kernel
theorem cc18 : ∀ i : Fin 64, PP (1152 + i.val) := by decide +kernel
theorem cc19 : ∀ i : Fin 64, PP (1216 + i.val) := by decide +kernel
theorem cc20 : ∀ i : Fin 64, PP (1280 + i.val) := by decide +kernel
theorem cc21 : ∀ i : Fin 64, PP (1344 + i.val) := by decide +kernel
theorem cc22 : ∀ i : Fin 64, PP (1408 + i.val) := by decide +kernel
theorem cc23 : ∀ i : Fin 64, PP (1472 + i.val) := by decide +kernel
theorem cc24 : ∀ i : Fin 64, PP (1536 + i.val) := by decide +kernel
theorem cc25 : ∀ i : Fin 64, PP (1600 + i.val) := by decide +kernel
theorem cc26 : ∀ i : Fin 64, PP (1664 + i.val) := by decide +kernel
theorem cc27 : ∀ i : Fin 64, PP (1728 + i.val) := by decide +kernel
theorem cc28 : ∀ i : Fin 64, PP (1792 + i.val) := by decide +kernel
theorem cc29 : ∀ i : Fin 64, PP (1856 + i.val) := by decide +kernel
theorem cc30 : ∀ i : Fin 64, PP (1920 + i.val) := by decide +kernel
theorem cc31 : ∀ i : Fin 64, PP (1984 + i.val) := by decide +kernel
theorem cc32 : ∀ i : Fin 64, PP (2048 + i.val) := by decide +kernel
theorem cc33 : ∀ i : Fin 64, PP (2112 + i.val) := by decide +kernel
theorem cc34 : ∀ i : Fin 64, PP (2176 + i.val) := by decide +kernel
theorem cc35 : ∀ i : Fin 64, PP (2240 + i.val) := by decide +kernel
theorem cc36 : ∀ i : Fin 64, PP (2304 + i.val) := by decide +kernel
theorem cc37 : ∀ i : Fin 64, PP (2368 + i.val) := by decide +kernel
theorem cc38 : ∀ i : Fin 64, PP (2432 + i.val) := by decide +kernel
theorem cc39 : ∀ i : Fin 64, PP (2496 + i.val) := by decide +kernel
theorem cc40 : ∀ i : Fin 64, PP (2560 + i.val) := by decide +kernel
theorem cc41 : ∀ i : Fin 64, PP (2624 + i.val) := by decide +kernel
theorem cc42 : ∀ i : Fin 64, PP (2688 + i.val) := by decide +kernel
theorem cc43 : ∀ i : Fin 64, PP (2752 + i.val) := by decide +kernel
theorem cc44 : ∀ i : Fin 64, PP (2816 + i.val) := by decide +kernel
theorem cc45 : ∀ i : Fin 64, PP (2880 + i.val) := by decide +kernel
theorem cc46 : ∀ i : Fin 64, PP (2944 + i.val) := by decide +kernel
theorem cc47 : ∀ i : Fin 64, PP (3008 + i.val) := by decide +kernel
theorem cc48 : ∀ i : Fin 64, PP (3072 + i.val) := by decide +kernel
theorem cc49 : ∀ i : Fin 64, PP (3136 + i.val) := by decide +kernel
theorem cc50 : ∀ i : Fin 64, PP (3200 + i.val) := by decide +kernel
theorem cc51 : ∀ i : Fin 64, PP (3264 + i.val) := by decide +kernel
theorem cc52 : ∀ i : Fin 64, PP (3328 + i.val) := by decide +kernel
theorem cc53 : ∀ i : Fin 64, PP (3392 + i.val) := by decide +kernel
theorem cc54 : ∀ i : Fin 64, PP (3456 + i.val) := by decide +kernel
theorem cc55 : ∀ i : Fin 64, PP (3520 + i.val) := by decide +kernel
theorem cc56 : ∀ i : Fin 64, PP (3584 + i.val) := by decide +kernel
theorem cc57 : ∀ i : Fin 64, PP (3648 + i.val) := by decide +kernel
theorem cc58 : ∀ i : Fin 64, PP (3712 + i.val) := by decide +kernel
theorem cc59 : ∀ i : Fin 64, PP (3776 + i.val) := by decide +kernel
theorem cc60 : ∀ i : Fin 64, PP (3840 + i.val) := by decide +kernel
theorem cc61 : ∀ i : Fin 64, PP (3904 + i.val) := by decide +kernel
theorem cc62 : ∀ i : Fin 64, PP (3968 + i.val) := by decide +kernel
theorem OMA.solution : OMA.R_oeis_a225538_R1.H1 := by
  intro n hn h
  have key : PP n := by
    have hq : n / 64 < 63 := by omega
    have hr : n % 64 < 64 := Nat.mod_lt _ (by omega)
    have e : n = 64 * (n / 64) + (n % 64) := by omega
    rw [e]
    interval_cases hh : n / 64
    · exact cc0 ⟨n % 64, hr⟩
    · exact cc1 ⟨n % 64, hr⟩
    · exact cc2 ⟨n % 64, hr⟩
    · exact cc3 ⟨n % 64, hr⟩
    · exact cc4 ⟨n % 64, hr⟩
    · exact cc5 ⟨n % 64, hr⟩
    · exact cc6 ⟨n % 64, hr⟩
    · exact cc7 ⟨n % 64, hr⟩
    · exact cc8 ⟨n % 64, hr⟩
    · exact cc9 ⟨n % 64, hr⟩
    · exact cc10 ⟨n % 64, hr⟩
    · exact cc11 ⟨n % 64, hr⟩
    · exact cc12 ⟨n % 64, hr⟩
    · exact cc13 ⟨n % 64, hr⟩
    · exact cc14 ⟨n % 64, hr⟩
    · exact cc15 ⟨n % 64, hr⟩
    · exact cc16 ⟨n % 64, hr⟩
    · exact cc17 ⟨n % 64, hr⟩
    · exact cc18 ⟨n % 64, hr⟩
    · exact cc19 ⟨n % 64, hr⟩
    · exact cc20 ⟨n % 64, hr⟩
    · exact cc21 ⟨n % 64, hr⟩
    · exact cc22 ⟨n % 64, hr⟩
    · exact cc23 ⟨n % 64, hr⟩
    · exact cc24 ⟨n % 64, hr⟩
    · exact cc25 ⟨n % 64, hr⟩
    · exact cc26 ⟨n % 64, hr⟩
    · exact cc27 ⟨n % 64, hr⟩
    · exact cc28 ⟨n % 64, hr⟩
    · exact cc29 ⟨n % 64, hr⟩
    · exact cc30 ⟨n % 64, hr⟩
    · exact cc31 ⟨n % 64, hr⟩
    · exact cc32 ⟨n % 64, hr⟩
    · exact cc33 ⟨n % 64, hr⟩
    · exact cc34 ⟨n % 64, hr⟩
    · exact cc35 ⟨n % 64, hr⟩
    · exact cc36 ⟨n % 64, hr⟩
    · exact cc37 ⟨n % 64, hr⟩
    · exact cc38 ⟨n % 64, hr⟩
    · exact cc39 ⟨n % 64, hr⟩
    · exact cc40 ⟨n % 64, hr⟩
    · exact cc41 ⟨n % 64, hr⟩
    · exact cc42 ⟨n % 64, hr⟩
    · exact cc43 ⟨n % 64, hr⟩
    · exact cc44 ⟨n % 64, hr⟩
    · exact cc45 ⟨n % 64, hr⟩
    · exact cc46 ⟨n % 64, hr⟩
    · exact cc47 ⟨n % 64, hr⟩
    · exact cc48 ⟨n % 64, hr⟩
    · exact cc49 ⟨n % 64, hr⟩
    · exact cc50 ⟨n % 64, hr⟩
    · exact cc51 ⟨n % 64, hr⟩
    · exact cc52 ⟨n % 64, hr⟩
    · exact cc53 ⟨n % 64, hr⟩
    · exact cc54 ⟨n % 64, hr⟩
    · exact cc55 ⟨n % 64, hr⟩
    · exact cc56 ⟨n % 64, hr⟩
    · exact cc57 ⟨n % 64, hr⟩
    · exact cc58 ⟨n % 64, hr⟩
    · exact cc59 ⟨n % 64, hr⟩
    · exact cc60 ⟨n % 64, hr⟩
    · exact cc61 ⟨n % 64, hr⟩
    · exact cc62 ⟨n % 64, hr⟩
  exact key h
