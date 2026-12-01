import OMAReductions.R_oeis_a236374_R1
import Mathlib

theorem good_of_aux (n k a b m c : ℕ) (h1 : Nat.totient k = a) (h2 : Nat.totient (n - k) = b)
    (hm : (4 * a + b) / 8 = m) (hd : 8 ∣ 4 * a + b) (h3 : Nat.totient m = c)
    (hp : (2 ^ (m - 1) * c - 1).Prime) : OMA.S_oeis_a236374.Good n k := by
  unfold OMA.S_oeis_a236374.Good; rw [h1, h2, hm, h3]; subst h1 h2; exact ⟨hd, hp⟩

theorem OMA.solution : OMA.R_oeis_a236374_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨8, by norm_num, by norm_num, good_of_aux 32 8 4 8 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨13, by norm_num, by norm_num, good_of_aux 33 13 12 8 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨1, by norm_num, by norm_num, good_of_aux 34 1 1 20 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨2, by norm_num, by norm_num, good_of_aux 35 2 1 20 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨4, by norm_num, by norm_num, good_of_aux 36 4 2 16 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨3, by norm_num, by norm_num, good_of_aux 37 3 2 16 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨4, by norm_num, by norm_num, good_of_aux 38 4 2 16 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨22, by norm_num, by norm_num, good_of_aux 39 22 10 16 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨6, by norm_num, by norm_num, good_of_aux 40 6 2 16 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨21, by norm_num, by norm_num, good_of_aux 41 21 12 8 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨12, by norm_num, by norm_num, good_of_aux 42 12 4 8 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨3, by norm_num, by norm_num, good_of_aux 43 3 2 16 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨4, by norm_num, by norm_num, good_of_aux 44 4 2 16 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨1, by norm_num, by norm_num, good_of_aux 45 1 1 20 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨2, by norm_num, by norm_num, good_of_aux 46 2 1 20 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨23, by norm_num, by norm_num, good_of_aux 47 23 22 8 12 4 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨28, by norm_num, by norm_num, good_of_aux 48 28 12 8 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨8, by norm_num, by norm_num, good_of_aux 49 8 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨15, by norm_num, by norm_num, good_of_aux 50 15 8 24 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨1, by norm_num, by norm_num, good_of_aux 51 1 1 20 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨2, by norm_num, by norm_num, good_of_aux 52 2 1 20 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨12, by norm_num, by norm_num, good_of_aux 53 12 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨6, by norm_num, by norm_num, good_of_aux 54 6 2 16 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨2, by norm_num, by norm_num, good_of_aux 55 2 1 52 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨22, by norm_num, by norm_num, good_of_aux 56 22 10 16 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨42, by norm_num, by norm_num, good_of_aux 57 42 12 8 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨7, by norm_num, by norm_num, good_of_aux 58 7 6 32 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨11, by norm_num, by norm_num, good_of_aux 59 11 10 16 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨5, by norm_num, by norm_num, good_of_aux 60 5 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨16, by norm_num, by norm_num, good_of_aux 61 16 8 24 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨22, by norm_num, by norm_num, good_of_aux 62 22 10 16 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨3, by norm_num, by norm_num, good_of_aux 63 3 2 16 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨4, by norm_num, by norm_num, good_of_aux 64 4 2 16 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨10, by norm_num, by norm_num, good_of_aux 65 10 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨6, by norm_num, by norm_num, good_of_aux 66 6 2 16 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨1, by norm_num, by norm_num, good_of_aux 67 1 1 20 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨2, by norm_num, by norm_num, good_of_aux 68 2 1 20 3 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨4, by norm_num, by norm_num, good_of_aux 69 4 2 48 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨22, by norm_num, by norm_num, good_of_aux 70 22 10 16 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨6, by norm_num, by norm_num, good_of_aux 71 6 2 48 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨16, by norm_num, by norm_num, good_of_aux 72 16 8 24 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨9, by norm_num, by norm_num, good_of_aux 73 9 6 32 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨23, by norm_num, by norm_num, good_of_aux 74 23 22 32 15 8 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨7, by norm_num, by norm_num, good_of_aux 75 7 6 32 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨20, by norm_num, by norm_num, good_of_aux 76 20 8 24 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨9, by norm_num, by norm_num, good_of_aux 77 9 6 32 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨14, by norm_num, by norm_num, good_of_aux 78 14 6 32 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨27, by norm_num, by norm_num, good_of_aux 79 27 18 24 12 4 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨5, by norm_num, by norm_num, good_of_aux 80 5 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨17, by norm_num, by norm_num, good_of_aux 81 17 16 32 12 4 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨14, by norm_num, by norm_num, good_of_aux 82 14 6 32 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨8, by norm_num, by norm_num, good_of_aux 83 8 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨44, by norm_num, by norm_num, good_of_aux 84 44 20 16 12 4 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨10, by norm_num, by norm_num, good_of_aux 85 10 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨16, by norm_num, by norm_num, good_of_aux 86 16 8 24 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨5, by norm_num, by norm_num, good_of_aux 87 5 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨16, by norm_num, by norm_num, good_of_aux 88 16 8 24 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨9, by norm_num, by norm_num, good_of_aux 89 9 6 32 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨8, by norm_num, by norm_num, good_of_aux 90 8 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨18, by norm_num, by norm_num, good_of_aux 91 18 6 72 12 4 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨10, by norm_num, by norm_num, good_of_aux 92 10 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨5, by norm_num, by norm_num, good_of_aux 93 5 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨12, by norm_num, by norm_num, good_of_aux 94 12 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨6, by norm_num, by norm_num, good_of_aux 95 6 2 88 12 4 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨8, by norm_num, by norm_num, good_of_aux 96 8 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨17, by norm_num, by norm_num, good_of_aux 97 17 16 32 12 4 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨10, by norm_num, by norm_num, good_of_aux 98 10 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨15, by norm_num, by norm_num, good_of_aux 99 15 8 24 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
  · exact ⟨12, by norm_num, by norm_num, good_of_aux 100 12 4 40 7 6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩
