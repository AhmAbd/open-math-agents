import OMAReductions.R_Green85_green_85_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Green85_green_85_R1_H1_R1.H2 := by
  intro N S hS
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range N)
    (fun p hp => (Finset.mem_product.mp (hS hp)).1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    obtain ⟨hp1, hp2⟩ := hp
    refine ⟨(Finset.mem_product.mp (hS hp1)).2, ?_⟩
    rw [← hp2]; exact hp1
  · intro p hp q hq h
    simp only [Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) h
  · intro j hj
    simp only [Finset.mem_filter] at hj
    exact ⟨(i, j), by simp [hj.2], rfl⟩
