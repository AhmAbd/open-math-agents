import OMAReductions.R_arxiv_1812_05930_R1_H2_R1
import Mathlib

namespace OMA.G5Arxiv

open OMA.S_arxiv_1812_05930
open Classical Filter Real Set SimpleGraph
open scoped Topology

theorem inc_card_succ {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {a b} (adj : G.Adj a b) :
    (incidentBlock G s(a,b)).card + 1 = G.degree a + G.degree b := by
  classical
  have row : incidentBlock G s(a,b) = G.incidenceFinset a ∪ G.incidenceFinset b := by
    ext f
    simp only [incidentBlock, edges, Finset.mem_filter, ← Finset.nonempty_iff_ne_empty,
      Finset.Nonempty, Finset.mem_inter, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_union,
      G.incidenceFinset_eq_filter, SimpleGraph.mem_edgeFinset]
    grind
  have common : G.incidenceFinset a ∩ G.incidenceFinset b = {s(a,b)} := by
    ext f
    simp only [G.incidenceFinset_eq_filter, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro h
      exact (Sym2.mem_and_mem_iff adj.ne).mp ⟨h.1.2,h.2.2⟩
    · rintro rfl
      have edge : s(a,b) ∈ G.edgeFinset := by simpa using adj
      exact ⟨⟨edge,Sym2.mem_mk_left ..⟩,⟨edge,Sym2.mem_mk_right ..⟩⟩
  have tot := Finset.card_union_add_card_inter (G.incidenceFinset a) (G.incidenceFinset b)
  simpa only [row,common,Finset.card_singleton,G.card_incidenceFinset_eq_degree] using tot

end OMA.G5Arxiv

theorem OMA.solution : OMA.R_arxiv_1812_05930_R1_H2_R1.H2 := by
  intro n G inst a b hab
  exact OMA.G5Arxiv.inc_card_succ G hab
