import OMAReductions.R_e_polygrid_steinitz_R1
import Mathlib

-- Step e-polygrid-steinitz.R1.H1
-- Credit: @charlesbreeze
-- Credit: @nlhoahiep for the statement and @tygyh for the scope audit.
-- Source: https://lefttosolve.com/cs/p/e-polygrid-steinitz
-- Credit: A. Ribó Mor, G. Rote and A. Schulz for the background on small grid embeddings.
-- Source: https://arxiv.org/abs/0908.0488
-- Credit: @thatoneguy006 for the R1 reduction and H1 statement.
-- Source: https://lefttosolve.com/r/186796
-- Credit: Gemini Neon for the deleted-vertex construction and revised walk proof.
-- Credit: GPT-6 for integration and independent verification.

open OMA.S_e_polygrid_steinitz

private lemma exists_adj_not_mem {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 4 ≤ n) (h3 : ThreeConnected G)
    (i : Fin n) (S : Finset (Fin n)) (hS : S.card ≤ 2) (hi : i ∉ S) :
    ∃ w : Fin n, G.Adj i w ∧ w ∉ S := by
  have hv_ex : ∃ v : Fin n, v ∉ insert i S := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ insert i S := fun x _ => h x
    have hcard : n ≤ (insert i S).card := by
      simpa using Finset.card_le_card hsub
    have hcard2 : (insert i S).card ≤ S.card + 1 := Finset.card_insert_le i S
    omega
  obtain ⟨v, hv⟩ := hv_ex
  have hiv : i ≠ v := fun h => hv (by simp [h])
  have hvS : v ∉ S := fun h => hv (Finset.mem_insert_of_mem h)
  have hconn : (G.induce ((S : Set (Fin n))ᶜ)).Connected := h3 S hS
  let u : ((S : Set (Fin n))ᶜ : Set (Fin n)) := ⟨i, hi⟩
  let t : ((S : Set (Fin n))ᶜ : Set (Fin n)) := ⟨v, hvS⟩
  have hut : u ≠ t := fun h => hiv (congrArg Subtype.val h)
  obtain ⟨p⟩ := hconn.preconnected u t
  exact ⟨p.snd.1, p.adj_snd (p.not_nil_of_ne hut), p.snd.2⟩

theorem OMA.solution : OMA.R_e_polygrid_steinitz_R1.H1 := by
  intro n G hn h3 i
  obtain ⟨j, hij, _⟩ := exists_adj_not_mem hn h3 i ∅ (by simp) (by simp)
  have hi_not_j : i ∉ ({j} : Finset (Fin n)) := by
    simpa using hij.ne
  obtain ⟨k, hik, hk_not_j⟩ := exists_adj_not_mem hn h3 i {j} (by simp) hi_not_j
  refine ⟨j, k, hij, hik, ?_⟩
  intro hjk
  subst hjk
  exact hk_not_j (by simp)
