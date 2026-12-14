import OMAStatements.S_arxiv_2205_12017

/-!
# Reduction for arXiv:2205.12017

We unconditionally discharge the empty subset `A = ∅` (via `l = []`), and split nonempty
subsets `A` not containing `0` by cardinality parity into even (`H1`) and odd (`H2`).
-/

namespace OMA.R_arxiv_2205_12017_R2

private lemma sequenceable_empty {G : Type} [AddCommGroup G] [DecidableEq G] :
    OMA.S_arxiv_2205_12017.Sequenceable (∅ : Finset G) := by
  refine ⟨[], List.nodup_nil, by simp, ?_⟩
  intro i j hij hj _
  simp at hj
  omega

def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G), A.Nonempty → Even A.card →
    (0 : G) ∉ A → OMA.S_arxiv_2205_12017.Sequenceable A

def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G), A.Nonempty → Odd A.card →
    (0 : G) ∉ A → OMA.S_arxiv_2205_12017.Sequenceable A

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2205_12017.main := by
  intro h1 h2 G _ _ A h0
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact sequenceable_empty
  · rcases Nat.even_or_odd A.card with hev | hodd
    · exact h1 G A hne hev h0
    · exact h2 G A hne hodd h0

end OMA.R_arxiv_2205_12017_R2
