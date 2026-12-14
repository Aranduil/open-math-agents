import OMAStatements.S_arxiv_2203_16658

/-!
# Reduction for arXiv:2203.16658

We unconditionally discharge the empty subset `S = ∅` (via the empty ordering `l = []`),
and split nonempty subsets `S` not containing `0` by cardinality parity:
* `H1`: even cardinality `S.card`,
* `H2`: odd cardinality `S.card`.
-/

namespace OMA.R_arxiv_2203_16658_R3

private lemma sequenceable_empty {G : Type} [AddCommGroup G] :
    OMA.S_arxiv_2203_16658.Sequenceable (∅ : Finset G) := by
  refine ⟨[], List.nodup_nil, by simp, ?_⟩
  intro i j hij hj _
  simp at hj
  omega

def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (S : Finset G), S.Nonempty → Even S.card → (0 : G) ∉ S →
    OMA.S_arxiv_2203_16658.Sequenceable S

def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (S : Finset G), S.Nonempty → Odd S.card → (0 : G) ∉ S →
    OMA.S_arxiv_2203_16658.Sequenceable S

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2203_16658.main := by
  intro h1 h2 G _ S h0
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact sequenceable_empty
  · rcases Nat.even_or_odd S.card with hev | hodd
    · exact h1 G S hne hev h0
    · exact h2 G S hne hodd h0

end OMA.R_arxiv_2203_16658_R3
