import OMAReductions.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1

/-
Spanning completions and minimal Hall obstructions for two forests.
Credit: @iKzN with OpenAI Codex.
Source: https://arxiv.org/abs/2610.00549, Conjecture 6.3.
Uses the rank lemmas of @0thomas (#351913), the sparse layers
of @Magicalliuning (#400676) and the two switches in #403623.

Work with all oriented colorings before the two cancellations.
A positive neighbor contains one of the negative coloring's forests.
If the rank is r and the edge count is m, every negative has at least
2r - m distinct spanning neighbors. For one direction take a pivot e
on the other marked path joining two different components. Complete
the enlarged forest in all possible ways, using H1. Removing e from
the opposite color destroys its marked connection.

A matching on the full sets suffices. H2 asks to rule out minimal
deficient families with tight cardinality, shared neighbors, overlap
across every split, and the above spanning degree bound. This is a
sufficient strengthening. There is no claim of an equivalence with
the counting inequality. The switches need not respect a matching.
-/

open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open OMA.R_random_cluster_connectivity_positive_correlation_R2 hiding H1 H2 main

namespace OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1_H2_R1

/-- A spanning extension and at least one alternative per unused rank. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H I : Finset (Sym2 (Fin n))), I ⊆ H → I.card + CC I = n →
    (∀ u v, s(u,v) ∈ H → CE u v (H.erase s(u,v))) →
    CC I - CC H + 1 ≤
      (H.powerset.filter fun T => I ⊆ T ∧ T.card + CC T = n ∧ CC T = CC H).card

def H2 : Prop :=
  ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
      s(a,b) ∉ H → s(c,d) ∉ H →
      CE a b H → CE c d H →
      (∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v))) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        n + CC H) →
      (∀ P ⊂ H, 2 ≤ P.card → CE a b (H \ P) → CE c d (H \ P) →
        CC P + CC (H \ P) + 1 < n + CC H) →
      H.card ≤ 3 * (H.card + CC H - n) + 1 →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE c d U ∧
      CE a b (insert f U) ∧ CE c d (insert f U)) →
      3 < H.card + CC H - n →
      H.card + 2 * CC H + 3 < 2 * n →
      (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * CC P ≤ 2 * n) →
      let F := fun A : Finset (Sym2 (Fin n)) => A.card + CC A = n
      let X := H.powerset.filter fun R => F R ∧ F (H \ R) ∧ CE a b R ∧ ¬ CE a b (H \ R)
      let N := X.filter fun R => ¬ CE c d R ∧ CE c d (H \ R)
      let G := X.filter fun R => CE c d R ∧ ¬ CE c d (H \ R)
      let D := fun U : Finset (Finset (Sym2 (Fin n))) =>
        G.filter fun T => ∃ R ∈ U, R ⊆ T ∨ H \ R ⊆ T
      let k := 2*n - 2*CC H - H.card
      ∀ U ⊆ N, k < U.card →
        (D U).card + 1 = U.card →
        (∀ A ⊂ U, A.card ≤ (D A).card) →
        (∀ R ∈ U, D (U.erase R) = D U) →
        (∀ A ⊂ U, A.Nonempty → (D A ∩ D (U \ A)).Nonempty) →
        (∀ R ∈ U, k ≤ ((D {R}).filter fun T => CC T = CC H).card) → False

section

private lemma fixed_path : OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1.H1 := by
  intro n R a b fr hr P
  have stable {A B : Finset (Sym2 (Fin n))} (h : A ⊆ B)
      (fa : CE a b A) (fb : B.card + CC B = n) : P B = P A := by
    ext e
    simp only [P, mem_filter]
    constructor
    · rintro ⟨he,hb⟩
      have ha : e ∈ A := by
        by_contra hn
        exact hb (inc_conn (subset_erase.mpr ⟨h,hn⟩) fa)
      exact ⟨ha,fun hc => hb (inc_conn (erase_subset_erase e h) hc)⟩
    · rintro ⟨he,ha⟩
      refine ⟨h he,fun hc => ?_⟩
      have hp := pivot_exchange e (erase_subset_erase e h) ha
        (by rwa [insert_erase he]) hc
      rw [insert_erase (h he)] at hp
      have hs := rank_size (B.erase e)
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hs
      have hl := card_erase_lt_of_mem (h he)
      omega
  have ex : (R.powerset.filter fun A => CE a b A).Nonempty :=
    ⟨R,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl R),hr⟩⟩
  obtain ⟨M,hm,hmin⟩ := exists_min_image _ Finset.card ex
  obtain ⟨hm,hc⟩ := mem_filter.mp hm
  have sub := mem_powerset.mp hm
  have eq : P M = M := by
    refine filter_true_of_mem fun e he ha => ?_
    have le := hmin (M.erase e) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),ha⟩)
    exact (card_erase_lt_of_mem he).not_ge le
  have path : P R = M := (stable sub hc fr).trans eq
  rw [path]
  exact ⟨hc,fun T ft ht => (stable ht hc ft).trans eq⟩

private lemma spanning {n : ℕ} (ext : H1) (H R : Finset (Sym2 (Fin n))) (c d : Fin n)
    (sub : R ⊆ H) (fr : R.card + CC R = n)
    (br : ∀ u v, s(u,v) ∈ H → CE u v (H.erase s(u,v)))
    (fb : (H \ R).card + CC (H \ R) = n)
    (neg : ¬ CE c d R) (pos : CE c d (H \ R)) :
    let F := fun A : Finset (Sym2 (Fin n)) => A.card + CC A = n
    CC R - CC H ≤ (H.powerset.filter fun T =>
      R ⊆ T ∧ F T ∧ CC T = CC H ∧ F (H \ T) ∧ ¬ CE c d (H \ T)).card := by
  intro F
  let Q := fun A : Finset (Sym2 (Fin n)) => A.filter fun e => ¬ CE c d (A.erase e)
  have cq : CE c d (Q (H \ R)) := (fixed_path _ _ _ _ fb pos).1
  have grow : ∃ e ∈ Q (H \ R), CC (insert e R) ≠ CC R := by
    by_contra! h
    exact neg (extend_closed h cq)
  obtain ⟨e,he,hg⟩ := grow
  obtain ⟨heb,cut⟩ := mem_filter.mp he
  obtain ⟨heh,her⟩ := mem_sdiff.mp heb
  have gain : CC (insert e R) + 1 = CC R := by
    induction e using Sym2.ind with
    | _ u v =>
      have k := count_insert R u v
      split at k <;> omega
  have fi : (insert e R).card + CC (insert e R) = n := by
    rw [card_insert_of_notMem her]; omega
  have l := ext n H _ (insert_subset heh sub) fi br
  refine le_trans (le_trans (show CC R - CC H ≤ CC (insert e R) - CC H + 1 by omega) l)
    (card_le_card ?_)
  intro T ht
  obtain ⟨ht,hi,ft,span⟩ := mem_filter.mp ht
  obtain ⟨et,rt⟩ := insert_subset_iff.mp hi
  have back : H \ T ⊆ (H \ R).erase e := by
    refine subset_erase.mpr ⟨sdiff_subset_sdiff (Subset.refl _) rt,?_⟩
    exact fun m => (mem_sdiff.mp m).2 et
  have fbt : F (H \ T) := by
    have low := rank_size (H \ T)
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at low
    have high := nullity_mono (back.trans (erase_subset _ _))
    exact le_antisymm (high.trans fb.le) low
  exact mem_filter.mpr ⟨ht,rt,ft,span,fbt,fun h => cut (inc_conn back h)⟩

/-- Both sides of a negative coloring admit completions. A common
completion would contain H, impossible since H is not a forest. -/
theorem degree_bound {n : ℕ} (ext : H1) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n)
    (br : ∀ u v, s(u,v) ∈ H → CE u v (H.erase s(u,v)))
    (cycle : n < H.card + CC H) :
      let F := fun A : Finset (Sym2 (Fin n)) => A.card + CC A = n
      let X := H.powerset.filter fun R => F R ∧ F (H \ R) ∧ CE a b R ∧ ¬ CE a b (H \ R)
      let N := X.filter fun R => ¬ CE c d R ∧ CE c d (H \ R)
      let G := X.filter fun R => CE c d R ∧ ¬ CE c d (H \ R)
      let D := fun U : Finset (Finset (Sym2 (Fin n))) =>
        G.filter fun T => ∃ R ∈ U, R ⊆ T ∨ H \ R ⊆ T
      let k := 2*n - 2*CC H - H.card
      ∀ R ∈ N, k ≤ ((D {R}).filter fun T => CC T = CC H).card := by
  intro F X N G D k R hr
  obtain ⟨hx,nc,yc⟩ := mem_filter.mp hr
  obtain ⟨hs,fr,fb,ya,na⟩ := mem_filter.mp hx
  have rh := mem_powerset.mp hs
  have eq := Finset.sdiff_sdiff_eq_self rh
  let L := H.powerset.filter fun T =>
      R ⊆ T ∧ F T ∧ CC T = CC H ∧ F (H \ T) ∧ ¬ CE c d (H \ T)
  let J := H.powerset.filter fun T =>
      H \ R ⊆ T ∧ F T ∧ CC T = CC H ∧ F (H \ T) ∧ ¬ CE a b (H \ T)
  have l : CC R - CC H ≤ L.card := spanning ext H R c d rh fr br fb nc yc
  have j : CC (H \ R) - CC H ≤ J.card :=
    spanning ext H (H \ R) a b sdiff_subset fb br (by rw [eq]; exact fr) na (by rw [eq]; exact ya)
  have apart : Disjoint L J := by
    refine disjoint_left.mpr ?_
    intro T ht hu
    obtain ⟨hs,rt,ft,_⟩ := mem_filter.mp ht
    have bt := (mem_filter.mp hu).2.1
    have eqt : H = T := Subset.antisymm
      (by rw [← sdiff_union_of_subset rh]; exact union_subset bt rt)
      (mem_powerset.mp hs)
    change T.card + CC T = n at ft
    rw [eqt] at cycle
    omega
  have inc : L ∪ J ⊆ (D {R}).filter (fun T => CC T = CC H) := by
    intro T ht
    have data : T ∈ H.powerset ∧ F T ∧ CC T = CC H ∧ F (H \ T) ∧
        ¬ CE a b (H \ T) ∧ ¬ CE c d (H \ T) ∧ (R ⊆ T ∨ H \ R ⊆ T) := by
      rcases mem_union.mp ht with h|h
      · obtain ⟨hs,rt,ft,span,bt,neg⟩ := mem_filter.mp h
        exact ⟨hs,ft,span,bt,fun v => na (inc_conn (sdiff_subset_sdiff (Subset.refl _) rt) v),
          neg,Or.inl rt⟩
      · obtain ⟨hs,rt,ft,span,bt,neg⟩ := mem_filter.mp h
        have sub : H \ T ⊆ R := (sdiff_subset_sdiff (Subset.refl H) rt).trans eq.le
        exact ⟨hs,ft,span,bt,neg,fun v => nc (inc_conn sub v),Or.inr rt⟩
    obtain ⟨hs,ft,span,bt,ma,mc,either⟩ := data
    have full := eq_count_conn (mem_powerset.mp hs) span
    have xt : T ∈ X := mem_filter.mpr ⟨hs,ft,bt,(full a b).mpr (inc_conn rh ya),ma⟩
    have gt : T ∈ G := mem_filter.mpr
      ⟨xt,(full c d).mpr (inc_conn (sdiff_subset : H \ R ⊆ H) yc),mc⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨gt,R,mem_singleton_self _,either⟩,span⟩
  have le := card_le_card inc
  rw [card_union_of_disjoint apart] at le
  have count := card_sdiff_add_card_eq_card rh
  change R.card + CC R = n at fr
  change (H \ R).card + CC (H \ R) = n at fb
  unfold k
  omega

/-- A smallest Hall violation has deficiency one. Every neighbor survives
each one-element deletion, and both sides of any proper split share a neighbor. -/
theorem critical {α β : Type*} [DecidableEq α] [DecidableEq β]
    (N : Finset α) (D : Finset α → Finset β) (k : ℕ)
    (mono : Monotone D) (join : ∀ A B, D (A ∪ B) = D A ∪ D B)
    (large : ∀ R ∈ N, k ≤ (D {R}).card) (bad : (D N).card < N.card) :
    ∃ U ⊆ N, k < U.card ∧ (D U).card + 1 = U.card ∧
      (∀ A ⊂ U, A.card ≤ (D A).card) ∧
      (∀ R ∈ U, D (U.erase R) = D U) ∧
      (∀ A ⊂ U, A.Nonempty → (D A ∩ D (U \ A)).Nonempty) := by
  let W := N.powerset.filter fun A => (D A).card < A.card
  have ne : W.Nonempty := ⟨N,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),bad⟩⟩
  obtain ⟨U,hu,low⟩ := exists_min_image W Finset.card ne
  obtain ⟨un,fail⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp un
  have minimal (A) (ha : A ⊂ U) : A.card ≤ (D A).card := by
    by_contra! h
    exact (card_lt_card ha).not_ge (low A
      (mem_filter.mpr ⟨mem_powerset.mpr (ha.1.trans sub),h⟩))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have size := (large x (sub hx)).trans (card_le_card (mono (singleton_subset_iff.mpr hx)))
  have gap := minimal _ (erase_ssubset hx)
  rw [card_erase_of_mem hx] at gap
  have upper := card_le_card (mono (erase_subset x U))
  refine ⟨U,sub,by omega,by omega,minimal,?_,?_⟩
  · intro R hr
    have le := minimal _ (erase_ssubset hr)
    rw [card_erase_of_mem hr] at le
    exact eq_of_subset_of_card_le (mono (erase_subset _ _)) (by omega)
  · intro A ha hn
    have strict : U \ A ⊂ U := by
      obtain ⟨z,hz⟩ := hn
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (ha.1 hz))).2 hz⟩
    have l := minimal A ha
    have r := minimal _ strict
    have h := card_union_add_card_inter (D A) (D (U \ A))
    rw [← join,union_comm A,sdiff_union_of_subset ha.1] at h
    have count := card_sdiff_add_card_eq_card ha.1
    exact card_pos.mp (by omega)

private lemma total {n : ℕ} (ext : H1) (obs : H2) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n) :
      a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
      s(a,b) ∉ H → s(c,d) ∉ H →
      CE a b H → CE c d H →
      (∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v))) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        n + CC H) →
      (∀ P ⊂ H, 2 ≤ P.card → CE a b (H \ P) → CE c d (H \ P) →
        CC P + CC (H \ P) + 1 < n + CC H) →
      H.card ≤ 3 * (H.card + CC H - n) + 1 →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE c d U ∧
      CE a b (insert f U) ∧ CE c d (insert f U)) →
      3 < H.card + CC H - n →
      H.card + 2 * CC H + 3 < 2 * n →
      (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * CC P ≤ 2 * n) →
      let F := fun A : Finset (Sym2 (Fin n)) => A.card + CC A = n
      let X := H.powerset.filter fun R => F R ∧ F (H \ R) ∧ CE a b R ∧ ¬ CE a b (H \ R)
      let N := X.filter fun R => ¬ CE c d R ∧ CE c d (H \ R)
      let G := X.filter fun R => CE c d R ∧ ¬ CE c d (H \ R)
      N.card ≤ G.card := by
  intro ha hb hne he hf hx hy br deg cut sep den piv lb sz sp F X N G
  let D := fun U : Finset (Finset (Sym2 (Fin n))) =>
    G.filter fun T => ∃ R ∈ U, R ⊆ T ∨ H \ R ⊆ T
  let k := 2*n - 2*CC H - H.card
  have mono : Monotone D := by
    intro A B hab T ht
    obtain ⟨hg,R,hr,hs⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hg,R,hab hr,hs⟩
  have join (A B) : D (A ∪ B) = D A ∪ D B := by
    ext T
    simp only [D,mem_filter,mem_union]
    constructor
    · rintro ⟨h,R,h'|h',r⟩
      · exact Or.inl ⟨h,R,h',r⟩
      · exact Or.inr ⟨h,R,h',r⟩
    · rintro (⟨h,R,h',r⟩|⟨h,R,h',r⟩)
      · exact ⟨h,R,Or.inl h',r⟩
      · exact ⟨h,R,Or.inr h',r⟩
  have many : ∀ R ∈ N, k ≤ ((D {R}).filter fun T => CC T = CC H).card :=
    degree_bound ext H a b c d (fun u v h => (br u v h).2) (by omega)
  by_contra! h
  have bad : (D N).card < N.card := lt_of_le_of_lt (card_le_card (filter_subset _ G)) h
  obtain ⟨U,hu,big,gap,mini,erase,both⟩ := critical N D k mono join
    (fun R hr => (many R hr).trans (card_le_card (filter_subset _ _))) bad
  exact obs n H a b c d ha hb hne he hf hx hy br deg cut sep den piv lb sz sp
    U hu big gap mini erase both (fun R hr => many R (hu hr))

end

theorem main : H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1.H2 := by
  intro ext obs n H a b c d ha hb hne he hf hx hy br deg cut sep den piv lb sz sp
  have le := total ext obs H a b c d ha hb hne he hf hx hy br deg cut sep den piv lb sz sp
  have eq := OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1.two_passes fixed_path H a b c d
  have ori := OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1.oriented H
    (fun A => A.card + CC A = n) (CE a b) (CE c d)
  dsimp only at eq ori le ⊢
  rw [ori] at eq
  omega

end OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1_H2_R1
