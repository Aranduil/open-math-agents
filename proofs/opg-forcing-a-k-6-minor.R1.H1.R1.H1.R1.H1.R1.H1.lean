import OMAReductions.R_opg_forcing_a_k_6_minor_R1_H1_R1_H1_R1_H1_R1

-- Credit: @yi908478-oss
/-!
# An order bound for regular graphs with a separating clique

A d-regular graph of order below 2(d+1) cannot be disconnected by
deleting a clique of at most d vertices. The cutoff is sharp: two
disjoint complete graphs of order d+1 have an empty separating clique.

Count incidences between the deleted clique S and each side of the cut.
Each side A has at least d+1-|S| vertices, each incident to at least
d+1-|A| members of S. Each member of S has exactly d+1-|S| neighbours
outside S. Summing forces the total order to be at least 2(d+1).
No triangle condition or minor theorem is required.
-/

open SimpleGraph Finset

namespace ShortSeparator

variable {T : Type}

private theorem swapSum [DecidableEq T] (C : T → Finset T)
    (sym : ∀ x y, y ∈ C x ↔ x ∈ C y) (A B : Finset T) :
    (∑ x ∈ A, (C x ∩ B).card) = ∑ y ∈ B, (C y ∩ A).card := by
  have count (U V : Finset T) :
      (∑ x ∈ U, (C x ∩ V).card) = ∑ x ∈ U, ∑ y ∈ V, if y ∈ C x then 1 else 0 := by
    refine sum_congr rfl fun x _ => ?_
    have h : V.filter (fun y => y ∈ C x) = C x ∩ V := by
      ext y
      simp [and_comm]
    rw [← sum_filter, h, sum_const, smul_eq_mul, mul_one]
  rw [count A B, count B A, Finset.sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [sym x y]

private theorem contribution [DecidableEq T] (C : T → Finset T)
    (S A : Finset T) (k : ℕ) (hc : ∀ x, (C x).card = k)
    (ha : A.Nonempty) (hs : ∀ x ∈ A, C x \ S ⊆ A) :
    (k - S.card)*(k - A.card) ≤ ∑ x ∈ A, (C x ∩ S).card := by
  have h (x) (hx : x ∈ A) : k ≤ A.card + (C x ∩ S).card := by
    have hh := card_sdiff_add_card_inter (C x) S
    rw [hc x] at hh
    have hl := card_le_card (hs x hx)
    omega
  obtain ⟨u,hu⟩ := ha
  have hu' := h u hu
  have hle : (C u ∩ S).card ≤ S.card := card_le_card inter_subset_right
  have m : k - S.card ≤ A.card := by omega
  calc
    _ ≤ A.card * (k - A.card) := Nat.mul_le_mul_right _ m
    _ = ∑ _ ∈ A, (k - A.card) := by simp
    _ ≤ _ := Finset.sum_le_sum fun x hx => by have := h x hx; omega

theorem connected [Fintype T] [Nonempty T] (G : SimpleGraph T) [DecidableRel G.Adj] (S : Finset T)
    (d : ℕ) (hd : ∀ x, G.degree x = d) (hc : G.IsClique (S : Set T))
    (hs : S.card ≤ d) (hn : Fintype.card T < 2*(d+1)) :
    (G.induce ((S : Set T)ᶜ)).Connected := by
  classical
  let C (x : T) := insert x (G.neighborFinset x)
  let Q : Finset T := univ \ S
  have cq (x : T) : x ∈ Q ↔ x ∉ S := by simp [Q]
  have mem (x y : T) : y ∈ C x ↔ y = x ∨ G.Adj x y := by
    simp only [C, mem_insert, mem_neighborFinset]
  have cardC (x : T) : (C x).card = d+1 := by
    have hx : x ∉ G.neighborFinset x := by simp [G.mem_neighborFinset]
    unfold C
    rw [card_insert_of_notMem hx, G.card_neighborFinset_eq_degree, hd]
  have sym (x y : T) : y ∈ C x ↔ x ∈ C y := by
    rw [mem x y, mem y x, eq_comm, G.adj_comm]
  have csize : Q.card + S.card = Fintype.card T := by
    simpa only [Q, card_univ] using card_sdiff_add_card_eq_card (subset_univ S)
  have hsum : (∑ x ∈ Q, (C x ∩ S).card) = S.card * (d+1-S.card) := by
    rw [swapSum C sym Q S]
    have h (y : T) (hy : y ∈ S) : (C y ∩ Q).card = d+1-S.card := by
      have sub : S ⊆ C y := by
        intro z hz
        rw [mem]
        exact or_iff_not_imp_left.mpr fun hnz => hc hy hz (Ne.symm hnz)
      have cut : C y ∩ Q = C y \ S := by ext z; simp [Q]
      rw [cut, card_sdiff_of_subset sub, cardC]
    rw [Finset.sum_congr rfl h, sum_const, smul_eq_mul]
  let H := G.induce ((S : Set T)ᶜ)
  have step (x z : ↥((S : Set T)ᶜ)) (hz : z.val ∈ C x.val) : H.Reachable x z := by
    rcases (mem _ _).mp hz with e | e
    · have he : z = x := Subtype.ext e
      subst z
      exact .rfl
    · have adj : H.Adj x z := e
      exact adj.reachable
  have : Nonempty ↥((S : Set T)ᶜ) := by
    obtain ⟨x⟩ := ‹Nonempty T›
    have h := card_le_univ (C x)
    rw [cardC] at h
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Q.card by omega)
    exact ⟨⟨z,(cq _).mp hz⟩⟩
  refine ⟨?_⟩
  · intro u v
    by_contra nope
    let P (x : T) := ∃ h : x ∉ S, H.Reachable u ⟨x,h⟩
    let A := Q.filter P
    let B := Q.filter fun x => ¬ P x
    have ha : A.Nonempty :=
      ⟨u.val, mem_filter.mpr ⟨(cq _).mpr u.property, u.property, .rfl⟩⟩
    have hb : B.Nonempty := by
      refine ⟨v.val,mem_filter.mpr ⟨(cq _).mpr v.property, ?_⟩⟩
      rintro ⟨_,hr⟩
      exact nope hr
    have ca : ∀ x ∈ A, C x \ S ⊆ A := by
      intro x hx z hz
      obtain ⟨_,h,hr⟩ := mem_filter.mp hx
      obtain ⟨he,hsz⟩ := mem_sdiff.mp hz
      exact mem_filter.mpr ⟨(cq z).mpr hsz, hsz, hr.trans (step ⟨x,h⟩ ⟨z,hsz⟩ he)⟩
    have cb : ∀ x ∈ B, C x \ S ⊆ B := by
      intro x hx z hz
      obtain ⟨hq,h⟩ := mem_filter.mp hx
      obtain ⟨he,hsz⟩ := mem_sdiff.mp hz
      refine mem_filter.mpr ⟨(cq z).mpr hsz, ?_⟩
      rintro ⟨_,hr⟩
      have hsx := (cq x).mp hq
      exact h ⟨hsx,hr.trans (step ⟨x,hsx⟩ ⟨z,hsz⟩ he).symm⟩
    have low := Nat.add_le_add (contribution C S A _ cardC ha ca)
        (contribution C S B _ cardC hb cb)
    have part : A.card+B.card = Q.card := card_filter_add_card_filter_not P
    have total : (∑ x ∈ A, (C x ∩ S).card) + (∑ x ∈ B, (C x ∩ S).card) =
        ∑ x ∈ Q, (C x ∩ S).card := sum_filter_add_sum_filter_not Q P _
    rw [total, hsum, ← Nat.left_distrib, Nat.mul_comm S.card] at low
    have bad := Nat.mul_lt_mul_of_pos_left
      (show S.card < d+1-A.card + (d+1-B.card) by omega)
      (show 0 < d+1-S.card by omega)
    exact (Nat.not_lt_of_ge low) bad

end ShortSeparator

theorem OMA.solution : OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro T _ _ G _ hn hd _ hcut
  obtain ⟨S,hs,hc,hdisc⟩ := hcut
  exact (hdisc (ShortSeparator.connected G S 7 hd hc (by omega) (by omega))).elim
