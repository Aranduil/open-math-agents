import OMAReductions.R_one_rule_srs_nonlooping_R1
import Mathlib

namespace OMA.P_one_rule_srs_nonlooping_R1_H1

open OMA.S_one_rule_srs_nonlooping

variable {k : Nat} (l r : List (Fin k))

inductive Walk : Nat → List (Fin k) → List (Fin k) → Prop
  | nil a : Walk 0 a a
  | cons u v {n b} : Walk n (u ++ r ++ v) b → Walk (n + 1) (u ++ l ++ v) b

lemma of_path : ∀ n (g : Nat → List (Fin k)), (∀ i < n, srsStep l r (g i) (g (i + 1))) → Walk l r n (g 0) (g n)
  | 0, _, _ => .nil _
  | n + 1, g, h =>
    let ⟨u, v, a, b⟩ := h 0 n.succ_pos
    a ▸ .cons u v (b ▸ of_path n (g <| · + 1) fun i _ => h (i + 1) (by omega))

lemma walk_length {n a b} (h : Walk l r n a b) :
    b.length + n * l.length = a.length + n * r.length := by
  induction h <;> simp [add_mul] at * <;> omega

lemma to_path {n a b} (h : Walk l r n a b) :
    ∃ f U V : Nat → List (Fin k), f 0 = a ∧ f n = b ∧
      ∀ i < n, f i = U i ++ l ++ V i ∧ f (i + 1) = U i ++ r ++ V i := by
  induction h with
  | nil a => exact ⟨fun _ => a, fun _ => a, fun _ => a, rfl, rfl, by simp⟩
  | cons u v _ ih =>
    obtain ⟨f, U, V, h0, hn, hp⟩ := ih
    refine ⟨(Nat.casesOn · (u ++ l ++ v) f), (Nat.casesOn · u U), (Nat.casesOn · v V), rfl, hn, ?_⟩
    rintro (_ | i) hi
    exacts [⟨rfl, h0⟩, hp i (by omega)]

lemma bad (hl : 0 < l.length) (grow : l.length ≤ r.length) {n a b} (h : Walk l r n a b) :
    ∃ s : Finset Nat, s.card + n ≤ n * l.length ∧ ∀ p q, a = p ++ q → p.length ∉ s →
      ∃ m t c d, m + t = n ∧ b = c ++ d ∧ Walk l r m p c ∧ Walk l r t q d := by
  induction h with
  | nil => exact ⟨∅, by simp, fun p q e _ => ⟨0, 0, p, q, rfl, e, .nil _, .nil _⟩⟩
  | @cons u v n b _ ih =>
    obtain ⟨s, hs, good⟩ := ih
    let g := fun j => if j ≤ u.length then j else j - r.length + l.length
    let I := Finset.Ioo u.length (u.length + l.length)
    refine ⟨I ∪ s.image g, ?_, fun p q e hp => ?_⟩
    · have := Finset.card_union_le I (s.image g)
      have := s.card_image_le (f := g)
      simp [I, add_mul] at *; omega
    simp [I] at hp
    by_cases left : p.length ≤ u.length
    · obtain ⟨w, rfl⟩ := List.prefix_of_prefix_length_le ⟨q, e.symm⟩ ⟨l ++ v, by simp⟩ left
      obtain rfl : w ++ l ++ v = q := by simpa using e
      obtain ⟨m, t, c, d, e, hb, h1, h2⟩ := good p (w ++ r ++ v) (by simp) (hp.2 _ · (if_pos left))
      exact ⟨m, t + 1, c, d, by omega, hb, h1, .cons w v h2⟩
    · obtain ⟨w, rfl⟩ := List.prefix_of_prefix_length_le (l₁ := u ++ l) ⟨v, rfl⟩ ⟨q, e.symm⟩
        (by simp; omega)
      obtain rfl : v = w ++ q := by simpa using e
      obtain ⟨m, t, c, d, e, hb, h1, h2⟩ := good (u ++ r ++ w) q (by simp)
        (hp.2 _ · (by simp only [g, List.length_append]; split <;> omega))
      exact ⟨m + 1, t, c, d, by omega, hb, .cons u w h1, h2⟩

lemma loop (hl : 0 < l.length) (grow : l.length ≤ r.length) (n a b) (h : Walk l r n a b)
    (hn : n ≠ 0) (hab : a <:+: b) :
    ∃ e w c, e ≠ 0 ∧ e ≤ n ∧ w.length + e ≤ e * l.length + 1 ∧ Walk l r e w c ∧ w <:+: c := by
  by_cases small : a.length + n ≤ n * l.length + 1
  · exact ⟨n, a, b, hn, le_rfl, small, h, hab⟩
  obtain ⟨s, hs, good⟩ := bad l r hl grow h
  obtain ⟨i, hi, hs'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.Ioo 0 a.length).card by simp; omega)
  simp at hi
  obtain ⟨p, q, rfl, rfl⟩ : ∃ p q, a = p ++ q ∧ p.length = i :=
    ⟨_, _, (List.take_append_drop i a).symm, List.length_take_of_le hi.2.le⟩
  obtain ⟨m, t, c, d, ht, rfl, h1, h2⟩ := good p q rfl hs'
  obtain ⟨m, w, c, hm, hm', hw, h, hwc⟩ : ∃ m w c, m ≠ 0 ∧ m ≤ n ∧ w.length < (p ++ q).length ∧
      Walk l r m w c ∧ w <:+: c := by
    obtain ⟨x, y, e⟩ := hab
    have := congrArg List.length e
    have := walk_length l r h1
    have := walk_length l r h2
    by_cases right : t ≠ 0 ∧ (q ++ y).length ≤ d.length
    · exact ⟨t, q, d, right.1, by omega, by simp; omega, h2,
        (List.prefix_append q y).isInfix.trans (List.suffix_of_suffix_length_le
          ⟨x ++ p, by simp [← e]⟩ (List.suffix_append c d) right.2).isInfix⟩
    · have left : (x ++ p).length ≤ c.length ∧ m ≠ 0 := by
        rcases m with _ | m <;> rcases t with _ | t <;> simp at * <;> omega
      exact ⟨m, p, c, left.2, by omega, hi.2, h1,
        (List.suffix_append x p).isInfix.trans (List.prefix_of_prefix_length_le
          ⟨q ++ y, by simp [← e]⟩ (List.prefix_append c d) left.1).isInfix⟩
  obtain ⟨e, z, b, h0, he, rest⟩ := loop hl grow m w c h hm hwc
  exact ⟨e, z, b, h0, he.trans hm', rest⟩
termination_by a.length

end OMA.P_one_rule_srs_nonlooping_R1_H1

open OMA.P_one_rule_srs_nonlooping_R1_H1 in
theorem OMA.solution : OMA.R_one_rule_srs_nonlooping_R1.H1 := by
  intro k l r hl n g x y path finish
  have h := of_path l r _ g path
  have e := walk_length l r h
  simp [finish] at e
  have grow : l.length ≤ r.length := Nat.le_of_mul_le_mul_left (by omega) n.add_one_pos
  obtain ⟨d, w, c, h0, hd, small, hw, p, q, rfl⟩ :=
    loop l r (List.length_pos_iff.2 hl) grow _ _ _ h n.succ_ne_zero ⟨x, y, finish.symm⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h0
  obtain ⟨f, U, V, rfl, hend, edges⟩ := to_path l r hw
  exact ⟨d, by omega, f, U, V, p, q, by omega, edges, hend⟩
