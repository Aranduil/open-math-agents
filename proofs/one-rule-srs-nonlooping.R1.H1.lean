import OMAReductions.R_one_rule_srs_nonlooping_R1
import Mathlib

open OMA.S_one_rule_srs_nonlooping

namespace OMA.P_one_rule_srs_nonlooping_R1_H1

variable {k : Nat} (l r : List (Fin k))

def Walk : Nat → List (Fin k) → List (Fin k) → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ u v, a = u ++ l ++ v ∧ Walk n (u ++ r ++ v) b

lemma of_path (n : Nat) (g : Nat → List (Fin k))
    (h : ∀ i, i < n → srsStep l r (g i) (g (i + 1))) :
    Walk l r n (g 0) (g n) := by
  induction n generalizing g with
  | zero => exact rfl
  | succ n ih =>
    obtain ⟨u, v, ha, hb⟩ := h 0 (by omega)
    refine ⟨u, v, ha, ?_⟩
    rw [← hb]
    exact ih (fun i => g (i + 1)) (fun i hi => h (i + 1) (by omega))

lemma walk_length {n : Nat} {a b : List (Fin k)} (h : Walk l r n a b) :
    b.length + n * l.length = a.length + n * r.length := by
  induction n generalizing a with
  | zero =>
    change a = b at h
    simp [h]
  | succ n ih =>
    rw [Walk] at h
    obtain ⟨u, v, rfl, ht⟩ := h
    have e := ih ht
    simp only [List.length_append, Nat.succ_mul] at e ⊢
    omega

lemma to_path {n : Nat} {a b : List (Fin k)} (h : Walk l r n a b) :
    ∃ f U V : Nat → List (Fin k), f 0 = a ∧ f n = b ∧
      ∀ i, i < n → f i = U i ++ l ++ V i ∧ f (i + 1) = U i ++ r ++ V i := by
  induction n generalizing a with
  | zero =>
    change a = b at h
    exact ⟨fun _ => a, fun _ => [], fun _ => [], rfl, h, by intros; omega⟩
  | succ n ih =>
    rw [Walk] at h
    obtain ⟨u, v, rfl, ht⟩ := h
    obtain ⟨f, U, V, h0, hn, hp⟩ := ih ht
    refine ⟨(fun i => Nat.casesOn (motive := fun _ => List (Fin k)) i (u ++ l ++ v) f),
      (fun i => Nat.casesOn (motive := fun _ => List (Fin k)) i u U),
      (fun i => Nat.casesOn (motive := fun _ => List (Fin k)) i v V), rfl, hn, ?_⟩
    intro i hi
    cases i with
    | zero => exact ⟨rfl, h0⟩
    | succ i => exact hp i (by omega)

def Split (n : Nat) (a b : List (Fin k)) (i : Nat) : Prop :=
  ∃ (m t : Nat) (c d : List (Fin k)), m + t = n ∧ b = c ++ d ∧
    Walk l r m (a.take i) c ∧ Walk l r t (a.drop i) d

lemma split_join (n : Nat) (a z b : List (Fin k)) :
    Split l r n (a ++ z) b a.length ↔
      ∃ (m t : Nat) (c d : List (Fin k)), m + t = n ∧ b = c ++ d ∧
        Walk l r m a c ∧ Walk l r t z d := by
  simp only [Split, List.take_append_length, List.drop_append_length]

lemma split_left (n : Nat) (u v b : List (Fin k)) (i : Nat) (hi : i ≤ u.length)
    (h : Split l r n (u ++ r ++ v) b i) :
    Split l r (n + 1) (u ++ l ++ v) b i := by
  unfold Split at h ⊢
  simp only [List.append_assoc, List.take_append_of_le_length hi,
    List.drop_append_of_le_length hi] at h ⊢
  obtain ⟨m, t, c, d, e, hb, hc, hd⟩ := h
  refine ⟨m, t + 1, c, d, by omega, hb, hc, u.drop i, v, ?_, ?_⟩
  · simp only [List.append_assoc]
  · simpa only [List.append_assoc] using hd

lemma split_right (n : Nat) (u v b : List (Fin k)) (j : Nat)
    (h : Split l r n (u ++ r ++ v) b ((u ++ r).length + j)) (hj : j ≤ v.length) :
    Split l r (n + 1) (u ++ l ++ v) b ((u ++ l).length + j) := by
  have aux (w : List (Fin k)) : w ++ v = (w ++ v.take j) ++ v.drop j := by
    rw [List.append_assoc, List.take_append_drop]
  have len (w : List (Fin k)) : w.length + j = (w ++ v.take j).length := by
    simp [List.length_take, Nat.min_eq_left hj]
  rw [aux (u ++ r), len (u ++ r), split_join] at h
  rw [aux (u ++ l), len (u ++ l), split_join]
  obtain ⟨m, t, c, d, e, hb, hc, hd⟩ := h
  exact ⟨m + 1, t, c, d, by omega, hb, ⟨u, v.take j, rfl, hc⟩, hd⟩

lemma bad_bound (hl : l ≠ []) (grow : l.length ≤ r.length)
    {n : Nat} {a b : List (Fin k)} (h : Walk l r n a b) :
    ∃ s : Finset Nat, s.card ≤ n * (l.length - 1) ∧
      ∀ i, i ≤ a.length → i ∉ s → Split l r n a b i := by
  have pos : 0 < l.length := List.length_pos_iff.mpr hl
  induction n generalizing a with
  | zero =>
    change a = b at h
    subst b
    refine ⟨∅, by simp, ?_⟩
    intro i _ _
    exact ⟨0, 0, a.take i, a.drop i, rfl, (List.take_append_drop i a).symm, rfl, rfl⟩
  | succ n ih =>
    rw [Walk] at h
    obtain ⟨u, v, rfl, ht⟩ := h
    obtain ⟨s, hs, good⟩ := ih ht
    let back := fun j : Nat => if j ≤ u.length then j else j - r.length + l.length
    let inside := Finset.Ioo u.length (u.length + l.length)
    refine ⟨inside ∪ s.image back, ?_, ?_⟩
    · have hi : inside.card = l.length - 1 := by
        simp only [inside, Nat.card_Ioo]
        omega
      rw [Nat.succ_mul]
      have h₁ := Finset.card_union_le inside (s.image back)
      have h₂ : (s.image back).card ≤ s.card := Finset.card_image_le
      omega
    intro i hi hnot
    have outside : i ∉ inside := fun he => hnot (Finset.mem_union_left _ he)
    have avoid (j : Nat) (e : back j = i) : j ∉ s := by
      intro hj
      exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, e⟩))
    simp only [List.length_append] at hi
    by_cases left : i ≤ u.length
    · apply split_left l r n u v b i left
      exact good i (by simp only [List.length_append]; omega)
        (avoid i (by simp [back, left]))
    · simp only [inside, Finset.mem_Ioo] at outside
      let j := i - (u.length + l.length)
      have hj : j ≤ v.length := by unfold j; omega
      have ei : i = (u ++ l).length + j := by
        rw [List.length_append]
        unfold j
        omega
      have eb : back ((u ++ r).length + j) = i := by
        simp only [back, List.length_append]
        split <;> omega
      rw [ei]
      apply split_right l r n u v b j _ hj
      exact good _ (by simp only [List.length_append]; omega) (avoid _ eb)

lemma find_split (hl : l ≠ []) (grow : l.length ≤ r.length)
    {n : Nat} {a b : List (Fin k)} (h : Walk l r (n + 1) a b)
    (large : (n + 1) * l.length < a.length + n) :
    ∃ i, 0 < i ∧ i < a.length ∧ Split l r (n + 1) a b i := by
  obtain ⟨s, hs, good⟩ := bad_bound l r hl grow h
  have pos : 0 < l.length := List.length_pos_iff.mpr hl
  have count : (n + 1) * (l.length - 1) + (n + 1) = (n + 1) * l.length := by
    rw [← Nat.mul_succ, show (l.length - 1).succ = l.length by omega]
  by_contra! no
  have sub : Finset.Ioo 0 a.length ⊆ s := by
    intro i hi
    obtain ⟨h0, ha⟩ := Finset.mem_Ioo.mp hi
    by_contra hn
    exact no i h0 ha (good i ha.le hn)
  have hc := Finset.card_le_card sub
  rw [Nat.card_Ioo] at hc
  omega

lemma smaller_loop {n : Nat} {a x y : List (Fin k)}
    (h : Split l r (n + 1) a (x ++ a ++ y) i)
    (hi : 0 < i) (ha : i < a.length) :
    ∃ (d : Nat) (w p q : List (Fin k)), d ≤ n ∧ w.length < a.length ∧
      Walk l r (d + 1) w (p ++ w ++ q) := by
  obtain ⟨m, t, c, b, steps, eq, hc, hb⟩ := h
  let u := a.take i
  let v := a.drop i
  have hu : u.length = i := by simp [u, Nat.min_eq_left ha.le]
  have hv : v.length = a.length - i := by simp [v]
  have join : u ++ v = a := List.take_append_drop i a
  have e : c ++ b = (x ++ u) ++ (v ++ y) := by
    rw [← eq, ← join]
    simp only [List.append_assoc]
  change Walk l r m u c at hc
  change Walk l r t v b at hb
  by_cases left : (x ++ u).length ≤ c.length ∧ 0 < m
  · have htake := congrArg (List.take (x ++ u).length) e
    simp only [List.take_append_of_le_length left.1, List.take_append_length] at htake
    have ec : c = x ++ u ++ c.drop (x ++ u).length := by
      calc
        c = c.take (x ++ u).length ++ c.drop (x ++ u).length :=
          (List.take_append_drop _ _).symm
        _ = _ := by rw [htake]
    refine ⟨m - 1, u, x, c.drop (x ++ u).length, by omega, by omega, ?_⟩
    rw [Nat.sub_add_cancel left.2, ← ec]
    exact hc
  · have bound : c.length ≤ (x ++ u).length := by
      by_cases hm : m = 0
      · subst m
        change u = c at hc
        rw [← hc, List.length_append]
        omega
      · omega
    have ht : 0 < t := by
      by_contra! ht
      have tz : t = 0 := by omega
      subst t
      change v = b at hb
      have len := congrArg List.length e
      simp only [List.length_append] at len
      rw [← hb] at len
      rw [List.length_append] at left
      omega
    have hdrop := congrArg (List.drop c.length) e
    simp only [List.drop_append_length, List.drop_append_of_le_length bound] at hdrop
    refine ⟨t - 1, v, (x ++ u).drop c.length, y, by omega, by omega, ?_⟩
    rw [Nat.sub_add_cancel ht, List.append_assoc, ← hdrop]
    exact hb

lemma short_loop (hl : l ≠ []) (grow : l.length ≤ r.length)
    (n : Nat) (a x y : List (Fin k)) (h : Walk l r (n + 1) a (x ++ a ++ y)) :
    ∃ (d : Nat) (w p q : List (Fin k)), d ≤ n ∧
      w.length + d ≤ (d + 1) * l.length ∧ Walk l r (d + 1) w (p ++ w ++ q) := by
  by_cases small : a.length + n ≤ (n + 1) * l.length
  · exact ⟨n, a, x, y, Nat.le_refl _, small, h⟩
  obtain ⟨i, hi, ha, hs⟩ := find_split l r hl grow h (by omega)
  obtain ⟨d, w, p, q, hd, hw, hp⟩ := smaller_loop l r hs hi ha
  obtain ⟨j, z, u, v, hj, hz, hzpath⟩ := short_loop hl grow d w p q hp
  exact ⟨j, z, u, v, hj.trans hd, hz, hzpath⟩
termination_by a.length

end OMA.P_one_rule_srs_nonlooping_R1_H1

open OMA.P_one_rule_srs_nonlooping_R1_H1 in
theorem OMA.solution : OMA.R_one_rule_srs_nonlooping_R1.H1 := by
  unfold OMA.R_one_rule_srs_nonlooping_R1.H1
  intro k l r hl n g x y path finish
  have h := of_path l r (n + 1) g path
  rw [finish] at h
  have e := walk_length l r h
  simp only [List.length_append] at e
  have grow : l.length ≤ r.length := by
    by_contra! bad
    have := Nat.mul_lt_mul_of_pos_left bad (show 0 < n + 1 by omega)
    omega
  obtain ⟨d, w, p, q, hd, small, hw⟩ := short_loop l r hl grow n (g 0) x y h
  obtain ⟨f, U, V, h0, hend, edges⟩ := to_path l r hw
  refine ⟨d, hd, f, U, V, p, q, ?_, edges, ?_⟩
  · rw [h0]
    exact small
  · rw [h0]
    exact hend