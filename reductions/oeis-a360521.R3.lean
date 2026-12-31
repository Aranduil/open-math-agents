import OMAStatements.S_oeis_a360521

-- Reduction oeis-a360521.R3 of Scott R. Shannon's Fuzzball sequence
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A360521. Statement by @Robertboy18.
-- @Ixionnyu's PR 192814 and notes introduced the dyadic complement test.
-- The prefix and zero-run lemmas below use @moussan's PR 335248,
-- https://github.com/lefttosolve2/open-math-agents/pull/335248.
-- Here two separated ones introduce aligned boundary obstructions.

namespace OMA.R_oeis_a360521_R3
open OMA.S_oeis_a360521 List
open scoped Classical

-- Supply of sums with exactly two set bits while the two possible
-- obstructing whole terms are absent. No concatenation tests occur here.
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
  let eligible := fun i : ℕ => ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ 3 ≤ u+v ∧
    binStr (a i + m) = (1 :: replicate u 0) ++ (1 :: replicate v 0) ∧
    ∀ x ∈ terms i, (binStr x).length ≤ u+v+2 ∧
      binStr x ≠ (1 :: replicate u 0) ++ (1 :: replicate v 0) ∧
      binStr x ≠ (1 :: replicate v 0) ++ (1 :: replicate u 0)
  ∀ L : ℕ, ∃ N : ℕ, L ≤ ((Finset.range (N+1)).filter eligible).card

-- A square-root saving along a subsequence after charging two types of
-- alignment at boundaries. The constant may depend on the shift.
def H2 : Prop :=
  ∀ m : ℕ, 0 < m →
  let eligible := fun i : ℕ => ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ 3 ≤ u+v ∧
    binStr (a i + m) = (1 :: replicate u 0) ++ (1 :: replicate v 0) ∧
    ∀ x ∈ terms i, (binStr x).length ≤ u+v+2 ∧
      binStr x ≠ (1 :: replicate u 0) ++ (1 :: replicate v 0) ∧
      binStr x ≠ (1 :: replicate v 0) ++ (1 :: replicate u 0)
  let spoiled := fun i : ℕ => ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ 3 ≤ u+v ∧
    binStr (a i + m) = (1 :: replicate u 0) ++ (1 :: replicate v 0) ∧
    ∃ (p : List ℕ) (x y : ℕ) (q : List ℕ), terms i = p ++ x :: y :: q ∧
      (((1 :: replicate u 0) <:+ binStr x ∧ (1 :: replicate v 0) <+: binStr y) ∨
       (replicate v 0 <:+ binStr x ∧
         (binStr y = 1 :: replicate u 0 ∨ ((1 :: replicate u 0) ++ [1]) <+: binStr y)))
  ∃ C : ℕ, ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    let E := (Finset.range (N+1)).filter eligible
    let D := E.filter spoiled
    E.card ≤ C * (E \ D).card ^ 2

-- The following elementary lemmas are from PR 335248.

lemma zero_prefix (u v : List ℕ) {b : ℕ} (hb : b ≠ 0) (k : ℕ)
    (h : replicate k 0 <+: u ++ b :: v) : replicate k 0 <+: u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [replicate_succ] at h ⊢
    cases u with
    | nil =>
      rw [nil_append,cons_prefix_cons] at h
      exact (hb h.1.symm).elim
    | cons c u =>
      rw [cons_append,cons_prefix_cons] at h
      exact cons_prefix_cons.mpr ⟨h.1,ih u h.2⟩

lemma leading {x : ℕ} (hx : 0 < x) : ∃ b v, b ≠ 0 ∧ binStr x = b :: v := by
  have h := Nat.getLast_digit_ne_zero 2 hx.ne'
  have ne : (Nat.digits 2 x).reverse ≠ [] := by
    simpa using (Nat.digits_ne_nil_iff_ne_zero (b := 2)).mpr hx.ne'
  rw [← List.head_reverse ne] at h
  rw [binStr,if_neg hx.ne']
  generalize (Nat.digits 2 x).reverse = l at ne h ⊢
  cases l with
  | nil => contradiction
  | cons b l => exact ⟨b,l,h,rfl⟩

lemma choice_eq (n : ℕ) :
    a (n+1) = sInf {m : ℕ | 0 < m ∧ m ∉ terms n ∧
      ¬ binStr (a n + m) <:+: concatBin (terms n) ∧
      ¬ (binStr (a n + m)).reverse <:+: concatBin (terms n)} := by
  rw [a,terms,getLastD_concat]
  rfl

lemma snoc (n : ℕ) : terms (n+1) = terms n ++ [a (n+1)] := by
  rw [terms,choice_eq]
  rfl

lemma member {x n : ℕ} : x ∈ terms n ↔ ∃ i ≤ n, a i = x := by
  induction n with
  | zero => simp [terms,show a 0 = 0 from rfl,eq_comm]
  | succ n ih =>
    rw [snoc,mem_append,ih,mem_singleton]
    constructor
    · rintro (⟨i,hi,e⟩|e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨n+1,by omega,e.symm⟩
    · rintro ⟨i,hi,e⟩
      by_cases h : i = n+1
      · exact .inr (h ▸ e.symm)
      · exact .inl ⟨i,by omega,e⟩

lemma chosen (n : ℕ) : 0 < a (n+1) ∧ a (n+1) ∉ terms n := by
  rw [choice_eq]
  let S := {m : ℕ | 0 < m ∧ m ∉ terms n ∧
      ¬ binStr (a n + m) <:+: concatBin (terms n) ∧
      ¬ (binStr (a n + m)).reverse <:+: concatBin (terms n)}
  let L := (concatBin (terms n)).length
  let m := 2^L + (terms n).sum + 1
  have big : L < (binStr (a n + m)).length := by
    by_contra! hh
    have pos : 0 < a n + m := by unfold m;positivity
    rw [binStr,if_neg pos.ne',length_reverse] at hh
    have lt := (Nat.digits_length_le_iff (by decide : 1 < 2) (a n + m)).mp hh
    unfold m at lt
    omega
  have ne : S.Nonempty := by
    refine ⟨m,show 0 < m by unfold m;positivity,?_,fun h => big.not_ge h.length_le,?_⟩
    · intro hm
      have h := List.single_le_sum (l := terms n) (fun i _ => Nat.zero_le i) m hm
      unfold m at h
      have hp : 0 < (2:ℕ)^L := by positivity
      omega
    · intro h
      exact big.not_ge (by simpa only [length_reverse] using h.length_le)
  exact ⟨(Nat.sInf_mem ne).1,(Nat.sInf_mem ne).2.1⟩

lemma distinct : Function.Injective (fun n => a (n+1)) := by
  have ne : ∀ i j : ℕ, i < j → a (i+1) ≠ a (j+1) := by
    intro i j h e
    exact (chosen j).2 (member.mpr ⟨i+1,by omega,e⟩)
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (ne i j h e).elim
  · exact h
  · exact (ne j i h e.symm).elim

lemma one_first {x : ℕ} (hx : 0 < x) : ∃ w, binStr x = 1 :: w := by
  obtain ⟨b,w,hb,eq⟩ := leading hx
  have mem : b ∈ (Nat.digits 2 x).reverse := by
    rw [binStr,if_neg hx.ne'] at eq
    simp [eq]
  have := Nat.digits_lt_base (by decide : 1 < 2) (mem_reverse.mp mem)
  have e : b = 1 := by omega
  exact ⟨w, by rw [eq,e]⟩

lemma shape (i : ℕ) : ∃ l, terms i = 0 :: l ∧ ∀ x ∈ l, 0 < x := by
  induction i with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ i ih =>
    obtain ⟨l,e,h⟩ := ih
    refine ⟨l ++ [a (i+1)], by rw [snoc,e,cons_append], ?_⟩
    intro x hx
    rw [mem_append,mem_singleton] at hx
    exact hx.elim (h x) fun eq => eq.symm ▸ (chosen i).1

lemma split_word {w A B : List ℕ} (hit : w <:+: A ++ B)
    (hl : ¬ w <:+: A) (hr : ¬ w <:+: B) :
    ∃ P Q : List ℕ, P ≠ [] ∧ Q ≠ [] ∧ w = P ++ Q ∧ P <:+ A ∧ Q <+: B := by
  obtain ⟨l,r,e⟩ := hit
  rw [append_assoc] at e
  rcases append_eq_append_iff.mp e with ⟨p,ha,eq⟩|⟨p,_,hb⟩
  · rcases append_eq_append_iff.mp eq with ⟨t,hp,_⟩|⟨q,hw,hb⟩
    · exact (hl ⟨l,t,by rw [ha,hp,append_assoc]⟩).elim
    · refine ⟨p,q,?_,?_,hw,⟨l,ha.symm⟩,⟨r,hb.symm⟩⟩
      · rintro rfl
        exact hr ⟨[],r,by simpa [hw] using hb.symm⟩
      · rintro rfl
        exact hl ⟨l,[],by simpa [hw] using ha.symm⟩
  · exact (hr ⟨p,r,by rw [append_assoc,hb]⟩).elim

-- Given a cut at a 1, either that 1 terminates the next zero run
-- or the cut must have gone past it.
lemma split_zeros (k : ℕ) (p q r : List ℕ)
    (e : p ++ 1 :: q = replicate k 0 ++ 1 :: r) :
    (p = replicate k 0 ∧ q = r) ∨
      ∃ t, p = replicate k 0 ++ 1 :: t ∧ t ++ 1 :: q = r := by
  induction k generalizing p with
  | zero =>
    cases p with
    | nil => exact Or.inl ⟨rfl, by simpa using e⟩
    | cons b p =>
      simp only [replicate_zero,nil_append,cons_append,cons.injEq] at e
      exact Or.inr ⟨p, by simp [e.1], e.2⟩
  | succ k ih =>
    rw [replicate_succ,cons_append] at e
    cases p with
    | nil => simp at e
    | cons b p =>
      rw [cons_append,cons.injEq] at e
      rcases ih p e.2 with ⟨eq,hq⟩|⟨t,eq,ht⟩
      · exact Or.inl ⟨by rw [e.1,eq,replicate_succ],hq⟩
      · exact Or.inr ⟨t,by rw [e.1,eq,replicate_succ,cons_append],ht⟩

lemma last_one (k r : ℕ) (p q : List ℕ)
    (e : p ++ 1 :: q = replicate k 0 ++ 1 :: replicate r 0) :
    p = replicate k 0 ∧ q = replicate r 0 := by
  rcases split_zeros k p q _ e with answer|⟨t,_,ht⟩
  · exact answer
  have bad : (1:ℕ) ∈ replicate r 0 := by rw [← ht]; simp
  simp at bad

lemma first_run {y k : ℕ} {l : List ℕ} (hy : 0 < y) (hl : ∀ z ∈ l, 0 < z)
    (h : (1 :: replicate k 0) <+: binStr y ++ concatBin l) :
    (1 :: replicate k 0) <+: binStr y := by
  obtain ⟨w,e⟩ := one_first hy
  rw [e,cons_append,cons_prefix_cons] at h
  rw [e,cons_prefix_cons]
  refine ⟨rfl,?_⟩
  cases l with
  | nil => simpa [concatBin] using h.2
  | cons z l =>
    obtain ⟨v,ez⟩ := one_first (hl z (by simp))
    have hz : concatBin (z::l) = 1 :: (v ++ concatBin l) := by simp [concatBin,ez]
    rw [hz] at h
    exact zero_prefix _ _ (by decide : (1:ℕ) ≠ 0) k h.2

lemma full_run {y k : ℕ} {l : List ℕ} (hy : 0 < y) (hl : ∀ z ∈ l, 0 < z)
    (h : ((1 :: replicate k 0) ++ [1]) <+: binStr y ++ concatBin l) :
    binStr y = 1 :: replicate k 0 ∨ ((1 :: replicate k 0) ++ [1]) <+: binStr y := by
  by_cases len : ((1 :: replicate k 0) ++ [1]).length ≤ (binStr y).length
  · exact Or.inr ((isPrefix_append_of_length len).mp h)
  have p := first_run hy hl ((prefix_append _ _).trans h)
  left
  exact (p.eq_of_length_le (by simp only [length_append,length_singleton] at len; omega)).symm

lemma interior (u v x : ℕ) (hv : 0 < v)
    (bound : (binStr x).length ≤ u+v+2)
    (absent : binStr x ≠ (1 :: replicate u 0) ++ (1 :: replicate v 0)) :
    (¬ ((1 :: replicate u 0) ++ (1 :: replicate v 0)) <:+: binStr x) ∧
    (¬ (replicate v 0 ++ (1 :: (replicate u 0 ++ [1]))) <:+: binStr x) := by
  constructor
  · intro h
    exact absent (h.eq_of_length_le (by simp; omega)).symm
  · intro h
    have e := h.eq_of_length_le (by simp; omega)
    by_cases hx : x = 0
    · subst x
      have len := congrArg List.length e
      simp [binStr] at len; omega
    obtain ⟨w,first⟩ := one_first (Nat.pos_of_ne_zero hx)
    cases v with
    | zero => omega
    | succ v => simp [replicate_succ,first] at e

-- A reversed match crossing only at its last digit must use an entire
-- swapped word before that crossing. Its first v zeros need a leading 1.
lemma swapped (u v x : ℕ) (hv : 0 < v)
    (bound : (binStr x).length ≤ u+v+2)
    (h : (replicate v 0 ++ (1 :: replicate u 0)) <:+ binStr x) :
    binStr x = (1 :: replicate v 0) ++ (1 :: replicate u 0) := by
  by_cases hx : x = 0
  · subst x
    have len := h.length_le
    simp [binStr] at len; omega
  obtain ⟨w,first⟩ := one_first (Nat.pos_of_ne_zero hx)
  rw [first,length_cons] at bound
  rw [first,suffix_cons_iff] at h
  rcases h with bad|tail
  · cases v with
    | zero => omega
    | succ v => simp [replicate_succ] at bad
  have eq := tail.eq_of_length_le (by simp; omega)
  rw [first,cons_append,eq]

lemma crossing {W : List ℕ} {x y : ℕ} {l : List ℕ} (hy : 0 < y)
    (hit : W <:+: concatBin (x::y::l)) (left : ¬ W <:+: binStr x)
    (right : ¬ W <:+: concatBin (y::l)) :
    ∃ P Q : List ℕ, P ≠ [] ∧ P ++ (1::Q) = W ∧ P <:+ binStr x ∧
      (1::Q) <+: binStr y ++ concatBin l := by
  change W <:+: binStr x ++ concatBin (y::l) at hit
  obtain ⟨P,R,hp,hr,e,suf,pre⟩ := split_word hit left right
  obtain ⟨w,first⟩ := one_first hy
  change R <+: binStr y ++ concatBin l at pre
  rw [first,cons_append] at pre
  obtain ⟨Q,eq,_⟩ := (prefix_cons_iff.mp pre).resolve_left hr
  subst R
  exact ⟨P,Q,hp,e.symm,suf,by rw [first,cons_append]; exact pre⟩

lemma detect (u v : ℕ) (hv : 0 < v) (x : ℕ) (l : List ℕ)
    (pos : ∀ y ∈ l, 0 < y)
    (cap : ∀ z ∈ x::l, (binStr z).length ≤ u+v+2 ∧
      binStr z ≠ (1 :: replicate u 0) ++ (1 :: replicate v 0) ∧
      binStr z ≠ (1 :: replicate v 0) ++ (1 :: replicate u 0))
    (hit : ((1 :: replicate u 0) ++ (1 :: replicate v 0)) <:+: concatBin (x::l) ∨
      (replicate v 0 ++ (1 :: (replicate u 0 ++ [1]))) <:+: concatBin (x::l)) :
    ∃ (p : List ℕ) (z y : ℕ) (q : List ℕ), x::l = p ++ z :: y :: q ∧
      (((1 :: replicate u 0) <:+ binStr z ∧ (1 :: replicate v 0) <+: binStr y) ∨
       (replicate v 0 <:+ binStr z ∧
         (binStr y = 1 :: replicate u 0 ∨ ((1 :: replicate u 0) ++ [1]) <+: binStr y))) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨bound,h,_⟩ := cap x (by simp)
    have clear := interior u v x hv bound h
    rw [show concatBin [x] = binStr x by simp [concatBin]] at hit
    exact False.elim (hit.elim clear.1 clear.2)
  | cons y l ih =>
    obtain ⟨bound,h,hs⟩ := cap x (by simp)
    have clear := interior u v x hv bound h
    have hy := pos y (by simp)
    have hl : ∀ z ∈ l, 0 < z := fun z hz => pos z (mem_cons_of_mem _ hz)
    by_cases later : ((1 :: replicate u 0) ++ (1 :: replicate v 0)) <:+: concatBin (y::l) ∨
        (replicate v 0 ++ (1 :: (replicate u 0 ++ [1]))) <:+: concatBin (y::l)
    · obtain ⟨p,z,t,q,e,c⟩ := ih y hl (fun j hj => cap j (mem_cons_of_mem _ hj)) later
      exact ⟨x::p,z,t,q,by rw [cons_append,e],c⟩
    refine ⟨[],x,y,l,rfl,?_⟩
    rcases hit with f|r
    · obtain ⟨P,Q,hp,e,suf,pre⟩ := crossing hy f clear.1 (fun k => later (.inl k))
      cases P with
      | nil => exact (hp rfl).elim
      | cons b P =>
        rw [cons_append,cons_append,cons.injEq] at e
        obtain ⟨ep,eq⟩ := last_one u v P Q e.2
        rw [e.1,ep] at suf
        rw [eq] at pre
        exact Or.inl ⟨suf,first_run hy hl pre⟩
    · obtain ⟨P,Q,_,e,suf,pre⟩ := crossing hy r clear.2 (fun k => later (.inr k))
      rcases split_zeros v P Q _ e with ⟨ep,eq⟩|⟨t,ep,et⟩
      · rw [ep] at suf
        rw [eq] at pre
        exact Or.inr ⟨suf,full_run hy hl pre⟩
      · have et' := (last_one u 0 t Q et).1
        rw [ep,et'] at suf
        exact (hs (swapped u v x hv bound suf)).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360521.main := by
  intro h₁ h₂
  refine ⟨?_,?_,?_⟩
  · rintro (_|i) hi
    · exact (Nat.not_succ_le_zero _ hi).elim
    · exact (chosen i).1
  · rintro (_|i) hi (_|j) hj e
    · exact (Nat.not_succ_le_zero _ hi).elim
    · first | exact (Nat.not_succ_le_zero _ hj).elim | exact (Nat.not_succ_le_zero _ hi).elim
    · first | exact (Nat.not_succ_le_zero _ hi).elim | exact (Nat.not_succ_le_zero _ hj).elim
    · exact congrArg Nat.succ (@distinct i j e)
  intro m hm
  change 1 ≤ m at hm
  by_contra no
  have miss : ∀ i, a i ≠ m := by
    rintro (_|i) e
    · change 0 = m at e
      omega
    · exact no ⟨i+1,Nat.succ_pos _,e⟩
  let eligible := fun i : ℕ => ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ 3 ≤ u+v ∧
    binStr (a i + m) = (1 :: replicate u 0) ++ (1 :: replicate v 0) ∧
    ∀ x ∈ terms i, (binStr x).length ≤ u+v+2 ∧
      binStr x ≠ (1 :: replicate u 0) ++ (1 :: replicate v 0) ∧
      binStr x ≠ (1 :: replicate v 0) ++ (1 :: replicate u 0)
  let spoiled := fun i : ℕ => ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ 3 ≤ u+v ∧
    binStr (a i + m) = (1 :: replicate u 0) ++ (1 :: replicate v 0) ∧
    ∃ (p : List ℕ) (x y : ℕ) (q : List ℕ), terms i = p ++ x :: y :: q ∧
      (((1 :: replicate u 0) <:+ binStr x ∧ (1 :: replicate v 0) <+: binStr y) ∨
       (replicate v 0 <:+ binStr x ∧
         (binStr y = 1 :: replicate u 0 ∨ ((1 :: replicate u 0) ++ [1]) <+: binStr y)))
  obtain ⟨C,hC⟩ := h₂ m hm
  obtain ⟨L,many⟩ := h₁ m hm (C*m^2+1)
  obtain ⟨N,ge,estimate⟩ := hC L
  let E := (Finset.range (N+1)).filter eligible
  let D := E.filter spoiled
  change E.card ≤ C * (E \ D).card ^ 2 at estimate
  have lots : C*m^2 + 1 ≤ E.card := by
    apply le_trans many
    apply Finset.card_le_card
    intro i hi
    obtain ⟨lt,ok⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp lt) (Nat.succ_le_succ ge)),ok⟩
  have small : (E \ D).card ≤ m := by
    rw [← Finset.card_image_of_injective (E \ D) distinct]
    apply le_trans (b := (Finset.range m).card) _ (Finset.card_range m).le
    apply Finset.card_le_card
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨he,nd⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨u,v,hu,hv,sz,eq,cap⟩ := (Finset.mem_filter.mp he).2
    have vacant : m ∉ terms i := by
      intro h
      obtain ⟨j,_,e⟩ := member.mp h
      exact miss j e
    have clear : ¬ (binStr (a i + m) <:+: concatBin (terms i) ∨
        (binStr (a i + m)).reverse <:+: concatBin (terms i)) := by
      intro hit
      apply nd
      apply Finset.mem_filter.mpr
      refine ⟨he,u,v,hu,hv,sz,eq,?_⟩
      obtain ⟨l,shape_i,pos⟩ := shape i
      rw [shape_i] at cap hit ⊢
      rw [eq] at hit
      apply detect u v hv 0 l pos cap
      simpa [reverse_cons, append_assoc] using hit
    have le : a (i+1) ≤ m := by
      rw [choice_eq]
      exact Nat.sInf_le ⟨hm,vacant,fun h => clear (.inl h),fun h => clear (.inr h)⟩
    exact Finset.mem_range.mpr (lt_of_le_of_ne le (miss _))
  have bound := estimate.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left small 2))
  exact (Nat.not_succ_le_self _) (lots.trans bound)

end OMA.R_oeis_a360521_R3
