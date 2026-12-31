import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1_H4
open SimpleGraph Finset

private def edgeBit (p i j : ℕ) : Bool :=
  i != j && p.testBit (max i j * (max i j - 1) / 2 + min i j)

private def nbrMask (k p u : ℕ) : ℕ :=
  (List.range k).foldr (fun v acc => if edgeBit p u v then acc ||| (1 <<< v) else acc) 0

private def adjsOf (k p : ℕ) : List ℕ :=
  (List.range k).map (nbrMask k p)

private def popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, m => popcount i m + (if m.testBit i then 1 else 0)

private def buildERows (allK s : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | u, a :: rest =>
      (if s.testBit u then ((a &&& (allK ^^^ s)) <<< 1) ||| 1 else a <<< 1) ::
      buildERows allK s (u + 1) rest

private def buildE (adjs : List ℕ) (allK s : ℕ) : List ℕ :=
  (s <<< 1) :: buildERows allK s 0 adjs

private def Ordered (k p s : ℕ) : Prop :=
  ∀ i j, i < j → j < k → (adjsOf k p).getD i 0 = (adjsOf k p).getD j 0 →
    s.testBit j = true → s.testBit i = true

private lemma edgeBit_symm (p i j : ℕ) : edgeBit p i j = edgeBit p j i := by
  by_cases h : i = j
  · subst h; rfl
  · have h1 : (i != j) = true := bne_iff_ne.mpr h
    have h2 : (j != i) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [edgeBit, max_comm i j, min_comm i j, h1, h2]

private lemma testBit_one_shiftLeft (u v : ℕ) : (1 <<< u).testBit v = decide (u = v) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma testBit_allK (k v : ℕ) : ((1 <<< k) - 1).testBit v = decide (v < k) := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.testBit_two_pow_sub_one k v

private lemma testBit_foldr_cond_or {l : List ℕ} {P : ℕ → Bool} {f : ℕ → ℕ} {v : ℕ} :
    (l.foldr (fun x acc => if P x then acc ||| f x else acc) 0).testBit v = true ↔
      ∃ x ∈ l, P x = true ∧ (f x).testBit v = true := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.mem_cons]
    cases hP : P a
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨x, hx, hpx, hfx⟩; exact ⟨x, Or.inr hx, hpx, hfx⟩
      · rintro ⟨x, rfl | hx, hpx, hfx⟩
        · simp [hP] at hpx
        · exact ⟨x, hx, hpx, hfx⟩
    · simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true, ih]
      constructor
      · rintro (⟨x, hx, hpx, hfx⟩ | h)
        · exact ⟨x, Or.inr hx, hpx, hfx⟩
        · exact ⟨a, Or.inl rfl, hP, h⟩
      · rintro ⟨x, rfl | hx, hpx, hfx⟩
        · exact Or.inr hfx
        · exact Or.inl ⟨x, hx, hpx, hfx⟩

private lemma testBit_foldr_ite_or {l : List ℕ} {P : ℕ → Prop} [DecidablePred P] {f : ℕ → ℕ} {v : ℕ} :
    (l.foldr (fun x acc => if P x then acc ||| f x else acc) 0).testBit v = true ↔
      ∃ x ∈ l, P x ∧ (f x).testBit v = true := by
  have h := testBit_foldr_cond_or (l := l) (P := fun x => decide (P x)) (f := f) (v := v)
  simpa only [decide_eq_true_eq] using h

private lemma testBit_nbrMask (k p u v : ℕ) :
    (nbrMask k p u).testBit v = true ↔ v < k ∧ edgeBit p u v = true := by
  unfold nbrMask
  rw [testBit_foldr_cond_or]
  constructor
  · rintro ⟨x, hx, he, hbit⟩
    rw [testBit_one_shiftLeft, decide_eq_true_eq] at hbit
    subst hbit
    exact ⟨List.mem_range.mp hx, he⟩
  · rintro ⟨hv, he⟩
    exact ⟨v, List.mem_range.mpr hv, he, by rw [testBit_one_shiftLeft, decide_eq_true_eq]⟩

private lemma getD_adjsOf {k p u : ℕ} (hu : u < k) :
    (adjsOf k p).getD u 0 = nbrMask k p u := by
  unfold adjsOf
  simp [List.getD_eq_getElem?_getD, hu]

private lemma popcount_eq_card (k m : ℕ) :
    popcount k m = ((Finset.range k).filter (fun i => m.testBit i = true)).card := by
  induction k with
  | zero => simp [popcount]
  | succ k ih =>
    simp only [popcount, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : m.testBit k = true
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg h, if_neg h, add_zero]

private lemma buildERows_eq_map (allK s : ℕ) (l : List ℕ) (u : ℕ) :
    buildERows allK s u l =
      (List.range l.length).map (fun i =>
        let a := l.getD i 0
        if s.testBit (u + i) then ((a &&& (allK ^^^ s)) <<< 1) ||| 1 else a <<< 1) := by
  induction l generalizing u with
  | nil => rfl
  | cons a rest ih =>
    simp only [buildERows, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.getD_cons_zero, Nat.add_zero, List.map_map]
    congr 1
    rw [ih (u + 1)]
    apply List.map_congr_left
    intro i _
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 i]

private lemma getD_buildERows {k p s i' : ℕ} (hi' : i' < k) :
    (buildERows ((1 <<< k) - 1) s 0 (adjsOf k p)).getD i' 0 =
      if s.testBit i' then ((nbrMask k p i' &&& (((1 <<< k) - 1) ^^^ s)) <<< 1) ||| 1
      else nbrMask k p i' <<< 1 := by
  rw [buildERows_eq_map]
  have hlen : (adjsOf k p).length = k := by simp [adjsOf]
  rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hi']), List.getElem_range]
  simp only [Option.map_some, Option.getD_some, Nat.zero_add, getD_adjsOf hi']

private lemma getD_buildE_succ {k p s i' : ℕ} (hi' : i' < k) :
    (buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (i' + 1) 0 =
      if s.testBit i' then ((nbrMask k p i' &&& (((1 <<< k) - 1) ^^^ s)) <<< 1) ||| 1
      else nbrMask k p i' <<< 1 := by
  unfold buildE
  rw [List.getD_cons_succ, getD_buildERows hi']

private lemma testBit_buildE {k p s i j : ℕ} (hi : i < k + 1) (hj : j < k + 1) :
    ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i 0).testBit j = true ↔
      if i = 0 then j ≠ 0 ∧ s.testBit (j - 1) = true
      else if j = 0 then s.testBit (i - 1) = true
      else edgeBit p (i - 1) (j - 1) = true ∧ ¬ (s.testBit (i - 1) = true ∧ s.testBit (j - 1) = true) := by
  cases i with
  | zero =>
    unfold buildE
    simp only [List.getD_cons_zero, ↓reduceIte]
    cases j with
    | zero => simp
    | succ j' => simp [Nat.testBit_shiftLeft]
  | succ i' =>
    have hi' : i' < k := by omega
    rw [getD_buildE_succ hi']
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases j with
    | zero =>
      simp only [↓reduceIte]
      cases hsi : s.testBit i' <;> simp
    | succ j' =>
      have hj' : j' < k := by omega
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1j : (1 : ℕ).testBit (j' + 1) = false := by
        simpa [show 0 ≠ j' + 1 by omega] using testBit_one_shiftLeft 0 (j' + 1)
      have hge1 : 1 ≤ j' + 1 := by omega
      cases hsi : s.testBit i'
      · simp only [Bool.false_eq_true, false_and, not_false_eq_true, and_true, ↓reduceIte,
          Nat.testBit_shiftLeft, hge1, decide_true, Bool.true_and, Nat.add_sub_cancel,
          testBit_nbrMask, hj', true_and]
      · simp only [true_and, ↓reduceIte, Nat.testBit_or, h1j, Bool.or_false,
          Nat.testBit_shiftLeft, hge1, decide_true, Bool.true_and, Nat.add_sub_cancel,
          Nat.testBit_and, Nat.testBit_xor, testBit_allK, hj', decide_true, Bool.and_eq_true,
          testBit_nbrMask, true_and, Bool.true_bne, Bool.not_eq_true']
        cases s.testBit j' <;> simp

private lemma testBit_buildE_symm {k p s i j : ℕ} (hi : i < k + 1) (hj : j < k + 1) :
    ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i 0).testBit j =
    ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD j 0).testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [testBit_buildE hi hj, testBit_buildE hj hi]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0 <;> simp [hj0]
  · by_cases hj0 : j = 0
    · subst hj0; simp [hi0]
    · simp [hi0, hj0, edgeBit_symm, and_comm]

private lemma must_spec {k p r s : ℕ}
    (hdeg : ∀ u < k, r ≤ popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0)) :
    let must := (List.range k).foldr (fun u acc =>
      if popcount k ((adjsOf k p).getD u 0) < r then acc ||| (1 <<< u) else acc) 0
    (∀ u ≥ k, must.testBit u = false) ∧
    (∀ u < k, must.testBit u = true → s.testBit u = true) := by
  intro must
  have hmust_bit (u : ℕ) : must.testBit u = true ↔ u < k ∧ popcount k ((adjsOf k p).getD u 0) < r := by
    unfold must
    rw [testBit_foldr_ite_or]
    constructor
    · rintro ⟨x, hx, hlt, hb⟩
      rw [testBit_one_shiftLeft, decide_eq_true_eq] at hb
      subst hb
      exact ⟨List.mem_range.mp hx, hlt⟩
    · rintro ⟨hu, hlt⟩
      exact ⟨u, List.mem_range.mpr hu, hlt, by rw [testBit_one_shiftLeft, decide_eq_true_eq]⟩
  refine ⟨fun u hu => Bool.eq_false_iff.mpr fun h => by have := (hmust_bit u).mp h; omega, ?_⟩
  intro u hu hm
  have hlt := ((hmust_bit u).mp hm).2
  by_contra hns
  have hsf : s.testBit u = false := Bool.eq_false_iff.mpr hns
  have hdeg_u := hdeg u hu
  have heq : popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0) =
      popcount k ((adjsOf k p).getD u 0) := by
    rw [popcount_eq_card, popcount_eq_card]
    refine Finset.card_bij (fun j _ => j - 1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have htb := (testBit_buildE (by omega : u + 1 < k + 1) hj.1).mp hj.2
      cases j with
      | zero => simp [hsf] at htb
      | succ j' =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsf, Bool.false_eq_true,
          false_and, not_false_eq_true, and_true] at htb
        refine ⟨by omega, ?_⟩
        rw [getD_adjsOf hu, testBit_nbrMask]
        exact ⟨by omega, htb⟩
    · intro j1 hj1 j2 hj2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2
      have h1 := (testBit_buildE (by omega : u + 1 < k + 1) hj1.1).mp hj1.2
      have h2 := (testBit_buildE (by omega : u + 1 < k + 1) hj2.1).mp hj2.2
      cases j1 with
      | zero => simp [hsf] at h1
      | succ a =>
        cases j2 with
        | zero => simp [hsf] at h2
        | succ b => simp at heq; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨j + 1, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [testBit_buildE (by omega : u + 1 < k + 1) (by omega : j + 1 < k + 1)]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsf, Bool.false_eq_true,
        false_and, not_false_eq_true, and_true]
      rw [getD_adjsOf hu, testBit_nbrMask] at hj
      exact hj.2.2
  omega

private def tb (m n : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m n) 2) 1

private lemma tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  have e : tb m n = Nat.beq (m >>> n % 2) 1 := rfl
  rw [e, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h | h <;> rw [h] <;> rfl

private noncomputable def lorB (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n ih => Nat.lor (f n) ih) N

private noncomputable def allB (f : ℕ → Bool) (N : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n ih => and (f n) ih) N

private noncomputable def lorL (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.lor (f a) ih) l

private noncomputable def fc (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun m _ => f (Nat.succ m)) n

private lemma fc_eq (n : ℕ) (f : ℕ → ℕ) : fc n f = f n := by cases n <;> rfl

private lemma lorB_spec {f : ℕ → ℕ} {N s : ℕ} :
    (lorB f N).testBit s = true ↔ ∃ n < N, (f n).testBit s = true := by
  induction N with
  | zero => simp [lorB]
  | succ n ih =>
    have e : lorB f (n + 1) = f n ||| lorB f n := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨a, b, c⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨a, by omega, c⟩
    · rintro ⟨a, b, c⟩
      by_cases h : a = n
      · exact Or.inl (h ▸ c)
      · exact Or.inr ⟨a, by omega, c⟩

private lemma allB_spec {f : ℕ → Bool} {N : ℕ} (h : allB f N = true) : ∀ n < N, f n = true := by
  induction N with
  | zero => intro n hn; omega
  | succ n ih =>
    have e : allB f (n + 1) = (f n && allB f n) := rfl
    rw [e, Bool.and_eq_true] at h
    intro a ha
    by_cases h' : a = n
    · exact h' ▸ h.1
    · exact ih h.2 a (by omega)

private lemma lorL_spec {f : ℕ → ℕ} {l : List ℕ} {s : ℕ} (h : (lorL f l).testBit s = true) :
    ∃ a ∈ l, (f a).testBit s = true := by
  induction l with
  | nil => simp [lorL] at h
  | cons a l ih =>
    have e : lorL f (a :: l) = f a ||| lorL f l := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨b, hb, hh⟩ := ih h
      exact ⟨b, by simp [hb], hh⟩

private def full (k : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.pow 2 k)) 1

private lemma full_bit (k s : ℕ) : (full k).testBit s = decide (s < 2 ^ k) := by
  have e : full k = 2 ^ (2 ^ k) - 1 := rfl
  rw [e, Nat.testBit_two_pow_sub_one]

private noncomputable def fX (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun k ih u =>
    cond (Nat.beq u k) (Nat.shiftLeft (full k) (Nat.pow 2 k))
      (Nat.lor (ih u) (Nat.shiftLeft (ih u) (Nat.pow 2 k)))) k

private noncomputable def fY (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun k ih u =>
    cond (Nat.beq u k) (full k)
      (Nat.lor (ih u) (Nat.shiftLeft (ih u) (Nat.pow 2 k)))) k

private noncomputable def fC (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun t => Nat.rec (motive := fun _ => ℕ) 1 (fun _ _ => 0) t)
    (fun k ih t => Nat.rec (motive := fun _ => ℕ) (full (Nat.succ k))
      (fun a _ => Nat.lor (ih (Nat.succ a)) (Nat.shiftLeft (ih a) (Nat.pow 2 k))) t) k

private lemma shl_bit {x k s : ℕ} (h : (x <<< (2 ^ k)).testBit s = true) :
    ∃ d, s = 2 ^ k + d ∧ x.testBit d = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨s - 2 ^ k, by omega, h.2⟩

private lemma lt_of_bit {d k u : ℕ} (hd : d < 2 ^ k) (h : d.testBit u = true) : u < k := by
  by_contra hh
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) (not_lt.mp hh)))
  rw [this] at h
  exact Bool.noConfusion h

private lemma fX_spec (k : ℕ) : ∀ u s, (fX k u).testBit s = true → s < 2 ^ k ∧ s.testBit u = true := by
  induction k with
  | zero =>
    intro u s h
    have e : fX 0 u = 0 := rfl
    simp [e] at h
  | succ k ih =>
    intro u s h
    have e : fX (k + 1) u = cond (Nat.beq u k) (full k <<< (2 ^ k)) (fX k u ||| fX k u <<< (2 ^ k)) := rfl
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [e] at h
    cases hb : Nat.beq u k with
    | true =>
      have hu := Nat.eq_of_beq_eq_true hb
      subst hu
      rw [hb] at h
      obtain ⟨d, rfl, hd⟩ := shl_bit h
      rw [full_bit, decide_eq_true_eq] at hd
      refine ⟨by omega, ?_⟩
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hd]
      rfl
    | false =>
      rw [hb] at h
      change (fX k u ||| fX k u <<< (2 ^ k)).testBit s = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, b⟩ := ih u s h
        exact ⟨by omega, b⟩
      · obtain ⟨d, rfl, hd⟩ := shl_bit h
        obtain ⟨a, b⟩ := ih u d hd
        refine ⟨by omega, ?_⟩
        rw [Nat.testBit_two_pow_add_gt (lt_of_bit a b)]
        exact b

private lemma fY_spec (k : ℕ) : ∀ u s, (fY k u).testBit s = true → s < 2 ^ k ∧ s.testBit u = false := by
  induction k with
  | zero =>
    intro u s h
    have e : fY 0 u = 0 := rfl
    simp [e] at h
  | succ k ih =>
    intro u s h
    have e : fY (k + 1) u = cond (Nat.beq u k) (full k) (fY k u ||| fY k u <<< (2 ^ k)) := rfl
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [e] at h
    cases hb : Nat.beq u k with
    | true =>
      have hu := Nat.eq_of_beq_eq_true hb
      subst hu
      rw [hb] at h
      change (full u).testBit s = true at h
      rw [full_bit, decide_eq_true_eq] at h
      exact ⟨by omega, Nat.testBit_lt_two_pow h⟩
    | false =>
      have hu := Nat.ne_of_beq_eq_false hb
      rw [hb] at h
      change (fY k u ||| fY k u <<< (2 ^ k)).testBit s = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, b⟩ := ih u s h
        exact ⟨by omega, b⟩
      · obtain ⟨d, rfl, hd⟩ := shl_bit h
        obtain ⟨a, b⟩ := ih u d hd
        have lt : 2 ^ k + d < 2 ^ (k + 1) := by omega
        refine ⟨lt, ?_⟩
        by_cases hh : u < k
        · rw [Nat.testBit_two_pow_add_gt hh]
          exact b
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) (by omega)))

private lemma popcount_congr {k a b : ℕ} (h : ∀ i < k, a.testBit i = b.testBit i) :
    popcount k a = popcount k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [popcount]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private lemma fC_spec (k : ℕ) : ∀ t s, (fC k t).testBit s = true → s < 2 ^ k ∧ t ≤ popcount k s := by
  induction k with
  | zero =>
    intro t s h
    cases t with
    | zero =>
      have e : fC 0 0 = full 0 := rfl
      rw [e, full_bit, decide_eq_true_eq] at h
      exact ⟨h, by omega⟩
    | succ t =>
      have e : fC 0 (t + 1) = 0 := rfl
      simp [e] at h
  | succ k ih =>
    intro t s h
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    cases t with
    | zero =>
      have e : fC (k + 1) 0 = full (k + 1) := rfl
      rw [e, full_bit, decide_eq_true_eq] at h
      exact ⟨h, by omega⟩
    | succ t =>
      have e : fC (k + 1) (t + 1) = fC k (t + 1) ||| fC k t <<< (2 ^ k) := rfl
      rw [e, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, b⟩ := ih _ _ h
        refine ⟨by omega, ?_⟩
        simp only [popcount]
        omega
      · obtain ⟨d, rfl, hd⟩ := shl_bit h
        obtain ⟨a, b⟩ := ih _ _ hd
        refine ⟨by omega, ?_⟩
        have e1 : popcount k (2 ^ k + d) = popcount k d :=
          popcount_congr (fun i hi => Nat.testBit_two_pow_add_gt hi d)
        have e2 : (2 ^ k + d).testBit k = true := by
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow a]
          rfl
        simp only [popcount, e1, e2, if_true]
        omega

private noncomputable def cubN (k a b N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (full k) (fun u ih =>
    cond (tb a u) (Nat.land (fX k u) (cond (tb b u) (Nat.land (fY k u) ih) ih))
      (cond (tb b u) (Nat.land (fY k u) ih) ih)) N

private lemma cubN_spec {k a b N s : ℕ} (h : (cubN k a b N).testBit s = true) :
    ∀ u < N, (a.testBit u = true → s.testBit u = true) ∧ (b.testBit u = true → s.testBit u = false) := by
  induction N with
  | zero => intro u hu; omega
  | succ n ih =>
    let I := cond (tb b n) (fY k n &&& cubN k a b n) (cubN k a b n)
    have e : cubN k a b (n + 1) = cond (tb a n) (fX k n &&& I) I := rfl
    rw [e] at h
    have h1 : I.testBit s = true ∧ (a.testBit n = true → s.testBit n = true) := by
      rw [← tb_eq a n]
      cases ha : tb a n with
      | true =>
        rw [ha] at h
        change (fX k n &&& I).testBit s = true at h
        rw [Nat.testBit_and, Bool.and_eq_true] at h
        exact ⟨h.2, fun _ => (fX_spec k n s h.1).2⟩
      | false =>
        rw [ha] at h
        exact ⟨h, fun hh => Bool.noConfusion hh⟩
    have h2 : (cubN k a b n).testBit s = true ∧ (b.testBit n = true → s.testBit n = false) := by
      have h3 := h1.1
      rw [← tb_eq b n]
      cases hb : tb b n with
      | true =>
        simp only [I, hb, cond_true] at h3
        rw [Nat.testBit_and, Bool.and_eq_true] at h3
        exact ⟨h3.2, fun _ => (fY_spec k n s h3.1).2⟩
      | false =>
        simp only [I, hb, cond_false] at h3
        exact ⟨h3, fun hh => Bool.noConfusion hh⟩
    intro u hu
    by_cases hh : u = n
    · subst hh
      exact ⟨h1.2, h2.2⟩
    · exact ih h2.1 u (by omega)

private def ebr (p i j : ℕ) : Bool :=
  cond (Nat.beq i j) false (cond (Nat.ble i j)
    (tb p (Nat.add (Nat.div (Nat.mul j (Nat.sub j 1)) 2) i))
    (tb p (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)))

private lemma ebr_eq (p i j : ℕ) : ebr p i j = edgeBit p i j := by
  unfold ebr
  cases hb : Nat.beq i j with
  | true =>
    have := Nat.eq_of_beq_eq_true hb
    simp [edgeBit, this]
  | false =>
    have ne := Nat.ne_of_beq_eq_false hb
    have ne' : (i != j) = true := by simpa using ne
    cases hl : Nat.ble i j with
    | true =>
      have le := Nat.le_of_ble_eq_true hl
      change tb p (j * (j - 1) / 2 + i) = _
      rw [tb_eq, edgeBit, ne', Nat.max_eq_right le, Nat.min_eq_left le, Bool.true_and]
    | false =>
      have le : j ≤ i := by
        by_contra hh
        have := Nat.ble_eq_true_of_le (show i ≤ j by omega)
        rw [hl] at this
        exact Bool.noConfusion this
      change tb p (i * (i - 1) / 2 + j) = _
      rw [tb_eq, edgeBit, ne', Nat.max_eq_left le, Nat.min_eq_right le, Bool.true_and]

private noncomputable def mat (k p : ℕ) : ℕ :=
  lorB (fun n => cond (ebr p (Nat.div n 32) (Nat.mod n 32)) (Nat.shiftLeft 1 n) 0) (Nat.mul 32 k)

private lemma mat_bit {k p i j : ℕ} (hi : i < k) (hj : j < 32) :
    (mat k p).testBit (32 * i + j) = edgeBit p i j := by
  have d1 : (32 * i + j) / 32 = i := by omega
  have d2 : (32 * i + j) % 32 = j := by omega
  apply Bool.eq_iff_iff.mpr
  unfold mat
  rw [lorB_spec]
  constructor
  · rintro ⟨n, _, h⟩
    change (cond (ebr p (n / 32) (n % 32)) (1 <<< n) 0).testBit (32 * i + j) = true at h
    cases hc : ebr p (n / 32) (n % 32) with
    | true =>
      rw [hc] at h
      change (1 <<< n).testBit (32 * i + j) = true at h
      rw [testBit_one_shiftLeft, decide_eq_true_eq] at h
      subst h
      rw [d1, d2, ebr_eq] at hc
      exact hc
    | false =>
      rw [hc] at h
      simp at h
  · intro h
    refine ⟨32 * i + j, show _ < 32 * k by omega, ?_⟩
    change (cond (ebr p ((32 * i + j) / 32) ((32 * i + j) % 32)) (1 <<< (32 * i + j)) 0).testBit _ = true
    rw [d1, d2, ebr_eq, h]
    change (1 <<< (32 * i + j)).testBit (32 * i + j) = true
    rw [testBit_one_shiftLeft]
    simp

private def rr (m v : ℕ) : ℕ := Nat.mod (Nat.shiftRight m (Nat.mul 32 v)) 4294967296

private lemma rr_bit {k p i j : ℕ} (hi : i < k) (hj : j < 32) :
    (rr (mat k p) i).testBit j = edgeBit p i j := by
  have e : rr (mat k p) i = (mat k p >>> (32 * i)) % 2 ^ 32 := rfl
  rw [e, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, mat_bit hi hj]
  simp [hj]

private noncomputable def pcr (w k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i ih => Nat.add ih (Nat.mod (Nat.shiftRight w i) 2)) k

private lemma pcr_eq (w k : ℕ) : pcr w k = popcount k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : pcr w (k + 1) = pcr w k + (w >>> k) % 2 := rfl
    rw [e, ih, popcount, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ k) with h | h <;> simp [h]

private def nib (w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight w (Nat.mul 5 i)) 32

private noncomputable def pDeg (k m v : ℕ) : ℕ :=
  fc (Nat.succ (pcr (rr m v) k)) (fun t => Nat.land (fY k v) (fC k t))

private noncomputable def pDom (k m v : ℕ) : ℕ :=
  fc (Nat.lor (rr m v) (Nat.shiftLeft 1 v)) (fun b => cubN k 0 b k)

private noncomputable def pTwin (k m v : ℕ) : ℕ :=
  cond (and (Nat.ble (Nat.succ (Nat.succ v)) k) (Nat.beq (rr m v) (rr m (Nat.succ v))))
    (Nat.land (fX k (Nat.succ v)) (fY k v)) 0

private noncomputable def pMax (k m i j : ℕ) : ℕ :=
  cond (or (Nat.beq i j) (tb m (Nat.add (Nat.mul 32 i) j))) 0
    (Nat.land (fY k j) (fc (Nat.land (rr m i) (rr m j)) (fun a => cubN k a 0 k)))

private def con (m x y : ℕ) : ℕ :=
  cond (Nat.beq x 0) (Nat.shiftLeft 1 (Nat.add 31 y)) (cond (Nat.beq y 0) (Nat.shiftLeft 1 (Nat.add 31 x))
    (cond (tb m (Nat.add (Nat.mul 32 (Nat.sub x 1)) (Nat.sub y 1)))
      (Nat.lor (Nat.shiftLeft 1 (Nat.sub x 1)) (Nat.shiftLeft 1 (Nat.sub y 1))) 0))

private noncomputable def okF (k w N : ℕ) : Bool :=
  allB (fun i => and (Nat.ble (nib w i) k) (allB (fun j => not (Nat.beq (nib w i) (nib w j))) i)) N

private noncomputable def pEmb (q k m w : ℕ) : ℕ :=
  cond (okF k w 10)
    (fc (lorB (fun i => lorB (fun j => cond (tb q (Nat.add (Nat.mul j 10) i)) 0 (con m (nib w i) (nib w j))) i) 10)
      (fun c => fc (Nat.shiftRight c 32) (fun b => cubN k c b k))) 0

private def bq (a b : Bool) : Bool := cond a b (not b)

private lemma bq_eq {a b : Bool} (h : bq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

private def ex (m s i j : ℕ) : Bool :=
  cond (Nat.beq j 0) (tb s (Nat.sub i 1))
    (and (tb m (Nat.add (Nat.mul 32 (Nat.sub i 1)) (Nat.sub j 1)))
      (not (and (tb s (Nat.sub i 1)) (tb s (Nat.sub j 1)))))

private noncomputable def pIso (k m : ℕ) (A : List ℕ) (t : ℕ) : ℕ :=
  fc (Nat.mod t 262144) (fun s => fc (Nat.mod (Nat.div t 262144) 4096) (fun x =>
    fc (Nat.div (Nat.div t 262144) 4096) (fun w => fc (A.getD x 0) (fun b =>
      cond (and (Nat.ble (Nat.succ x) A.length) (and (okF k w (Nat.succ k))
        (allB (fun i => allB (fun j => bq (ex m s i j) (ebr b (nib w i) (nib w j))) i) (Nat.succ k))))
        (Nat.shiftLeft 1 s) 0))))

private noncomputable def big (q k p : ℕ) (A es is : List ℕ) : Bool :=
  Nat.beq (fc (mat k p) (fun m =>
    Nat.lor (fC k (Nat.succ (Nat.div (Nat.succ k) 2)))
      (Nat.lor (lorB (fun v => Nat.lor (pDeg k m v) (Nat.lor (pDom k m v) (Nat.lor (pTwin k m v)
          (Nat.land (fX k v) (lorB (fun j => pMax k m v j) k))))) k)
        (Nat.lor (lorL (pEmb q k m) es) (lorL (pIso k m A) is))))) (full k)

private def Fits (n q k p s : ℕ) (A : List ℕ) : Prop :=
  (∃ f : Fin n ↪ Fin (k + 1), ∀ i j : Fin n, i ≠ j →
      q.testBit ((min i j).val * n + (max i j).val) = false →
      ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (f i).val 0).testBit (f j).val = false) ∨
    (∃ b ∈ A, ∃ f : Fin (k + 1) ≃ Fin (k + 1), ∀ i j : Fin (k + 1),
      ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i.val 0).testBit j.val = edgeBit b (f i).val (f j).val)

private def validE (n q k p : ℕ) (A : List ℕ) : Prop :=
  ∀ s : ℕ, Ordered k p s → (∀ i ≥ k, s.testBit i = false) →
    popcount k s < n → 2 * popcount k s ≤ k + 1 →
    (∀ j < k, s.testBit j = false → ∃ i < k, s.testBit i = true ∧ edgeBit p i j = true) →
    (∀ u < k, popcount k s ≤ popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0)) →
    (∀ a < k + 1, ∀ b < k + 1, a ≠ b →
      ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD a 0).testBit b = true ∨
      ∃ c < k + 1, ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD a 0).testBit c = true ∧
        ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD b 0).testBit c = true) →
    Fits n q k p s A

private lemma cond_bit {c : Bool} {x s : ℕ} (h : (cond c x 0).testBit s = true) :
    c = true ∧ x.testBit s = true := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

private lemma okF_spec {k w N : ℕ} (h : okF k w N = true) :
    ∃ f : Fin N ↪ Fin (k + 1), ∀ i, (f i).val = nib w i.val := by
  have hh := allB_spec h
  have le (i : Fin N) : nib w i.val < k + 1 := by
    have := hh i.val i.isLt
    rw [Bool.and_eq_true] at this
    exact Nat.lt_succ_of_le (Nat.le_of_ble_eq_true this.1)
  have ne (i j : ℕ) (hi : i < N) (hj : j < i) : nib w i ≠ nib w j := by
    have := hh i hi
    rw [Bool.and_eq_true] at this
    have := allB_spec this.2 j hj
    intro e
    rw [e] at this
    simp at this
  refine ⟨⟨fun i => ⟨nib w i.val, le i⟩, ?_⟩, fun _ => rfl⟩
  intro i j e
  have e' : nib w i.val = nib w j.val := congrArg Fin.val e
  rcases lt_trichotomy i.val j.val with h1 | h1 | h1
  · exact (ne _ _ j.isLt h1 e'.symm).elim
  · exact Fin.ext h1
  · exact (ne _ _ i.isLt h1 e').elim

private lemma one_shl_self (v : ℕ) : (1 <<< v).testBit v = true := by
  rw [testBit_one_shiftLeft]; simp

private lemma ex_eq {k p s i j : ℕ} (hk : k ≤ 18) (hi : i < k + 1) (hj : j < i) :
    ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i 0).testBit j = ex (mat k p) s i j := by
  apply Bool.eq_iff_iff.mpr
  rw [testBit_buildE hi (by omega : j < k + 1), if_neg (by omega : i ≠ 0)]
  unfold ex
  cases hb : Nat.beq j 0 with
  | true =>
    have := Nat.eq_of_beq_eq_true hb
    rw [if_pos this, cond_true, tb_eq]
    exact Iff.rfl
  | false =>
    have := Nat.ne_of_beq_eq_false hb
    rw [if_neg this, cond_false, tb_eq, tb_eq, tb_eq]
    change _ ↔ ((mat k p).testBit (32 * (i - 1) + (j - 1)) && !(s.testBit (i - 1) && s.testBit (j - 1))) = true
    rw [mat_bit (by omega) (by omega)]
    cases edgeBit p (i - 1) (j - 1) <;> cases s.testBit (i - 1) <;> cases s.testBit (j - 1) <;> simp

private lemma emb_sound {q k p s w : ℕ} (A : List ℕ) (hk : k ≤ 18)
    (h : (pEmb q k (mat k p) w).testBit s = true) : Fits 10 q k p s A := by
  obtain ⟨h1, h2⟩ := cond_bit h
  rw [fc_eq, fc_eq] at h2
  have cube := cubN_spec h2
  obtain ⟨f, hf⟩ := okF_spec h1
  left
  refine ⟨f, ?_⟩
  have key (i j : Fin 10) (lt : j.val < i.val) (hq : q.testBit (j.val * 10 + i.val) = false) :
      ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (f i).val 0).testBit (f j).val = false := by
    have use (u : ℕ) (hu : (con (mat k p) (nib w i.val) (nib w j.val)).testBit u = true) :
        (lorB (fun i => lorB (fun j => cond (tb q (Nat.add (Nat.mul j 10) i)) 0
          (con (mat k p) (nib w i) (nib w j))) i) 10).testBit u = true := by
      refine lorB_spec.mpr ⟨i.val, i.isLt, lorB_spec.mpr ⟨j.val, lt, ?_⟩⟩
      have e : tb q (Nat.add (Nat.mul j.val 10) i.val) = false := (tb_eq _ _).trans hq
      rw [e]
      exact hu
    have out (u : ℕ) (hu : u < k)
        (h : (con (mat k p) (nib w i.val) (nib w j.val)).testBit (32 + u) = true) : s.testBit u = false := by
      refine (cube u hu).2 ?_
      change (_ >>> 32).testBit u = true
      rw [Nat.testBit_shiftRight]
      exact use _ h
    have inn (u : ℕ) (hu : u < k)
        (h : (con (mat k p) (nib w i.val) (nib w j.val)).testBit u = true) : s.testBit u = true :=
      (cube u hu).1 (use _ h)
    have ne : nib w i.val ≠ nib w j.val := by
      rw [← hf i, ← hf j]
      intro e
      have := f.injective (Fin.ext e)
      rw [this] at lt
      omega
    have xi : nib w i.val < k + 1 := hf i ▸ (f i).isLt
    have xj : nib w j.val < k + 1 := hf j ▸ (f j).isLt
    rw [hf i, hf j]
    generalize nib w i.val = x at *
    generalize nib w j.val = y at *
    apply Bool.eq_false_iff.mpr
    intro bad
    rw [testBit_buildE xi xj] at bad
    by_cases hx : x = 0
    · subst hx
      rw [if_pos rfl] at bad
      have := out (y - 1) (by omega) (by
        change (1 <<< (31 + y)).testBit (32 + (y - 1)) = true
        rw [show 32 + (y - 1) = 31 + y by omega]
        exact one_shl_self _)
      rw [this] at bad
      exact Bool.noConfusion bad.2
    · have bx : Nat.beq x 0 = false := by
        cases x
        · exact (hx rfl).elim
        · rfl
      rw [if_neg hx] at bad
      by_cases hy : y = 0
      · subst hy
        rw [if_pos rfl] at bad
        have := out (x - 1) (by omega) (by
          unfold con
          rw [bx]
          change (1 <<< (31 + x)).testBit (32 + (x - 1)) = true
          rw [show 32 + (x - 1) = 31 + x by omega]
          exact one_shl_self _)
        rw [this] at bad
        exact Bool.noConfusion bad
      · have yx : Nat.beq y 0 = false := by
          cases y
          · exact (hy rfl).elim
          · rfl
        rw [if_neg hy] at bad
        have e : tb (mat k p) (Nat.add (Nat.mul 32 (Nat.sub x 1)) (Nat.sub y 1)) = true := by
          rw [tb_eq]
          change (mat k p).testBit (32 * (x - 1) + (y - 1)) = true
          rw [mat_bit (by omega) (by omega)]
          exact bad.1
        have c : con (mat k p) x y = 1 <<< (x - 1) ||| 1 <<< (y - 1) := by
          unfold con
          rw [bx, yx, e]
          rfl
        refine bad.2 ⟨inn (x - 1) (by omega) ?_, inn (y - 1) (by omega) ?_⟩
        · rw [c, Nat.testBit_or, one_shl_self, Bool.true_or]
        · rw [c, Nat.testBit_or, one_shl_self, Bool.or_true]
  intro i j ne hq
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [min_eq_left lt.le, max_eq_right lt.le] at hq
    rw [testBit_buildE_symm (f i).isLt (f j).isLt]
    exact key j i lt hq
  · rw [min_eq_right lt.le, max_eq_left lt.le] at hq
    exact key i j lt hq

private lemma iso_sound {q k p s t : ℕ} {A : List ℕ} (hk : k ≤ 18)
    (h : (pIso k (mat k p) A t).testBit s = true) : Fits 10 q k p s A := by
  unfold pIso at h
  rw [fc_eq, fc_eq, fc_eq, fc_eq] at h
  obtain ⟨h1, h2⟩ := cond_bit h
  change (1 <<< (Nat.mod t 262144)).testBit s = true at h2
  rw [testBit_one_shiftLeft, decide_eq_true_eq] at h2
  rw [h2, Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨hx, hf, hb⟩ := h1
  generalize Nat.mod (Nat.div t 262144) 4096 = x at *
  generalize Nat.div (Nat.div t 262144) 4096 = w at *
  have hx' : x < A.length := Nat.le_of_ble_eq_true hx
  obtain ⟨f, ff⟩ := okF_spec hf
  right
  refine ⟨A.getD x 0, ?_, Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective), ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
    exact List.getElem_mem hx'
  · have key (i j : Fin (k + 1)) (lt : j.val < i.val) :
        ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i.val 0).testBit j.val =
          edgeBit (A.getD x 0) (f i).val (f j).val := by
      rw [ex_eq hk i.isLt lt, ff i, ff j, ← ebr_eq]
      exact bq_eq (allB_spec (allB_spec hb i.val i.isLt) j.val lt)
    intro i j
    change _ = edgeBit (A.getD x 0) (f i).val (f j).val
    rcases lt_trichotomy i.val j.val with lt | e | lt
    · rw [testBit_buildE_symm i.isLt j.isLt, edgeBit_symm]
      exact key j i lt
    · have := Fin.ext e
      subst this
      have r : edgeBit (A.getD x 0) (f i).val (f i).val = false := by simp [edgeBit]
      rw [r]
      apply Bool.eq_false_iff.mpr
      intro bad
      rw [testBit_buildE i.isLt i.isLt] at bad
      by_cases hi : i.val = 0
      · simp [hi] at bad
      · simp [hi, edgeBit] at bad
    · exact key i j lt

private lemma big_sound {q k p : ℕ} {A es is : List ℕ} (hk : k ≤ 18)
    (h : big q k p A es is = true) : validE 10 q k p A := by
  intro s ordered hge hn h2 hdom hdeg hmax
  have hs : s < 2 ^ k := Nat.lt_pow_two_of_testBit s hge
  have hU := Nat.eq_of_beq_eq_true h
  rw [fc_eq] at hU
  have hbit := congrArg (fun x => x.testBit s) hU
  rw [show (full k).testBit s = true by rw [full_bit]; simpa using hs] at hbit
  have orb {a b : ℕ} (h : (Nat.lor a b).testBit s = true) : a.testBit s = true ∨ b.testBit s = true := by
    have h' : (a ||| b).testBit s = true := h
    rwa [Nat.testBit_or, Bool.or_eq_true] at h'
  have andb {a b : ℕ} (h : (Nat.land a b).testBit s = true) : a.testBit s = true ∧ b.testBit s = true := by
    have h' : (a &&& b).testBit s = true := h
    rwa [Nat.testBit_and, Bool.and_eq_true] at h'
  rcases orb hbit with h | h
  · have := (fC_spec _ _ _ h).2
    change (k + 1) / 2 + 1 ≤ _ at this
    omega
  rcases orb h with h | h
  · exfalso
    obtain ⟨v, hv, h⟩ := lorB_spec.mp h
    rcases orb h with h | h
    · -- degree of an old vertex outside the neighbourhood
      unfold pDeg at h
      rw [fc_eq] at h
      obtain ⟨a, b⟩ := andb h
      have out := (fY_spec _ _ _ a).2
      have big := (fC_spec _ _ _ b).2
      rw [pcr_eq] at big
      have e : popcount k ((adjsOf k p).getD v 0) = popcount k (rr (mat k p) v) := by
        apply popcount_congr
        intro i hi
        rw [rr_bit hv (by omega), getD_adjsOf hv]
        apply Bool.eq_iff_iff.mpr
        rw [testBit_nbrMask]
        exact ⟨And.right, fun h => ⟨hi, h⟩⟩
      have := (must_spec hdeg).2 v hv (by
        rw [testBit_foldr_ite_or]
        exact ⟨v, List.mem_range.mpr hv, by rw [e]; exact big, one_shl_self v⟩)
      rw [out] at this
      exact Bool.noConfusion this
    rcases orb h with h | h
    · -- the neighbourhood dominates
      unfold pDom at h
      rw [fc_eq] at h
      have cube := cubN_spec h
      have e (u : ℕ) (hu : u < k) (hh : (rr (mat k p) v ||| 1 <<< v).testBit u = true) :
          s.testBit u = false := (cube u hu).2 hh
      obtain ⟨i, hi, si, adj⟩ := hdom v hv (e v hv (by rw [Nat.testBit_or, one_shl_self, Bool.or_true]))
      have := e i hi (by rw [Nat.testBit_or, rr_bit hv (by omega), edgeBit_symm, adj, Bool.true_or])
      rw [si] at this
      exact Bool.noConfusion this
    rcases orb h with h | h
    · -- twins are used in order
      obtain ⟨c, h⟩ := cond_bit h
      rw [Bool.and_eq_true] at c
      have hv' : v + 1 < k := Nat.le_of_ble_eq_true c.1
      have eq := Nat.eq_of_beq_eq_true c.2
      obtain ⟨a, b⟩ := andb h
      have := ordered v (v + 1) (by omega) hv' (by
        rw [getD_adjsOf hv, getD_adjsOf hv']
        apply Nat.eq_of_testBit_eq
        intro i
        apply Bool.eq_iff_iff.mpr
        rw [testBit_nbrMask, testBit_nbrMask]
        refine and_congr_right fun hi => ?_
        have h3 := congrArg (fun x => x.testBit i) eq
        change (rr (mat k p) v).testBit i = (rr (mat k p) (v + 1)).testBit i at h3
        rw [rr_bit hv (by omega), rr_bit hv' (by omega)] at h3
        rw [h3]) (fX_spec _ _ _ a).2
      rw [(fY_spec _ _ _ b).2] at this
      exact Bool.noConfusion this
    · -- the extension is maximal
      obtain ⟨a, h⟩ := andb h
      have sv := (fX_spec _ _ _ a).2
      obtain ⟨j, hj, h⟩ := lorB_spec.mp h
      unfold pMax at h
      cases hc : or (Nat.beq v j) (tb (mat k p) (Nat.add (Nat.mul 32 v) j)) with
      | true =>
        rw [hc] at h
        simp at h
      | false =>
        rw [hc] at h
        rw [Bool.or_eq_false_iff] at hc
        have ne := Nat.ne_of_beq_eq_false hc.1
        have no : edgeBit p v j = false := by
          rw [← mat_bit hv (show j < 32 by omega), ← tb_eq]
          exact hc.2
        obtain ⟨b, h⟩ := andb h
        have sj := (fY_spec _ _ _ b).2
        rw [fc_eq] at h
        have cube := cubN_spec h
        rcases hmax (v + 1) (by omega) (j + 1) (by omega) (by omega) with h | ⟨c, hc, h1, h2⟩
        · rw [testBit_buildE (by omega) (by omega)] at h
          simp [no] at h
        · rw [testBit_buildE (by omega) hc] at h1 h2
          cases c with
          | zero => simp [sj] at h2
          | succ c =>
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
            refine h1.2 ⟨sv, (cube c (by omega)).1 ?_⟩
            change (rr (mat k p) v &&& rr (mat k p) j).testBit c = true
            rw [Nat.testBit_and, rr_bit hv (by omega), rr_bit hj (by omega), h1.1, h2.1]
            rfl
  · rcases orb h with h | h
    · obtain ⟨w, _, h⟩ := lorL_spec h
      exact emb_sound A hk h
    · obtain ⟨w, _, h⟩ := lorL_spec h
      exact iso_sound hk h

private def OK (k : ℕ) (A l : List ℕ) : Prop := ∀ p ∈ l, validE 10 72057645653176374 k p A

private lemma ok_nil (k : ℕ) (A : List ℕ) : OK k A [] := by intro p hp; simp at hp

private lemma ok_cons {k p : ℕ} {A l : List ℕ} (es is : List ℕ) (hk : k ≤ 18)
    (h : big 72057645653176374 k p A es is = true) (g : OK k A l) : OK k A (p :: l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact big_sound hk h
  · exact g a ha

private noncomputable def bat (k : ℕ) (A : List ℕ) (d : List (ℕ × List ℕ × List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => and (big 72057645653176374 k x.1 A x.2.1 x.2.2) ih) d

private lemma bat_ok {k : ℕ} {A : List ℕ} (hk : k ≤ 18) (d : List (ℕ × List ℕ × List ℕ))
    (h : bat k A d = true) : OK k A (d.map (fun x => x.1)) := by
  induction d with
  | nil => exact ok_nil k A
  | cons x d ih =>
    have e : bat k A (x :: d) = (big 72057645653176374 k x.1 A x.2.1 x.2.2 && bat k A d) := rfl
    rw [e, Bool.and_eq_true] at h
    exact ok_cons x.2.1 x.2.2 hk h.1 (ih h.2)

private lemma ok_append {k : ℕ} {A l m : List ℕ} (h : OK k A l) (g : OK k A m) :
    OK k A (l ++ m) := by
  intro p hp
  rcases List.mem_append.mp hp with a | a
  · exact h p a
  · exact g p a

private def L17 : List ℕ := [0x1ff03fe0ff87fc7fcffbffff000000000,0x407fff0000001fc1fc3f8fe7f7ffe00000,0x9f80c00003f81fc1fc3f8fe7f7ffe00000,0x8f80e00003f81fc1fc3f8fe7f7ffe00000,0xf8000f0003f81fc1fc3f8fe7f7ffe00000,0xf000007e01fbf03f001f87e3f3f7ff8000,0xf8000f803e000fc0fc1f87e3f3f7ff8000,0xfc00003e00f807cf81f07c01f1f3effc00,0x98e04e01f80038007c0f83e1f1f3effc00,0xc70041c040fc07fc007003e1f1f3effc00,0x9e0003c1cc0198007c0f83e1f1f3effc00,0x8c60870080f76009800ac30061e2af5409,0x8d80840682a700ce002a4c01878a819cf8,0xa460870080f2057181c0430061e2af5409,0xb0608431e0004182153c5c106c130315a9,0xb0608431e0004182153c58306e030315a9,0xb0608431e00041821528dc106e030315a9,0xb0608431e0004142193c58306e030315a9,0xb00384c1e0004502613190f1483c0c50f8,0xb00384c1e00045026023d071483c0c50f8,0x901c84c1e00044c20c2e519138cc01cc1e,0xb0608430630341a2150c50306e030315a9,0xbc008430630059870483303e0180cc45a9,0xbc0081307800d188942284c98314dc01a9,0xbc00813078005148982304a91384dc01a9,0xc4603301108e6011810c430061e2af5409,0x3f007e01f8003c03c07801e0f0f1e7bfc0,0xb0189802063301a099e05401e3531c0009,0xbc00800619800f00f1e07800c0c679801e,0x800fc020330660018c29b07130c3867000,0xb060910018c30622618350c60e002315a9,0xb060910218c30622618350c60e000315a9,0x801ec0426600f18a998344a183823c0009,0x80633c01c30180c46c4c22898e006c5026,0x801ec0426600f18a9982c4c18383188009,0x801ec0426600f18a9982c4c183823c0009,0x800f3c01c06180c58c682a0e08c06670c0,0x98600c31c0c19804184320c8698c0c45a9,0x98600c31c0c198040c41a068398c0c50e6,0xc0f01e6079bc0fc0c781e0cccc0003300,0xb01890421e03c028806314c052631c01a9,0x98600c31c0c19804184320c8691c0c45a9,0x98600c31c0c19804184320a8698c0c45a9,0xb018904018303182984a97cd8b80108009,0xb018804c6600f00a818c47005260d281a9,0xb018804c6600f00a858c47006250d281a9,0x98600c31c0c19804144320a8698c0c45a9,0x980c0c07c019830540702a0e083181cf1e,0xb018804a6600f00a818c47006260b301a9,0xbc0080701e003182998c462062631881a9,0xbc0080701e0030c28d8c468032331a00e6,0x98600c31c0899804184320c8698c0c45a9,0xbc0080701e003182998c462062531881a9,0xc4032230c42700c9808c1c1836030dd026,0xc460220cc40f18086083131e0110cc45a9,0xc40c2206c487030980819c18c50067cf00,0xc460220cc40f18086083123e0180cc45a9,0xbc0080681e0030c28c8a470072329c00f8,0xbc00804e1e003502e181c46143807180f8,0xbc0080621e003142998c470052631c01a9,0xe60000f0470241b9800c20c85e030315a9,0xe60000f0470241b9800c20a86e030315a9,0xe60000f0460a41b9800c20c85e030315a9,0xe60003c0484a05be003002c0d161aaba01,0xe60000c6443a46380c302289483c0c50f8,0xe60003c0484a05be003002a0e161aaba01,0xe60000c6462245398001a3094e006c50f8,0xe60003c0484a057e003002c0d161cb3601,0xe600033041c209b860c008c25464bc01a9,0xe600033041c209b860c008c25454bc01a9,0xe0180f00610a097860c008c26454dc01a9,0xe0030f0061220d380cc00b0345471180f8,0xe300108c22342611164c6009138c0c19a9,0xe6000306413a0d380cc00a8385471180f8,0xe300108c223424509a4c60098314dc01a9,0xe3001016225c1c102e38600b0649602f06,0xe003123024a49814633000698e006dd026,0xe300104c223426109a4c60091384d881a9,0xe300104c223426109a48e0098314dc01a9,0xe0c01260318402d4c2059810bc01662f06,0xe300100e227c1a101e34600a8708e01fc0,0x4bc0c03ca10dc023020c00c15263d2e009,0x4bc0c03ca10dc023020c00c15262b36009,0x4bc0c03ca10dc023020c00c15253d36009,0x4bc0c078a01dc0230218018152a2b5048c,0x4bc0c062a015c00306188183c2a795008e,0x4991c08a9104e02062307021846c0c19a9,0x43c18072a015c06302188183c2a7950086,0x5246c930490e485261236429846c2c19a9,0x503cc780601f00cf001e6600c0c679801e,0x481ea7812100c620795018c052623c0409,0x5330d980007ccc330019866c3c31863300,0x481ea7812100c620555018c062631c0409,0x481ea7812100c620555018c062623c0409,0x48cca6612018f0233198078050a231048c,0x481ea7812108c620555018c062631c0009,0x48cca6612018f02330888780d0a6110484,0x4836a7812048c1a055441e030280c70601,0x4815a7812100c620795018c062623c0409,0x4836a7812048c180d5449e030290c70201,0x4825a7812040c1a0d9441e030290c70241,0x4825a7812040c1a0d9441e030290a70241,0x4025a7812040c1a0d9449e030290c70241,0x4825a7832040c1a0d9441e030280c70241,0x48cca6612018f00315888780c0a611048c,0x48cca6612018f00115988780c0a631008c,0x5a30898d0846019300e061045302341789,0x488da6432010f02331980780c0a61180c4,0x4889a6432010f02331980780c0a61180c6,0x4885a6432010f02331980780c0a61180cc,0x5ac0883d090606101a80d4118062bf0409,0x5a30898d084601930280c5106c02341789,0x5ac0883d090606101a8094138062bf0409,0x5ac0882b090606101a8094138063df0409,0x5a0c89e108163010c280c19c0300a5168d,0x5a0c89e1081e3010c28140bc030185328c,0x5a0c89e1081e3010c281403c030185328e,0x5a0c89e1081e3010c28140bc030185168c,0x5a0c89e1081e3010c28140bc0300a5168c,0x468cb2610217800230262605145e00168d,0x5a0c89e1001e3010c281403c031185328e,0x5a0c89e1001e3010c28140bc0310a5328c,0x5a0c89e1081e3010c28100bc130185328c,0x5a0c89e1081e3010c281003c130185328e,0x5a0c89e1081e3000c681013c1301853286,0x5a0c89e1081e3000c68100bc130185328c,0x5a0c88a308163010c281c19c0301a53684,0x5a0c888308163010c281c19c0301a536c4,0x468cb261021f80021426260704cc40168c,0x4605b261024780021822a607046d201a71,0x5a09894308163010c281419c030185b2c6,0x520d898308163010c281c19c03018536c4,0x520d894308163010c281c19c030185b2c4,0x520d892308163010c281c19c030185b684,0x468cb261001f800230262447045e01168c,0x468cb261021f800230262447045c40168c,0x468cb261001f800214262447045e01168c,0x468cb260001f804230262447045e01168c,0x460da243021780023026a44704cc6032c4,0x92c0c24040f105507b6024118062b36009,0xc13070010461809a3222a60704cc40168d,0xd01847014031183181c040c18668ac45a9,0xd0184701403118318180c0c18668ac45a9,0x9211c240463131531b08a41c00631061a9,0xd01847014031182982c043006668ac45a9,0xc106700130402c18a228a0c46709c01789,0xc106710113010611473030098780c315a9,0xc106710113010601473030298780c315a9,0xc04670411c01061247c008c3845c0c19a9,0xc4c0704108c08188788aa3dc0202bc1809,0xc04670411c01045663c008c3805c0899a9,0xc1147101101918011f01b08e06330c50f8,0xc40647014304063019c04c01878a2315a9,0xc43070050e00830b30c2b993002601968c,0x8c30e0047800e30930460981170c40968d,0x8c06e0107800ec0984580e006458a41a71,0x8c30e0107800e189144308c3061e041a71,0x8c30e0107800e189144308c3051e041631,0x8c30e0107800e189144308c3061c241a71,0x8c30e0107800e189144308a3070c241a71,0x8c30e0107800e189144308a3070a241631,0x8c30e0107800e189144308a3061e041a71,0x8c30e0107800e189144308a3051e041631,0x8c30e0107800e189144288c3061e041a71,0x8c03e01078006509c04a0e007438641e38,0x8c30e0107800a149184308a3061e041a71,0x8c30e0107800a149184288c3071e041a31,0x8c30e0107800a149184288c3061e041a71,0x8c30e01078002149184288c3171e041a31,0x8c30e0107800a149144308c3061e041a71,0x8c30e0107800a149144288c3071e041a31,0x8c06e0127800ec09c0580a206468a41631,0x8c05e0107800ec0984580e006458c41a71,0x8c30e0047800e30124460982370c2132c6,0x8c30e0047800e30924460922270a212686,0x8c30e0047800e30924450983061c2132c6,0x8c30e0047800614930450981170e01168d,0x8c21e0047800e30124460982370e0132c6,0x8c21e0047800e30924450983061e0132c6,0xd0304e01260201710598018cc8a631328d,0x8c21e0047800a24930450983061e0132c6,0xc4c04070503c81f3001c20fc0380e39df8,0xc4604430483c41f1810c20f0780f039df8,0xc4604430483c21f1810c10f07e03039df8,0x878000f13300663860f000e07070e39df8,0xb30088301e0029b3011c04c062531881a9,0xb30088301e0029b3011c04c062523c01a9,0xb30088301e0029b3011c04c052631881a9,0xb30088301e0029b3011884c062523c01a9,0xb30088301e002993051884c062531c01a9,0xb0188e0006c029b3011c04cc6a501081a9,0xb0188e0006c02973011c04cc6a501081a9,0xb0118e0006c029b3011c04cc6a501081a9,0xb1809c000f001da1800b0aa4e151c02601,0xb0c08e0006c00d70615004c153e0d30009,0x9e0003c1cc0198005c0782e0f171ebbe00,0xb1809c000f001561800b0ec4d161c02601,0xb1809c000cc017a0e0230aa7846c201809,0xb1809c000cc017a0e0230aa7146c201809,0xb1809c000cc01560e0230bc7146c201809,0xd0184701230201b181c040c18668ac45a9,0xd0184701230201b18180c0c18668ac45a9,0xd00c0781218240f401604060c30679b31e,0xb03083806183832c0460282f00c0a5328d,0xb00683806033846c2060310c6302341789,0xb03083806183832c0860304610c12532c6,0xb03083806183832c0860206610c1a532c4,0xb03083806183832c0820a06f00c0a5168c,0xb801838061808a84f10621b810279580c4,0xbc01838061808f0cc106604c00c2b5048d,0xbc00838061800accc106604810c79580c6,0xb80180e07800e309304509a0362e0036c4,0xac0180e07800e30934450982263e0032c4,0xac0180e07800e30924450982263e0032c6,0xa80180e07800e309344509a2263e0032c4,0xb80180e07800e309304509a1162e003685,0xb801821c6600aa0f011861206300c71741,0xb801821c6600aa0f011861206300c69b41,0xb801821c6600aa0f011861206300c69781,0x8306b8001e028380d87815230290c68241,0x8306b8001e028340d87815230290c70241,0xbc0080f07800e809185088c1851b0019a9,0xbc0080f07800e809185088c1151b0019a9,0xbc0180f07800e809185008c1851b0019a9,0xbc00809c78006a09c0540a20d468c01781,0xbc00809c78006a09c0540a20d458c01781,0xbc01809c7800ea09a0540e006458c01b41,0xb401809c7800ea09a0548e006458c01b41,0xb801809c78006a09c0540e20d468a01b81,0xb801809c78006a09c0540e20d458c01b81,0xb80880e07800e189184309c1151d001789,0xb80880e07800e189184289c3049d001781,0xb80880e07800e189184289c1149d001781,0xb80880e07800e189144309c3049d001781,0xb80880e07800e189144289c3069d001b41,0xb80880e07800e189144289c3049d001781,0xb80880e07800a149184309c3069d001b41,0xb80880e07800a149184289c3069d001b41,0x820eb8001e03c180d83095030290a70241,0xb80880e07800a149144309c3069d001b41,0x820db8001e03c180d87815030290a70241,0xb80880e07800e189184289c0951d001781,0xb80880e27800a149184289c3069d001b81,0xb80880e27800a149144309c3069d001b81,0xb40280e27800e24930458983062e003286,0xb00380e07800e309304589a1162e003684,0xb00980e07800e189184289c3049d001781,0xb40880e07800e189184708a2849e001781,0xb40880e07800e189184708a2849a201781,0xb40880e07800e189144708c2849e001781,0xb40880e07800e189144708c2849a201781,0xb40880e07800e189144688c2849e001781,0xb00980e07800e189184709c2851e001781,0xb00980e07800e189184709c2851a201781,0xb40880e078006149184708a2968e001b41,0xb40880e07800a149144708c2869e001b41,0xa0388e01860201909b1003085a631881a9,0xa0388e01860201909a1083045a623c01a9,0xb40880e27800e149184688c2868e001b81,0xb40880e27800e149144688c2868e001b81,0xa0318e01860201909b10830c6a623c01a9,0xa40980e07800e189144708c2869e001b41,0xa40980e07800e189144708c2849e001781,0xa40c80e07800e0c91c45886286cc800fc0,0xb0098700630305a85804f0060151caba01,0x9302c030461128931382030d021034506d,0x9302c030461128931302830d0a9014d065,0x9302c030461128921782030d0a9014d065,0x9302c030461128921782830d0a8014d065,0x9302c030421928931382022d02103450ac,0x38c0c380e18083081581682300c631328d,0x38c0c380c18882483081782220c6113286,0x38c0c380e18083003481f04210c611b2c4,0x38c0c380e0308c08a084f1005300c69b81,0x38c0c380e0308c08a084f1005300c69781,0x38c0c380e0308c08a084f1005300a71b81,0x38c0c380e0308c08a080f1005300a71b89,0x38c0c380e0308c08a084f1005300a71b41,0x38c0c380e0308c08a084f1005300a71781,0x38c0c380e0308c00a58471005300a71b41,0x3803c206a420860860c26068418c0ddc20,0x38c0c380a01883083081f80030c6183fc0,0x38c0c380e0308c00a484f1005300a71b81,0x3e00c882c98023021425244704ce0030cc,0x3818c2308130a80b0190e7006c00b301a9,0x3818c2308130a8090590e7006c00b301a9,0x3818c2308128a80b0190e7006c00b301a9,0x38c0c380a0288448a184f1006300c71781,0x2618dc0002f4600178cc08a26454d04409,0x2618dc0002f4600154cc08a26464d06009,0x2618dc0002f4600154cc08a26464d04409,0x2618dc0002f4600154cc08a26454d06009,0x3980e40008a91800390b42b806092b3a01,0x3980e40008691800590b42b806092b3a01,0x3980e4100cb11800590ac2d806090aba09,0x3818e44002f16001191348c18557d00409,0x3838e44002f16001152344c18557d00409,0xec00018c0e0cc003181b05a352e6140201,0xe0c00c60c1444c181a83111c0090a71781,0xe0c00c60c1444c181683111c0090c69781,0xe0c00c60c1444c181683111c0090a71781,0xe180183013c4983060f04c180060a315a9,0xe180180c53049830180c431801e2af5409,0xe00c0cc0f00d048780a8301120c385540d,0xe00c0cc0f005048780a9301110c2a6680d,0xe00c0cc0f005048780a9301110c2a2e80d,0xe00c0cc0f005048780a910312093866c06,0xe00c0cc0f005048780a91031209384ec06,0xe00c0cc0f0050487802990312093866c06,0xe00c0cc0e00d048780a9301110c382e80d,0xe00c0cc0e00d048780a9301110c2a6680d,0xe00c0cc0d00d048780a9303120c384ec06,0xe00c0cc0c00d048780a9303130c382e80c,0xe0c00c62c18440d83284905c030185b286,0xe00c0cc0c00d048780a9303130c342f00c,0xe00c0cc2f00504818429b01120d3a66804,0xe00c0cc2f00504818429b01120d3667004,0xe0c00c60c14442581a83111c0300a71781,0xe0c00c60c14442581a82911c0300a71b41,0xe0c00c60c14442581a82911c0300a71781,0xe0c00c62c14442581a82911c0300c69b81,0xe0c00c62c14442581a82911c0300a71b81,0xf8000c0c01b04a5906e005130066b70201,0xf8000c1a01e048db02c0845300c79580c4,0xf8000f000c305148a23801a4628e041781,0xf8000f00046853088e380164c31e01b284,0xf8000f000c285188a63801a4628e049b81,0xf8000c6000a8438a26e001b06306d70601,0xf8000f0005305188e22884c4631b1001a9,0xf8000f0005305188e22884c4531b1001a9,0xf8000f0005305188e02884a4638b1001a9,0xf8000d8005304988e28884d05c031881a9,0xf8000d8005304948e28c04d06c031881a9,0xf8000d8005304948e28c04d06c023c01a9,0xf8000d8005304948e28c04b06c023c01a9,0xf8000d8005304948e28884d06c023c01a9,0xf8000d8005304948c68c04d06c023c01a9,0xbc00878001f03182998c462062531c0009,0xbc00807c1e003182998c462062531c0009,0xbc00807c1e003182998c46206253188009,0xbc00807e1e0014c28c8e45813233960000,0xd0c0420230910b10b3e00022d1a54e4045,0xf80000f80c5053188a30b194530e0100cc,0xd0304480380123113398004854ce01168d,0x3cc0e0606600830425052192182611b2c6,0xf18980c18c4c1b06060140c0a00b361a9,0xcc6860c6604f020398041230096141781,0xcc6860c6604f020398041230092341781,0xcc6860c6604b060398041230296141b41,0x28e9e000637300c181b01a30286140641,0xa89860c660431bc000301a30286141781,0x9806846124460188a09826dc0012b70609,0x98c0840d21863008198458c30362340629,0x98c0840701a630080c8610e34336160218,0x9a01811909178004c03810a4a4ce00b28d,0x9e00811909858044c011918c2c2626b284,0x9e00810b098380448c38118c2c0606328c,0x9e008151082b82043823160c1c00d81b41,0x98c08419210c7010c098604f00c0a530cc,0x98c0840b098620483181780300c611b28c,0x981885810906060b00d057101060d305a9,0x98c0840d28463008148758b08306141b41,0x9e00811303858044c0389184a4cc403286,0x9e00811303158044c0389144c4ce003286,0x9e00811b03158044c0389144c4be003284,0x9e00811303158044c0389184a4ce003286,0x800f886198010ff030199805cac2718000,0x4318e60006030620e1e054006250b301a9,0x10c6380a98c60c4001e0540062631c01a9,0x3f18661e1bc0c33c661983c3c6180000,0x5086a1c060c6304c018350c189800f5409,0x3f219e981f0300c0a1d064c8c6180000,0x5184cc08411260b808241236011c09612d,0x5184cc08411260b808241236011c08e12d,0x5184cc08411260b808240236011c29612d,0x5184cc08410260b80824131411882a4c2c,0x5184cc08411260b808241316018c0a448b,0x5184cc08411260a804241136018c096165,0x5184cc08411260b80824131211842ae0ad,0x5184cc08411260980c249316018c296066,0x5184cc08411260b808241302111c0ae0ad,0x5184cc08411a60b808240236011c29612c,0x5184cc08411260980c249316018c0a24e6,0x5184cc08411260880c209236018c0a60ac,0x51a0cc4042824238200312306111c6da01,0x51a1cc4042824278200312306501c6da01,0x458dd0c29015030607c00241c60a057045,0x4599d0c29025060607c00c0192288550a5,0x458ed0d0900d018623c00a01621a02da09,0x4d09c4c084170044612214498e00895073,0x4d09c4c08417004461031c098a208d5063,0x4d09c4c084170044610314498e008d5063,0x4d1984c28417004461031c098e008550a3,0x4d18c4c084170084250294298e0085d0e4,0x4c12c4c0800f008461221c098e202cd033,0x4d18c4c0041f0104652098298a208554a4,0x4d18c4c084170104450198298e008554ac,0x4d0ac4c08487008431281a08ca1042f04d,0x446cd300109510487306220602aaa1440d,0x446cd300109510487302a20602ab81440d,0x446cd300101d18087306022602bb214086,0x446cd300101d10487306220602aaa1448c,0x446cd300101c18487306222602aaa1408c,0x4c50c418841704058102918e095005708d,0x4c50c40c80470405810310ae096102da29,0x4c50c418801704058102918e09c045548d,0x4c50c40a80470405810310ce095102da31,0x4c50c41884170405810510ae09c002f08d,0x4c50c412801704058106118e099045f086,0x446dd102109518083706024602bb814044,0x4c50c41880170405810510ae09c042f08d,0x446cd102109508883706220602bb81c044,0x446cd102109508887706022602bb81c004,0x4449d202109510887306220606cb604c06,0x4449d202109418887306224606cb604406,0x45e0d018901ce011438800a600a2a6680c,0x45e0d018901ce011438800a600a266700c,0x4598d0c09024e01047018c018238a550ac,0x4598c0c29024e01047c08c0182288550ad,0x4598d0c0802ce01063c00441903885d4a4,0x4598d0c0802ce01063c00061922885d4a4,0x459990c29024605063c00c0192288550a5,0x4598d0c0102ce01067c00441803885d4a4,0x4598d0c0102ce01067408441823885d0a4,0x459990c29014e05063c0044182288d5026,0x459990c29014605063c0044192288d5026,0x4445d30080c481918302b00686eb004589,0x4425d30080c481918302b00686eb00c189,0x4429c302109483118b05b00606ca40c306,0x404bd300908482510b06302606ca404f06,0x4598c0c4102ce0102fc10c01821884d0e4,0x4598c0c4102ce0102fc10c018210acd0a4,0x440bc302908483110b06b00606ca40cf04,0x419a90c4802ce09063c0046196088cd024,0x419a90c4800ce09063c0046196088cd026,0x419a90c4802ce09063c0006196088cd424,0x4436d30082448c1017109104e2e8b80241,0x4436d30082448c1017109104e2d8d80241,0x458cd0c0009ce01037408a01c612457004,0x458cd0c0008ce01037408a01c612457005,0x4505d0c08094e01033808a01c22265700c,0x4509d0c08094e01033808a01c22a257006,0x458d90c28094605033c00a01d22a057005,0x458d90c28094605033c00a01d602457005,0x4598c0c21034e01053c08c0182288550e8,0x443cc30212148c1127189040c2a9980086,0x443cc10212148c1127189040c2b9980086,0x4485d0601844b0141b8085006c06149b81,0x4485d0621844b0141b8005006c06149b81,0x403dd10292148c103215483802b9980084,0x4a09e1820983832c0018262820c7950086,0x9230800f26028c330003a61c0076f40238,0x86303083c181904430452188ab0826328d,0x86603007c30180c4604c22898e006c50e6,0x860c3007c06180c580702c0e08c067c3c0,0x86303083c181904430452148cb0826328d,0x8660300dc3018184604c22291e00cc45a9,0x818c4c053062607e000e0c01122a05e486,0x818c4c05102a603e000e0c25022a05704d,0x80f00e031e010c6cc2608180c0a185328d,0x91188807130246298201cc1804436dd026,0x908c8c0309822324c300a4470c0446b685,0x8918c108900998106b21109800736cdc20,0x83c0380378043040b0150382c1a54e404d,0xa01927018c00981061cc4c204228a550a5,0xa40927018c08981061cc44404600cd5063,0xa41827058c00909061cd44204600acd821,0xa40a270188189810618ccc204608ac50a4,0xa580047182c0819481cc40c4005c0299a9,0xa409270188189810618d48404608cc5862,0xa40a20638380e010311e700013dc468085,0x845127018880835181e0c14100a3866c04,0xa058270188c0819181e441c11052c2f401,0xa058270188c0819181e441a10052c2f841,0xa45027078890815181f0418100c3854c0c,0xa4092701980814902bc10a01c60a267006,0xa4092701980814902bc10a01c60a266c06,0x51a0cc40021a6139000d10d094230c5862,0x51a08c04422260f1040c30919403095832,0x51a08c04422261b80808b0b184030d5c28,0x803696000630856c1a1811cc0896140601,0x90310e18d985c0003206860c1837950084,0x9380c82053001b00a8c62161c60a214486,0x521ac184092a8533009160ca01813c0061,0x5011c980086200f3008641903c06113684,0x4e04c160800f010c20508d092749008a65,0x4c18e0c01031262078700ccf8550c00409]

private def L18 : List ℕ := [0x1ff01ff03fe0ff87fc7fcffbffff000000000,0x960180635009700860a1880c0f05479aa010b0,0x10861e0043c0008c92484544c0c2c3c208c5830]

private def L19 : List ℕ := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_0 : List (ℕ × List ℕ × List ℕ) := [
(0x38c1870386040c81909e01406c50f8,[0xaa60c8f6ae00,0x227a470029cb,0x2272470381e6,0xe64b961409a0,0x1ac22d06280ea,0x855018d7ad10,0x414c0ee79860,0x2279e034a9cb],[]),
(0x38c1870386041883103e0110cc45a9,[0x12230c8b381ee,0x1855102d7810b,0x1457848c02db0,0x8f52e0260125,0xee30d0013429,0x1221ae0f38086,0x4b1bcc901c8a,0x18d2214532c20,0xac6a8015a1e4,0xc74b96240da0,0x122199eb01c8e],[0x41ee6b16a4a0e62906208043c3202]),
(0x38c1870386041883303c1180cc45a9,[0x14f22e022806c,0x14b63cc403445,0x18d2a14402cc1,0x1c7325a818022,0x69138103bc26,0x184594cd7810a,0xee49828181a2,0x1c919e0130102,0x14f588a41b200,0x8b63cca03445,0x8b53006789a5],[0x41ee6b16a4a0e6290620804400d28]),
(0x38c1870386040c03909e01406c50f8,[0x184598ad4a900,0x221b9f03a920,0x4172470301e7,0x8c6ad0650125,0x1263ac0c12081,0xee309000b469,0x1457816c191b0,0x854b98b83da8,0x1ac590e650105],[]),
(0x38c1870380c4608a309c4033019cf8,[0x14b63cc4100a1,0xa9240ee79860,0xee320a969060,0x16a7b0a4080c2,0x16c68142385e6,0x12e3950330204,0x22532006bd0b,0x1c928cc701110,0x14b6048f100ad,0x18b504cd780e2,0x226a90058e0c,0x417b0605c10a,0x85339404ae07,0x41629007b60b,0x1865b5270910a,0xc72258072d05,0x14b231c6795a1],[0x29e580447690ce00d684b04140451,0x41ee6b16a4a0c710c052044380455,0x41ee6b16a4a0e6290620804440521,0x41ee6b16a4a0e6290620804480531,0x41ee6b16a4a0e62906208044c0541,0x41ee6b16a4a0e6290620804500545,0x41ee6b16a4a0e6290620804540549,0x41ee6b16a4a0e6290620804580551,0x41ee6b16a4a0e62906208045c0949,0x156661d2a23c4180c0d4383180989,0x41ee6b16a4a0e6290620804680d41,0x3a057a1276916a00cc11302701415,0x3a0d7a5022814b610233983541451,0x21a97a96c740a43986208045c2231,0x21a97a96c740a4398620804442409,0x21a97a96c740a43986208044c2411,0x21a97a96c740a4398620804502415,0x21a97a96c740a4398620804542431,0x21a97a96c740a4398620804482449,0x21a97a96c740a4398620804582451,0x21a97a96c740a4398620804682611,0x41ee6b16a4a0e62906208047c3411,0x11ed81d282b8035a8c11302704445,0x1e5809096b98452c233983544451,0x21a97a96c740a43986208047c4541,0x3d845a927316031040d438318a221]),
(0x3861858290040c81981b040066331e,[0xa6038e8131a9,0xe498680c1a2,0x163229c07a5ac],[0x41ee6b16a4a0e1018a41884602505,0x41ee6b16a4a02731483100464250c,0x21a97a96c740e4198a10084602514]),
(0x3807841b9104508c301836030ddc20,[0x412352e59500,0x16a63da619c80,0xca590ef6b200],[]),
(0x3819846304c540b03019c03c01cc1e,[0x64395c959900,0xc772550181e4,0x22628af02e0d,0x4c5b4a153d00,0x83720e9018ad,0x222a16c03db0],[0x3a027a504681811ad453982b00455]),
(0x3807841a9104508c309836030ddc20,[0x1c2235210150b,0x224a08e015a3,0x16a790e62b1a0,0x4168164638a8,0xe66014f42e0d,0x1c2204095950d,0xec329007b46b],[0x20b7850728c49229cd6183cc1609]),
(0x3e0191032601182304a91384dc01a9,[0x1886ac29281e4,0x10523dac82c20,0x18b2214d2812f,0x674b9e11020a,0x4374127029e6],[0x41ee6b16a4a0e62906208046c480c,0x10c4c08a309a1194eb73c3404905]),
(0x38c1870285041c81b09e01806c50f8,[0x4909de33400e,0x414c0ce79c03,0x1220b87033c07,0x18d22d06280ea,0x18d598a43a900,0x1452320f5806d,0x4149e0373c06,0x8c2ad0d500cf,0x1c63a56103448,0x2249e0373d46],[0x25ab231ee540a21990101c11c3450]),
(0x3819846204c540b03219c03c01cc1e,[0x834a0ce01da5,0x1c63a88b00db0,0xcb3a86e791a0,0x8e3352301d0b,0x416154f42e00,0x225300f5c0ad,0x12730064838af,0x417b2055250b],[0x41ee6b16a4a0e6290620804700445,0x41ee6b16a4a0e6290620804740c45,0x20c7850728c8a335624b83c81425,0x41ee6b16a4a0e6290620804782445,0x1e4805076998a195624b83d84425,0x1e4805096b94b195823984184445,0x31c8798821ae076a4a10282904c44]),
(0x3e0191022441182304a98384dc01a9,[0xe95bdc242860,0x10c6a48b095e0,0x674bdc202a01,0x10c5b5e501029,0x4e1c14722406,0x1856848802de6],[]),
(0x3e01910225010c2184e983847a00f8,[0x18878c8502da9,0x93a90b13dae,0xac235e802c66,0x1886a4ab011e3,0x417192a81c60,0x12a709a03ac61,0x10c5b52503c64],[0x2b1410461d461a5c56bc2c84905]),
(0x2619b8000be300179982313469c300,[0x647990710121,0x14e4ad0c69ca0,0x6449907029ed,0x1883c14e7a4a0,0x41698ab20203,0x6449c26535e8,0x64399497a1a1,0x4133d70200a3,0x22798b020163,0x8369949080e2,0x14e6152b01da8,0x18e4152a81d6f],[0x120d79543138c9604083ac41c028d,0x41ee6b16a4a0e6290620804800295,0x41ee6b16a4a0e6290620804840a05,0x41ee6b16a4a0e6290620804880a15,0x41ee6b16a4a0e62906208048c0a85,0x2dac7ba083a926290620804842085,0x2dac7ba083a926290620804882095,0x2dac7ba083a9262906208048c2285]),
(0x2619b8000be3000f9982313469c000,[0x6443d272a8c0,0x837840629da2,0x8302426389aa],[]),
(0x2781a600c8e03109e180010469f01e,[0x881a98703925,0x647200564147,0x97986c110e1],[]),
(0x38c1828383040c89b01e00c266701e,[0x2233dc901e0b,0x41740c901de5,0x837a16c029b0,0x8a595e36b200,0x41839e04a8c5],[]),
(0x3b01d00047008c264998023269f01e,[0x41595cc79940,0xc274161531e0,0x41628ce02e05,0x2672e02429ec,0xf8188710d01,0x4132d4c700b0],[]),
(0x3e01910b2601182304a98384dc01a9,[0x1ac42c2920145,0x6e51cc248201,0x433c14e024cf,0xe950d62081ee,0xac220cd7802b,0x6e11cd04802a,0x1c33844a024d0,0xa44360063ccb,0x1ca09cc01b449],[0x6222d81428e62b5307b828c0985,0x15e982cc861dae088801a84104905]),
(0x3981c80032c8c003a170bc06122de0,[0x1465946f7020c,0xce2a9305806c,0x2268ce8491e0,0xaa5bdc603207,0x4123d3040067,0xe8235e160960,0x14b61cc5439e0,0x14f58ca641e00,0x14658cae4320f,0x1072018d78562,0x16a2b1e70190e,0x222212d78067,0xc5b4ae41927],[0x41ee6b16a4a0e6290620804902241])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_1 : List (ℕ × List ℕ × List ℕ) := [
(0x3819c8000bcb0009a47130c5efc000,[0x64135e508166,0x833354c08162,0x640958d79962,0x830954f1196d],[]),
(0x3981c80021c8c005a170bc06122de0,[0x1465940f60e0e,0x14b3bd85038c8,0x4168c8849de0,0x107691600b1e2],[0x41ee6b16a4a0e6290620804942241]),
(0x3981c80024c83011a4713c018e701e,[0x645a8af6020e,0x16c729a718104,0x413410f49ca0,0xe83014f1056d,0x8353d8b038b0,0xe833da10096a,0x18b0354e410e5,0x837256c828a0],[0x41ee6b16a4a0e1018a220c4900845,0x41ee6b16a4a0e1018a220c4942045,0x2b1118a31d09715a383c2bc4415]),
(0x3e01910b2601182284c98384dc01a9,[0x1213adca40da0,0x623c14e7a4c0,0x8c2bcc04344b,0x2e1992a01db0,0x18b6a4a8511e0,0x1493840e589a3,0x14e4844359ccd,0x10b624ad0102f],[0x41ee6b16a4a0e62904300446c060c]),
(0x3981c82032c8c005a170bc06122de0,[0x16a2b1e73010e,0x1c66254302e05,0x16c53903281a6,0x18b5006e399a5,0x412360938068,0x10768024609eb,0xca7141058dec,0x1c62a54c02c70,0x14b331e71950e,0x222212d3806f,0xaa331e05c0ee,0x18b1b90d300ea,0x1cc599a352125,0x6c7354b49900],[0x62204e832989835e55b827c02a5,0x41ee6b16a4a0e6290620804980425,0x622050732989835e55b828404a5,0x25a67a96c81d0e188a40044980a25,0x41ee6b16a490674040231449c4425]),
(0x3819c8800bcb0011a27230c5efc000,[0x643342203cab,0x642b54c10161,0x223248d00cb0,0x1483c18e7aca0,0x10e3a54c82ca0,0x640b5e62896c,0xc72cad3a48a],[0x41ee6b16a4a0e62906208049c0095,0x622058a32db079d054b826c0295,0x2b1118a315b079d034b82bc2215,0x41ee6b16a494c1020e220c4984095]),
(0x3861ca002cc83041a878330806331e,[0xa63b54c08162,0xc5434415bce0,0x223a4ad81900,0xa60a18d11d6f,0xe610e95360b],[0x41ee6b16a498a321c0112049c1095]),
(0x27c1930266100f3022807030ec50f8,[0x10a2192d014eb,0x18548c8f0220d,0x1044b14d018af,0x109694ea61804,0x89429e56b006,0x2272c70381e6,0x1463ada80248e,0x18578d09811a0,0x12d410e62814c,0x10d494ea2180c,0x4180d6e780ec,0x2200d67799cc,0x1a941cac3106a,0x12869984515e7,0x1044a9e53300d,0x12d414ea2180c,0x128219ec5142d],[0x41ee6990520d6c104075244a041c1]),
(0x2761918263100f182984303878331e,[0x12d410ca61403,0x1ec3905018409,0x644bd4863407,0x836360743c09,0xec7808910da1,0x1a8490ca1940c,0x8943da3628e0,0x1e76105048403,0x1095348333d85,0xc55b90a101a1,0x4172cf0301e5,0x834bda83a980,0x18f3806911101,0xc50392d12141,0x10d4a98428c06],[]),
(0x3839c8800bcb0011a47130c5efc000,[0x64689650b006,0x8d194c25840c,0x1a3214c25802c,0x18e42d25501a7,0x18e5a1a538d2a,0x41218ad78d20,0x16c53860411a7,0x1075418e7ad20,0x646996c09542,0x640accf2894d,0x1077416a4b1e0,0xe0538d05bd2c,0x8368965331e1,0x23235e6288ec,0x18e594e86a920],[0x41ee6b16a4a0e6290620804a00895]),
(0x463086c430008c2b976c3a30901020,[0x450b90419cc0,0x1ca624c4780ab,0x1497116c03da5],[]),
(0x580ce40c3000c180410f0a80c69781,[0x18b3b4a801822,0x64731420bda0,0x6912d4e03c2d,0x827006a33dac],[]),
(0x580ce20c3000c180410f0a80a71b89,[0x18b30507715a0,0x43539a978164,0x16c434a701822],[]),
(0x5830e60430008d8044047a329c10f8,[0x2258d0773200,0x188584803b4c2,0x1c54906b5018f,0x2238c105a1ec,0x8572d4903dac],[]),
(0x5830e60430008d82440c3a329c10f8,[0x4158d070320e,0x414196c81dc0,0xaa7a404719a3,0x2238d8b821c0],[0x12870585809af3906b51826c2415]),
(0x433042f411b800c00aa7846c201809,[0xa461867709a0,0xe32882d2020c,0xa46984748d80],[]),
(0x25e1918073140e99d810c00061b31e,[0x10d3a88c28c06,0x16249a012bdc0,0xe86b0ca21403,0x647b1703a408,0x8f1a588800eb,0x107694833312a],[]),
(0x5806e6243100e180440d8b407180f8,[0x413386c7816a,0x1676348019528,0x41729864806f],[]),
(0x401e98648c03012e55803332718000,[0x227996c039a5,0x83524ad39808,0x837010712541,0x46011e11b0ad],[]),
(0x401e98640c0300ae55813232718000,[0x6d3154410121,0x1c320128128e1,0x642b4e908146],[]),
(0x7f318060dec2b801e4c0c9818000,[0x453248150c08,0x821b0a17980d,0x12552c06120e1],[]),
(0x4cc070b405a6003030109161aaba01,[0x1626914301587,0x4c2c16302888,0x1632b5820a880,0x1a51ac01540c2],[]),
(0x4cc070b405a6003010308151cb3601,[0x182590a34aa00,0x4b2b58302886,0xac5044342e00,0x62694905818a],[]),
(0x4c30723411a6001c30120454dc05a9,[0x16a0b58329c40,0x16a1840c689c7,0x16250c8d380cc,0xe11c14c02d0d,0x1476044b00da8,0x14b3848d608a3,0x671416d0282c],[]),
(0x4cc070ac05a6043030108161cb3601,[0xab531a209860,0x2c5206572e00,0x1815b8aa20d00],[]),
(0x4c30703c10e6101c301204347a00f8,[0x16250da101ccc,0x226c14702d86,0xae2216a78069],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_2 : List (ℕ × List ℕ × List ℕ) := [
(0x5830e02c09830180440c6a631c05a9,[0x4c5b50321cc0,0x18b4044301dae,0x4838df0580cc,0xa02314e33c2d,0x120705ea59207,0x125239ab7802a,0x8572d4963da0],[]),
(0x5830e03c08c30180440c3a329c10f8,[0x4c5b50119cc0,0x12e2bc6052ce4,0x16c68c85081c2,0x413c163031a8],[]),
(0xec0000d860e6000d8f05478a819c20,[0x4158d096aa00,0x1ae33ca70106a,0x414116a825a5,0x1eb6286e401a9],[]),
(0xe0c018c30622618350c60e002315a9,[0x4a48c906810e,0xeb33cac69020,0x18b284c7011f0,0x6e13d4d02428,0xeb6180f205a5,0x85440cc01d6a,0x12a041c30b445,0x1ae1bd41024e2,0xac21e0b30028],[0x41c628824181ac4a16a3bc078c005,0x41c628824181ac4a16a3bc07cc085,0x41c41a9620818d424e533c0acc402,0x41cd62d4941cc520c4103c078c880,0x41cd62d4941cc520c4103c07cc881]),
(0xec00031878260031836171b2ec5020,[0x1cd1bc2558880,0x1ae23c250086a,0x1c56bc0320981,0x411c1c53b480,0x22241c503466,0x16f62860425ae,0x18f538044a0ab,0x1485b0c049c8f],[0x41ee6b16a4a0e6290620804a42301,0x41ee6b14b424c728c820804a42481]),
(0xe0c018c30622618350c41e002315a9,[0x165240ec01829,0x85331483820b,0x62538086c1e9,0xec5bca609100,0x4e6986a0250f,0x6e6bd4202501,0x16c298203c1e4,0x4a48c906810e,0x1ae00823325ea],[]),
(0xec0003606326002e0c65363a60401e,[0x83595096aa00,0x4e6840629d8f,0x644c14802cc5,0x1c26bcc129d80],[]),
(0xe0c018c306226182d0c60e002315a9,[0x1cd0bd4302447,0x855c0cc01d09,0x10c308a479e00,0xe65bcac0110d,0x6e53502081e9,0x1490c1c303445,0x14248c906810e,0x184400a781962,0x18621c48581e5,0xa4440ec51960],[0x1406411614b98768c507a8060c086,0x1407609e36c1064848e5a8060c882]),
(0xe0c018c305226181d0644e00819cf8,[0x16733cac69060,0xab240ec01869,0x16c38c8579a00,0x41728084be0d,0x18b28cc7811e0,0xa7104933608,0x41025ed53870,0x1872986b201e8],[0x41ee6b16a4a0e6290620804a800d1,0x41e638824281ae4a86c5a04a800d5,0x41ee6b16a4a0e6290620804ac08b1,0x3e0a4b16e6a0a4398620804ac08c9,0x41ee6b16a4a0e6290620804b008d1,0x8ed4920c33c6b429c101404cc880,0x354943d67314831040c838168c881,0x41ca5904638dac4a0a103c0c8c884]),
(0xe030063301a099e05401e3523c0009,[0x43231062820b,0xac5bc64008c1,0x1ae4bcea02024,0x16c284436920f,0xac19006585e2,0x18523c6b00826],[]),
(0xe030063301a095e05401e3e23c0009,[0x18628c0123e02,0x62230062a20b,0x855bc6c688c0,0x6b60810284e4,0x7012ccc3a020,0xa433c6c70960],[]),
(0xe0301e03c028846314c062531c01a9,[0xe8141c34b420,0x16523d4c6a420,0x16a62410284e4,0x1c21b40f41887,0x4e68c8f380c8,0xc103a082a86f,0x14b4b0f020025,0xd488a43adc8],[]),
(0xec000360472600360c65363a60401e,[0x644196a825a0,0x83595096aa00,0x1485a5cc23c03,0x10b525cf18184,0x14b4308978c0e,0x109591801be0a],[0x41ee6b16a4244101cc520c4a40305,0x41ee6b16a42441018e51904a40485]),
(0xe18030604f24c3061e130c00618cde,[0x642a93039968,0x64340e04a145,0x1071bd4d311c5,0x644014d29d66,0xe8300646154f,0xc54918083d03,0x14d0388810ceb,0x1072b58f199c4,0x18f038c8114e1,0x982cc309482,0x64400a669d2a,0xc5622003a48f,0xe3241aa2a026],[0x41ee6b16a4a0e6290620804b40055,0x3da87320951cc100c4522c4642430,0x39ea6416d4840311cc52204646430,0x3dcb6a54c81cc310405220464a430]),
(0xe18030194c24c3018190cc01e7bfc0,[0xc53a54b7a20c,0x411c1aa4b964,0x221b60b72544,0x640b92c6c1e2,0x830a5cf83582,0xe82b96a619af,0x1072b58f599ca,0xa63b1704292f,0x18f038c8194e4,0x1300304430465,0x1ae0286241027,0x14b0410611ca1,0x64125a00b9f0,0x412352074163,0x10733d4062da5,0xc542de03b12a],[0x41ee6b16a4a0e6290620804b80055,0x3a0d5256f4148101cc31303285500,0x2db04a9c879cc311481030328aa00]),
(0xe0180899e03800c18c65360a06701e,[0x8342da9500af,0x646154b03d2e,0x8353d2872dac,0x6443569028af],[]),
(0xe0602a01832133c0006433cf800cde,[0xc522de33b140,0xc41bce502d8a,0xa621dec181cb,0x41720e90320f],[]),
(0xe0301833c028846314cc0a131c01a9,[0xe3141c84b420,0xa45bd4c6a4c0,0x1c838de1680c2,0x18b50485825e0,0xac229e658029,0x68141c733420,0x1a0488a41adc7,0x70118e80242a,0x8503d2b329ae],[0x4024358550ce622e0973c35c0235,0x2550ce2435868248b73c35c2035]),
(0xe00c1983c0282078150c1890c71781,[0x276ad0503a0f,0xe8704c56820f,0xe50c1c8034cb,0x18312c8f50029,0x625bd4c0248d,0xe5441a60b80b,0x12a0404c28d66],[0x6024154d60ce0799644b83d41415]),
(0xe00c1983c0282478150c0890c71781,[0x1835882f4808a,0xa73360970168,0x1831116a0242f,0x62a5cd52050,0xe5804c85a5c0,0x625bd4c0248d,0x1a0718622bd28,0x18b50443825e0,0x1835044b225e0,0x2053982942d40],[0x39e5231a730c504056a0243400615,0x41ee6b16a4a0e6290620804bc2015,0x35473320522de2181280b81b4c441,0x3807789a1624881c16a2980b4cc01])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_3 : List (ℕ × List ℕ × List ℕ) := [
(0xe00c1983c0282478152c0890c71b41,[0xe56a5065ba00,0x4363d2b029a4,0xe6441a503921,0x16951462031b0,0x107704a60360f,0x10e305a7015e4,0xe62c1c803429,0x4b1b549030af,0x18350824481eb,0xa6021306a8ee,0x1a0708e579923,0x1624b583029e5,0xa73360072169,0xc5441a753924,0x107019ee83425,0x8103d4c74068,0x1c83bcc069481,0xa95c1aa008c7,0x1e3131c45802d,0x1404c06c30885,0xd7146233d28],[0x41ee6b16a4a0e6290620804c00145,0x41ee6b16a4a0e6290620804c40165,0x41ee6b16a4a0e6290620804c80292,0x41ee6b16a4a0e6290620804cc02b2,0x6024154d60ce07988b7243d40325,0x41ee6b16a4a0e6290620804d00692,0x3e062b1631200e6854921c4c00945,0x1a0f2b9076a88b60c011244401184,0x3dcd614e94082b5020331026c203a,0x3dcd60ce94148b502013082bc209a,0x41ee6b16a4a0e6290620804d42125,0x41ee6b16a4a0e6290620804d82145,0x41ee6b16a4a0e6290620804dc2232,0x41ee6b16a4a0e6290620804e02324,0x28042886183d093b4ce5b03903124,0x28611140483d283b4ce5b03c83144,0x41ee6b16a4a0e6290620804ec4cc0,0x3c0a4b9a838c4c584c52404f08cc0,0x35473320522de3101280b81b0c441,0x400b79123408e1339ac2a80d0cc01,0x292f3ad8e820c46886009436ccc80]),
(0xe00c1983c0282478152c0890c69b81,[0xa63c1c803429,0x625bd4c0248d,0x106704e523600,0x183511620a5e0,0x1624b583029e7,0xc5441a70b920,0x4363d2b229a0,0xe56a50603a0b,0xed715e030968,0x12b508a01c0ec,0xed700a67a122,0x16950043831a5,0x24031cf52070,0x1c8004e5234cf,0x180508244c1eb,0xc581c20429c9,0xc82b9416c087,0x1cf011a209c68,0x627b0046b94b,0x183129c44bc2b,0x1500052562cc4],[0x3e0a4a0ee6b162180c52044c0016a,0x180c509e34b5612c0e8710268032a,0x1a0f139076a82b614032244441194,0xa11b909389e622d4c6c04881215,0x615b8a6209ec520e96c04501225,0xd4483d211140e331076ac3cc1322,0x14183ce42886672d286b03941324,0x41ee6b16a4a0e6290430044c01415,0x40c76a82f139001916c2a44441922,0x1409389e11b90a634c45c0488212a,0xc06209e15b8a74b58a440450212c,0xa000950d730837a4e65a84c82314,0x394941006104e38156f6b02c02322,0x41ee6b16a4a0e6290620804e82324,0xc34b56c509e7438258102683015,0x28611140483d283b5c662c3cc3114,0x28042886183ce9434ce5b03943124,0x29c6104e94100b7b4702b02c03214,0x404d730800950732c6f4a84c83222,0x3e0a4a0ee6b163104c52004e83224,0x41ee6b16a4a0e6290620804f04cc0,0x3e0a4a0ee6b163104c52004f08cc0,0x41cd625073082b5148303c0b4c0c8,0x29a52320943d62080e61b8198c481,0x354943d652320730c41038198c848,0x254e820cf3ad830048d114370c8c0,0x3a073082d625041816a2bc0b4cc01,0x292f3ad8e820c468860094370cc80]),
(0xe0c018c30622058350c60e030315a9,[0x12a13604700a3,0x16c29c01241e6,0xeb33cac69020,0x437212a0360f,0x4a1c1a903888,0xec33cab41020,0x165240ec01829,0x1205342574163],[]),
(0xe0c018c30622058350c41e030315a9,[0x16733cac0102d,0x1656103038126,0x14248c106910e,0xa45b60930147,0x4e521a3025e6,0xec5982f28104,0x3705494360f],[0xd4483d2e33107088a05b43c8142a,0x41ee6b16a4a0e6290620804e45422]),
(0xe00c198340682078150c1880c71b41,[0x1634b5820a9e0,0xe56a5065ba00,0x18b48443829e0,0x1a7404a67b920,0x43531c0491eb],[0xcc47b56c51527438410402b01505]),
(0xe0c018c30622058350a60e030315a9,[0x1666bc8701582,0x6a4ba011010d,0x8b2a4cd81c40,0x1873150023c2b,0x49536041816e,0x166391ed60045,0x14980443011c5,0x1437250168202,0x85040cc51d69],[0xd4483d2e33107088a06ac3c8122a]),
(0xe00c1983c0682478150c0880c71b41,[0x12b1a9a2080ac,0x16a6404908ca0,0x18351161025e2,0x2b481833a9f0,0x437818b73544],[0xc34b56c509e7438a12402680545,0x39b0088ea4950c599e01902201505]),
(0xe00c1983c0682478150c0880c71781,[0x1215a8f0180ac,0x1634882c6a9e0,0xe82b820341ed,0x13051561330e0,0x12b50ca1640e2,0xa73012d83968],[]),
(0xe0c018c30462058350c60e030315a9,[0x1a623967115e0,0x16763ca6091a0,0x6a125107002d,0x1246a9651020e,0x12a1c1a20b880,0x1424ba0069103,0xc763cab011a8,0xeb315e063424,0x62725006be0a,0x16c284c7011f0],[]),
(0xe0c018c305221181d0644e03019cf8,[0x41525107006d,0xec5986f28104,0xab21e0c68066,0x18732d0f28064,0x1a90102e58945,0x85040cc49d6a,0x1ae508c0091e9,0xeb301856906f,0x16c28cc7011f0,0x8d2a8e64adc0],[0x41ee6b16a4a0e6290620804f41051,0x234a0e2590ce2b60c53c4d41055,0x404d7308732c6f081454244d01431,0x41ee6b16a4a0e6290620804f81449,0x41ee6b16a4a0e6290620804fc1451,0x41ee6b16a4a0e6290620805005421,0x41ee6b16a4a0e6290620805045441,0x8c509e35b8274a0cd2c027c5501]),
(0xf8001830078261b058218980cf5409,[0x14969c6170206,0x12d5384638161,0xea3212e03430,0xcd4b80b389ea,0x2e6bd470250c,0x1c76a9814bd06,0x1ae49827129eb],[]),
(0xf800181806c261b0588189406ddc20,[0x2260c856ae00,0x41241854ac60,0x1cd33d475a460,0xee321aa7a460,0x85600227ae08,0x1ae03d2662963,0x222b0035c1a4,0xee6bd4662503,0x147321ae82460],[]),
(0xf8001830078245b05c018980cf5409,[0xac5902f10103,0xea484ce03510,0x18522d0f18022,0x16c23c6568820,0x1c73212a0342f,0xea724013220d,0x18b00443710af,0x20a480e608903,0x62201ab2b130,0x163131202b424],[0x39e73358a8144120d0902c4000a82]),
(0x600e19a3c0282078158c0880678ec0,[0x224b1ab501e3,0x2223d4c70d60,0x221a9a92016c,0xc82ba0019c8d,0x12b530b009c02,0x601112a0b0ce],[0x35473320522de3101c94041b01115,0x35473320522de2181c94041b41125]),
(0xf800181806c251b05c0149806ddc20,[0x225a48d03143,0x226346b01524,0x41200ac82c6a,0xa3112d83848,0x6c595cf10101,0x161609c32152d],[0x41ee6b16a4a0e6290620805081841]),
(0x600e19a3c028207a158c0880658ec0,[0x2248d8a6ac80,0x225bd4c0248d,0x225116c1a5e0,0xc82806e83487,0x66381c869489],[0x400b79123408e13394d6140d01115,0x3807789a1624881c0cb5140b41125,0x3a073082d62504181eb5140b41145]),
(0xf8001830078245b05c011980cf5409,[0x4d2296303126,0x1464c1c713500,0x435912d2814c,0x18b2bc64009a1,0x16c195a4089e0,0x8c2bc6b409a0,0xca800e9209c8,0x622360a5952c,0xca4ba071010d,0x64115ac82960],[0xd44820e672ca07a4226343cc142a,0x1418212e3304379c855b4394182a,0x41ee6b16a4a0e62906208050c5428,0x1e169d6a4a04e618a41c05045828]),
(0xf80019803c02a18341ac0880a71b41,[0x1ae48823029eb,0x12a0c1c333440,0x1c168d8f50089,0x143111ae02430,0x1c21bd2d02964],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_4 : List (ℕ × List ℕ × List ℕ) := [
(0xf80019803c02a18341ac0890c71781,[0x1ae13d435a420,0x14248c106988e,0x6e1348f4802a,0xec2ac2d401e6,0xe53418802c29,0x1c350824481ed,0x86148133e0b,0x6a13a0468029],[0x3e095148d7310730c400ac4ac1145,0x39eb5250d60cf0098a40082c81215,0x39eb5250d614f0198410102b03211]),
(0xf8001e0031829988c70062623c05a9,[0x2d4acae029e7,0x2951dcd01570,0x2d72d49794e0,0x18240c86581e7,0x62620065be07,0x434196c01df0,0x8a4c1c5434c0,0x8e03d456a4cc,0xa47192a7b600,0x145236004982e],[0x41e7335c52254362c404044b0110a,0x41e7335c52254362c404044a8111a,0xa11b14621d3013dc86ac488118a,0x3e0522547335c362c404044ac120a,0x615a4ea610d013dc56a0450128a,0x140621d211b15013dc86ac488190a,0x140621d211a15013dcc6ac4801988,0x404588ca60cf02bdc96a04381a88,0x41e7335c52254362c404044ac210a,0xc0a610c15a4f013dc56a0450290a,0x2a60ce4588d02bdc96a04382988]),
(0xf8001e0031829888c70052631c05a9,[0x18a0110271ccd,0x1cd2bd4402581,0x481b2063814b,0x1071ae0160122,0x1c42a9e64818d,0x43618e802e0f,0x8a019a5125d0],[0x39ed61cc942a0520c4102c40420a1,0x41ee6b16a4a0e6290620805142aa0,0x27724656ac504198a7904d82b80,0x40b115a919dd0629067904d82e80]),
(0xe0c0183b00e2118c52860e006c50f8,[0x225b60938146,0x20a1a50508082,0x416ad4930207,0xc763c2b009a8,0xaa225106806e,0x1c52212a7b460,0x4162c7038126],[0x41ee6b16a4a0e6188052044e41229,0x41ee6b16a4a0e61040520c5003221,0x41ee6b16a4a0c71040520c5043241]),
(0xf8001e0030c28c8a470072329c10f8,[0x8e2a9e64818d,0x223c18802cc3,0x8a4c1c5034c8,0x1ae48c855a9e0,0x1c4530ad025e6,0x8e6b0aa024cf,0x1ae2a5e350164,0x8a299ae82580,0xae23d2d62866,0x184724c153d0d],[0x41ee6b16a4a0e6290620805101211,0x3e0a494c21b5c062c283904d41889,0x41ee6b16a4a0e6290620045102109,0x41ee6b16a4a0e6290620805182a21,0x40b115a9199d0629e83904d42e01,0xcc45310d4acef2ba020805185809]),
(0xf8001830078245b058218980cf5409,[0x1646bc6c308a0,0xee51828681e9,0x1621912d600c5,0xca3c1a903848,0x1493b60370446,0x1842bc6b409a0,0x6222e006152d,0x12a80cc209da0,0x14733a084902d,0x1493c1a60b840,0x620416553089],[0xd44820e672ca07a4226b03cc122a]),
(0xf80018c006c21da25c0038330ddc20,[0x14933604380ae,0x1c66bd4762500,0x41611002be0b,0xea70cc943600,0x1463b60072089,0x4158c857b200,0x85580226b209,0xe67212a0360f,0x12a80cc7291c0,0xe3535014c1ee,0x149690e62ba00],[0x41ee6b16a4a0c71040520c5081241,0x41ee6b16a4a0c7104051905082121,0x23498e25918a695e87404c42215,0x39e942970080476b0c520c2a84145,0x39eb531b018888494e10180486144]),
(0xf8001830078245a0dc018980cf5409,[0x8c12ccd181e5,0xea7212603601,0x4322e006952c,0x8c5bc4d28cc0,0x12d008ea1b8cb,0xca3c1a943840,0x14980cc201da1,0x16c201af115c3,0xea484ce83500,0x14980cc2381a1,0x18b215af181c2,0x60115306282b,0x1496c1c711823],[0x1418212e3304379c856ac394122a,0x14181d2e330437a0856ac3901a22]),
(0xf80018c006c21ca25c0078330ddc20,[0xca4c1c723500,0x855b12d10141,0xce530ed025e8,0x2228d8b811e0,0x4158c850320f,0x856002252e0d,0x1c63bd4d02588,0x1c703d2d428c3,0x1c63b50f53009,0xe6029ee83509,0xa46340b50921],[0x404588ca640af38d0e4b443808a9,0x40437b9a1029843a12532c4dc0a29,0x18274298f1006922dcd2c02c80a89,0x14181d2e330432156f4343901829,0x41ee6b16a4a0e62906208051c2a11,0x8142d893984f1a9cd2c028c4829,0x1e16996a4a04e2906c3c05005821]),
(0xf800181806c250a25c0149806ddc20,[0x41628a46ae00,0x222c18402d43,0x4158c854b200],[]),
(0xf80019803c02a58341ac0890c71b41,[0x122515cd00d70,0x167634c57a120,0x4e1bd2d22960,0x1073056c015f0,0x496946a5ba00,0xe53258b021b0,0x4e6bd430248b,0x18742c0f285a6,0x24029ee83066,0x4a1c1a9238a0,0xeb2b50c019e9],[0x41e7335c520809505881ac4b0049a,0x40cb61daf139030142a4904480564,0x41ed71cc95310520c400ac4b01145,0x40c76ad830054f125c82904481292,0x1a0f10c0b639076942a4904481854,0x1a0303c476854b625c82904482582]),
(0xf8001830054261b05c018980cf5409,[0x12d7296238066,0x147498306810e,0x1464ba003890d,0x12d5386030562,0x401a490694cb],[]),
(0xf80018c015038181d0644e03019cf8,[0x12d72964100a1,0x16c29da3201e6,0x16c338a401daf,0x2d4b86b115ea,0x12d7100a588a1,0x1a9038ab10c8a,0x4148dcd029f0],[]),
(0xf8001e0014c28c8e4581323396401e,[0x83519ae025f0,0x41595070320f,0x836bd4e2a4c0,0x224196c01df0,0x14e019a462468,0xeb015024b02d,0x4163ceb320a0,0x64495cd029f0,0x10c0196251c2e,0x12d015443b86b,0x647192a0360f,0x223958b821e0,0x120535072416e,0x1ae03d446246b,0x1041ba0658549,0x6a43a0658489,0x672154d83121,0xe91b4255416c,0x221bd466c185,0x14868d8171cc9,0x1ab09c6543d2c,0x16d1bd4e0a585,0x1220950b1b8f0,0x127195cd0a970,0x1cc09de3419ab,0x12c72d4d40ce1,0x1003a96c489d0,0xc5b8e86894f],[0x41ee6b16a4a0e6290620805200485,0x41ed72d8951d00314831045140515,0x39ec698e84c14b290620804040525,0x41ee6b16a4a0e6290620805240585,0x41ee6b16a4a0e6290620805280605,0x41ed72d8951d05310620805200845,0x41ed72d8951d05310620805280905,0x39ed61cc942a05590620804040a15,0x41ee6b16a4a0e6014831045140a25,0x41ed72d8951d05310620805240a45,0x3e0951d0d72d80314831045141055,0x3dc84c14c698eb290620804041065,0x3e0951d0d72d85310620805281085,0x41ec5b9a83a926288241805201205,0x41ec5b9a83a926288241805241245,0x3e0a4a0ee6b166290620805241845,0x3e074254b635c5308241805241a05,0x3e0a4a0ee6b166290620805282045,0x3dc942a0d61cc5590620804042095,0x3e0a4a0ee6b1660148310451420a5,0x41eb635c742545308241805202105,0x41eb635c742545308241805242185,0x3e0951d0d72d85310620805242485,0x3e083a92c5b9a6288241805242505,0x156c41a0d49d4f710620804044185,0x1568640c96a8ee790620804044245,0xce5310d4acef814831045145805,0xca7218969d70794831045146405,0x180d4acee5310f814831045148185,0x180969d6a72190794831045148245,0x2cad49d4c41a0f710620804049805,0x2ca96a8e8640ce79062080404a405])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_5 : List (ℕ × List ℕ × List ℕ) := [
(0xf8001b0014c24c8e5181383c06701e,[0x1ae5258618164,0x834c1ca03505,0x41594c70320f,0x1ae4a96618184,0x6452510680ae,0xe662d4d08122,0x4163ceb018a8,0x223958b819e0,0x1cd03d445a46c,0xc7041824ac2a,0x14d4b8e624183,0x647212a7b600,0x1ae49163019ea,0xc75892063601,0xe6604026ae0a,0xca6a42773203,0x22018b05a0ec,0x1ab30d8171de9,0x6403d4d2a5c8,0x63b12a141c1,0x1a07258b23ce3],[0x41ee6b16a4a0e62906208052c0525,0x41ee6b16a4a0e6290620805301025,0x41ee6b16a4a0e6290620805341045,0x234b8e2590ad8314833c4d81055,0x41ee6b16a4a0e6290620805381245,0x41ee6b16a4a0e62906208053c1445,0x41ee6b16a4a0e6290620805401845,0x3e073254b615cd4082418052c1a05,0x3e073254b615cd408241805342025,0x4056ac4774069220cc53c4d820a5,0x3e073254b615cd408241805402125,0x3e073254b615cd4082418053c2225,0x3e073254b615cd408241805382425,0x1e66916a4a06209dc564050c5405,0x1e26996a4a0a408dcc3c04e45805,0x3c052254b3044d430e37404e48125,0x3c031254b204cd4158774050c8225]),
(0xf800103806c261b05c0189406ddc20,[0x226a58b00c8a,0xee521a61a5e0,0x1ae481477986b],[]),
(0xf800183806c251b0588189806ddc20,[0x20a1a507080c2,0x412ae0020d2c,0x14748cce0b510,0x8b6bc4c304a0,0x16c6bc44004ae,0x1c63bd2d42960,0x222a48b831a3,0x8c2bc4b005a8],[0x41ee6b16a4a0e62900310450c1229,0x1e66916a4a0ee2b20310450c3a01]),
(0xb0190f0180de02880c05003266701e,[0x645312802dcf,0x55c069091c2,0x18052026208e3],[]),
(0xb0190c19981e02880061360a06701e,[0x22438cc481b0,0x644954b721e0,0x64595097a9c0],[]),
(0xb0070cc1981e028203014608819cf8,[0xc46154868207,0x85819c802587,0x224ac03539e8],[0x41e07358b52507314831044ec0a89,0x41e07358b52507314831044f00aa1]),
(0xbc0100d87801e02a30707182819c20,[0xc4520a702e0c,0x410392d28d90],[0x8666aca9628e823dc1040290088b,0x41e07346241d8b524262904f008a9,0x1f041d8b73462524262904f00a89]),
(0x780219883c02a18341cc0880c69b81,[0xe55a5060320d,0x1c3511a20a5e0,0x1cd02d496082f,0x12a034c51402e,0x43728046be09,0x143111ae82420],[]),
(0xbc010f0007c18c29b191c032667000,[0x8381509081a2,0x417954b200e3,0x64695097b200,0x41814c718164,0x1c8499ac38150,0x1c63a9285c180,0x64780226160d,0x41594c702a0f,0xce429270416c,0x6403445605e8,0x832812d0bd82],[0x41ee6b16a4a0e6290620805440285,0x250c0900f50d62299c76c04e802a5,0x41ee5a9ac39928288241805440825,0x250c03c245894329da67404e808a5,0x21a21b80638530530ab23c3e80a25,0x21a20186e4c0e152c8c2bc3e80a85,0x398659c907952d50c410200dc3540,0x3da9800ae320225a98321c08c4a05,0x41cf31c6b029a1221256081a080a5,0x39b0524c562d0720c4103c074e010]),
(0xc0b0b00309260001b06275471180f8,[0xc38358b100a1,0xa43bd6c728c0,0xab6906650187,0xac3ade3500c4,0x80629e9599c5],[]),
(0xc0b0b0020926000190f235471180f8,[0xa760d6a791a0,0x8b618e5029a9,0xe550c8c02ded,0xe52280e63dab,0xe4580ae635ea],[]),
(0xf80001f03182998c462c6a531c0009,[0x854c1ca034c2,0x1cd4bcaa0102b,0x433110083165,0x10760c0113e0b,0x203120a639020,0xc52287070820,0x430196c29d04,0x103118ec82c20,0x75a5026b20f],[0x19ec51d0d5952e1047001038c1015,0x4c261143415c059da97c05141055,0xc1639424148359da97c05181815,0x19ec51d0d58d2e290100883d03015,0x1608331493b56e1048303c080c0a1,0x160c520cd5a4ee20c4103c088c221]),
(0xd0c08c00e008590b7c008151caba09,[0x1e57044332d40,0x1ee12ce418185,0x655844f03950,0x62594107914e,0x1e37080558544,0x1ac3392708088,0x65129cf82c20],[]),
(0x9e01019c333c000781ef0f0061b300,[0x1a8390d079403,0x30135c6200a3,0x418386929146,0x646c1e811c01,0xa6838eb0a182,0xc5821c068987,0x6d21c30408af],[0x60e01cc31250d6148b53c070f000]),
(0xf80001f03182998c462c6a53188009,[0x668082820185,0x8219cb05992c,0x20221cc301509,0x14e684857a4c0,0x6232e04614e8,0x66120b00102c,0xd028c0122902,0xa40246269a0e,0x167609e043523,0x145238666c029,0x89694e052e0e,0x4419cb059920,0x623c1882acc4],[0x19ec51d0d5892e2901018440c101c,0x41ec5b9a521cc01892a0a050c141c,0x2040334907946e3a98b4844a0203a,0x1eb385ac309d02912a1a0504241c,0x19ec51d0d5892e29010184408301c]),
(0xbc0100f878018c29b191c032667000,[0x837158d08130,0x4181dc531160,0x834b605601c8,0x227154b180e4,0x6481509701a1,0x223ae05501c6,0x18d411404bdc3,0x222b8eb18150,0xc7509005be01,0x16a309803bdc1,0x1884b4cf18144],[0x1c8a6344e48e0533d610200e40227,0x41ee6b16a4a0e6290620805480285,0x41ee6b16a4a0e62906208054c02a5,0x39f04a0e66b16a290620805480825,0x1c8a1398d815233040f5a00e4088d,0x41ee5a9ac399282882418054c08a5,0x39f04a0e66b16a2906208054c0a25,0x39f0399285a9ac2882418054c0a85,0x28c83960d5bc8960c410380dc1550,0x3da9800ae530643990112c08c2a05,0x39ed524c562d0720c41040074400f,0x41ee6b16a4a0e628c410105505540,0x25af53064800ae3990112c08c80a5,0x3a0d524c562d0720c4103c074e010]),
(0xf80001f03182958c462c6a631c0009,[0x1c96bcaa0102b,0x66120b061020,0xa4809201a9a6,0x1875bc680082d,0xd0284430110a,0x7030828280e4,0x401918b29db0,0x802b46271969,0xa4341ca18122,0x438110029d66,0x16d038ec209e9,0xec42c0f105a3,0x14e484857b4c0],[]),
(0xf80001f03182958c462c6a63188009,[0x103618e20ae00,0x14549030700cd,0xeb634627a080,0x4321cd00150b,0x14e48485034cf,0x1ca285a9311e0,0xd0284430110a,0x12e6bcaa0102b,0xaa241c933423,0x1452192e83422,0x80289cd82563],[0x41e7339ac58c402912a0a04e4051c,0x1eb305ac389d02912a1a0500241c]),
(0xd0c08c00e008590afc008151cb3a09,[0x1cb7948203061,0x6f714020914b,0x6b2ba0278081,0x1e50a9c302c46,0xe66a4204394c,0x16f710231140c,0x437948b03a0a,0x435c1e503944,0x1cf58d84288e1],[]),
(0xf80001f031829588c70c6a63188009,[0x7032082094e0,0xec5b4627a080,0xaa719240b600,0xaa4c1c40b4c0,0x4c3910302ccd,0x12a704857b600,0x471916c821a0,0x4334188280e4,0x4381cc441580,0x802b86668989],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_6 : List (ℕ × List ℕ × List ℕ) := [
(0xd0c08c00c048590b7c008161aaba01,[0x1ee58984180e5,0x1641bc0174182,0xa37882a7020b,0x1631148f03830,0x1632044f6b8b0,0x1640b5ec80dc0,0xc743140725ed],[]),
(0xd0c08c00c048590afc008161ab3a01,[0x1eb110a30382c,0x6b20830780ae,0x6f285cb50880,0x651296f83820,0xe93340162888],[]),
(0xd0c08c00e048550b7c008161cb3601,[0x8b7844363a00,0x164135ee80d80,0xaf1296303826,0xa21b9407c0cb,0x1874988f405cd,0xec69880725e8,0x4b1808e83da5],[0x2852d2e2b48c83c4730c28c404d,0x41ee2358b315490804838c0f0420d,0x2a6356e324a383c48390044440d]),
(0xd0c08c00c048550b7c008161ab3a01,[0x8b7844363a00,0x1c07984538d0c,0x8b10c107342f,0xec4b5e4405c6],[]),
(0xd0c08408e008590b7c008151cb3a09,[0x6b708252020f,0xc74bdac021ca,0x1ac325c700488,0xec69889401e1,0x1632804f83881,0xe66a0014b94c],[]),
(0xd0c08c00c248590b7c000161aaba01,[0x6f588242814e,0x1450082f81868,0x62590af03950,0x6b2be0170082,0x253e053a164,0x1ea0148231c61,0x20a0148142462],[0x2d8e535f041cc520c410240fc420d,0x41ee6b16a4a0e6290620805544309]),
(0xd0c08c00c248590afc000161ab3a01,[0x4b790a363a00,0x1e32844b0388a,0x24040e91b54b,0x432be0a7008b,0x1402a02683ce2,0x2a20c107a4a7],[0x41ee2a4203114d62c4838c0f8420d,0x3c0e2912881947634620ac2144249]),
(0xd0c08c00c248550b7c000161ab3a01,[0xe9305ac52080,0x8f00ce15b142,0x200129642b428,0x1276050603544,0x6f2a96203881],[0x41ee12927620c51808d5840d8420d,0x3c0e31d8d811454a0620ac2104249]),
(0xf80001f031429988c70c6a631c0409,[0xc2232030150e,0x12a285cd011f0,0x1071858b809e0,0x1af5b82961d40,0xa403a0268cc9,0xeb004436b109,0x1a9785ca580a7,0x862b86254180,0x1674302f101a3,0x1031416703026,0x1a95bcae39141,0xa96a8e172e04,0x854c1ca1b4c2,0x6221cd06150b,0x16d3b12f105c3,0x623910c82cc5,0x67584486b209,0x82299ae1a590,0x438208639581,0xeb6390278e0d],[0x41ee6b16a4a0e629062080558050c,0x31414c0af6988859c437005581052,0x2d20438503142d530643bc08c2aa0,0x1da06389051469320225bc08c6a80,0x3a0732d49435851048303c08cc0a1,0x3a0b51ccd6250520c4103c08cc221]),
(0xd0c08c20c2084d09fc0041316bae20,[0x18d70cc859d20,0xc83a5ac53860,0x18d3a50623860,0xc81b98d2a4e0,0x1a86240333a07,0x2279d6e2146a,0x1066a4071b14e],[0x1eb3998d516044a1c31042102825,0x3c0e2912881947635631042142885,0x3c0e31d8d815444a1631042143025,0x3c0e31d8d811454a1631042103085]),
(0xd30080c08c48992373000464dc01a9,[0x437a96703a06,0x1e00a0cc3ad2a,0x10c6b829215e0,0xe35be011354e],[]),
(0xd30080c08c48952373000464dc01a9,[0x1623c1e3038cd,0x109615e12014d,0xca0082f82464,0x1252314668028,0x2f0314831d2b],[]),
(0xd300801889c8d12c706005471180f8,[0x8b3c1e5038cd,0x6a341e5100e1,0xc07a46c52c44,0xca8002220d25,0xe558c8f83940],[]),
(0x4e18a6660c0c0e61860c0c0618331e,[0x149798412b80c,0x1420b8cf59409,0x1497b1c030885,0x1e5341210284c],[]),
(0xf80001f830c2cc8e45893a319e0000,[0x4141cd06140b,0x642992e08150,0x1020b0a63c00b,0x224416733005,0x224320659467,0x643154e10130,0x4142e053986c,0x224158b81c06,0x1ae5258f18164,0x480c1672b006,0x4141cd06146b,0x16c3b40f121c1],[0x2e0e31c85431aa4840313c090c0b0]),
(0xd0608e00b0082d05d490030163ade0,[0x445c1e103949,0x225be040254e,0x417906a5820e,0x2248d6e811e0],[]),
(0xd0308900e009192373020454dc05a9,[0x1857102f68106,0x18569028301e9,0xef0ad401a04e,0xe31296f83820,0x8c6a1c5019e9,0xac2392d7a0c0,0x18d7140122d06,0x625c1e703946],[]),
(0xd0308900e009191373001464dc05a9,[0xeb7044363e00,0x10523d2c53420,0xa46b90c025e6,0x167185cf00990,0x16778c0173202,0x623ad50700cf],[0x41ee6b16a4a0e62906208055c0115,0x4445a8ae6b0680193079c3446015]),
(0x333130c66018021088c25464dc01a9,[0x1256848833160,0x12442da5530c0,0x1ed3b02818122,0x1282858d011eb,0x433bdd0600cd,0xa9220cd5802a,0x125220cd02c2c],[]),
(0xc39f08063013c1788623536700000,[0x645950a324e0,0x83395e1008ca,0x64101e730505,0x83020c93adea],[]),
(0x3cc1c0c19804184320c8698c0c45a9,[0x1ab5102c01ca6,0x1a52310e5802a,0x14c335272002b,0x1ab614040990a,0x14b61c06091ed,0x1e3140e941820,0x123140ef0182e,0x147580cc0b52f,0xea32d2f6802c],[0xc22218a74260072daf5301ec1445,0xd09214c708a0072daf5301ec1845,0x35f05258b41cc520c410380cc8611,0x35075312b7c0c520c410380cc8a11]),
(0x3cc1c0c19804184320c869882c45a9,[0x18a59c0669121,0x1475982f6812c,0x18d2856a010ee,0x16d3114c01ca8,0x18d51404099cb,0x14b61c01315ed,0x1ab6048a398a0],[]),
(0x3cc1c0c19804184320c8691c0c45a9,[0x16a09d8d794c0,0x16c6982a014e4,0x18a22d26280ed,0x18d5140121dcb,0x14b69c06611e1,0x1ab6048502907,0x14b61c01315ed],[]),
(0x3cc1c0c19804184320c8598c0c45a9,[0xca3ac4f6240d,0xca3b0495bc0d,0x16d61c8a094c0,0xad2218b72820,0xea330495bc0d,0x1e3140e941820,0x6978830381c6,0x1a559028501cc,0x1ac51cab01026,0xa40214b831ae,0x434bdd038106,0x1463b44063c8b],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_7 : List (ℕ × List ℕ × List ℕ) := [
(0x30c7cc0018d063023c01b1b2ec5020,[0x22331e4380ad,0xcd3a04c50409,0x411bda7580c5,0xc76a04c50409,0x149438ed01870,0xed305491206c,0xab78c90081c2,0x412bd84580c3,0xe6689400a1ec,0x223b1e530c8d],[]),
(0x3319c018631183083066c60a01c0de,[0x832bda958107,0x6479d062818b,0x1a94314220023,0x1672c08f70cc0,0x10d4888c08c0a,0x1286888c50c01,0x834256f698ac,0xaf5806481d2a],[]),
(0x3cc1c0c19804184320a8698c0c45a9,[0xc75bd8a13520,0x18a594ed01824,0x14c3856d018a9,0xad2394c02c28,0x1ac59caa01026,0x6f140e941820,0x14c698272152b,0xad62dc02050a,0x624bdd030107,0x11070c02091e5],[0x8015b54c724a47a0d019c3c81845]),
(0x3cc1c0c19804184320a869882c45a9,[0x1e9184c700950,0x18d2856a710e0,0x1aa594ec01824,0x18a594ed21820,0xc702c62625ed,0x1e3140e901828,0xe65a84f68d2c,0x14c698272012b,0x147325ac7ac23,0x12f38c0132a02,0x6911e007b826],[0x41ee6b16a4a0e629062080560092a,0x8016354b31ca47a1d01a43cc1864]),
(0x3cc1c0c198041842a0c8691c0c45a9,[0x14b3858d018af,0x1ab61caa31020,0xca62d27201ed,0x14c3116d49ca0,0x12219dc07c186,0x1ab2a801220ec,0xc7531e96804b,0x437a510301c7,0x1863a8496808b,0x14b684c72b1e0,0x14b69c06291ec,0x850214b831ae],[0x41ee6b16a4a0e62906200456004aa,0x98d31d280054f72e051901440c2a,0x29055a58269c0f70e013101d8442a,0x14ee60d4b080cf691228200888a18]),
(0x3331c30066101b008f1866082315a9,[0xad21d2c52006,0xa46a14649c0c,0x109231e22806d,0x8c314483812d,0x1a75388601581,0x6b78830401c9,0x188489a4194c0,0xa46a9283b1e6,0xad3110c50127,0xe65388d81580,0x1a5220e64a980,0xa469d2c3200a,0x104489ac594cf,0x1a42b14641c09,0x1a5225474182c,0x856a14661de9,0x856b146480e8,0x1204156f68c2c,0x856a9093b1e6,0x856b14649c08,0x1a52214649d6c],[0x1d4b089e6641cd190a04a014418a4,0x4149694e65b04120dc803c4a03884,0x1c6013c9062906095ab7240588868]),
(0x3c73c0018f980c1836171828c5020,[0x4148cc76a1e0,0x22410e6025ed,0x41799a439500,0x1e568c9000582],[]),
(0xc1f0c6180e60f063011060a07fc00,[0x820a8a302568,0x8352c226a0a0,0x1e733590580aa,0x412ac647a540,0x83429c0125a1,0xa780de17316d],[0xdac4260072c2f518e42881f40455,0x1dcd7c0c520c4102d895200a48115]),
(0xc790d818326331830140038018cde,[0x83320e90158a,0xc429d030292b,0x64324072ad88],[]),
(0xcc70c1998278301b01041828c50f8,[0x2258cc70292d,0x2232d2752060,0xe23256142860,0x1e42a9806c0cb,0x470a548580c3,0x16a308803bda1,0x413256742860,0x19071060425e5,0x22024e672d03,0x19070c804a1e5,0xaf6c00352d84],[0x801724a47a16a3406c69c3cc0455]),
(0xcd90c61982783063011003201c0de,[0x64594c70292d,0x2241a0c039ea,0x14b30c413bda4],[]),
(0xcf10f018626633030101060a315a9,[0x16a699e238c80,0x144299eb38048,0x6d78830501cb,0xc42a16a49c40,0x1d060c01425a2,0x20e60c024a1a1,0x6f684505a980,0x864144a48167,0x19070823481e8,0xa732d2052024,0xe522d203202a,0x144588e679500,0x16a208e6795a3,0xc7201282a9cb,0xe825a160ce8,0x180825e140cae,0xe53256042824,0xa442980325e7,0x863a16a49440,0xc72816a491a8,0x70139ed62828],[0x80172e037a8a74a1ac3102ac0a86,0x1d4b2999073422191e04a014c12a2,0x9cb006037a92829dac3102ac2286,0x1ca652d9073464089e04a014c428a,0xdac42410728c7215e112c1f45282,0x5286356e828c72146078820880aa,0x3d28635cb81483104c70281c09282,0x3d8d4a1cb8144120cc70281c0c282]),
(0xf19301863260f060c05060a01cf1e,[0x646a9e659d00,0x416150970170,0x225a5c54018a,0x644196a025af,0x1a7798b0201c3,0x20c714c7081e2,0x83428e64bdab,0x128580221a984,0x16a400640a5a2,0x41595098298e,0x83521a649deb,0x224954b821cc,0x20c714c7005e2,0xac809e071d21,0xae800226b167,0xcd391c07c143,0xef3406d610a0,0x1e76c00629183,0xf02b1af08cce,0x207331af08cae],[0x41ee6b16a4a0e6290620805640045,0xdac424c7215e11400e5a81f40055,0xd096b08531c011414b73c1fc0145,0x8017258d52e063948f40c3cc0155,0xdac424c7214011414b73c1fc0445,0x9c90054b636063948f40c3cc0455,0xdac424c7214011414b73c1f80545,0x1a0f6b96c4a887404031140bc054c,0x218959cc270c8a834a103c41c0554,0xd096b08531de11400e5a81ec0845,0xd096b08531de11400e5a81e80855,0x801290e93220c6bd4e1ac1480865,0x80131d6d5320e4948f40c3c80945,0xdac424c7215e11400e5a81ec2045,0xdac424c7215e11400e5a81e82055,0x8a4004c83a60c6bd4e1ac1482065,0x8c70054c5b60e4948f40c3c82445,0x1d8d73d4b42605308032045642815,0xdac424c7215e11400e5a81d02845,0x41ee6b16a4a0e628c820045645025,0x1d8d73d4b42605308241805648005,0x3d28634e6290620b9700281f48025,0x3d28634e6290620b9700281f08045,0x18d4a0a4398620add053c1fc8085,0x412e081ac5a84733d0520c3cc80a5,0x128634e6290620add053c1fc8205,0x40204b96a6b04733d0520c3cc8225,0x11cd7c18b524c838c410140bc8283,0x128634e6290620add053c1f88285,0x112c3ac6e119105040d2bc41c82a1,0x3d28634e6290620b9700281ec9005,0x40202150649c4d6386f52c1489015,0x3d28634e6290620b9700281e89025,0x40203998a6ac4973d0520c3c89205,0x3d8d4a0a4398620b9700281ecc005,0x4085081274184d6386f52c148c015,0x3d8d4a0a4398620b9700281e8c025,0x40e6081ab6284973d0520c3c8c085,0x3d28634e6290620b9700281d0d005]),
(0x3307c30060d053020c7986088c50f8,[0x1a209d2c3200a,0x4d0a14649c0c,0x22634e640149,0x18d3102870920,0xab79070481c8,0x414b5e040d4c,0x10c4902d008c5,0xc75382d00990,0x4169d2c52006,0x1ac1192838081,0xab2412f72060,0x226a909331e7,0x226a9283b1e6,0x16f00d09510b0,0x1a63b00e12881,0x2d1214661d69,0x41481ac1a0cf,0x2d1214761969,0x16579060825c8],[0x1d4b089e6641cd0150322414408b1,0x382050c444a0ac81ccb6bc2a08831,0x1272bc90629066adc110c0588861]),
(0x3cc1c0c198041842a0a8698c0c45a9,[0xef4a84600d61,0x18b690e650045,0x1a45b105301ca,0x8d62dc550106,0x12378830381c6,0x1e3140e941820,0x16c510e62b440,0x20e4082320125,0xe93286f0082c,0xe65256c7b443,0x49180e683d8e,0x14d594e061824,0xad0394c0ac88],[0x98d31d280054f72e0520c144092a,0x801324e86354f72e0520c144442a]),
(0x3cc1c0c19804144320c8698c0c45a9,[0x16c69caa31020,0xea604cb4b5e0,0x1a45b105301ca,0x123140ef71820,0xea5bd8603521,0x14733d8b4b420,0x12378830381c6,0x14c694eb21820,0x8d2b94c12c08,0x6f140e941820,0xea331e968c2b,0x8d2816a430ce,0x8d62dc550106,0x6f4c00131d02],[0x1051ad8a3b8cf691228040888611,0xee1b16a414cf691228040888a11]),
(0xc1f0c6180e60e0e3011060a07fc00,[0x64128ab005a8,0x412280b415e3,0x4152c0f1b0a4,0x642b82968900],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_8 : List (ℕ × List ℕ × List ℕ) := [
(0xcc70c1998278203b01041828c50f8,[0x4148cc70216e,0xc74280c0a5e2,0x1e56c14402d83,0x1065302720920,0x223ad0602543,0x2a598a43b502,0x14b3048513da7,0xaf22e006b06a,0xc7500227a12b,0x1452350e5b02f],[0x41ee6b16a4a0e6290620805680291,0x41ee6b16a4a0e62906208056c02d1,0x80131ca47a18a7406b6a43c80651,0x41ee6b16a4a0e6290620805701289]),
(0xc1f0c6180e44f063011060a07fc00,[0x44195010292b,0x41224082a983,0x22195095a984,0x1d0600c83a5a5],[]),
(0xcc70f0180e41f30301041828c50f8,[0x4158cc77a920,0xe23040b42869,0x1aa22d06780e5,0x856bdd05018b,0x470ad0602543,0xc7409a00b96a,0x4101de34316a,0x261216a61c89,0x1465b42720900],[0x1d4b29990734227810322414c02a9,0x41ee6b16a4a0412900730c5700a89,0x2d4369c1073085784c84881a44289,0x402050d8b714c413d074b446880a9,0x3905080cf6916348a0a61c08881a1,0x12d30d0e7956461d411401988281,0x3c20641ab490e61286e2a047c8289,0x12d30d0e7956461d4114019082c1,0x3d45641ab49c831040e320474c281]),
(0x3cc1c0c19804144320c869882c45a9,[0x1475982f6012d,0x1a42a18b028ce,0x1e34c0c209d00,0x14761829681eb,0x16d618a43a900,0x16a604c7035e5,0x6f140e941820,0x14733d8b13429,0x434bdd030107,0x1e3140e940026,0x14733d8b4b423,0x16a618a7005a4,0x1a43218b028a2],[0x9c952d8d31ca47a0101843c81464,0x9c952d8d31ca47a0101843cc1864,0x34cc41d2572c707904102838c4328]),
(0x3cc1c0c19804144320a8698c0c45a9,[0x14761829681eb,0x16d510e603045,0x1ab3100251d0c,0x1e9184c700950,0xef4a84608d60,0x8d2a18b1280e,0x8d62dc53010a,0x14c580e623525,0x14c594e02182d,0x20e4044301125,0x850394c82da8,0x123140ef0182e,0x1e91982710150],[0x98d399280054f72e0520c148012a,0x9862a4e800470791ae5a82ac212a,0xc22218a742410729ed62c1ec412a,0x3c4129c86635cb800694281e0812a]),
(0x3067c0601cd5032001fb00f9e03300,[0x4d090cc1940a,0xa67802241dab,0xcf2a4474040b,0x1a20b14430065,0x12b440cf714e0,0x22690cc51403],[]),
(0x301fcc0007d143083066c6cb81cc00,[0x1e419c453040b,0x4d0a48c50c08,0x64794cb080e2,0x1a20b14820123,0x837984d58587,0x10d6384900546,0x1eb2c067010ca,0x1673406f710a0,0x1ac09928209c3,0x226b10922803,0x12a40022734b0],[]),
(0x3cc1c0199804504c22898838819cf8,[0x1e43212559e00,0x12f38c8551a00,0xcb69147431e0,0xea62566035e3,0x416b94c42c60,0x12733d8a2b464,0xaf4901030d07,0x16a680c7131e1,0xc752caf6248d,0xa923dd038066,0x1663b5e46150a,0x1e42a0e602570,0x16a600e6135e1,0x1ab500223b106,0x16d518403850c,0x226396d1a900,0x1e50106941e06,0x416360e50d0b,0x416b20e5a06a],[0x2189309c3541a5591e101c41c1870,0x34cc41d2272c102906f0a840c4321,0x34cc3a04920e002b96f0a840c4449,0x41eb52507314831040e634480c601]),
(0x208fcc0018d063023c01b1b2ec5020,[0x1a63a04c4840a,0x1a9538c819d80,0x223bd861b480,0x1a7305491206c,0xc76b1490a002,0x222bd84580c3,0x2231c8f600ad],[]),
(0xc790d811326323830140038600cde,[0xc32a5443ad00,0xc5180e452568],[]),
(0xc1f0c6104e60e0e3011060a07fc00,[0x241254302d05,0xed7c1462adc0,0x83489c808145,0x224a08361540,0x410308850d2f,0x4322d012a540],[0xdac4260072c2f518e42881d00645]),
(0x3cc1c0c19044184320c869882c45a9,[0x1e34c0c201d01,0x1ac504cb010e5,0x1ab2a904080cc,0x16d61c8a014c1,0x14b61c01695e6,0xea0a5ac02ccf,0x1a42adc8500cc,0x437a12601dd0,0xc02214b731ed,0x624c0cf71d00],[0xc22310e56b20072d0f5241e81464,0xdac31c8508a0072d0f5241e81864]),
(0x3cc1c0c19044184320c8691c0c45a9,[0x14d6048b398a0,0xcc2256a034ee,0x16d0b1053808a,0x14b61c01315ed,0x14b69c06611e1,0x14733dab4b022,0x624bdd038106,0x16d604853a900,0x6f11d004c026],[0x9862a4e800470791ae52c2ac142a]),
(0x3399c80033100d01c79c0306180cde,[0x1a41b12831c05,0x1283b04b1840d,0xa61a98d791c0,0xe84b04b18404,0x417816851d30,0xa650c0d7b984],[]),
(0xa39301863260f060c05060a01cc1e,[0x6433d483812d,0x644ade5401aa,0x645a5a5501e8,0x200329886bc4e],[]),
(0x28f3c0018f980c1836171828c5020,[0x41234c878125,0x4138d09019af,0x2248cc76a1e0],[0x112c3ada51b846441e102841c00ab,0x41ee6b16a4a0e6290620805740219,0x5286360a31c851804b73c20802a9,0x3c83081ac418e5129305b842080a9]),
(0xaa10c619821b3c00181c03261cc1e,[0x6433127020b0,0x8349dc530188,0x1283006451dcb,0x1a2780305a9c5,0x1e059c2550986],[]),
(0xa890c1998218fc0006071828c50f8,[0x14832e04481a7,0x8f500b05b586,0x2046b9e542980,0x1a57906082dca,0x8a5a1ed31600,0x413a583401c6],[0x3c830820b418e5129cd62442080a9,0x41ee6b16a4a0e6290620805788211]),
(0x83f0c6180e60f063011060a07fc00,[0x222bc8b00d4c,0x4322d21020aa,0x832b42b0094e],[]),
(0x8b90c61982783063011003261cc1e,[0x83494c70216e,0x6432d27520a0,0x4f6c0a052d81,0x227c00c695ca,0x226b9e502d90],[]),
(0x8f90d818325331830140038600cde,[0xc41a0e552d20,0x862a54302d07,0xa622c0a1a1a7],[]),
(0x3c61c2018c040c41a06c3c0606331e,[0x18b6a8e6200a3,0x836256a735e0,0x645bd8a03528,0x18b6988a38c05,0x646a14b031ee,0xc55256c7b420,0xa60256c11d4f],[]),
(0xe792180c3303198180c0c00618cde,[0xc41a90549c0b,0x107219e01b1a5,0x832994b3a408,0xe86b9f028186,0x14903cc412c6d],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_9 : List (ℕ × List ℕ × List ℕ) := [
(0x98c108348631808310ce69802c45a9,[0x1ec594c450101,0x1c730d6910028,0x6970830301a7,0x1e42a16c028cd,0x855358f82d00,0x1e5535840ad00,0xe6439ec10163,0x624b9b030107,0x6272130301a7,0x1c74980b18582,0xaf531a458101],[]),
(0x98c108348631808290ce69802c45a9,[0x1c74ac4600d81,0x6e11e0930028,0xe66380b43d22,0x4e38c0833209,0x69140ee69820,0xa453e0d5810c,0xaf535840ad00,0x1c9184c700970,0x18641c0f71162,0x1ec22d00514e6,0xe6725025b060,0xc71258e1a160],[0x2dc86c062510e5019e960438400d4,0x350e594ef004705244661038400d5,0x41462b523081ee2204c59c11010c5,0xa83b06983c2a3344b71003c10c6,0xa73298d83c2822c4970c28810d4,0x2dc86c062510e5019e960438020d4,0x186b3bd5041422681c462418c2892,0x4061418b414ed1b9e44a836c40d4,0x873298d83c282ac4970c28450c4]),
(0x98c108348631048310ce69802c45a9,[0x1c34c0c209d00,0x10230c8d3820e,0xee4982b18182,0x18f594c40810a,0x6e1012781828,0x434b4e603910,0xe64304e00d6f,0x8553e0d5810c],[0x1c8100d8d7c1484b96229805420aa]),
(0x98c108348471808310ce69802c45a9,[0x10270c90301a7,0xe6439ec18162,0xce3b04858c80,0xaf5358402d01,0x184598af72900,0x8f2a16c6a8c0,0x624c0ee0190d,0x1e46214532da0,0x1ec594c40a900,0xee325030304b,0xaa0be0d6008b,0x4372130301a7,0x18b790e6501c5],[0x1c8100d8d7c1484b96231405410aa,0x243a14b33983141a97940548898]),
(0x980708c491300c8a1309be008ddc20,[0x224ac8e19580,0x412312e01568,0xa472130101a1,0x41725045b0a0,0xea33e0d6006b,0x1c44404530520,0xa920a000b46e,0x410156373d28,0x22239ec4a165],[0x29c9640c459c057a1a110c37800d1,0x41ee6b16a4a0e62906208057c00d5,0x186b3bd504140d7112113018c08c9,0x41682bd4118047225cc6980c41095,0xaa3b06983ccd12dc80900381099,0xa83298d83c8b1a5c71042b810c9,0xa83298d83c8b125c708c28010d1,0x29c9640c459c057a1a110c37420d1,0x261a14b83c4929dcd23037040d1,0x883298d83cab125c708c27c5091]),
(0x98c1083486318083303e0180cc45a9,[0xee4982818182,0x1ec22d06500e5,0x855358f82d00,0x1ec598a402907,0x43040e9699ca,0xaf5048c6ad00,0x123139503b426,0x6272e0032547,0x2016a4032a9c8,0x160310626394f,0x18b010e62b9ea],[0x38ea299ed5c109104830300a011a0,0x6683dcd62caa225023840e08891,0x358a781c9820e6188a40ac20ca881]),
(0x98c1082c8631808310ce69802c45a9,[0x1c730d6910028,0x624c0ce69d00,0x18f590e62810a,0x1e42a16c6a8c0,0x6e140e941820,0x1c93844301a0b,0x6970830301a7,0x8f62900599a5,0xaa03e0d6048b,0x102190e6839ed,0x18b29c8f728c1,0x1c73012360828,0x4372130301a7,0x8f031a53290b],[0x35cf808253816c491461a057c00d4,0x312e5044f00cd05a08569c37800d5,0x2d1a14b83cc4488e563836c08d4,0x2da8390650818e3284f8240f010c5,0xa83b06983c2a6984b71005410c6,0x6b2b50983c26610477282fc10d4,0x261a14b83da4488e56383702894,0x360f30407524657204462c34840d4,0x19432002d83ce82ac497302c4a880,0x39041c1220156a09dac33c3f4a881,0x19410118d83ce82ac4970c278a884,0x19420118d83ce82ac697042bca888,0x19440058d83ce812ca970c26ca890,0x14441b0c783c0a6852b720330a8a0]),
(0x98c1083486310483301e0180cc45a9,[0x1c74980818582,0x18f598a43a900,0x1ec22d06280ea,0x8f2b1a8580ca,0x6e3844901a0b],[]),
(0x980708c491300c8c309836030ddc20,[0x414b86820185,0x22638685bd20,0xa4039b012921,0xef531a358106,0x224a08e61403,0x1aa041e729864,0x41724085b065,0x1a382140395e9,0x8570609101ab],[0x404b005e869527629c32180881185,0x41aa4a0e430c412b80b63c4945009,0x8aa83dcd62cc9410e100c0d488c4]),
(0x3ce1c2018c040c41a0683c0606331e,[0x836256a735e0,0x16c534c721403,0x83525ac7adc0,0x645bd8a43520,0xc552d2f68027,0x16a68cc521dec,0xa6505877ada9,0x18b51c8d28c06],[]),
(0x9861021c8331c081b01b04c860331e,[0xc55b82260127,0xc57302740960,0x16c39543311ee,0xc54b9e810181],[]),
(0x9e010234263c004c07046254dc01a9,[0x1c75882303209,0x18b3a42e00d42,0x14f4242b28184,0x1c31320658027,0xa443e0d500c9],[]),
(0x98c1081c86318081b09631836c5026,[0xee3258810061,0x1452358f82c60,0x41324803adae,0x418008573569,0x14f60c8542da0,0x41499a074087,0xe65b9ec10101,0x225b8a039206,0x1c74986810181,0x22498a474167,0x223012e59e04,0x41690e62a570,0x41290eb6b8d0,0xa45814f131a1,0x1a080c85485e8],[0x41ee6b16a4a0e6290620805800055,0x41ee6b16a4a0c72140110c5800455,0x39ed4a8f041982190a102c4600720,0x2c31d0268caa825cb23c3e01055,0x150b719e96c18a1040321c0801145,0x34c561e0e7ac414a0032285442415,0x10a2199103a98d4b9e102c4602700,0x1cc31156a2412e635e10204602704,0x41ee6b16a4a0e6290610085842720,0x44722d2c401a51a9e67404e04055,0x10682aa0f7052c034463ac18c4451,0x35ee6408a5952311cc10204604720,0x28e3835c562c0f321240884cc5041,0xe0c31d026808a0a5cb2bc3a05045,0x28e3835c562c0f321240884c85051,0x28035a60e7b48531d811205445121,0x4040535c562c6f3212121c4cc5141,0x1d285b5c664083794410280d48a88]),
(0x9e010234263c004c07045264bc01a9,[0x1cc128eb00d26,0x670b9b06004b,0x6e0c18732c40,0x1b01100831ca3,0x1cc5844301cc9,0x671416e0302d,0x1b011c0341824,0x16c3892e00543],[]),
(0x9861081c1330c081980734c1e03300,[0x271020430da5,0x161009251b8c4,0x8301c30789ac],[]),
(0x9e010234263c004c06246254dc01a9,[0x1c36044732e00,0x12b0284e41d84,0x26039b05146c,0x1690308f3a142,0x6e6044752e06,0x1e551904625a1,0x67139b06002b,0x1ea0048862ca6,0x20068827221c6,0x1e4429a5580c9,0x1c33c18202cc1,0x18e028e908966],[]),
(0x9e010234263c004c06245264dc01a9,[0x4e618e352e00,0x623c18e6acc0,0x1c7604434ae00,0x1cc5a4670082a,0xa44354f824c0,0x10f225a55002b,0x1c311cd06002b,0x1b03102500d02,0x20d29cc209068,0x18b0092a1bdc7],[0x414103dc96998b41c4419410c1825,0x2020bd6431d8d514694382105821]),
(0x98c108a480f1108c30178033619c20,[0x415914f2b1a0,0x85040ee1192d,0xee2980b20d89],[]),
(0x980708c491300c8a1311b80c0ddc20,[0x4148dc559100,0x41221250386c,0x36a1255404f,0xf530685b446,0x1c44c04500506],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_10 : List (ℕ × List ℕ × List ℕ) := [
(0x9e010234262c044c06246264dc01a9,[0x1ea0b10901566,0x6e3b201580c2,0x18e59d4918022,0x8f2b52802966,0x1ea414040acc9,0x1494056f01185,0x12f4056a29180],[]),
(0x98c1082c8631808310d668030c45a9,[0x12e3844359a00,0x1c8184c700990,0xee30d8810029,0xc7125e01a16e,0x40490e66b9f0,0x1b00a1230144a],[]),
(0x9e010234247c004c07046254dc01a9,[0x1ea404855a4c0,0x4371cd0581ac,0xa44354f824c0,0x169028ee4098f,0x433c18e02ccd,0x1c23a60060c8b,0x1b0080a638c88,0x60b54f1b090,0x1b00806732045,0x18b3812e08943,0x95116e2b048],[0x41aa4ad88390a3104ce03c4905402,0x41ee6b16a4a0e6290620805888225,0x1d0d5906c704a013cca8240f88231]),
(0x9e01021c253c004c070432747a00f8,[0x14f4246b20185,0xc3680227c185,0xa82354f82460,0x228386603587,0x1b001066388a8,0xaf2354802466,0x14f28d2831160,0x8042607535cf,0xaf43544024c3,0x12a0218b2b9e4,0xb61d4913901],[0x186b3844a7808c8352e41418c0235,0x38cd820ef291231040a5b03105101,0x21270148f588c11b1aa8381fc8225,0x86d8292f720c7231610141008234]),
(0x9e010234247c004887046264dc05a9,[0x1e8504855a5a0,0x8a4b0af720c0,0x1050be0d4808a,0x14f4b0a4020cb,0x1670244c40dc1,0x1cc1196321d40,0x12b50580438ef,0x670416e6b041,0x1e451406431a9,0x433b9b0600cb,0x1c21c18732c80,0x47239b062069,0x12f4116a28580,0x101480af3a9ab,0x28494e07ae0a,0x1095a84e09c8f,0x10f2a40153564],[0x312e5180219c24441a57ac35821c8,0x144a024e11910e341ab7b0318818a,0x2438d8852dae140c97940388198,0x3967321ea63470214410243f481c8,0x2438d8852dae140c979403c8298,0x23331474256e140ad79027ca188,0x23331474256e140ad790284a288]),
(0x8839081c94303089b010f60c667000,[0x225948303927,0x41724d0201a3,0x83494080b9e2,0x6470509130ab,0x2900883815cd],[]),
(0x9e010234263c004c0624661c2c19a9,[0xee60cc11020b,0x671418e02c2d,0x12b1390061143,0x857a0cd50209,0x12b600437b90a,0xe370830601ab,0xaf519040a5a0,0x854354f824c0,0x1c760cc15aa02,0x1e5519040a5ac,0x16943c4020d8a,0x18e59d40124c3,0x10403e0d588aa,0x62039b0620e9,0xf51026431ab,0xe60cc14aa02,0x1050be0d50c89,0xc7139b05902c,0x43580ee43209,0x884bc402adaa,0x1a7604437ae06,0x14581924721e1],[0x31ae7a430010e3114cb4285840550,0x186229c240398f5a5a85404600554,0x1443310270216a6352e7c04600558,0x41ee6b16a4a0e62906208058c1460,0x150b7298678c404902d81c0c01462,0x2480cec5a92513dc64344741468,0x408103dc369c4b525862a01181862,0x4081035837984e4a16a29c0c01c60,0x350e58e072a44079026628380242a,0x41ee69ccc59128500221945802468,0x292d7a02e0118558c473404602550,0x35cf8316730943484044145804115,0x2dc869ca3819ec104890283804185,0x3da95382801d66608642c04604550,0xc01408c45b12d53dc78145805444,0x21ee298ea5b130104830344745460,0x308101a0929c4b7a1c36a83805c04,0x35cf8292c588a138c8830058c8111,0x408103163398484b9ea2b44748115,0x3968299ea635301048301c0c08191,0x2d8929da673d50104830201188291,0x2480ded6292512d0671c0c08311,0x15cf4296638c404902c834474a111,0x20201916231d504b9ec694580a118,0x24624a680ded139075a8380a308]),
(0x9e010234263c00488704661c0c19a9,[0x14f42c8909580,0x1ea2190562420,0xa44354f024d0,0x1c312e0760029,0xe312e087342c,0x6012e086342e,0x1c71b200104cb,0xaf2190a0242d,0x20d020e111864,0x18b70d49381e2],[0x2dc869ca3819ec104890283904485,0x41ee6b16a4a0e6290620805905804,0x1d0500d2173cd01314d5900f88291]),
(0x9e010234261c04488704660c0c19a9,[0x1ea404855a4c0,0x854354f824c0,0x1cb624e30082a,0x6e3858b80920,0x207192a3acb0],[]),
(0x9e010234247c004c0704661c0c19a9,[0x14f404855a4c0,0xaf2190a0242d,0x1c21a60059c8c,0x10f2a80123569,0x1cc59d401a4c2,0x2d820c501de3,0xc10354f830a7,0x20d0810329c46,0xa808deb8292d,0x8043e0d488aa,0x1205218b2b864,0x4371d2c82da0,0x16c4b9ea10403],[0x3522098e8701f0615635101b01485,0x2dc869ca3819ec104890283944485,0x41ee6b16a4a0e6104a400c5945802,0xc8601d2173d101314d5940fc8291]),
(0x9e01009c232c40460784360c0e0c1e,[0x224b9055820c,0x647992a6a0a0,0x1c261ca10260b,0x414a1c50320b,0x227156c01d30],[]),
(0x98c108348623810c13181780c315a9,[0x1815b9e748103,0xc743dcc20165,0x12174163431a0,0x12312e0d6002e,0x1631358953820,0xef315882002a,0x8551a007b507,0x18e5840918907,0x1c160d0059e09,0xef2982850184,0x6974161031a2],[0x1a22846b330e9428907b831c0455,0x18eb72983225e8105a50403f00645,0x41ee6b16a4a0e629062080598204c]),
(0x9e0102a420dc10438465860c01e0f8,[0xab48d8e410e0,0x417990a0246d,0x37192a82c47,0xa4639a74820b],[0x186101d0c52c4e7a48d2c02840195,0x41ee6b16a4a0e610c052045900911,0x41ee6b16a4a0e6290620805942109]),
(0x98c108348623810893180780c315a9,[0x14f38485599a0,0xaa234ef81820,0x12372e01601a2,0x1e62314701568,0x300254d4146e,0x14d8102510de0,0xc743dcc28164,0x1c04a16c088d0,0xe67b00b229c8,0x6912e0d6002e],[]),
(0x9c09021c253c004c0704364c0c0cf8,[0x415a1c91b200,0x224a18b83860,0x1e551904625a3,0x2b11c0e42583],[]),
(0x98c1081c8523810c13083d40019cf8,[0x14f38c85599a0,0xe87b086195c0,0x16c700223a466,0xc779160429c5],[]),
(0x98190a8480e23109906e08f207fc00,[0x6413caa00568,0x4a28483801ed,0x4a0be0d21403,0x1c734169030a8,0xb4958e5188d],[]),
(0x98c108348463810c13180780c315a9,[0x1e73156a20028,0xe87b086015c1,0xe8330af71020,0x6b4882d7014c,0x625b94063609,0x1457902d38206,0x691358b03830],[0x41ee6b16a4a0c729043004598024c,0x18eb729802a5e8189a40c03d40645]),
(0x98c1083426318083303e0180cc45a9,[0x18f22d06500e5,0x141041e51b1ae,0x69139b030027,0x6e140e951820,0x204258783dcd,0xe6725801ad02,0x855358f82d00,0x1e52290d5802c,0xe93306e4082f],[0x29c961a057b44120ce802c37c4604,0x29c961a057b44120ce802c3744605,0x41ee6b16a4a0e62906208059c5024,0x2da500dcf64101224ca3880d88a11]),
(0x980708a498220d221c1806330c50f8,[0x4150de759900,0x1e23314141d60,0x381dc85244d,0x14f309a039161,0xe4b0685c044,0x1252416e0306d],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_11 : List (ℕ × List ℕ × List ℕ) := [
(0x98c1083426310483301e0180cc45a9,[0x1c311d4b48026,0x1c34844781960,0x1677182c181e2,0x18f594c40810a],[]),
(0x980708c431300c8c1289be000ddc20,[0x412b90048d84,0x6f431a710141,0x1cb0308252426,0x1e760cca42da1,0x1b04186721540,0x222b08e1a568,0xc052da7641ee,0x4100dc9790a8,0x1b01a50501c8a,0x1202416e68545,0x12470605101ab],[0x1d0d5b1cf540833144102410888c4]),
(0x980708c431300c8a1309be000ddc20,[0x41221250386c,0x4148c855b900,0x4172ca961060,0xa3416e3b12d,0x20d3a504198aa,0x1a3821402a5e7],[0x19f068ca4431423b96102434800d5,0x41682a9e74b84120c0c6980d01095,0x29b07a0e520d861040972c42040c5,0x20b090c7635451a5027b82085085]),
(0x9861081ca030c0819817080181b31e,[0x95b8c121443,0xe0339ec4a085,0x220416e51928],[]),
(0x98c108a420f1108c301e0033019cf8,[0xae22d270186a,0x6c588e053901,0x227a14c02c6d,0xc7039ec22169,0xa971a0020da7],[0x41ee6b16a4a0e610c0520459c0431]),
(0x980708c4a0300c8a1311780c0ddc20,[0x12e1c04538480,0x8e02441330b0,0x224940322d0e],[]),
(0x98c1081ca0311081907638430c50f8,[0x16c239e532860,0x2271e0330109,0xe498a414187,0x41335c941e00,0x850356f4b150],[]),
(0x98190b04a02070b01a16c90061cc1e,[0x832b9ec02167,0x646390503ceb,0x643b90548186,0x2252cac03dcd],[]),
(0x98c1081ca131808190f638430c50f8,[0x1c649c8b08182,0x1a3820aa101e1,0x1ea60c8542da0,0xce3a58b08082,0x41434e081923,0x1642b12e500cf,0xaa2358f82c60,0x6801da27c02c,0x6d441ea100a1,0xc7021226382f,0x18f52d0720cc5,0x413b8604a206,0x1642b9ec828c9,0x16c798a4029c7,0x1b0024622a024,0x12e010e680965,0x22499a074107,0x4180d206b8e8,0x18b239e5028e6,0x1ea2b5841ad00,0x1444358f818a1,0x1653b9ec48c81,0x29708b0311a7,0x16f490e668585,0x20a60c850b9a8],[0x41ee6b0e2491661a0a10285840603,0x1cc31156c221c953da10404600607,0x10a21998b3b90d7a9210404600623,0x41ee6b16a4a0e6290620805a40a09,0x116d73d4c804670184542457c0a29,0x186b3a9f0224226818e4141840a89,0x44a72503619643c00d2bc35810a9,0x109798ae591423b42c1c04cc1229,0x21496bd6c71c83314410404601603,0x258d73d4b81100088673145a01621,0x312e508680acc081c8d2bc3582055,0x2ccf4a1c50288169c4c1c04cc2415,0x39ed4a98b410e2298610404602603,0x41ee6b16a4a083104073145a02605,0x2ccf4b9050288169c4c1c04dc2815,0x10e20b4ae50169419ec1c04cc2a05,0x4071194c1920d5bdc542457c2a09,0x41ee6b16a4a0e6290620045a44411,0x41ee6ad8a20c22300e542457c4415,0x114758e0f3052c0344e4141844451,0x40c1360f490c750d6e4141844511,0x29074b08e59a021bca10341004550,0x1c9798a8591423b42c1c04dc5029,0x2e0021c683302e4894d2bc3585121,0xcc23818a0c08e7ada542457c5411,0x29a111dc522c0f3212c1c04cc5421,0x25a2601f00988b1a8ee4141848a09,0x2d893a1c4540c578c410341008a88,0x18e4041035858a125cd2bc358a805]),
(0x98190b04243030b01a15c80061cc1e,[0x83498a75810e,0x833b0ce2a568,0x4152e0e6012f,0x414b9b059540],[0x41ee6b16a4a0e6290620805a00115]),
(0x980708c4a1300c8a1311b80c0ddc20,[0x222312e41560,0x414ac8e19580,0x1473356f83060,0x414b9eb28d84],[0x2ccf4b905028ed60e040884dc0545,0x38ec299e96c0831040a5a00b41115,0x2a7212220e076b0cb2bc3c41145]),
(0x98190b04243030a81c15c80061cc1e,[0x644acce29d80,0x8372ce9018ac,0x642a1277acc0],[]),
(0x98c1082ca031808310d668030c45a9,[0xce49c8b10183,0x1c93ac4600c81,0x4970c10311a7],[]),
(0x98c1083ca0311081907638030c50f8,[0x1c910cc780161,0x4170cc782500,0x12e80c8510161],[]),
(0x980708a4a0300d305091883c0c50f8,[0x470b9e61a960,0x89714d0601ab,0x473394103c6b],[]),
(0x98c1009ca03140819076390186701e,[0x645a54f731a0,0x83629c55820f,0x837a58b029cd,0x835b00f72545],[]),
(0x98c1089ca02140819276380186701e,[0x12e2889008c07,0x834b4b05b940,0x6462cae5012f,0x64835c90156a],[]),
(0x9e0102340e3c004c07046254dc01a9,[0x18b3a42e00d42,0x1e5229a648028,0x1c7608234ae00,0x14f414014acc4,0x1cb49d481002c,0x16e6052a18107],[0x392c3296878db00888029c39814c1,0x10222b068035278296e7981fc44c1]),
(0x9e0102340e3c004c07046254d881a9,[0x1cb628e908900,0x1e5229a648028,0x14f40485024cb,0x1cb61d4910103,0x16e3b10918142,0x623b1a0740cb,0x1ea094064308b,0x1e550488325a0,0x471b9b06100b,0xe20418e2246d,0xe27260058c8c,0x1ea4918042cc5],[0x28eb190a670050625e16a019c1405,0x28eb190a670050625e16a01901485,0x41ee6b16a4a0e6290620805a85402,0x625a02d7254723d868140d88291]),
(0x9e0102340e3c004c07045264bc01a9,[0x16e128ec00d28,0x1c758c0162602,0x1cb61d4248101,0x16c3b80208d49,0xee60c015a602,0x16c081c748c4f,0xe270d10601ab,0x1697310a081e7],[]),
(0x9e0102340e3c004c06246264dc01a9,[0x857a0cd4820a,0x1495b10f71020,0x62039b0598ec,0x20639ea49907,0x1ea49025020cb,0x1e5524c4081a8,0x1c71ac281412c,0x29428ee7c185],[0x41e72a5a67310b100640a81148291]),
(0x9e0102340e3c004c06246264d881a9,[0x12a4056f71180,0x1e942c2a21580,0x1ea490205b0c8,0x282a6007b5ca,0x2a4bc0c438c5,0x1e5519040a5ac,0x14f4940442cc1],[]),
(0x9e0102340e3c004c06246264bc01a9,[0x1ea48485620c0,0x12a43dcb20185,0x14f2a40141984,0x620418e6ace6,0x857b54802606,0x168039ea39122,0x14f2b08932161,0x104781a55a60a,0x1695218e200ef,0x14f491802acc8],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_12 : List (ℕ × List ℕ × List ℕ) := [
(0x9e0102340e3c004c06246264b881a9,[0x10722e024b5c0,0x1ea48485620c0,0xaf51904025a1,0x12a5bdcc40024,0x1671218e00d24,0x16e3b10910143,0xa44354f824c0,0x1b030c82014e1,0x1e5229a648028],[0x150322a0c49c0b719ed08818c068a,0x1c813360562542721e01ac1a0448a,0x4087005e35a8ce6b12828808c8198,0x40e4031693094170caf434440828a,0x1587719eb50c20691228200808298]),
(0x9e0102340e3c004c06246254dc01a9,[0x1e551904025a1,0x1052354f82420,0x16e61d4910103,0xc10354f830a3,0xee0083062069,0x1e550488625a6,0x1e52354802426,0xee1a18b08930,0x623b1a05c0ce,0x12a7a18b281c4,0xcd8102500de2],[0x275a1ac7192513d4480c1188291]),
(0x9e0102340e3c004c06245264dc01a9,[0x1e54102d480ca,0xee604434ae00,0xa44354f824c0,0x1ea491802acc8,0x43039b0598ec,0x1b03102028d02,0x8f520c5581a9,0x12b5218e780e4,0x1a681404089e3,0xe31418e02c2d,0x1e5220cd4802a],[0x396101dea190506b1282980808191]),
(0x9e0102340e3c004c06245264bc01a9,[0xee6044302e09,0x10a2244b281cf,0x14f201692a186,0xee5a46c40820,0x1e5225a04182a,0x1cb11d4860123,0x40199cc6ad50,0x4409ea6a4d0,0x4e3b1001c14b,0x10a491cb2804f,0x16a4b88803c4c,0x1497aca8611c0],[0x150322a0c49c0b719ed10418c04ca]),
(0x98390b04243030b01c15c80061cc1e,[0x83595c9780ec,0x83395c941960,0x83395c94196c,0x18b78083095ca],[]),
(0x9981005c4c3301182610bc01662f06,[0x412256c8380d,0x22239b06240b,0x412418e6ac09,0x820b2095b40e,0x1a54c1e608142,0x1483accf0146e,0x1ea320032b567,0x412018b6b8e9,0x412020d5a4ae],[]),
(0x9e0102340e3c004887046254dc01a9,[0x1e451905625a0,0x1c75844343200,0x67139b06002b,0x1052354f82420,0x1c712e0360029,0x1e8514014ada4,0x20d09cc041443,0x1e42a4c04358a,0x16e61d4918102],[0x2dc969c408182c291e81a83c844c1,0x1d250054373cd0235885880e08291]),
(0x9e01021c0e3c004a070432747a00f8,[0x1ea219050246c,0x10f50c855a5a0,0x1052354f82460,0x413c16e6b060,0x1cb0310a38d22,0x1a3341e508102,0x22818e06b983,0x1e52354832460,0x1a680c85081e2,0x1cb61d4910101],[0x1d0a1152373db0231610181008294]),
(0x9e0102340e38044c07046254dc01a9,[0x2e3a18b00d50,0x1e551924021a1,0x1cb4a1870082a,0x18e3a42b10d40,0x14f404855a4c0,0x1676380110d09],[]),
(0x9e0102340e2c044c06246264dc01a9,[0x1ea0b10901566,0x8f435455a4c0,0x121428ee2818f,0x1cc5a4670082a],[]),
(0x9819011c70303160321230c47830de,[0xc20b9b05a40c,0x647b14b29dc0,0x1ea220072ada3,0x460a56c6b810,0x22339306340b],[]),
(0x9e0102340c7c004c07046254dc01a9,[0x14f404855a4c0,0x1e5220cd4802a,0x16e61d4910103,0x16e3b10918142,0x4e3a60060c8b,0x60b54f1b090,0x1ea2a00121969,0x1e54048a024cd,0x1e15190502dac,0x1484acaf71020,0x18b3b82048d42],[0x3522098e870170615e35101b414c1,0x106c284486814971deb8184444485,0x30c76a4408382b291e81a83cc44c1,0x41ee6b16a4a0e6290620805b45402,0x2d8939068704a013cca8340f88291]),
(0x9e0102340c7c004c07045264dc01a9,[0x12f4282b28184,0x1cb61d4918102,0xa47a0cd50209,0x1c75806243209,0x620416e330ed,0x18b3a44e08d40,0x12a42c0e79185,0x20d3102518102,0x20d300a418901,0x40818e36b984],[0x18eb72988781b0188a40a434c14c1,0x41ee6b16a4a0e6290620805ac5402,0xa87260a590416b06733c3d45481,0x2f2a0cc52cee1352480c0b48191]),
(0x9e0102340c7c004c07045264bc01a9,[0xeb6244e08d00,0x148239e911560,0x1cb3a44c00d48,0x1e5224c04342a,0x18b3b9e910543,0x62039b0618eb,0x1b03144408d00,0x20d018e328444,0x1b0120c4380a3,0x433ada8741ec,0x16e6092a18107],[0x18eb72988781b0188a40a435c14c2,0x41ee6b16a4a0e6290620805b05480,0x216a7a5a5230c3104ee04051c5482]),
(0x9e0102340c7c004c06246264bc01a9,[0x14f48485020cc,0x104500af725ab,0x16e61d4918102,0xaf51904025a1,0x20d0206720445,0x10b2244e780ea,0x21b8d05b48c,0x1ea284893200c,0xe21c16e6b100,0x16e49c880284c],[0x21ac306032914b709e03a4150448a,0xc4b011c13a5067a8ac6c02045488,0x4086005e35a8ee6b1282880888198,0xc8f31d0c52d2e2b4410403c8a288]),
(0x9e01022c0e3c004c06246264dc01a9,[0x10952c2e780e4,0x12a7a18b201c5,0x671418e6ac20,0x1c76044302e09,0x2e3812c80d48,0x14f2012b32185,0x43039b0618eb,0xa00b528829e6,0x80425a5541eb,0x857a0cd4820a,0x12a2b88863d61,0x12b5218e200ef],[0x390d82d4f48460118872b00601191,0x6671deb531056912280408c8191,0x6671deb53105691228040808291]),
(0x9e0102a408fc004184e583869180f8,[0x1c72218b01530,0x1cc3ac6920145,0x414354f824c0,0xa4039b0598ec,0x41329a30412f,0x415190f1a5b0,0x18b024a7791ca,0x1490310f1896e,0x1b001cc3208a8,0x12a43dcb10181,0x12a08de27200c],[]),
(0x9e01022c0e3c004c06246264bc01a9,[0x1047944d4820a,0x1c71418342c20,0x1e4520c5481ab,0xee6244b08d00,0x882be0d4804a,0x401b1a6741eb,0xa47a0cd4820a,0x104794096ad42,0x18e58d203a822,0x14f4958022cc8],[0x1c813360562542721e058c1a004ca,0x21ac306032914b709e049c150248a,0x9800b6063a46b721ea29018c44c2]),
(0x33313cc61818030000e07070effc00,[0x432858d201ee,0x12b520ae39006],[]),
(0x9e0102a408f81041846583471180f8,[0x16e3b10928144,0x22520c34820f,0x1cb4a18751060,0x1c35a0a753200,0x1e95218b11001],[]),
(0x9e0102a408ec104184e583871180f8,[0x103480223aa0e,0x12a7a18b101c1,0xee62c6901504,0x1020a5a01c1ea,0x6a48980438c1,0x417a0cd4820a,0x1cc3a40359544,0x802996c839ed,0x1c33a4082c14c,0x149405c378182,0x14942c0f0898e],[0x41ee6b16a4a0e6188052045a80149,0x41ee6b16a4a0e6188052045b42109,0x41ee6b16a4a0e6188052045ac2209]),
(0x9c0302340e3c004c07046254dc01a9,[0xaf429a1480c4,0x1cb4a1870082a,0xaf50488025a6,0x1617310a181e7,0x1cb6242700d02,0x1c74c16243060],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_13 : List (ℕ × List ℕ × List ℕ) := [
(0x9a0302340e3c004c07045264bc01a9,[0x16e11d481812c,0xee6244b00d01,0x85441ea024cd,0x1cb61d4248101,0x14441450480cf,0x857b54802606,0x4e3b2001a14b,0x16e4a8ec00448,0x12b61d4073d01],[]),
(0x83e1206440d3c319a01cc00061b31e,[0xa65a90e11c01,0xa67850911c0a,0xe87158359126,0x1075988070d25],[]),
(0x83e12064c013c319a00cc03061b31e,[0xa65890e09c0a,0x1e62a90911c01,0x107710cb1940c,0x1072b9e65a403],[]),
(0x8f01c00019c61c3c0ce6778f0001f8,[0x430a4ef4180c,0x430c12c3a006,0x1a5238f05980a],[]),
(0xa18101c7c0001c7c1f0c7c70001df8,[0x620b10f81c0b,0xc5234e84b80a,0x853360a38128],[]),
(0x81e148050327c101b873c001860cde,[0x107708c90b00a,0xc5624643ac08,0xa6625643806e,0x223a92e7a200,0x1071012e504cf],[]),
(0x1f8107c7c0031c1c07007070001df8,[0x436040f42e07,0x1676052812883,0xc5234ea02130,0x435850061dcf],[]),
(0x98078181f03c007801833331e7b300,[0x1841894f72401,0x1a62b91011c01,0x837b1a2505c9,0x41710cd1940c,0x1ea4b10b21c03,0xe802e067b4aa,0x14903d0724163,0x836094f72401,0xa6684e01216e],[]),
(0x83191086180e33c00b80360a01cc1e,[0x412c12e6816c,0x64429e6480ee,0x10e4ac8a08c02,0x4172c10495a8,0x1287284b18404],[]),
(0x83071026180e0fc008e186088c50f8,[0x41429e6480ee,0x12e42c4a28404,0x411a987480ce,0x1c94144058464,0x12870564115ea,0xa402d8d741e9],[]),
(0x801f108660087f06226606cb81cc00,[0x1c419c453040b,0x1c41a8cb29c01,0x41515092018e,0xc77ad8d20203,0x83715670980a,0x10c4be0d100c1,0xcb3be001b90d],[0x41ee6b16a4a0e628c410105b85540]),
(0x9f01003e18181c0c0f07867ce001f8,[0x430c16e32807,0xad21d2f32010,0x856bce64c008,0x620a8ec7180b,0x856a60079dc8],[]),
(0x43190c181807b0ae3c75300200401e,[0x8339509019cf,0x64438e9018aa,0x6433d27020aa],[]),
(0x4319cc001818320e3c15003261cc1e,[0x83494c7721e0,0x83438e9518a0,0x8339509019cf,0x22828ab63dc0],[0x41ee6b16a4a0e6290620805bc00c5,0x41ee6b16a4a0e628c820045bc0125]),
(0x6066619bc03c00601803c3c79e001e,[0x4103566730a8,0x1493c02b78988,0x1074bc2d809ca,0x64039866acaf,0x1ae088c538c08],[]),
(0x43180f199807b0ae3071300200401e,[0x4139509819c0,0x41438e9018ac,0x413312881dc0],[]),
(0x73000f6018d8320e3c15003260401e,[0x6439509819c0,0x643292881dc0,0x412bced8018b,0x64428e60260e],[]),
(0x218e87c7c000006398ef8f80001df8,[0x620bd0e51c09,0xa6239903ac08,0x853218d3ac0e],[]),
(0x218f07c7000c006398ef8f80001df8,[0xc52218d72c07,0x620a90e79c09,0x430bdca68127],[]),
(0x600f07c3c00f006398e38380001df8,[0x43504e8481cf,0xa62398d42c07,0x16c040c55348f],[]),
(0x606661e3c03c00601803c3c679801e,[0x1cd2904638403,0x16c3002219544,0xc56886b71181,0x1cd200e830de5,0x22301ae595ec,0x83301ae5950c,0xc5185cd5904c,0x1ae3006409502,0x41031a6538a9,0x2203cce495aa,0x64040cc41567],[0x41cb5250730c410148d63c070c030]),
(0x780098180cc031e078030301e7b300,[0x411912a5c00c,0xc53b5e80c00b,0x4160166234a3,0x400b4c553169],[]),
(0xa330403e01d9830c30180070effc00,[0x430ac8553410,0x1ee2a9245a0c0,0x430c08b0154c],[]),
(0x5818e064c00300118262f1f5efc000,[0x83139a628161,0x41214cd00e0e,0x83139a530580,0x2269483819c0,0x22218ad70e00],[0x10610358931d0a28a0b7b85bc0185,0xc800b587424ca28a0b7b85bc0245]),
(0x101e58623c2f020006633331e7b300,[0x14958d072418e,0x647054912d8d,0x22694833398f,0x837354b0a402,0x64709406a581,0x226b8cf21403,0x1078012a2ad86,0xc57802243587,0xa67b51009c02,0x22690c01958e,0x12a5910019d8e,0x107824c553d8b],[0x41ee6858b52507314831005c4f400]),
(0x10c6701a633070003c15003266701e,[0x413b1a62b940,0x644320953ca0,0xcd3bc2e48808,0xc76bc4e48408,0x1097c0ed19804,0xed3392f12001],[0x41ee6b16a4a0e6290620805c05005]),
(0x50c1700063307001bc15003266701e,[0x1e94349038c06,0x838154b4818f,0x413b8056bd66,0x128798833c18d],[]),
(0x13064b838331c000307430c9803fc0,[0x647a84d58410,0x226a08f70c09,0xe0131c9204c3,0x4d7840e1a124,0x18702c4430465,0x8f68c1012961,0xa6601674260a],[0x41ee6b0831040b525073145c01015,0x41ee6b0831040b2a1263a85c04015])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_14 : List (ℕ × List ℕ × List ℕ) := [
(0x7e6198f0fc0c661983c3c6180000,[0x415016c3a4c8,0x646b90f31c05,0x1077b55022403,0x1493c02b4098f,0x83334402850e],[0x41ee6ad4941cc520c410305c400cf]),
(0x508743818331c0c0307430c9803fc0,[0x8f1b57008142,0x1a20bdc818124,0x1af1c0292090a,0x1ed0a06a49202,0x227b528201c3,0x836be0a10161,0x416b86041189,0x647ac20508f0,0xe062c2428866,0x8f1b60a12c01,0x2d1386c490a8,0x2f11d091b4a4],[0x41ee6b16a4a0e6290620805c81015,0x41ee6b16a4a0e600c811145c84015,0x30300390d7a92521cc312c4647400,0x246a1356e7c18521cc10204647500,0x406b1314f725a5204073204647600]),
(0x281e10f898c941c66200063a667000,[0x1620b08d30c07,0x646a04b70409,0x2219dab51185,0x22514c718184,0x642a9c910101,0x83485cd52165,0x22229a302cc5,0x2b1306d311c7,0x1611306d391e6],[0x41ee2b48c5a92838c410185cc5540]),
(0x299806780fc0cde1e063c3c6180000,[0x1076b88b48c0a,0x64395ab12181,0x22200a640e07,0x10712860091a9,0x1a74388b48d8a,0x1a742d4e1a5e4,0xe80b883489aa,0x640ace8309a5,0x149722006bc47,0x1641b0ed32005,0xc5612001bc4b],[]),
(0x5181980104030d8184a4cb01982b88,[0x441bd2703970,0x4770483425e0,0x837240d13207,0x160835e44898a],[]),
(0x5181980104530b810484cb01982783,[0x1243ac620ba00,0x833b12e789a0,0x50025e35988a,0x1612a9e881c09,0x834b4ee80980,0x2b01e094288f],[]),
(0x518198010043098104c4cb01982149,[0xc573048029ed,0x1b05942a024c4,0x18f0996801ca3,0xa613dc882980],[]),
(0x5183980904130b810484cb01982f82,[0x824ac670b9e0,0x8238d6970600,0x1c10208c134ea],[]),
(0x518198090403098184c4cb01982712,[0x305a4aa03444,0x2a489b072ca0,0x10309aa79523,0x2a5953043440],[]),
(0x51859811045307808484cb01982715,[0x64041cd0b12f,0x2b01ca84a9e4,0xc50350c83c4a,0x4e0314d424c7,0x8303dc782581,0x1450082b6c106,0x2b01caf4c104,0xa80082b63d46,0xd6188313a05,0x18e00c46221a7,0x8301e097342c,0x2006a86929026,0xa42dc209925,0xf61ca821823,0x2b0410f49caa,0xa6b8a614109,0x95343072c82,0x100638a613d47,0xe07088940d6c,0x643a40163e0e,0x8349e01701ed,0xf2983042c6c,0x102bda60a86b,0xe68869510e6,0x16183d24280ea,0x742dc20b12f,0x1617c00429d28,0xc06b205129ee,0x8303d303b42c,0xc0635e51220e,0x16179e0428128,0x161829e029109,0x30024ab1bd44,0x1e008cb022cc7,0x1a0128a64b20e,0x1207088750d6d,0x833a58e081af,0x922dc708c50,0x833b809605af,0x1e15820441c65,0x1803204e7b4e5,0x13a50b23d43,0x834b80768590,0x405212e2b4e6,0x2428ee2b126],[0x41ee6b16a4a0e6290620805d00285,0x41ee6b16a4a0e6290620805d402a5,0x41ee6b16a4a0e6290620805d802c5,0x3e0e635683a926290620805d80385,0x41ee6b16a4a0e6290620805e40a09,0x41ee6b16a4a0e6290620805ec0c4a,0x3e0e635683a926290620805e41089,0x3e0e635683a926290620805ec150a,0x24e55206d831e2705662005d01c08,0x24e55206d831e2705662005d41c0a,0x29036b16981dee114c40805e02019,0x41ee6b16a4a0e6290620805f422c4,0x3e0e635683a926290620805f42384,0x24e55206d831e2705662005ec40a5,0x24e55206d831e2705662005d85c08,0x24e55206d831e2705662005f45c10,0x1d254286c7b602705662005ec8225,0x1d254286c7b602705662005d89c08,0x1d254286c7b602705662005f49c10]),
(0x51859811041307808484cb01982b45,[0x640bdc702590,0x1c43b123105a0,0x1240b9603c043,0x893ac6103a02,0x871b12e0044f,0x1241b4ee80440],[0x41ee6b16a4a0e6290620805dc0154,0x290449ccd831e2705630145dc2019]),
(0x51859811045307808484cb01982b0d,[0x14502cd043422,0x64034ec4bdd0,0x20103d4b324a3,0x1cd025831188a,0x6638a81bd4d,0x1e03ac640b208,0x160490303a9e2,0x1001298e29ccb,0x18079cc8215c3,0x259d48495c4,0x1a08288930dc5,0x952dc20b490,0xe04316f70482,0x6033dac0b890,0xa603d504342c,0xa8029e61302b,0x801356971e0c,0x4609e770d6d,0xd3298e80c45,0x60825e1218ed,0x6079e0161924,0x1048483535eb,0x2f0220638cab,0x16103d50424a7,0xb3bd2408a08,0x140121ae2a4cb,0xa6b8a614109,0x180438a63bda2,0x1cc00c473208d,0x1c2025875208d,0x804c0eb689e3,0x803bd2b60a03,0x468a0960d6e,0x203287043d25,0x55bc480a990,0xa082daa79841,0x57c1860a1ab,0x1c01a4cd3b144,0x1519302ac68,0x1c038d0c208c9,0x20418ef52c65,0xe48d4d388c4,0x413167725ed,0x60225e77302d,0x46b203725e2,0x4635e311e0e,0x603302f740ed,0x6835e32858a,0xd3286e83125,0x3835e648584,0x66146d7ba08,0x60bca882983,0x607988c81da1,0x104b42a22cc3,0x12020d676882e,0x200698832a5ea,0xf38d0122ccc,0x720d696082e,0x1e06188329e08,0xe05902f12069,0x95c0e40886a,0xb1288929e08,0x55c04a7a1a1,0xa07ad8809850,0xa5a2012a4c2,0x80a8eb33c45,0x40521ae2a58b,0xa6c04933965,0x1404b43072cc2,0x10011cab729ec,0x1006184e29d4f,0x1003b02f72cc2],[0x41ee6b16a4a0e6290620805e00017,0x41ee6b16a4a0e6290620805e80165,0x41ee6b16a4a0e6290620805f001a5,0x2e0e135e83986a2912c0805e801c5,0x2dee1320a49868290ed0805f001e1,0x3e0e635683a926290620805f00265,0x2e0e135e83986a2912c0805f002c5,0x416e689e61a0ea2912c0805e80345,0x3d6e60a061a928290ed0805f00361,0x416e689e61a0ea2912c0805f00385,0x416e689e61a0ea2912c0805e00911,0x41ee6b16a4a0e6290620805f80c1a,0x41ee6b16a4a0e6290620805fc0e04,0x2e0e135e83986a2912c0805e01051,0x3e0e635683a926290620805f8141a,0x3e0e635683a926290620805fc1484,0x290449cd06bd8b0b8432805e81c12,0x290449ccd831e2705630145dc2019,0x290449cd06bd8b0b8432805f82065,0x24e55206d831e2705662005f820a5,0x190419d506ac4f0b9892805f820c5,0xce53212d8096c705ea2005f820e1,0x21443a4cf641ab0b8432805f82125,0x31a17c04742543214cb7005f021a4,0x19441a50f62c500b9a72805f821c1,0x9a15c18740cc92154f7005f021e0,0x1d254286c7b602705662005f82225,0x358183c4951d03214cb7005f02264,0x358183c4951d03214cb7005e822a4,0xd25328ec7896d706082005f822c1,0x9815bda950cc7215107005f022c4,0x9a15c18740cc92154f7005e822e0,0x20c438d4b141af0b9892805f82305,0x1c65419225b60c705ea2005f82321,0x28c448d0b13d900b9a72805f82341,0x344182d8331d092154f7005f02360,0x2465518e25b1ed706082005f82381,0x30417ada332547215107005f02384,0x344182d8331d092154f7005e823a0,0x24e55206d831e2705662005e02428,0x21443a4cf641ab0b8432805fc4122,0x358183c4951d03214cb7005f8441a,0x19cb288707a4ea6b1040045f8481a,0x14403388f81d28635435845f84c18,0x9815bda950cc7215107005fc5180,0x1d254286c7b602705662005f0540a,0x290449cd06bd8b0b8432805f05412,0x28c448d0b13d900b9a72805e85812,0xdcb208d07a9096b0e50045f85818,0x1c65419225b60c705ea2005f05c08,0x28c448d0b13d900b9a72805f05c10,0x2465518e25b1ed706082005e06208,0x290449cd06bd8b0b8432805fc8062,0x31a17c04742543214cb7005f8841a,0x2dee1320a49868290ed0805fc8a40,0x24e55206d831e2705662005f08c0a,0x21443a4cf641ab0b8432805f08c12,0x38cb114693c1ea6b1040045f8901a,0x8a0718874be08635435845f89418,0x19441a50f62c500b9a72805e89812,0x386b110ca441e96b0e50045f89818,0xce53212d8096c705ea2005f09c08,0x19441a50f62c500b9a72805f09c10,0xd25328ec7896d706082005e0a088,0x24e55206d831e2705662005e8c40a,0x2465518e25b1ed706082005f0c80a,0x20c438d4b141af0b9892805f0c812,0x10401b8af82147635265845f8c818,0x2465518e25b1ed706082005e8cc08,0xd25328ec7896d706082005f0d00a,0x190419d506ac4f0b9892805f0d012,0x88070ca853e07635265845f8d018,0xd25328ec7896d706082005e8d408])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_15 : List (ℕ × List ℕ × List ℕ) := [
(0x51819801041313820444aa1150b345,[0xe0b50a60cc4,0x64040e97b961,0x1e02a0465c187,0x105a8814bda5,0x1630a89043d20,0x6b224303bd40,0x57896762126,0x6b829e149100],[]),
(0x518198110413138204248b0150ab45,[0x1c11a889401a6,0xc154103039ed,0x47044969e0c,0x1404b9631410d],[]),
(0x51839809041313820444ab0158330d,[0x107946b31142,0x1c0484475118d,0xf110b03996c,0x1410196868cae,0x533d501356c,0x80825636bce2,0x1630250783c24,0xc3902e7a1a2,0x163381012254f,0x2e4014361d26,0xc56b002541e1,0xcc281017b5c2,0xa60285043da1,0x106a4aa11964,0x1e061ca811964],[]),
(0x51839809041313820444ab01582706,[0x824b4ee80580,0x443b121039af,0x2e6a444530e0],[]),
(0x518398010493138204049b01592706,[0x506a88930165,0x1eb0149008c48,0x456b2060a9e0,0xc0538ad1c188,0x12438c2e5b410],[]),
(0x518198110413108285251283544925,[0x1aa708c44b200,0x8d3418a0b840,0xc29c825b5cf,0x1aa041c233124,0x1033a40b0bd4e],[]),
(0x51819811045313820505029354c925,[0x20150c865b5e0,0x1a433a0a60440,0xc1041036bd44,0x22a48d3b1cb,0x1506852b20866],[]),
(0x51a198810a13038000c68855029b89,[0x4c0388343da7,0x4d038834c18a,0x610350c83dca,0x1c20314d3a468,0x62021aa7c1cc,0x1404396510523],[]),
(0x51a198810913138201668835018de0,[0x417288d43200,0x416a98e81100,0x2263da443a00,0x808184f4858d,0x1404946b7410d,0x83adc51b14f,0x163040ef4a0ca,0xae01da94288c,0x8d6142e00926,0x1a46144e30409,0x416c184539e3,0x417208c1b5ea],[0x2d046a8457c0cc0382919c5242149,0x21ed608a3800c47052a59c2b02849,0x3d0d130a030e047052a59c2b03109,0x3c8b4a9a33ba06620a20803b86109,0x11eb525ae80ce6620a20803b8a049]),
(0x5183980905130b8105058a431244ad,[0x604182a7adac,0x72848c5bdc9,0x80718e2625ed,0xc083da322982,0x18033da4438a3,0x563da320607,0x2824c453dcb,0x1e01410b21c66,0x14058c50424c1,0x1205c0e51048a,0x1602bc271a510,0x106a46a21965,0x100585e71898a,0x1695491b96c,0xe321ac51022,0xd73121328a4,0x8079e022992c,0x140704484996d,0x909d4e5b445,0x83b04f0acce,0x652203135ee,0x9214478396d,0xc01208f7418a,0xd241862b869,0x3684ca2c10c,0x712c897b8a8,0x32ada17b150,0xf1c1062b04b,0x2002a5eb20c4d,0x1e06150339964,0xa6a4d008c4e,0x97288209e0d,0x20615071b96d,0xe070489608a8,0x17314d42467,0x100339ec10cea,0x25a50753dd0,0x60829eb3150d,0x14008d2d5ba08,0x2728e931168,0x8504ce1898b,0xa04848d5c187,0x10209a93154f,0x180238a76bc26,0x478987815c6,0x205a0a752583,0xf2c0e45b043,0x16083d421a505,0x7585e848985,0x180704cd41067,0x44b8ad3c182,0xc06b86a2410c,0x10058c4f51cc1,0x32b20f0accd,0x1604955038861,0xd4954123870,0x180395017b864,0xe3a50113144,0x223dc782506,0x3698ac805ea,0x67906c121b0,0x140819621a50d,0x4083d2b228e6,0x3405ec518ab,0x58116f48ced,0xa03b12122daf,0xe3344a62124,0x1801b5060bdc5,0x1050c4b325ed,0x1208288d115cb,0x85844753dc3,0x2049dae5a985],[0x24e66b17053d03138810145dc000f,0x24e66b16a821ee20c410145dc0033,0x9636c10c73c24524073145dc0164,0x19e952d8d710f0404031145dc018c,0x3cc95a987239a1041031145dc01b0,0x3cc95a9843b5d0404031145dc024c,0x19e952d8e69c81041031145dc0270,0x9666c0ee605ea201281945dc0298,0x24e65208d831ee584430145dc0429,0x2d0d4b9f02198a388201945dc0906,0x2d0d4b9e4830c20a8e01945dc0a12,0x284f811c60b0e04ada81945dc0d20,0x284f811c131d8b681281945dc0e08,0x216d725e66408a388201945dc1046,0x216d725ec312020a8e01945dc1092,0x94f241cc398204ada81945dc1460,0x94f241c7604cb681281945dc1488,0x9667048c6be084a8e01945dc1c02,0x290449cd06bd8b708201945dc2016,0x41ee5208d4b0e6584031145dc240c,0x41ee5208969d81019631145dc2430,0x1dd05a98f219a1125030145dc4121,0x1dd05a9847b4c9404430145dc4209,0x35cf8044401d035192c5945dc4b00,0x1dd02350b7a8c960c410145dc5003,0x1c8a735e8082021a58b3145dc5180,0x1c8a735e1440096086b3145dc5240,0x2c8e535e80b062824073145dc6104,0x2c8e535e140d8900a073145dc6210,0x2c8e08c08531a7825e23145dc7400,0x38f052d866bc81125030145dc8061,0x38f052d8d311e9404430145dc8089,0x38f06910a32de960c410145dc8803,0x39904910a081ed38c465945dc8980,0x39904910153c03134e65945dc8a40,0x39af0c047410035192c5945dc90c0,0x116e6a9ec1a022824073145dca044,0x116e6a9e36050900a073145dca090,0x116e1840c6a147825e23145dcac00,0x382412ccc6be07525030145dce001]),
(0x51a198810a13138200668835018ee6,[0x16333ca782500,0xa34b96751900,0xe35a125799c0,0x16649067815e0,0xa35a127519c0,0xa33adc830149,0xcb3906979600,0x80335ec81c49,0x695a8e5019d0,0x1c02a98849c4d,0x1232a8cb41e0e,0x672a0cb525ee,0x22035e45418e,0x410320d72888,0x18079c28309c4,0x220388c43daa,0xd499c522990,0x169340a379d44,0x16733ca382504,0x220418f6a08a,0x64948d1c187,0x6390a978dac,0x167315ec49103,0x416010e7b544,0x806b126140e1,0x1630c1ca7a124,0xa04b8c76ad8a,0x1232a8cb71e0d,0x53a58e5a1a6,0xc3bdc821446,0x180234e613ca1,0x226b14e20110,0x1a073125128c1,0xc734e5120c1],[0x290483c4969d86015c158c5d00419,0x41ee49cad5310b104033105e80549,0x24e583dca6a1803104158c5d02025,0x358149c1053d025b8a33105e82145]),
(0x51a198810a12078080c68865029b89,[0xed0388c49845,0x2b019458212f,0x430289043dae,0x106a46a20826,0x10050d61115ee,0x1e08044359106,0x436380d79148,0x620350e82984,0x1a7611c601522,0xec0388243da5],[]),
(0x51a198810a12138200668835039ee0,[0x1434396510121,0x411c1ca021af,0x225350e80d80,0x4143d4363a00,0x7315ec4910b,0x6a439650a402,0x417346a0220c,0xec019c5221af,0x227b068201d0],[0x41ee6b16a4a0e62906208060002a1,0x41ee6b16a4a0e0290611186002025,0x3d0d00c82332057242a59c26c3301,0x41ee6b16a4a0e6290620806049221]),
(0x506d96004210db6021130062b70609,[0x1c5584c300987,0x6c13dc501824,0xc312c8f2b00e,0x66639e201165,0xcf1148c58123,0xa313dcb61820],[]),
(0x503d960048507b6024318062b36009,[0x435b9e551180,0xa47b163489c0,0x6222c0e7b145,0x851b00f12d2e,0x622380b2bd4c,0x851bc0c1392b,0x18f194c120122,0x16e208e818145,0x432ac0e7b144,0xa41300f1ad2e,0x442ac0e7b103,0x651300f22c2e,0x851b16e780e2,0x1c2190cb2a90c,0x4363c8503966,0x16e120a450ce0,0xa45b8433bd80,0xc06a98142470,0x6829e14246d,0x1829e66a467,0x16a98682467,0x12069d81818a8,0x981de1418ad,0x100825676a886,0x7825680a88d,0xa8196869c41,0x86a5c782886,0xe06a5c80a890,0x140699c881c41],[0x394b63e053350920c4101c22c2415,0xa0f0254b73588290e61843603806,0x94903e0e58d0c31c85684364380a,0x94903e0e58d0c31c85684368380c,0xa0f0254c4356e398a41843683812,0xa0f0254c4356e398a41843643814,0xa0f0254c4356e398a41843603818,0x3a0f62d49400c51902269c22c488a,0x12a141eb73588290e6184360c406,0x1f01292e58d0c31c85684364c40a,0x1f01292e58d0c31c85684368c40c,0x12a141ec4356e398a4184368c412,0x12a141ec4356e398a4184364c414,0x12a141ec4356e398a4184360c418])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_16 : List (ℕ × List ℕ × List ℕ) := [
(0x5079960040d0f360207300c4b500cc,[0x1867848311409,0xcf6144920403,0x6b290ee78146,0x643380b2bd4c,0x1867912218405,0xcc78d2120805,0x1e6604a311169,0x18678864095c9,0x1cb20d0a280e6,0xcc7a48508dc2,0x490b20d78106,0xcc7942920803,0xcf610222a403,0x16e2a06439940,0x1e66086449561,0x6472d86515e0,0xcf60c412a404,0x1e66248508d62,0xcc784a3111c9,0xf06954340569],[]),
(0x5079960040d0f360207300c3b50484,[0x64619e570560,0xa333d840382b,0x1ec3144918024,0xa32182f7018b,0x861b00f72c45,0x65610ce0816f,0x853306f02c2e,0xa47ad83305c0,0x16e198e02a904,0x851b82c33c0b,0x65205cb618ef,0xa32382c5bce6,0x832b16e0994f,0x652382c5bda6,0x832b82c33dab,0x6523dcb098ec,0x832bdcb0994c,0xa322c2f3320e,0x832ac2f73206],[]),
(0x502b96004810576024118063d36009,[0x1cb50443380a8,0x6f6044531160,0x1cb3954122060],[]),
(0x4599a182402830603993003601968c,[0x1487086401de1,0x144788e800dcc,0x1481b9e120047,0x1620c1cd600ca,0x10479c0a189c9,0x162031a60ba0a,0x1827182b22a09,0x1a62816e81c49],[]),
(0x4599a182402830603993003231168c,[0x104708ea00de6,0x1433848f72180,0x144788e860dc0,0x674254f70024],[]),
(0x458da18240281860f80090e6141781,[0x687914201dc1,0x10770543689e0,0x435218f70087,0xc50256d53a0c,0x1c3110e80282b,0xe850d2f70022,0xa033549830eb,0xcc7256450a05],[]),
(0x458da18240681860780280e6049781,[0x1e31288c38028,0x7728c513528,0x1ea4044301d89,0x6253dc801c8c,0x1600b464831c5,0x24731a95a203,0x8c58823041e6],[]),
(0x458da18240681860780090e6141781,[0x10f1854720920,0x10750d2f1002e,0x4353dc801c8c,0x164018301358e,0x1c92b5863a881,0x16c20206188a1],[0x881180ed3152b83d0c53855c0055,0x39af1820b53087104a832446c0445,0x3e0e63487188292814642c1bc480d,0x41ee6b16a4a0e629062080608c809]),
(0x45e1a02a4028c060551010e0c69b81,[0xc8710aa01de1,0xcf530e522120,0xc53a92f72180,0x1053b92603c2a,0xc83bdca01489,0xc485e659490],[]),
(0x458da18240681860782280e6141b41,[0x1e14288338189,0x1e14b0ea02070,0xea4082f72460,0x4a3806f72185,0x10a3892f1840e,0x148385c34880f],[]),
(0x4599a18240a83060780300c231168d,[0x1ea1b10409c40,0xea43dc349020,0x1c50b58b38cc9,0x20c484c578162,0x14821c4f1812e,0x1a50a5c082cc7,0xab0c00d638c3],[0x3e0e6352a41cc31148102c1c84b01,0x41ee6b16a4a0e62906208060cc901]),
(0x450ba18240281860780280e6149b41,[0x8b0b1a61ba00,0x43710e8029eb,0x1e850c0112487,0x14238ca04398f,0x624280f3918e,0x687914201dc1],[]),
(0x450ba18240281860702280e6149b81,[0x68710e20a9e0,0x1e31288c40027,0x623b9e80288b,0x103784ea209c0,0x1483bdc348820],[]),
(0x448fa1a240280c60780280b6940ee0,[0x411b98b3808a,0x414114f71d80,0x1c359420688e6],[]),
(0x458fa1a240280c62780280b6140ee0,[0x223b9e802883,0x22790e8029cc,0xea43dc148c40,0x1023840e78c8a,0x1c0585a411903,0xe3720cd09522,0x225218f3808e],[0x41ee6b16a4a0e62906208061020a5,0x41ee6b16a4a0e6290031046082225]),
(0x458f21a240281c60780280b6140ee0,[0x411b98b4008a,0x14810de770520,0x4153dc800cec,0x227114800deb,0xc55b4700312e,0x1077a80913461],[]),
(0x4599a18240e83060780300c231168c,[0x1ea20c4c40027,0x1ea3a48800c41,0x250256c38e0d,0x30131ab480af,0x2096182203da5,0x121035822aa07,0x1300b1a579cc2],[]),
(0x4599a18240e83060780110c6113684,[0x41021844aded,0x1226002f3410a,0x4e4a82863486],[]),
(0x4599a18240e83060780110c6112686,[0x490b59043cc0,0x2c8080b4948f,0x1891183053ca0,0x1e90a1823c140,0x1c83854468c49],[]),
(0x4599a18240e83060780110c611168c,[0x291359043ca0,0x1824983003d6a,0x14472182399e3,0x1301358103ca6],[]),
(0x4599a18000683060f80300d6113685,[0x1071a80e79121,0x1487a467011c2,0x14723dc808d20,0x883bdca00c41],[]),
(0x448ba0c2602818306c0800630c45a9,[0x10f1199018127,0xc750d2f70102,0x16ace82a46e],[]),
(0x459ba18240a83060f80300d6113685,[0x1c1394830216d,0x8353ce10390c,0x1443bc081b841,0x1011b80723daa,0x14f4112238181,0x64704e85a9e0,0x14443c033b981,0x232380743caa,0x2e19d65501a8,0x1041a80f3844e,0x14f2218208123,0xea1a00f70524,0x1040a80f71c43,0x1480bc041b847,0xea1bc0823921,0x643bc0a43981],[0x9ca83d6d620e500c8149811820ac,0x9ca5b20d78c85020e149811820e8,0x11cc83cea4844b014c34340e0222c,0x9c85b20d7a543014c139010c2264,0x9c65b0030a4b0391a853c0f82268,0x112a635ee820e2098a058c02c228a,0x9c600563611b03a4a853c0f822a4,0x11cc00ce1489505a0ad33c0d822a8,0x11cc3a60a794cb004434340e022e0,0x94983c6603904615ab38403423c0,0x94918206795a46390b3840342a0c,0x94983dab61d04014c170c02c4055,0x112a7c0071b4a25a1cc304034440d,0x112a00de7821c25b4ac30403450c1,0x2d8e49de880824198a05340e0c00d,0x418e18126395046a84b0bc0d8c045,0x40ce62c2a03482415271bc0f8c049,0x154e62de981d0209060698118c04c,0x40ce0818a59522434871bc0f8c085,0xd0e7c1875a922098a069010cc089,0x2d8e7c128398a4188205340e0c0c1,0x154e7c1895906209d00698118c0c4])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_17 : List (ℕ × List ℕ × List ℕ) := [
(0xb37431d06060fc00c01b6088c5026,[0x412192862dc0,0x1694154f20062,0x1642bc4968500,0x417218649c80,0x85480227ad88,0x1c76187008142,0x85481eb0a1a2,0x222218659dc5,0x22418a472d87,0x22038a93ad0c,0x41410065b989,0x12822c0f09542,0x1873402e68860,0xee3402c0086a],[0x11cb641af4a8453a0c100c1240153,0x41ed62d4941cc520c4e00460c0155,0x11d079d2829962534610301000453,0x41ed6186141d65128807246080455,0x11c74412f53562298610301000543,0x41e60b46c1296541c807246080545,0x41ed62d493a0a61040e1906100741,0x41eb4b54c104a63a00e1906101451,0x1d8e6bd704a88331441020084c098,0x1d8f8396d314834a841020084c188]),
(0x4515a18240283060f80300d6113685,[0x1040b9ea01c43,0x2740dae780a4,0x8a7886861dc0,0x677848a821c0,0x14f4112218187],[]),
(0x446fa6024228c003e0688346f58220,[0x430b8ca6bca0,0xca13c050b983,0xc113dc522860,0xaa138030bce6,0x653280e7ace2,0x4178c802a5a6,0xca7942260dc0,0x22011466b9e9,0x14371422399e0,0x4153dc549860,0x461840f7148a,0x1422bc0133923,0xc22bc0153883,0x6e2896009daa,0x435040e799a5,0x4a3040f70d25,0x46a51012d81,0x923590120e1,0x417b4c3229c9,0x417953051106,0x4178c90325a5,0x22024ca695e4],[0x114983dab618a8389c100c030202b,0x11c683d6d608e9520a100c1082093,0x19cc3a4432ae0a23d010340d420a3,0x9c683ce94016d530a32040f820b1,0x19cc3a60a7ac43215010340d42283,0x9c683d6d600e9520a32040f82291,0x9c85b06524006685493bc0fc22a1,0x114983ca8119ab3b1c100c0302303,0x94e7c189590c8395a100c11cc013,0x2d0e7c086188253812d5300fcc015,0x2cce7c0240090519d2d5300f8c025,0x14e7c0c8289893ada3204118c031,0x418e289aa5992821c6103c0d4c034,0x2cce7c105388241812d5300f8c205,0x14e7c189588c8395a3204118c211,0x418e28928399aa22c6103c0d4c214,0x1cce62de58106a489a1020108c224]),
(0x8df4c1d18003f06220636cb8040c0,[0x6723c4b004c5,0x4143166480ee,0x8b1bc26508e0,0x6411dc0584a6,0x16733c2368880,0x41311805a1c7,0x1c943150080a2,0x837816651c45,0x10c48022838cd,0xe3301e412ca1,0x223248341dcc,0x1402b9b01bd04,0xe6200227ad83,0x41720604916c,0x647c16629c2a,0x41020eb490cc,0x8302caa339e7],[0x11d079d2812daa614c100c1000147,0x41ed618612ad424a0ee0106080155,0x11d07adac11d2a414c100c1000507,0x41ed62d49298620a0ee0106080705,0x412b514e4188c80b1ae03c5548025,0x34640a1862bceb838490285888045,0x28640bcf02a18b309c04b45888065,0x34640bcf02a18b338490285888405,0x28640a1862bceb809c04b45888425,0x3d2b514e4188c80b5807405548445,0x118f8396d3214938c41014090c02c,0x98f8214723969694c100c084c064,0x98f8396d22149394c100c084c424]),
(0x4515018a40283460782300c6113285,[0xb008ccc02567,0x1077a48a00c2d,0x1441b10f09c40,0x10a205e770d20,0x833b9e052161],[]),
(0x45e1a02a4228c06055101060c69b81,[0x1262b10f09c80,0xcf5310521d20,0x1e6414893818a,0xe3a9622b468,0xa83a5c60282f,0x106285e971c80],[]),
(0x4d19898210223300a44704ce01168d,[0x16a0b8686bc80,0x8850c4f5818e,0x685100f5858e,0x6b4040e790aa,0x1e35a0e450181,0x10a5b9e418041,0x16353c040b8e8,0x10a5bdc400c41,0x8f40c0c508eb],[0x320f418e9729a520c4102c2302885]),
(0x4d19898210223300a44704ca212686,[0x41029a97c1c4,0x1a97182202a05,0x1a171d225aa05,0x1227182d62a08,0xc02a46c81d0d],[]),
(0x4d19898210623300244704ce01168d,[0x6b5102f720e0,0x685102f5818e,0x10450c4f5818e,0x8f1a00c51c4b,0x16343c04538e1,0x6b5048f400ee,0x1a04954e30970,0x10a5900f70443],[0x40cf1a18a2adc9081a43883440895,0x31286848200d475c0ae7983400985,0x320f418e9729a520c4102c2302885]),
(0x4c2d8b020278204b242e09612aba01,[0x625a08f2a80e,0x622a9ae5a00f,0x6a2ac2f70082,0x4e594e8501a3,0x6513da85b80a,0x4b1b88a2bc08,0x6b539e229100,0x1627a905181c4,0x10e69c6231560,0x1ea58d8428022,0x6242cae7b544,0x14313da55b824,0x6f1148a4002b,0xa3129ae7a00b,0x627214b695e0,0x625b88a43d25,0x1621a08f2a80e,0x622bda85ba0a,0x6b1208f2a80e,0x1631388a2bd28,0x622b9ea42c8d,0x451a9ae5a00f,0x1631388a43c05,0x651354f72c28],[0x3a0f0342b62924314e240c23c100e]),
(0x491b898a10223300244714ce013285,[0x1a509d2603a0b,0x881b14f0ac40,0x64585e770188,0x1035bc2453980,0x8872c4a181e1,0xc96ba0208185],[]),
(0x4d19898210780046244514ce012686,[0x8f4046b128e0,0x1047086a6ade0,0x10a72c401a5e4,0x163238e043caa,0x885086e02daf,0xc50359019d2e,0xd29dc309890,0x8f5854838c40,0xcd2c1c938043,0x1e442da1188ea],[0xa0b004aa4b587191e87185780491,0x8830056c835e74954e32028c108b,0x41ee6b16a4a0e629062080614900b]),
(0x4d1b898a10223300a44704ce013285,[0x2d72cc5024ea,0x1c1014834a166,0x8f40c0c508eb,0x1481bdc458440,0x6b21dc1020af,0x12d3082e01550,0x16170da5518e8,0x14e0a4886ac46],[0x41ee3054258d2d2a0e4030608202d,0x41ee6b10728c4b3288102460c20a5,0x41e03044a29c8d5a06973060820a9]),
(0x4d1b098a10223700244704ce013285,[0x64505eb020ee,0x64405ec580ea,0x61590a74018a,0x16343c24038ea,0x1635002e7a0a4,0x18009483320e9,0x6479d0b8282c],[]),
(0x4d19898210780046206704ce01168c,[0x4104109629af,0x1047086a6ade0,0x1220182c6aa0e,0xb390a61b1cf,0x18034167115e9,0xf3848362d10,0x1a1024e510e08,0x1cd384c219125,0x50b06783569,0x1a501d261ba01],[0x98a00503811eb3b52e2982e45083,0x15a75980e40a0f0912c50c5fc8580,0x41ee6b16a4a0e629062080620d003]),
(0x4d19898210780046206704ca213684,[0x1a911830400ae,0x835a8ef70028,0x1e450c01408eb,0x1a93145072020,0x887014b10ded,0x1e41a9a159c48,0xa00a46d61dd0],[0x8830054d831e74956e320294100b,0x35f07154b4258730c41010338300b,0x41ee6b16a4a0e629062080618900b]),
(0x4d19898210780046206514ce013684,[0x1e440563028e2,0x8870c0d5082b,0x6b238e043caa,0x1a5024e170e06,0x8f185483ac40],[0x8830054c835e74956e320284108b,0x41ee6b16a4a0e62906208061c900b])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_18 : List (ℕ × List ℕ × List ℕ) := [
(0x4d19898210780446244704ce01168d,[0x1487096448de0,0x6b09d0f2a880,0x10a78c44581c1,0x16f19d4122180,0x10e229a21812b,0x16f09d4362080,0x1635102f720e0,0x1481bdc40ac40,0xcd03a0511d24,0x6b0a8ee4148f,0x20c0182713ca9,0x6b50485438ef,0x10a1b9e92044b,0x10372d2553424,0x40339892414d,0x1485bdc408c40,0x1041b9ea6ac40,0x7805a56186f,0x98082c3154d,0x14b0a0a91b1cf,0xc2a56131d50,0x629dcd8248c,0x1a04950e30870],[0x40877b9ac0a903019692885600591,0x41ee6b16a4a0e6290620806240e28,0x116900ca160948740cd79c2381085,0x35f0330e8208257246b0283d41095,0x35f03310770d652244102835c1185,0x15cf320e91a88d808205b0204242c,0xcc573d4b03530091883885602590,0x35f0430433940e3248152c3442628,0x11a200ce14312582ccf5385382630,0x31cf6a42252ce3814804181942720,0x220f18046715a462c2a49c2382e00,0x18412b9233a80d43d6c81032c2e01,0x98a2810458d26838ef6842342e08,0x1520618622202d73ceb82835c2e10,0x41ee300684a8ed291620b06242e20,0x15206184371d6d23d018283d42f00,0x35f07154b425863886009032c3085,0x41ee5212c12da6390a01841a8404a,0x3544331077156203d211c02ac406a,0x35f07154b4258030c4121c338422c,0x35f07154b4258030c4121c3344628,0x3e0e104a7619a34a88802c1e0484a,0xd40088c44950f640ed72c1e0504a,0x19cd01467821e25b0895042345085,0xca84b5648040c538477981948095,0x156a1818681de4434291385388185,0x34810194b28c504bd077306249085,0x9e3618a90202d728eb2402acc04a,0x392a620a43082d3bc6082c344c085,0x642b9223282d43d6c81c334c08c,0x642b9223282d43d6c81c338c20c,0x344b4194181c051b9247b0204c281,0x1881635032ac504bd47700624d084]),
(0x4d19898200780446244704ce00b685,[0x1c3590a7401aa,0x10a7086402de9,0x8343dcb0a8e0,0x1061d25105af,0xed700c510e04,0x163439e4504e0,0x8e1a0ed5804a,0x8b53dc3020e1,0x10a1bdc402c41],[]),
(0x4d19898210780446244704de013685,[0x1047086a02ded,0x2b3b08f00d45,0x881bdca0ac40,0x148708644ade0,0x8b1a8ef4040e,0x163205c83a80f,0x1e13b06b01150,0x8359d0e0a9af,0x1eb19d4102184,0x16450de1020ee,0x163228ef70408,0x163205c83a8af,0x275bccc21603,0x83585c87a9a7,0x1641bdca0a0c7],[0x256e83d8d0110230ce550405c0385,0x2d8e83ca63a542090606a00440781,0x2cce83d8d3a542090602a00544381,0x2dae83ca63a5420906062003c4780,0x1a83146b4a9c2830ef20405cc085,0x1cca0808c5b5c28146f4a0044c089,0x1cca0808d5b1c28146f4a003cc209,0x1daa08086595c28306f4a0054c281]),
(0x4d0b898210380446244704ce01328d,[0x1485b9e400c41,0x1eb19d4122180,0x1045086e02daf,0x2b78d87400aa,0x1634102f728e0,0x10a5b9e408043],[0x4080635032ac464bd4770461c20a5,0x41ee6b16a4a0e6290620046142225,0x41ee6b16a4a0e62906200461824a1,0x41ee6b16a4a0e62906200461c2621]),
(0x4c13898210380446244704ce213286,[0x14e4096448c20,0x8f52c01408e3,0x8f5814808c47,0x2072cc5224ea,0x603b5e42ad10,0x144439e21802b,0x102a46d61d06],[0x34810194b28c504bd07638624202b,0x196c7c14921c620b500714304204b,0x41ee6b16a4a0e6290620806282063]),
(0x4d0b898a10380046244704ce01328d,[0x6e42da1500a4,0x1485b9e400c41,0x1c82356302822,0xa169d261b980,0x1045086e02daf,0xc92b4100b04e],[0x404c4008d715e7504695984a03181]),
(0x4c1b898a10380046244704ce213285,[0x6409d4b6b9e0,0x887086a6ade0,0xc54b1a1038f0,0xc50b1a903a07,0xad3040774069,0x16353c24438e0,0x16453c23038e8,0x8a4386b03c22],[]),
(0x4c13898a10380046244704ce213286,[0x1a24a02e01890,0x224a9ae61880,0x881a9ae5804f,0xa64860c700ed,0x2d338e049482],[]),
(0x4d19898210780846260704ca21168d,[0x16f50483620e0,0x1c8219426ad20,0x10a5880e78d24,0x8b40c0f708ea,0x148238025bd23,0x16453c03138e8,0x10a7086b491e0,0x6b228ef70028,0x200624e113da6,0xad01d261ba01,0x14858c4e78124,0x8b5086f700e8,0x1c811006525ab,0x16a23c021b988,0x202b06783569,0x7604b0599af,0x2004844c699e5,0xc0834493b105,0x1045380313dab,0xd2986748490,0xc8044929947,0xe02986d8048c,0x120698304158e],[0x29f06b84158c056110931c254244a,0x18206404429c6a721af4ac4982e01,0x41ee6b16a4a0e62906208062c2e10,0x320f73464009665052829c2544384,0x3801830e8188a9311ed52c49850a8,0x15cf635043ad218284330062cd088]),
(0x4d19898210780846260514ce01168d,[0x14b78868011cc,0x10a5880e20d2f,0x16453c03138e8,0x16f1b10a09047,0x1045380313dab,0x1681bdca01041,0x8a7096830de0,0x200604c9389af,0x10470d4b689e0,0x6b220ef5002e,0x10a7096400de9,0x142020c97b1c4,0x10b20c0f7082a,0x4a72d2021988,0x4a7310b491e6,0x1eb1a8e020588,0x1427a568611c6,0x16a2080f40d8e,0x1804c142299e1,0x180308f0515e9,0x12a46d81d0c,0xc0c16f29c49,0x72986d8048c,0x7604b0599af,0x1202b1c683541,0xc029dcd8248c,0x1a5004c93ba03,0x4a70cc54260b,0x1eb1b82551e04],[0x9cd83d4532c083b02448c264244a,0x9cd83d45431263ac2400c2642483,0x88183caa4ad003b1ae30c264422c,0x88183caa030c93adae40c2644384,0x110900da75396f130a680422c508a]),
(0x4d19898210f80046260434ce00168c,[0x27131b0780ab,0x417b1003ad30,0x1a7008a130e04,0xec8002f30965,0xc54b1b0500ee,0x22031a95a207,0x4d718293a204],[0x11ca83da15a58229d0618011c9043]),
(0x4d19898210f80046222624ce003684,[0x47819ec0056d,0x1035382403dab,0x8309d0f0296d],[]),
(0x4d19898210f80046222624ce002686,[0x413b59003d24,0x4c398305bd20,0x18183d2011547,0x1040094b0b9ed,0xcd041c510d27],[0xa0f004a659dcc6a483428368104b,0x9c683d2d0102b38ca86280f89043]),
(0x4d19898210f80046222624ce00168c,[0x476183003dab,0x2d024e540e02,0x201608a9781a7,0x2023982c6bd20,0x5061d26081af,0x20c398222bd20,0x2e6a0a349d42],[0x9c883d2d1988b01ca16280fc9043]),
(0x4d19898210f80046222434ce003684,[0xe11359023ca0,0xec1183003cab,0x1a10248880c45,0x14072ca61a588],[]),
(0x4d19898210780846222704ce01168d,[0x8b7086a021e6,0x1481bd6403841,0x16478d48389c0,0x10a7086b491e0,0x16440c0f708ea,0x1485bc0313824,0x8870c4a6ade0,0x14b7888860dc0,0x10a238025bd23,0x16453c03138e8,0x10618274bda2,0xa069d260b983,0x16440c4e780ca,0x164708683a9e6,0x20031c4c6a5e5,0x10399ec2844d,0x202a46d81d0c,0x100a5ec69c45,0x98044c2994d,0xd2986780489,0xc819e728569,0xc81c462a561,0xc029dcd62490,0x53986d605d0,0x9285cd8190c,0xd285c981907,0x16450c0f720e2,0x104581c353da2],[0x41ee6b16a4a0e6290620806300e14,0x9892808881deb30dcd5042402e04,0x41ee280884a8e66ac620b06302e10,0x19cd01467821eb11189504240508a,0x1589599c38110a088ed7805e08218,0x15895986e509f0090ed4005e08490,0x15cf635043ad2182843300630908a,0x35cf0154b3912182043330630d088]),
(0x4d19898200780446260624ce00b685,[0x1c458868029a7,0x6443dcb0a8e0,0x1ae3980520d22,0x163439e4504e0,0x8b40c4e780e1,0x8e1a0ed5804a,0x16478948385c0,0x153cac1a608,0x4e690083a566],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_19 : List (ℕ × List ℕ × List ℕ) := [
(0x4d19890a10b80046260624ce00b2c6,[0x2d120c9241c0,0xc9694300098e,0x206624e5081a2,0x10a5802e1912f,0x1045bdca00462,0x8853c2b03843,0x16a43c201b984],[]),
(0x4d19898210f80046206514ce003684,[0x470b59023cc0,0x837a0e1581aa,0x8850c0f5882e,0x834056f028ed,0xa7035861ae01],[0xa0f0048659dcd624a81a8364104b,0x11cc83d453a12b004436980d89043]),
(0x490b898210b80046260434ce00168c,[0x103239eb6a820,0x1eb40483128e0,0xe00b5821acc5,0x2064b1a2500e5,0x140710a642603,0xc384c57c12b],[]),
(0x4d0b898210b80446260624ce00b28d,[0x14b0bd030388c,0x682396a6bc20,0x103538045bda1,0x685900e505af,0x16853c040b843,0x6a5840e790a8,0x16f2310a38c22,0x47031b0790cb,0x12501941831cd,0x148704834ade0,0x1430b9e82ac80,0x4703db05988c,0x16f40c44080ea,0x8b1a0ef7004a,0x14172ca042583,0x408248d61d06,0x78148d60866,0x120309cd61510,0xa031dcd8246c,0x47801e463566,0x2a710a61a608,0x1eb2385019cc8],[0x41ee6b16a4a0e5310610086140465,0x41ee6b16a30c254910700861404a3,0xdd0780874192d0aca25302142425,0x9cd4254b19c048198f2842542445,0x41ee6b14b28c493110101c6182464,0x9cd4254b831e4198e02842542483,0xdd0780870944d42cc953021424a1,0x41ee6b14b320292906201c61824a2,0x10a64256a79e0203583704254421c,0x10a64256a030627b4f07042544388,0x24046b16a08cd01390579c618821c,0x15cf635033ad30081462086188388,0x354b780e4118234c0a8730214c20c,0x14046b14b0a0d03b869788614c214,0x220e03ca661da3128815a4214c288,0x25cf63468128b00816621c614c380]),
(0x4d13898a10b80046260624ce00b286,[0x282354e12d20,0x292b1a60384a,0x1a533a0009c69,0x10b53c241b840,0x1641a0ef7004a,0x8850c2e7ada0,0x125339806c141,0xc90b58270205,0x1485840e20d2f],[]),
(0x4c13898a10b80046260624ce203286,[0x292b1a653840,0x1a6088a903a07,0x1b001d221a0c5,0xc92b5900804e,0x23accc7c024],[0x410e62d49214620b4c079c0fc1063]),
(0x4913898a10b80046260634ce003286,[0x121688a603988,0xc569d2183980,0xc92b59070041,0x1647a04051c23,0x205035893a8c3],[0x2d8e49d0128c46791506800d41063]),
(0x490b898a10b80046260634ce00328c,[0x2d28d2e39900,0xc92c02d63840,0x296980272185,0x20c008a93a8cf,0x25b08f0a207],[0x8ce7c0a163564429271801081063]),
(0x4d19898210f80446244704ce00168c,[0x10a0886f02c89,0x187094505bcc0,0x6b0b9482bc87,0x7140cd790a1,0x20c0944703cc9,0x8343da05b8ea,0x1901182703ca9,0x1485902f00c4e],[]),
(0x4d1b098a10b80446260624ce00b285,[0x835b9e80a9a0,0x64539e8581a1,0x2e40d2a200ab,0x685bdc4005aa,0x1e459d03029a2,0x8f19d0b0284d,0x14172d2019588,0xc92820c6844e,0x885bdc3005aa,0x885b9e30a9a0,0x1e44086b028ed,0x6453dc8585a0,0x881b56f0284e,0x18049606508e1],[0x3549811e129d807190b10c080302c,0x21cb3892c28c06791b0504058304c,0x21cb3892c7b60629060504058308a,0x3549811e172160298ec10c08030a8]),
(0x490b88c2183800432405146b0061a9,[0xc21bc0753608,0x16378548389c0,0xca0410f48c4c,0x625a0ef500ce],[]),
(0x4913898210b80046244514ce002686,[0x1e45854800c47,0x10452c4f70023,0x887046b029ed,0x1a50247071cc1,0x60390ad5c1cf,0x5033007535e9,0xc808a97982a],[]),
(0x4d0b898210b80446244704ce00b28d,[0x1037102a02ded,0x14b78468611c0,0x10a7902312dc0,0x16370548011e5,0x163790283a9c0,0x1480b9e302c89,0xa64b1b0080ee,0x20713586780a4,0x207131a6200af,0xa64b590700e1,0x14b4040f1918e,0x685900e505af,0xa031c2c6a570,0xe0815ec3096d,0x202035e74b086,0x50030874b5e6,0x1203082c8154d,0xc5031c983427,0xe08148d3086c,0x9309cd8150c,0x6b4002e790aa,0x1481b8017ad24],[0xd6a03cc469581438e980821020a5,0xdd078087419216acac5082142225,0xdd0780e46958142cc950821424a1,0xdd0780e56918142cc95082102621,0x11c581c4c799215b5434005e48224,0x11a83c1467b1215b8432805e484a0,0x60e03c8661da34a8a8588210c08c,0x60e03cc549103628ed588214c20c,0x60e03ca661da34a888588214c488,0x54b780a7619a34c088708210c608]),
(0x4d1b898210b80446244704ce00b685,[0x2b70d0a011e5,0x8a7a06112dc0,0x163791013a9c0,0x2a720644ade0,0x103239ea0056d,0x2b7a88800dcc,0x1411b8085bd24,0x6b53c04438e1,0x2b1a80f2218e,0x880b8035bdaa,0x2b23c0a43983,0x14b4040f20d8e,0x8b40c0f704ea,0x8a0a00f58c4e,0x885bc0a1b841,0x1035100e0adaf,0x1015a80e1912f,0x6152c0e790a8,0x2b1bc0a2218e],[0x9c600523811e75b54c2a00f8202d,0x9c85b1a581de01a54430410c20a5,0x9c6004695a9878348f2a00f820a9,0x9c683d2d0102758cac5200f82225,0x9c883d2d19880594ec5040fc2229,0x9c819125819e05b54c3840fc222c,0x94983d666b9841a0e028402c228a,0x9c65b06d02827824af2200f822a4,0x11cc3a42a0186b8150f1340d822a8,0x9c883da959d80194c45040fc2429,0x11cc3a541821eb014c31340d8242c,0x94983ccb19c046a1cc28402c244c,0x9c683da95958700c815200f824a1,0x9c65b1a3815e7025412200f824a4,0x9c8190a95a980834cf3840fc24a8,0x11cc83d453a12b004433340d82621,0x9c85b1a581de01a5443040fc2624,0x9c883da959d80194c45041042628,0x9c85b0ad1a880824ef3040fc26a0,0x949180c881de46acac70402c2e01,0x112a634ae0206279d7030402c4381,0x112a635c57ae0201d0330402c4415,0x112a00ce579a026390d58402c508c,0x10e7c0c722462629ab2840fcc00d,0x10e7c0e66356222923284104c085,0x10e7c0e663562229232840fcc089,0x2d8e7c1024a8e4198a00b40d8c08c,0x10e20cca7a60261cab6840fcc205,0x1cce0808a7a6026146b6a00f8c209,0x1cce7c0850a402629ab1a00f8c20c,0x2d8e49d067aa04188202b40d8c281,0x10e62cea7b602218a34840fcc284,0x2d8e49cc818404789502b40d8c405,0x1cce0814460d62795306a00f8c409,0x10e20d466156279d306840fcc481,0x10e62d4721462799b04840fcc484,0x1cce7c0a4635620a9201a00f8c488,0x1cce62d4508c02791b04a00f8c604,0x10e7c0e6635622292328410cc608,0x1cce62caa7b602090604a00f8c680]),
(0x4c13898210b80446244704ce203286,[0x1647850a38dc0,0x1447850b10dc0,0x14f5850460c40,0x1445850f70c40,0x1038c4f6b105,0x8a43dcb10c20,0x1001a9ae7912b,0x1c06a48830d45],[0x15cf635043ad300894600c630006b,0x196c7c14921c620b500714304204b,0x41ee6b16a4a0e6290620806282063,0x1a0f01c65591cd624480a8344404b]),
(0x4d13898a10b80046244704ce00b286,[0x282354e12d20,0xa64b590080ee,0x8850c2e02daf,0x10153849581a4,0x144585e870c40,0x10e2354102d23,0x10a5bc241b840,0x1445bc281b840,0x1045846e781aa,0x101710cd5a44a],[]),
(0x4c13898a10b80046244704ce203286,[0xa66a4f070181,0x1260944c6820e,0xc92860c6804e,0xa609d2d03a0c,0x1266c02513980,0xd124e1810a8,0x71402d610af,0x490060d620ca],[0x10e7c0e663562229230941041063])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_20 : List (ℕ × List ℕ × List ℕ) := [
(0x4913898a10b80046244714ce003286,[0x2d488a6438e0,0xa7031b058cc1,0xc54b590080ee,0x645a0e053dae,0x25308f4a0f0],[0x10e20cca7a60261cab0b40fc1063]),
(0x4d1b098a10b80446244704ce00b285,[0x10353dc4005ab,0x885b9e30a9a0,0x835bdca00507,0x8850c4f581a1,0x161728a020d88,0x647b5483adc0,0xa64820c684ee,0x1035100e785ab,0x2e5006b490a8,0x18031c2512570,0xc54c00c684ee,0x1035b9e40a9a0,0x10470d6a005ed,0x64539e80ada0,0x2e0248a2ad06],[0x98972de6821a500c813a80b4302c,0x9cd004a3510eb7a4d0620038304c,0x9cd0046579a0b52487620038308a,0x1102835ea70525018e35b00d030a4,0x98972ccf0102580d0d3a80b430a8]),
(0x4d0d8982127804432507046d001781,[0x1870949003ccb,0x1e438d8114140,0x181228ef4c160,0x6b5082f020ee,0x62728e45b5e8,0x2f38d840414b,0x1903982403d25,0x16a4002f10d8e,0x1c8035622a869],[]),
(0x4d0d8982127804432506846e001781,[0xec094905bcc0,0x6f4044b028e4,0xec815e101166,0x14b4002f10d8e,0x681116f6a820,0x103728825b5e1],[0x3e0e5a883484074144d618144404d]),
(0x4d0781a212380041a506847e800ee0,[0x2219d4b039ed,0x4150deb020ee,0x14b1006e404af,0xa66a47071d80,0x4159dc3029af,0xd029c0c1a48d],[]),
(0x4d0b8982123804432506846e009b89,[0x1037082a6ade0,0x16a0bd0363840,0x14172c051a588,0x624116f6a8e0,0x6b53c02438e1,0x6b4080f704ea,0x16a4040f1898e,0x10a1b80113d2b,0x437a00451dab,0x1035880e785aa,0x10a5840e1892f,0x14b0b9e302045,0xe0815ec3116d,0x92b1a60c08a,0x90035e74b046,0x5331c93b550,0xe404062335ec,0x9331c583544],[0x41ee6b16a4a0e62906208063400ad,0x41ee6b16a4a0e53046400861c0465,0xdd0780c70944d4248b53020c20a5,0xdd0780e569188088cb5242102425,0x96c734c538c084a88f8042602445,0x41ee6b14b28c493050401c61c2464,0x218b6b864018e2524b07842604382,0x15cf635033ad300994020861c8382,0x19cf635033ad30215411006348612,0x220e03c8661da3104aa5a4210c282,0x25cf63468128b00996021c61cc380,0x360e03ca4118234a0ea5b020cc602]),
(0x4a1f930224300c864a08ce0067f0c0,[0x644956f68500,0x415992e61140,0x2272d4618189,0x6b23dc242420,0x121238021bd4b,0x16413c030b909,0x837a4055a1a1,0x1225840e1914f,0x8958c0f708a1,0x4172ce61a989,0x140618b011da1,0x100694d021d83,0x837a5055c1a2],[0x19cc5b462514f0784044240d4204d,0x11cc83d474240b6844530c0e02145,0x11cc83d474240b6844530c0d82445,0x19cc83d474248b684031140dc244c,0x19cc83d474244b68c810140d42544,0x1d8e6ad45188cf811010240d4c007,0x1d8e6ad45410cf804031240dcc103,0x18e7c10951c8d594c110c0d8c105,0x18e7c10951c8d594c110c0e0c405,0x98e7c10951ccd584032140d4c501]),
(0x4c0f89a212380041a506843e800ee0,[0x4119d4b039ed,0x16253c61438e0,0x6b508a00b0ee,0xa64c06d638e0,0x224016a73c6d],[]),
(0x480f89a212380041a506c43e800ec0,[0x224116f028ed,0x415bc6750088,0x417ac0751068],[0x418e291416a16649de31000dc106c]),
(0x440f89a212380041a586843e800ec0,[0x1251b1a603a0a,0x224354e22c60,0x6629d2d63880],[0x98e7c1034a8e66aca10100d4106c]),
(0x4c0b8982123804432507046d201b81,[0x1e35844a02087,0x870358610603,0x100708ad5a60a,0x1437844b221c0,0x1e311d4b02024,0xf11d4b82184,0x6e12c874342a,0x6b5044f720e0],[]),
(0x4d19898210b80846260704ca20168d,[0x14b23dc310028,0x16f50d81400e4,0x6b23dca3a020,0x10e229a01992b,0x1eb19d4402041,0x10a238405bd23,0x4e419646a8e9,0xec8082f31560,0x1a50c0091b8c7],[0x19454244138c0c7920e6ac1c05045]),
(0x4d19898210b80846260514ce00168d,[0x6b784883a9c0,0x8b40c4f500ee,0x68239eb6a820,0x8b50c4f020ee,0x1634048f028ee,0x4a0308b4a1e6,0x1eb11d040a86c,0x148238401bd2b,0x10b53dc301022,0x88501c37ada2,0xd2986748490,0x2076182503da2,0x9331a513a0a,0x256820748d8e],[]),
(0x4d0d88c2083880432305846a3045a9,[0x6b728e1401e2,0x4e43563028e4,0x4343dcb028e6,0x16f50c01130e6,0x6b78827301ca,0x6b5044f020ee,0x1c311d4b6a020,0x16243dc3028e6],[0x2dae83cc508c0c121243a803c2445]),
(0x4d19898210e23300260624ce00168c,[0x476183003da4,0x1eb1a00151c44,0x1c9088ad628c8],[]),
(0x4d19898000623300a60624ce00b685,[0xe3886c6950b,0x47010cc7c1cb,0x16343dc4028e1,0x1047894b60dc0],[]),
(0x4d19810a10a23300260634de0032c4,[0x18783c2201885,0x815886803987,0x4c805203bd06,0x885bdc300542],[]),
(0x4a37930221246201cc098e006dd026,[0x22725aa2180b,0x22718a452c0d,0x16923c050b862,0x4172ccd22809,0xaf48c8b60900,0x4e091a65a809,0x1c20a8a93100d,0x1e558c8900988,0xcd540070b902,0x41711a62a80b,0x2270165691ea,0x4e0ad4d49805,0x417192452ded,0x4172969315ed,0x417352b515e6],[0x11ca5b12541a0269c6103c11c2548,0x88e7c1ac5a8c91a0e1014130c508]),
(0x491b898a10a23300260634ce003284,[0x1256c02653980,0x1820408f320e9,0x835bc2853980,0x1208eb60da8],[]),
(0x491b890a10a23300260634ce0032c4,[0x241ad8770048,0x16443c23038ea,0x41020eb4b48c,0x1870408f30c45,0x140715636a1e9],[]),
(0x1a37131c46300d3018898e006c5026,[0x4b0b14e49805,0x162098a45300e,0x225a8a971006,0xaf60c8902da8,0x415b14e298e4,0x147339b010061,0x85481ec12d01,0x1246140f0ada2,0x41598a47300a,0x8c5940f0a502,0x411a8a973167,0x41598a4530ee,0x1e54b58402d03,0x225a4ca238ec,0x415b0ce4a804],[0x8cd83dcb628882a4e100c130c908]),
(0x4d19890a10b80846260704ce00b2c6,[0x14b4080f08d84,0x10b2086a039e1,0x1eb21d4202183,0xd04b1a5100e1,0x14b43c201b984,0x88538030bdab,0x8a5b9e800861,0x14112568311cc,0x19030807095e9,0x8b7894800c27,0x4a0ae0c425e4],[0x35443310771560125e38042ac042b,0x8a5b8a7620cd125f01842ac808b])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_21 : List (ℕ × List ℕ × List ℕ) := [
(0x4915898210380446260624ce00b28d,[0x10b1b9e402841,0x10a0b9eb00c89,0x8b78868029c7,0x68538045bda1,0xa1539891c0c0],[]),
(0x4a29930220300c8c4c098e006dd026,[0x224900f5960e,0xab0b9e911060,0x41041ca624cf,0xa95b80323da2],[]),
(0x4915818a10380046260624de203285,[0x164505e3020ee,0xb03b58600523,0xc56a43071d80,0xb00b00a38d26,0xe00c08332ded],[]),
(0x4907898210380046260434ce00168c,[0x68239eb6a820,0x1e459d4302202,0x16f088683808c,0x1ae11829220a0,0x6452e0f400ee],[]),
(0x4d0d888a083880432305846a3061a9,[0x1c359d02029a1,0x1c240c8d580ea,0x6a119cb0202f,0x16a3044303dcc,0x1a4714093a202,0x437a0eb301ca,0x4371d4b6a1e0,0x14b400cf10d8e,0x4b53dc3020e6],[0x2d8e83cc508c0d121243a80442445]),
(0x4d0d888a083880432305146b1061a9,[0x6b70548388c0,0x68119cb0282f,0x6e4044b028ed,0x4371d0b029ed,0x4b539e3018e8,0x10b119c37a820,0x6e135683a825,0x4b7a8e3301c8,0x6b33c20120ea,0x1ae3882301504],[0x256e83dac31caa1048302005c2445]),
(0x4c13898a10b80846260704ce203286,[0x4b21d4f0a180,0x14b438441bc20,0xa64b590080ee,0x144409cb78c20,0x1641a8ef70048,0xa069d211b990,0x16a1050463dc0,0x1820a8eb019e9,0x8b50c4f720e0,0x1444384b1bc20],[]),
(0x446da6004268c08760c88304b70241,[0xca28d8f70022,0x6f1114601429,0x1c53296c180e2,0x1c55098031d03,0x167431b02802e,0x43019242b5ee,0x433288f2812e,0x435192f2808e,0x16ac64824c7,0x1c5029071ad82,0xd4a062391d0],[0x260e7a0c2230e50046b5345541225,0xd885ba0d7a4263a8a40083342245,0xd885b8265260d3bca40083342425,0x160f1a96773589418410103b03025,0x160f1a98933567438410103b03205]),
(0x446da6004268c08760c88302b70601,[0x1c53296c100e3,0x433288f70125,0xae518ec18162,0x14530d8f70022,0x43028892b5ee,0x1e35082928086,0x1a802d2470a07,0x6a1152f3002e,0x10b041cc218ed,0x2199a45250e,0x16c710e131608,0xe0685cb820a9,0x8d4a02010d70],[0x260f69401411871296670c3000415,0x35f0281c9590c7130281a83ac0455,0x3e0e01167188a8329896841941015,0x41ee6b16a4a0e6290620806381055,0x3e0e01167188a8329896841901215,0x41ee6b16a4a0e62906208063c1415,0x260f69401411871296670c2f84415,0x3e0e4a18a68866380a40ac1e44b01,0x41e05a4a8219aa3b0620b8608c809,0x41ee290c2035680a54760c610c901]),
(0x446da6004068c08760c88302b70609,[0x6f524c201481,0x623288f70125,0xaa30d8f70022,0x43710a66a9e0,0xaa73066009e7,0xc57304a58de0,0xc2710a3429e0,0xaa7b04608dc0,0x1206903011de8,0x18e5982541d44,0x10b71c8c01a0d,0x203b1302b5eb,0x1451982f1018e,0x1a90404438d01,0x8d425c012c70],[0x8834ba0579c0c6a16a30428c2252,0x8834ba0579c0c6a16a3042842254,0x41ee6b16a4a0e62906208064022c2,0x35f0280c7611c912c281a83ec2454,0x883020eb3412c538ad78428c3016,0x41ee6b16a4a0e6290620806443054,0x883020eb3412c538ad7842843206,0x41ee391030ada6131454806443242,0x41ee6b16a4a0e6290620806483244,0x35f072c81198a9400e26283ec3282,0x41ee391030ada6131454806403414]),
(0x446da6004268c08760c88304b68241,[0x1ea3044361520,0xae3296c180e2,0x625192f2808e,0x1e6184aa20980,0x1c5508071b106,0x43011464b9ed,0x1075b4ae83040,0x1e65044361490,0x18501cca5bdc8,0x1a4020698044b],[0x160f1a96773589418410103cc3026,0x160f1a98933567438410103c83206,0x35f030503601cb4914229c33c4092,0x41ee28924381aa40563618624409a,0x3c034356e3a9862260510437440d2]),
(0x446da6004268c08760c09302b70601,[0x1ca2b04638d00,0xae3296c100e3,0x1462b04e00d0f,0x1e31148052426,0x14673065409e0,0x62010a66b9e9,0x433288f70125,0x435192f70085,0x20101c8963dab,0x43024aa6b9e4,0x10069c498114b,0x167041cc69501,0x203b1302b5eb,0x15c0ac69de4,0x204bcf01b584,0x123d704b583,0x1c94288263467,0xd490f018562,0x7685cb820a9,0x160691c881cc1],[0x98a3ba0d78169414640982f848a8,0x98a3b9692820d43c640982f84b80,0x41ee6b16a4a0e629062080664c888,0x41ee6b0e62216a2a462080664c980]),
(0x446da6004268c08760c09306b68201,[0x1457304600de7,0xc57b06a009c1,0x62010a64b9ed,0x1c53296c180e2,0x435192f70085,0xcf1854520980,0xa67898b185ca,0x14e11cc540d80,0xc31148f7002a,0x123d704b583,0x806ac61424d0,0x1a8040475b924,0x1076c00b4b982],[0x360f280880ad4239869730268202e,0x41ee6b16a4a0e62906200464020aa,0xa0f0298933567438a41843903016,0xa0f0298933567438a41843943026,0x30827c06a3200149dae5944f830a2,0xd885ba0d780263a88512433442a2]),
(0x441fa30064280cc66189003c07cf00,[0x2243d6518184,0x835242f00906,0x2223dca18188,0x641290f70121,0x227b06a291c0,0x834242f68940,0x1803b8ab54046,0xc70358e4a970,0x9835e831487,0x583d6c49c48],[0x410b0346a624af718e11105701485,0x15cf8006222ccd61c295202042245,0x8c47c0aa62d000b5c919c52c3045,0x15491b0086ae0e784463905703405,0x35f04956661c0e404432283144245,0x214b2b1e6810410246d71c52c8485,0x184b1920e03cac6a5470a0204c085,0xc75b12f2c1a870c81128314c205]),
(0x4467a6004328c087e060c302f59200,[0x417914619409,0x417952351006,0x1e20986452405,0xaa73026389e0,0x1246c023409e0,0xce2a96c10101,0x1e20a4aa19804,0x2278cc522809,0x69234100bce2,0x4179523311aa,0xc55380c0bd62,0x1a9190f008102,0x227a88930c05,0x417a4ca195c4,0x417a4ca19404,0x417992428c0a],[]),
(0x4c5188321038205820c46709c09789,[0x16f328e440185,0x1c851521581a6,0xa85182e7ada0,0xa8584ce7a9a0,0x14b2bdc608088,0x1eb510a6620e0,0x1c80b5651a8c9],[0x15cf635043ad22500301986302415,0x320f7354941cc520c4102c2442451,0x35cf0154b391224303019862c2605]),
(0x4c5188321078205820c46709c01789,[0x166790aa021c7,0x1e5404cb828e0,0xcb510af720e0,0x16f530a1220e0,0x1654182f728e0,0xa833da053a0b,0x30030a74b5e3,0x1831097b547,0xa17a01059daa,0x1055182e7ada0,0x1c06a4c819542],[0x34810194b28c4f4313071c6240455,0x41ee6b16a4a0e62906208064c0485,0x320f7354941cc520c4102c2442451,0x3e0e5a8a44082d181276181544451]),
(0x4c51881a0138205820643709620ee6,[0xc571d4b021ed,0x1eb510a660ce0,0xa379a08581aa,0x1eb328e418188,0xcb5148e400ef,0x1c6580a83a9a4,0xcb728e4405e5,0x60425ea69990,0xa6520035bdae,0x2004b103135e1],[0x41ee6b16a4a0e6290620806500225,0x41ee6b16a4a0e4184062886280415,0x41ee6b16a4a0e62906208065840a1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_22 : List (ℕ × List ℕ × List ℕ) := [
(0x4c5188320078205820c46709c09789,[0x14b790a6621c0,0x1c629d4b6a080,0x282a9a07c12b,0xcb79487501c8,0x14b43dc608085,0xab7a0e6501c1,0x1055182e02daf,0x120831011b542],[0x41ee6b16a4a0e6290620806540415,0x320f7354941cc520c4102c2442451,0x34810196a4a0ef1b0b07086242454,0x41ee6b14b1a0062912209c64c2484,0x41ee6b16a4a0e62906208066040a2]),
(0x4c5188321078205820a46709c01b89,[0xa8538265bda0,0xa609d4f6a160,0xcf59d4522020,0x16a79106615c0,0x143d303358a,0xa8505c602daf,0xc82b9ea0056d,0xca43dcb08085],[0x41ee6b16a4a0e62906208065c0225,0x2a0e03da2410232ad2761815c4071]),
(0x4c5188320078205820a46709c09b89,[0xc57354802c27,0x16f510a6620e0,0xa80b54683dc0,0xcb79d05029c4,0x1055180e0adaf,0xc55200173dab,0xc8505c57ada0,0x9831011b542,0x1c4008cb4a8e3],[0x41ee6b16a4a0e6290620806680225]),
(0x446da6004268848760c88306d68241,[0x1e35082930085,0x451a9ae300ef,0xca28d8f1002e,0x1e33044a21520,0xae51c62019ac,0x6f124ca01424,0xae3304a58ce0,0x1ea30c0113125,0x8900e01121ed,0x623148053dae,0x60128893342e,0xae11cca00d8d,0xae3a9a062c62,0x433288f71520,0x6a1192f2802e,0x11059c8d60520,0x200425813aded,0x2080118b69c29,0x20802d2d090ec,0x120835e438448,0xae635433984b],[0x360f5180261563484e87102c8043c,0x5006bcca288875a5cc80c49c202d,0x11a283d0b480ac0a8c770c53c20a4,0x41ee6b16a4a0e62904300463820a5,0x41ee6b16a4a0e62904300464420ac,0x11a283d0b480ac0a8c770c5402284,0x41ee6b0e62216a2a44300463c2285,0x8c47c0aa601091adae38453022a2,0x11a283d0b480ac0a8c770c53422a4,0x80383ce47056d629282984102305,0x15f06810b0a542330677102cc2306,0x41ee391a662d03104aa0246402384,0x15f0601c95b4623902832828c2425,0x25ed3050a138e56008b80c438242c,0x31287c0251100638dcd52c4e024a4,0x154280dcf59801391286b03f830a4,0x360f5180261563484e87102bc4438,0x1a883d2c708eb518a41843acc012,0x15267c02a008e81b1a472c300c01a,0x1a883d2c708eb518a41843a4c032,0x38485306f011a15c0e62a42f4c038,0x41ee6b16a4a0e629062080674c052,0x1a883d2c708eb518a418439cc212,0x218d53dcb80c47300a40a44e4c830,0x218d53c27009cb340a41a4500ca10]),
(0x446da6004268448760c88302b70601,[0x14f184c500989,0x1457304600de7,0xa67304a58de0,0x1e3124aa21820,0x430388d2a4ca,0x1ea2844361920,0x14530d8f70022,0x9690f01a022,0x623288f70125,0x10069cce80989,0x10090eb7b1a9,0x120821e468447,0x10d0096e49cc4,0x10d20966481d0,0x1686b80639190],[0x160f1a96770189418222343b042a2,0x360f5180162c8910ce87142744434,0x3e0e08169288864358750c1744828,0x3e0e181672904832989684170482a,0x40436bcea48024599c861462c48a2,0x41ee6b16a4a0e62906208066c48a8,0x41ee6b16a4a0e6290620806704aa0,0x2e0f08066509253b9a46203704c28]),
(0x446da6004260c48760c89306d68201,[0xaa7304638de0,0xcf1854500984,0x14e11cc568d80,0xa650d8f70022,0x1c53304a00ceb,0x1e31192450025,0x43524cf69480,0xc57b06a089c0,0x104a1e169187,0x46a0698082b,0x43010a66b9e9,0x6278545218e9,0x142181c5798e9,0x623288f2812e,0x4a195ae300ef,0x110580243b52c,0x208005a961c8b,0x2080358b204e9,0x168041c70b584,0x4d540663b889],[0x15cc809643254f19c016a04d02094,0x9ac83d0b480663a8857044f820a2,0x9ac83d0b480663a8857044fc20a4,0x41ee391030ada61314502464420aa,0x41ee6b16a4a0e62904300464820ac,0x9ac83d0b480663a8857044f422a4,0x25ed3810b1b8c52054c808438242a,0x39af40204530e2314235a4480242c,0x15cc809643254f19c016a04c82494,0x31287c0271100628dcd52c4e824a4,0x38826c06a3200179d6c49445430a2,0x38826c06a3200179d8b49445c30a4,0x29cf081092c1ac11d633101c83422,0x31cf281423c1a45a4614181683424,0x360f20162714c84b0e11a827c4b40,0x1a883ceb3092c538a41843ecc012,0x41ee6b16a4a0e629062080678c052,0x1a883ceb3092c538a41843e4c212,0x1a883ceb3092c538a41843dcc222,0x218d53c26009cb3c0a41a4504ca10,0x20ad53dc481ccc580620a450cca20,0x412a6b1e87148730c4102c570cb00]),
(0x446da6004268c08761c41306b70201,[0x142191c64940f,0x4353dc5480c4,0x4450d09781a6,0x1e61854500984,0xa67306a589e0,0x834854f688c0,0x1421bdc549804,0x661148f72820,0x1e62854360880,0x1e3119242a820,0x14313dc549804,0x1003b92d5c04c],[]),
(0x4437a300612860c1f066018c0dd026,[0x41428a4781c9,0x4a0912f72005,0x414a8c0435cf,0x857304a585e0,0x1e848c4a004b0,0x4a0a1c579009,0x480a4af0114d,0x4a0bdc541009,0x414a8ce4348f,0x4a0912873c05,0x225152f2200e,0x2a121c4794e9,0x222390a03ca6,0x1481152f08064,0x22521c5791a9,0xaa2310f70860,0x2253dc4414c9,0x4153dc5490e8,0x1411152f220ee],[0x2dae41c0553050325e32040440499,0x2dae41c0553050325e320403c4419,0xca83d65724486b0e3204044c089,0xca83d65724486b0e320403cc091]),
(0x446da6004268c08761c01306b68201,[0x661148f72820,0x1e6284430288c,0x49520643bda0,0x834844f028cd,0x142199242bd0e,0xa67304a00deb,0x1e3310a20a920,0x6f1192402825],[]),
(0x441fa30064280cc67185003c07cf00,[0x64521c278409,0x8a1892f72001,0x417308a00deb,0x834a9a6401cf,0x227a96c195c4,0x4f428a118184,0x835052873da2,0x830a90f70122,0x10979200195aa,0x64728e60b522,0x1432052813cee,0x227b08a2a1c0,0x1441a1c24840f,0x6a23dc1488e8],[0x2dae41c4953090794c100c0480487,0x1aa83d6c7244838c85304054c085]),
(0x4239a60280240c1645903c05ee40c0,[0x83139e9018a1,0x411980f4920e,0x64784a9101c6],[]),
(0x409fac028420b021c862c5c5f040c0,[0x4171d2d20143,0x64798ac10161,0x22238063bd23,0x8313c07338a1,0x643382203ceb,0x2279c64519c0,0x20062969299af,0x1a80152b3ba0a,0x41339e3490e0,0x643bc412b8c0,0x8333c0c0aca2,0x1206a91012d81,0xa4b590120a1,0xa062d10229a3,0x1602b20823523],[]),
(0x411fa30284223081e068ce0207f0c0,[0x414b9e30110d,0x8343c410392c,0x22724cd20143,0x414b94d180c4,0x837a00c09562,0x6472121589e0,0x2223c091b948,0x55b1b019d44,0xe60350b831ca,0x150035e533127,0x1227288130ded,0xb2b2071b4c4],[0xdd0781095a82d618e428820c20c5,0x54b7818d83869418e428820cc105]),
(0x4599a18240670105780300c2313685,[0x143205076b9e0,0x8a40c4e381af,0x10f3a48a00c4c,0x1471a02f71120,0x1487886449dc0],[0x3e0e49948690a202d871842040255,0x152072cc753d0d20c418303d4440d]),
(0x4599a18240670105780300c221b684,[0x8a1b50e01c41,0x14f208e800d21,0x16d012021982e,0x14440c0e789a7,0x10f5246711180,0x1650182c68e0e],[]),
(0x458da1824227010378030062341789,[0x14811c8f00d2e,0x1c35082d38168,0x43411ca01daf,0xea78443021c9,0x434388a03da7,0x625388d40167,0x4a400833b9af,0x190494060916f],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_23 : List (ℕ × List ℕ × List ℕ) := [
(0x458da1824227010378011062341789,[0x434388a03da7,0x148218624bdc0,0x441b50a5bcc0,0x2061d654c1cf,0x6e11da052c28,0x10a38d2f70082,0xa102d2c69e0e,0x4a1a00e7b4e4],[0x29cf69c22331688012329020c04aa,0x3e0e499486948010d6c09c20408aa]),
(0x4599a18240670105780110c601b684,[0x1e8208ea08d20,0x1071a98f70124,0x1ae00c4a2988b,0xa0331ab4b827],[]),
(0x4599818a40270105782300c611328d,[0x6e51da1400a4,0xe81b1417b920,0x148788e400dc9,0xc50b5900256e,0xe35200f0918e,0x1077a46a0102c],[]),
(0x45e1a0324067011471006300a71b89,[0xc53b82a43da0,0x148790e6015c9,0xea2a02f3012e,0xef4298930025,0xca4148e381af,0xe55382603d68,0xc50b9475bd0d,0xa672d470202d,0x2533d6053587,0xc7505c50216f,0x62035305b08e,0xa132de76a990],[0x384a6006133d28391a582c284c211,0x384a6006133d27411a582c27cc221]),
(0x45e1a01a4127011471003300858ee6,[0x1462b50e19c80,0xa71b0cf5a900,0x1c6534e502164,0xef5206928186,0xe65386503d68,0xa331c0b7b58a,0xe5339ea00d0b,0xef1a4aa0190c,0xa333d703b58a],[0x154903466220271317073c57020d1,0xcc50242b1118d520f073c56020e1,0x1969509ec3b503241c101425c28d0]),
(0x45e1a0324067011471006300a71b41,[0xa63a96e781a8,0x14f3202428127,0xef4298930025,0x14833c042b927,0x1463bdc809480,0x1e8500e549984,0x62041cd62c89,0xa0721623b58a],[0x41ee6b16a4a0e62906208067c2244,0x212b635ee80867300a40a859cc030,0x18e9535ee8086b600a40a0590c210]),
(0x45e1a0324067011471006300a69b81,[0xa74398033d6a,0x1ea3202428127,0x1c62b50a01c8b,0x1c6534e522160,0xa0304ef6a98b,0x10f524a721980,0x107031454b9e2,0x18012d07824a3],[0x41ee6b16a4a0e6290620806802244,0x1869535ee81c4c580a40a05a8c060]),
(0x458da1824227010368230062341789,[0x6a70507009ed,0x10272d4331c80,0x6a13dc702024,0x1c3134ea0202b,0x1e75202910183],[0x29cf69c22331688012321420c02aa,0x41ee3348c0a4655004b41c1e4488c]),
(0x45e1a0324067011471005300c69b81,[0x1c62b50a01c8b,0x1e83282428127,0x1474392033c45,0xc571dab4040a,0x10f2b14709920,0xa033d613b58a,0x43035307308b,0xa63a96e781a8],[0x41ee404e600ca2511ab4b064000ad,0x41ee6b16a4a0e62904300467c2094,0x41ee6b16a4a0e62904300468020c4,0x360f3308919d02080ab7282845029,0x40a61052b035446206f71c560c029,0x1869535ee81c4c580a40a05b4c060,0x18e9535ee8148b60c41020594c210]),
(0x459b218a40270505780300c6113285,[0x1c41b50a58440,0x1441b50e01c4f,0xe87b08302829,0x275006e410a9,0x26c14f3112b],[]),
(0x4599a18240a70106780300c231168d,[0x10a21c4f1812e,0x16d2986e80480,0x677050a011e5,0xea1a02f70124,0x1e83a48a00c4c,0x1c35102d38168,0x1ab7182500e04,0x1cd1ac042a8c1,0xea43dc349020,0xc062d0282485,0x1206202731542],[0x883004e532da98298f72029c1301,0x35f0714e3029664092c0903343301,0x198b2880d09d248214f70c31c4405,0x41ee6b16a4a0e6290620806884c05,0x883004e532da98298f7202985301,0x3c016a16e3c069518446143805405,0x4080634cf0a0692a9623b861c9301,0x3c013b0c5691c85404958c54cd001,0x41ee6b16a4a0e629062080694d101,0x3c85408e11a80b6c0cc7244f0d201,0x3c036998538a0a4388b484548d401]),
(0x4599a18240a70106780110c231168d,[0x8e1b50a59cc0,0x14821c4f1812e,0x677008a2a1e1,0x1650c1cd60cc0,0x8a40cce381af,0x10f3a48a60c40,0x10a79122180c7,0xf3a48a08c4c,0x16d281c330490,0xae1b50a59cc1,0x6e3808a2a1a1,0x1cd1ad44280c1,0xc83a9892144e,0x12c01c4f2c101,0xa1731ab48e07,0xc0488b0531a8,0x12c7c102080c7,0xcd5b84404145],[0xda9599888148a73c0111c58808e8,0x40803058e6a0692a9623bc61c1330,0x41ee6b16a4a0e62906208068c21b0,0x3ca26a16e3c060618245243802270,0x41ee6b16a4a0e6290620806902330,0x25ed18081809487316531c47428a0,0x25ed18081809487316531c47028a8,0x41ee6b16a4a0e62906208069828b0,0x3c08229671b130099cd11419828e0,0x41ee6b16a4a0e62906208069c2ca0]),
(0x45a9a03a4027011471003300659ee0,[0x10a3b9e619480,0xa83a80f1b0ce,0xea2bc6803926,0x10a31c8f2812e,0x415c1cd60c80,0xe550de80198e,0x6571c2b4358a,0xe81a4aa0b9ec],[0x40a61052b03544620e37b85602245,0x412a20da601c480b1657b85702285]),
(0x4599a18240a70106682300c231168d,[0x1c35350409d60,0xea78503491c0,0xe37048a2a1e0,0x6a3848e021af,0x1c442d4331da0,0x1c41a1ab380ca,0x14743dc349020,0x10a21c4f70123,0x4602d2c6c104,0xc494500bd67,0x166030822b510,0x189040e1315e2],[0x160f539893044d1a0e402c3fc08d4,0x41ee6b16a4a0e6290620806840cc4,0x31cf6a42241cca82c602141b420e8,0x90d005ca495661919079c3a020f0,0x15f0191893044d720eb0282a821d0,0x21cf4ac8a618a180c403b467821e0,0x21cf4ac8a618a180c403b467423a0,0x8833810532da98298f70428028c0,0x39af20cac4044982d4701845828d0,0x19a552dee230613a40880842828e0,0x3c030a92e614885c0c768837829c0,0x2daa299ee220413a40c80c4302cc0,0x41ee3348c0a46552c4041c1e048c4,0x41ee4008a08cad588c961c6404c84]),
(0x4599a18240e70106780300c2313684,[0x6a3b82443da0,0x643b82a43da0,0x496202f04146,0x20c4982203d65,0x2000ade22a58d,0x14e2050768d22],[]),
(0x4599a18240e70106780300c231168c,[0x12c09c4f2c100,0x20112d2c03cad,0x12c815e1008e6,0x10a3912f70043,0x1828012f3050b,0x16d70cc428801,0x10f3a48a60c40,0x496202f04146,0xcb0359071444],[0x9490046f690ce414ec5c03641303,0x9c85b0090b4a3828ef21810c9103,0x1102834a663d4071c291ac0d0d003]),
(0x4599a18240e70106780300c221b684,[0x14f2200218527,0x1824983003d68,0x190488a678161,0x1075392023cc3,0x1e83a98918044,0x645380d40567,0x12c104ce7a0b0,0x1650406d63826,0x1c30296d41487,0x12c31e08289e0],[0xa0f005697148c69cc34283601303,0x41ee30ceb50829610a06a01844805,0x11cc83c011a8ab389096980e09103]),
(0x446da60242241908e0cc0302b40631,[0x657044a019e7,0x1ae5982541d40,0x143784c5009c9,0x623298f2812e,0x14570c01335e2,0x43031464b9e7,0x961c901a022],[]),
(0x4599a18200670106780300d6113685,[0x148708e400de9,0x143405c401daf,0x883b9ea18440,0x8a1b9e768500,0x14879c49201c1,0x14e410c21a5a7,0x1481b9e438440],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_24 : List (ℕ × List ℕ × List ℕ) := [
(0x4599a18200e70106780300d2313684,[0x8a088ef68d00,0x10a3a48f70c40,0xea1bdc801121,0x643b82a43da0,0x14443c6703822,0x1a05886433950,0x1e83a48a60c40,0x83385ca7a1a0,0x1441bdc103447,0x1650406d3382c],[]),
(0x4599a18200670106780300d2313685,[0xea1bdc809120,0x10a7086401de9,0x14e208e800d2d,0x643b82a43da0,0x1ea21c4818121,0x1650186d805cc,0x1ab2ba0618440,0x1433b82403da8,0x64385ca7a1a0,0x2e2b1ab38c49,0x189019e881c45],[]),
(0x4599a18240e70106780110c601b684,[0x2020ad2c03ccd,0x20c498222bd60,0x10f488ea0808c,0x837054859ded,0x20c0944903ccb,0xa602d2c69e0e,0x1e82282238123,0x64521ae78167,0x20c118295bca0,0x830296d785c7,0x41831ab79009,0xab682060b983],[0x9616b20623d43495070386682c80,0x9ca83c080b46559d2c3101189103,0x3549810071bc257190b608080d003]),
(0x4599a18240e70106780110c2313684,[0x12c09c4f04105,0x10a3912f1804e,0x201131ab780a9,0x12c815e1308e0,0x64705475a1ed,0x1891183043ca0,0xe1b50a29ccb,0x41b50a09c4b],[0x41ee6b16a49d03118a101067c0c84,0x9c6004e440d305b54c7940f89103,0x98972ca8519f000c8169c0b4d003]),
(0x4599a18240670106780110c2313685,[0x8e1a96d40047,0x1483bdc400c49,0x25031ab48e07,0x144438023bda3,0xe32382043caa,0x144708e868de0,0x83381ca0a1af,0x14871c49199e4,0x10f3a98918044,0x10a7086401de6,0x8a1b9e869c40,0x837b4ea0a1cb,0x16d00864805c6,0xa062ce182466,0x18903cd039441,0x371da542c2a],[0x41ee404e60146b6a84c4906400c8a,0x260f180817096c69cc55202f8288a,0x198b2880a0a4f02350e78c318440a,0x198b2880a0a4f02350e78c314448a,0x41ee304e268d2a2b1680101e0488a,0x41ee6a40361d053288112c6844c0a,0x98a0056428d303b50e7982ec5302,0x40084ad8a690662bce20b868cc40a,0x41ee6b16a4a0e6290620806a0d002,0x40084ad8a690662bce20b8698d00a,0x41ee6b16a4a0e6290620806a4d102,0x4008114cf09c6c5a8896b869cd202]),
(0x4599a18200e70106780110d6113684,[0x10a3a48f70c40,0x1041a82f3804e,0x10f508e400c29,0x1e83854400c4c,0x83521ae3816f,0x643a82043dae,0x15b08283505,0xe81b9ea20121,0xa0339896c0eb,0x1c06a8a61ad24,0x16d28c0e09890],[0x35f0331c951d0520c4102c3d4048b]),
(0x4599a18200670106780110d6113685,[0xe81bdca09120,0x10a71122181e7,0x1e821c4a08123,0x833a82073da8,0xe3405c0228af,0x1650186d805cc,0x1c450c4d40167,0x83701475a1ed,0x1043a98f1844e,0x10723dca08d20,0x2e19da522d28,0x1ab710a301822,0x1ab2b82334080],[0x35f0331c951d0520c4102c35c248a]),
(0x4599a18240e70106682300c2313684,[0x8a0b4e303dc2,0x12c0945003cc7,0x14f3a48140c40,0x14440c4f3802e],[]),
(0x4599a18240670106682300c2313685,[0x6450507039ed,0x8e40c4b381aa,0xef0a98920103,0x1433b82403da8,0x1c450c4d40167,0x1c41a1ab3804a,0x10a21c0f70923,0x83385ca7a1a0,0xe35382023ca8,0x5604d04ada7,0x8a1b9e80804d],[0x883004c83c16f5158d724204448a,0x41ee304e268d2a2b1680101e4488a]),
(0x4437a60249246101e3044032f1e020,[0x41538cd20165,0x1901a56778106,0x8a2b9200bd02,0x22500cd7b965,0x183498e08156f,0x1904a06603d67],[0x41ee6b16a48c4141c062906800c09,0x41ee30ceb5312d104042a018c4825,0x19cc5b4ea48a0f190a10200d49124]),
(0x4599a18000670106f80300d6113685,[0x1071bdca01121,0x6a3900173da8,0x144734e302022,0x10a79122181c7,0xab0186d805cc],[]),
(0x4437a30260240d0a6066018c6c5026,[0x22710e650185,0xaa79068081a2,0x417912c280ca,0x1c52296d08062,0xae5106d08162,0x22624af39146,0x14523da810061,0x16d1c0a83808e,0x20049d0333dac,0x16483dae618a8],[0x39af8240152d07118a32304844419]),
(0x44f1a01a6025810a6880318c6010f8,[0x413b9861a560,0xe6024aa111e1],[]),
(0x441fa30260207101e185013d81cc00,[0x643b92603145,0x225206f010ad,0x831280f71521,0x83101ea2852e],[]),
(0x446da6024264191860cc0306b48231,[0x1433082f0152e,0xa60b46a5bdc0,0x190490e878161,0xaa339e368440,0x1e11a4ca0148c,0x2f1a4ca8148c,0xa61b82a13da0,0x19022568780e1,0x1431152f70026,0x2a3106f0152d,0x437298931de5,0x1ea0a4c381444,0x1ea1992128082,0x62281ea71927,0x12c83ce20a064],[0x31cf6a42244143594e60101ac0455,0x160f53989334683904102c4080855,0x154903466241c713c285b05700c15,0xcc50242b141ca6bd843a05600c25,0x41ee18089289a8330eb50414c4815,0x41ee18089289a8330eb5041444825]),
(0x4437862248240d0a60ec01837c1c20,[0x222298f70125,0x4a28de171120,0x1452342e00866,0x221a4aa3b9e0,0xae2344a0046b,0x225112f70185,0x225112f70d85,0xae5100d08d62,0x110018ed60d69,0xa47a966081a2,0x2228dea0112e,0xc083dab4a0ac,0x20801ccb1b589],[0x8c971e0d780ab429832042fc2089,0x3d6a42466005ac3ba042881e42095,0x2985198e20360f0a12e22c57c20c9,0x8c971e0d780ab429832042f82289,0x31cf6a0014c14612ca321c1682449,0x38820260b38d0553dac09845c2489,0x154203468238cc3be090ac3f82491,0x40066356a4a0872b9e310466c2889,0x360f200c71956e089484b027c2c09,0x168634871c1cf3292111456c8015,0x168634871c1cf329211145688215,0x12b515ee4099031da3204478c011,0x12b515ee4099031da3204470c211,0x204d715e68106062d470a4538c411]),
(0x4467a60201240d18606c0346f40238,[0x22724ca015e7,0xa250dc1798e0,0x1c5309600b4ea,0x4129d4e19920,0x16d7010721606],[]),
(0x4467a60203240d18606c0346f60218,[0x415152e300ef,0xa67342a58860,0x22724aa019e7,0xa610dca785a0,0x1462806f7088d,0x9002dec4246d,0x19022d201bce8,0x412a98f70d26,0x4133dca61523,0x4a339e028d21],[0x2d8e3a80540a064bda32040380435,0xde0834a6611c71242a5a00ec0455,0x15cf4ad8a6c028398041886a08055,0x41ee6b16a4a0e6290620806a88415,0x41ee6b16a4a0e6290620806ac8425,0x12c51568709a67c0e32040b4c015,0x392a18087835817944642c080c025])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_25 : List (ℕ × List ℕ × List ℕ) := [
(0x446da6020264191860cc0316b48231,[0xa6185ca009af,0x625152e300ef,0xca0b46503dc4,0xa67296d10023,0x1432880f70526,0x627a4aa619c0,0xc553dc00b443,0x43724ca015e7,0x12c03ce282064,0x62724aa399ec,0x190201090bceb,0x107040495b98d,0x90031ab4a02f,0x43724aa399e8,0xa61b82a03da2,0xa60b46a5bdc0,0x1ab041c709504,0xc5185ca609af,0x20402d2c6bd01,0x10610e80a5af,0xe802d2c68a0e,0xb3c0ad63828],[0x41ee6b16a498a4188e800468c02aa,0x2dd050c2813da961ca40181b00455,0x8835196773408484b07b026c0855,0x410b1b001215e23b8ca4b45700c15,0x40870a00c10ded539662a45600c25,0x19ae7c148390620818b494248222a,0x41ee204a2428e95b5830181e4482a,0x15006b16a4c024198ef7086988055,0x408d43c6650827700ab4b047c8415,0xa610464438ea5c18d7a4440c022]),
(0x442ba60248246103622c0063d36009,[0x1ea1848530920,0x432296e281af,0x14370445011ed,0xaf5246400981,0x20c02568218ef],[]),
(0x4467a60201240d18606c4346740238,[0x4171cc502869,0x4130dc57a8e0,0x167680702a18e,0x10b690f070d86],[]),
(0x4467a60203240d1860644346f40218,[0x4119cc503dcc,0x225152e780e6,0x1462bda013881,0x222bdca19920,0x80825a862d4f],[0x2dd069c2433d4560c084881b00455,0x2d00098af141a71b1ca22469c8055]),
(0x446da60042641918e0cc0306b48231,[0x145185c6009af,0xca2b5e170c80,0x6f124aa61820,0xa6185ca009af,0x2a790a648da0,0x1433082f71520,0xc57346a0082b,0x622a8e03392f,0x1883a57013880,0x188041c748964,0xec020628392b,0xa65002d1396f,0x187400497406b,0x1ab01481740c7,0x1413106f0152d,0xca2882f68c8e,0x9002d2c6bd01,0xe802d2c68a0e,0x75b0ae83468,0xa61b82b53da2],[0x19cf4a98b6c0a7408830041580055,0x41ee6b16a498a4188e800469802aa,0x2dd050c2813da961ca40181b40455,0x11697c148398a20818d70c248222a,0x39af20cac4020b51c223244444292,0x41ee080456a8cc5a12419c1bc482a,0x15006b16a4c024198ef70868c8055,0xd5031dcb78824281886a44188415,0xc462a12a038e15c18d790448c822]),
(0x446da60042641918e0ac0306d48231,[0x145185c6789a0,0xae12d4638da0,0x1413106f69520,0x1e3124aa0182c,0xaa339e30044d,0xa6185ca789a0,0x4e19cc562960,0x1ea0a4c321440,0x167030ae83448,0x4e1958752566,0x204021e96b02b,0x2a3106f69528,0x432a8e03392f,0x2080358722561,0x208025670b584],[0x8e57356a4998418110784250222a,0x9051c1ca480cc69d647843fc2284,0x360f010c7615634b9020a82c8442a,0x41ee380c36a88c5a1220941c8482a,0x15f019808235c93ac225302844c22,0x19cf601236c0474148a5846848055,0x354b190a203d213a0ce8301bcc015,0x1a87c125708eb51983204288c022,0x2c452292e63d068346101c384c02a,0x1a87c125708eb51983204274c032,0x41ee6b16a4a0e6290620806b0c422,0xc443c12c038a15a14f698454c822]),
(0x4467a60203201d18606c0346f60218,[0x2233dca18125,0x222bdca01923,0x1c5309a00acea,0x22724aa019e7,0xc3514800bd62,0x160690a683868,0x20c2010b78ce9,0x4a33dc119520,0x4128ce03398f,0x1e30104a814cc,0x482de3430cd,0x60790a68096c,0x190201091bceb],[]),
(0x4599818a40a70104f82300c6113286,[0x674398023caa,0x10a23c2713920,0x8a3bc281b840,0x2a409c401da9,0xb28e0c719ed,0x14409c40735e8,0x10f51c4920183,0x1043a8011b84f,0x10750d2078584],[0x41ee6b16a4a0e62906200468800ab]),
(0x4599818a40a70102f82300c611328d,[0x10f5112238183,0x1c32350a01c2b,0x1483a48f08c40,0x10f3b14448c40,0x6e0b50a01c85,0xea1bc2823920,0x107185ea71120,0x1e82298218127,0xe81bc2a63924,0x14371107005ed,0xd0031a548562,0x2060144b4b581,0x2060144b0b1a9,0x6172ce82a9ed],[0x11022b5875196073c2980c2f020a8,0x41ee6b16a49d0530c8100868820aa,0x3d6a42466010ad0b8e28301e420e1,0x11022b5875196073c2980c2e820e8,0x8c471e0d7a1202a86b6042e42268,0x292b29e06788241b5807202502283,0x258d5a9e3014873404172015c228a,0x3d6a01482184e86b8cc8241bc22a1,0x41ee6a40361d053288158868422a2,0x8c471e0d7a1202a86b6042ec22a8,0xc24399e8015825416d724228288a,0x41ee6b16a4a0e6290620806b828a8,0x41ee6b16a4a0e6290620806bc28e0,0x292b29e06784440358870c2584054,0x15f072cc75212d008640b02bc4454,0xa839a0c1b5624914e7843bcc044,0x15cf4ad8a690700a0e600869cc054,0xa839a0c1b5624914e7843b4c204,0xa839a0c1b5624914e7843b0c244,0x14863a20d7b8620a9205b052cc444,0x11ee0b00a808a858cc969c6b4d204]),
(0x44d9a41a442431306188360d81c3c0,[0x226208958c10,0x64339e710141,0x1620c0cd63808,0x83718ea101e1,0x2240d6e4b4cc,0x861b9e712801,0x41734664120b],[]),
(0x4467862242240d1260ec0306740318,[0xce2b44a58460,0x417140730d8a,0x4a33c6103925,0x223146e780ea,0x483dab620c9],[0x242b241866880a78dc541c65c8025,0x242b241866880a78dc541c668c021]),
(0x444ba60242241910e0cc0306d48271,[0x143784a6009c9,0xce5142d10163,0x1e22b14301930,0x1e31280933025,0x44a14183dac,0x62281ea71927,0xec009701a0a9,0x12c0406221de8,0x16d018ee220a1,0x43281ec51d2e],[0x306033c4e0c12442d476946880c34,0x35f072001491425b0e628c2ec4434,0x31ed5a0a63b9420c08302448c4438,0x41ee4152b6b0e41a8410181884838,0x254b33c4e0c184400676946844c30,0x41ee6b16a4a0e6290620806b49212,0x29ee405226b0063c06b2141b0c032,0x39a83982a00a0c28d647a43e8c038,0x39a83982c00a0a28d647a43e0c218,0x41ee6b16a4a0e6290620806c0c430]),
(0x4593a18a40a70106780300c6113286,[0x16d2c0261b840,0x1483bc241b840,0xab33a000b06d,0x8a720030b5e7,0x8a438030bda7,0xe823c2a1b920,0x1111286b0ea],[0x35f0331c951d0520c4102c3d0048b]),
(0x44cda08a202581036c0188630c45a9,[0x147704c300909,0x437296d30107,0x6a41da1301c2,0x16d0044e41070,0x1461bdc740920],[]),
(0x4593818a40a70106782300c6113286,[0x141208e86b920,0x10723c2a1b920,0xe80a48a039ec,0x10a3900f0a46e,0xb28d90699ee,0x14438c2e7a1a0,0x10a21c4f70123,0x1483bc241b849,0x1e83a98920043],[0x280b304e268d302b1c8790214088b]),
(0x4593a18a40a70104f80300c6113286,[0x141409c401da9,0x14419dae78028,0x1715073112b,0x2e034ea32085,0x8a40c2e79da0,0x14438c2e021af,0x1a172c0432845],[]),
(0x459b218a40a70506780300c6113285,[0x645342e01d6f,0x1077a98918024,0x1ea4086401da9,0x647350a585e0,0x144439e301da1,0x834296e385af,0x277010a29123,0x14f208e868d20,0xab0186e8342c,0x883a80f08c4e,0xea4100f0a46e,0x1653040e8346c],[0x3c013b0c5691c8540491ac54c00ab,0x100559d88809c353ccd0a40b8088b,0x21c35a6050094c204c77b46ac08a9,0x21ca09ca9011a678d9058805808c9,0x1102834a663d4071c2958c0d020a9,0x3549810071bc257190b1300802261,0x98972ca8519f000c813b40b422a1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_26 : List (ℕ × List ℕ × List ℕ) := [
(0x4593218a40a70506780300c6113286,[0xe87a98918024,0x8a788e868c20,0x1043bc2a1b840,0x14809c49701e4,0x165039866c023,0x8a1b50f71c40,0x10a385e970044,0x148385e400c4e],[0x346472cc752502096007b02b0048b,0x41ee304e268d2a2b168010210088b]),
(0x459b218a40a30506780300d6113285,[0x10f3a98920043,0x8a439e301da1,0x645342e0216f,0x1c3090ab381a8,0x6443dca005a7,0x1e24a1aa60090,0x6a3b9e40a1a0,0x83734ea021eb,0xc3242512cf0,0x1715075a986],[0x9c6004e440d8b7a5b02a8054540c]),
(0x419b218a40a70506780310c6113285,[0x8a1a1af70047,0x10f3a98918044,0x6e390a14016a,0x6e21d61400aa,0x107228201b92f,0x1e851c4920183,0x834296e385af,0x18900606388a8,0x10f3a48a08c4c,0x165305ae0406c,0x202019e96a98b,0x12c014503bcc1,0x1660145073581,0xa602d2c7402d,0x674002e510af,0x2020352f3314b,0xa6005ab4c1cc,0xee0a46829146,0x1603342583062,0x12b9875a506,0x14f222021b527,0xc02ad2c6844e],[0x3c85408e11a80b6c0cc4b84f000ab,0x41ee304e268d2a2b168010208088b,0x9857a20b69cc30248172846808a9,0x9cd4ae0c790662a0e0504320208b,0xd6a03c2e1188869cac82420820a9,0x3c85408e11814d59a0e4b04f020aa,0x3542191cf5a12031c2c8143e02260,0x3542191cf5a12031c2c8143dc2268,0x24ca4046012c906b1ee29c5802270,0x4008114cf09c6c5a88973469c22a2,0x41ee6b16a4a0e6290620806c42320,0x41ee6b16a4a0e6290620806c82322,0x41ee6b16a4a0e6290620806cc2330,0x8057c124731a3329670a02682350,0x40030910f3094561d2d72c2202382,0x21a33918e099404944b7c06b423a0,0x11f0531ab70448014c349c3244054,0x9cd4ae0c78c8601d015143204254,0x34095b88f09c653204c82834c4854,0x41e162920690662a0e272c6cc4c0c,0x19cf4ad8a68c9011d050046908254,0x15cf4ad8a690700a0e6008690c054,0xda87992c710a20a96081c3d8c844]),
(0x459b018a40a70506782300c6113285,[0x148205e700d2e,0xe87a46a61020,0x647296d081e8,0x147185e80112e,0x14f208e868d20,0x1070a48a60de0,0x1e851c4918184,0x647b4ea5a1c0,0xa602d2c6860e,0x147220011b92f,0x6a21c0e4342f,0x10a19c017b924,0x1c3090a051d68,0x107505e371180],[0x9cd004e440cab7a4d0628038444c,0x21cb388030a586791b0514058448c,0x9cc41c24024cb78cb06a803848c4,0x21ca08043391a67a59059405848c8]),
(0x443da60208246102e30c0262b36009,[0x14572464089e0,0x143139e569020,0x14378485009c6,0x851298f70123],[]),
(0x443da60208246102e22c0263d36009,[0x1c551029180e2,0x8513dca00d2c,0x143118af0102d,0x14378485309c0,0xa47246a009e7,0xc05b062835e8,0x104192c69deb,0x62239e55a80d],[0x15f019189335ca104e802c28c2055,0x41ee391aa02d01308a36246382095]),
(0x404fa62242240d18606c4306740318,[0x67720206892b,0x1676a01071583,0x1407c0c5489a4,0x22724ca395e3,0x4178ca6629c9,0x1ab71c0541a03,0x1ab198ee020a4,0xa6505ae1016f,0x2279580524e6,0x80835ea5a4c8,0x41018e32b1ca],[0x1cce7c06a111896ad0101410811c4]),
(0x444fa62242240d12606c0306740318,[0x411a4ca039e7,0x16d3946e020d0,0x222a98f3012e],[]),
(0x443da60208646103630c0262b36009,[0x857246a009e7,0x6a114cf2002e,0x1ea1940111924,0x10b01c4d819cc,0x143118af69020,0x14520d2f1002e,0xcd5882304148,0x16803590718e2,0xd08ceb341ca,0xa47a46a609c0,0x2c4ba063bd65,0xc81de1598a8,0x107031ab4ba04,0x1007352759202,0x627280d2acc4],[0x35f0331c9514833a04102c3d80415,0x21cf4ac8a6402d3146201c6780455,0x160f619a702c64124287283bc0855,0x41ee391aa02d01118654b06380c15,0x8830052571e0f6b16a3202a41301,0x15f019189335ca104e802c2982055,0x35f0331c9514833a04102c39c2415,0x35f0721262a96c20c4101c3143301,0x41ee6b0c2024a45a8683846349301]),
(0x443da6020864610363041262b36009,[0xa47244a00de7,0x1421b48e31500,0x1ca120a400d2d,0x1c21b48a59500,0x857a44a00dcc,0x8e51509180e2,0x3001dec6992b,0x10b01c4d819cc,0xc078e011316a,0x1614cf3c069,0x2c040a959de6,0x4a191ae01905,0x143038c223da5],[0x98a314ed7020f191090ac2f4088a,0x21cf0b48a3a600288c35b06740c8a,0x15cf6b202018644a8e142c2043380,0x120f439a72818a088cb1a42ec488a,0x41ee305a2624a05a88838c62c9380]),
(0x4587a0c248270101f80240729260f8,[0x1c20a86d42c07,0x1c20b50a19c0b,0x16333590080a2,0x227286d42c07,0x1077a98910081,0x2270d075a9ed,0x41720603adea,0x41721ab50cc7,0x417350a59c03,0x1ab70c8508202,0x1c11296d38c88,0x2e134ea1a0ab,0x6b686061018e,0x1075052f70182,0x22020663adee,0x9620a47c146,0x227194869deb,0x2e12d076a983,0x4173da342cca],[]),
(0x458da0c248270102f802006310e1a9,[0x10f5044349cc0,0x1ca11da4400a3,0x1c219d604348a,0xa401dae4ad4c],[]),
(0x4437a60209246101e3044272f1e020,[0x417296d200c5,0x41514cf70064,0x1c451509080e2,0x222a86f200ce,0x6b698f008182,0xa47a42a609c0,0x1ab30d10100e1,0x855380913ce1,0x19000d073256f,0x22518af69060,0x2b114c373584,0x2270c855a9ed,0x2202d4e195a6],[0x41ee6840662ce4515221a06700c09,0x41ee6b16a4a0e6290620806d00c49,0x41ee6b16a4a0e6290620806d40c89,0x1da5838047a02a5b12219850c2449,0x9ac006067a06a59d242b85042451,0xdac8380b7850931d442884e42489]),
(0x45b1a01a4827010a70820180720cf8,[0x10f5248701583,0x4171c6a5b520,0x4149c0a80dcc],[]),
(0x443da60208646103622c0262b36009,[0x625348e31560,0x14f28443010c9,0x1c222d43415a0,0x14f1848530920,0xa47246a009e7,0xc05c06d4082c,0x1a602d4340450,0xaa20d2f1002e,0x19002568798e1,0xc09cd04bd65,0x20c005077ad26,0x627296d280c4,0xec4c08828161,0x1ea1c0a430921],[0x25ed7146a011071302b818478085c,0x41ee6a424614c041d4312c6bc0c1c,0xdac8380b7850931c851284e42388,0x35f0331c95008341c225943a0408a,0x41ee3052b209ac1a00a39461c418a,0x35f0331c95008341c2259439c428a,0x883005cb440e6530ad7a4284440e,0x304780d287ac0a734c52044cc448a,0x41ee1b42c00945324eb4101c0481c,0x21cf636030ac87518450246c0488a,0x41ee6808a621692986209c6484c0a,0x41ee3818322d01119454b46444c0c]),
(0x4587a0c249270101e88200329060f8,[0x1471206f70121,0x2242d4e31da0,0xea4244f00464],[]),
(0x458720a248271101f80240331060f8,[0x223b9ea021a3,0x417b50a01dc6],[]),
(0x442ba60208246103630c0263d2e009,[0x14571029101e3,0x142190c02b5ee,0x85128ee78123,0xcb6c02800d82],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_27 : List (ℕ × List ℕ × List ℕ) := [
(0x44c7a0c221258101ec0848730c50f8,[0x470a1c67a803,0xe20a86f3200e,0x223990f70c0a,0x6b6a0b008182,0x14672427209e0,0x1e81b047804c0,0x2241d637b406,0x2813da33ae06,0x22419a03adcf,0x2270cc76a9eb,0x413ad4e199a8,0x223a90333dae,0x6b43590080a2,0xa4041cd4a96c,0x10111d633358f,0xc713dca40121],[]),
(0x442ba60208246103622c0263d36009,[0xaa239e348820,0x14378485309c0,0x17290d49cc5,0x432296e781a5],[]),
(0x403fa60208207101e18d0331f1b000,[0x412154f00cce,0x415188f68ca0,0x647a8a1009c9,0x830b9ea28927,0x221954f710cb,0x832858011dee,0x1c02242a389a3],[0x41ee6b0c2024a40ad4341c6342095]),
(0x441f248208247101e18b0231ff8000,[0x41215e3028ce,0x6413dc131540],[]),
(0x458da18202270102f80280e6149b41,[0x14e4244708ca0,0x1c31296d40027,0x1e81114301c2c],[]),
(0x458da18202270102f80280e6049781,[0x10a71c29181e2,0x1c31350a59c20,0x10a19c2f1012e],[]),
(0x458f20a248271101f80200331060f8,[0x223bc68038ca,0x10238de1028ce],[]),
(0x4437a22220240d0c6068498c0ddc20,[0x2270c8502909,0x45221c17a860,0x1c42a96d080c2,0x227a4aa011cc,0x22221c56286f,0x200331ab49d0f,0x16d040a831067],[0x2dd069c24301e3615484881b42415]),
(0x41a720e248274101f803003190301e,[0x223b9ea2a1a0,0x22728e8015ed,0x4179cc0434aa],[]),
(0x441f228220247101e189083c07fc00,[0x44095e372900,0x64115e870181,0x417b46851160],[]),
(0x458da18202270102f02280e6149b81,[0x6a121ae78027,0x10713dca00d2c,0x148704e3009e9,0x1481b9e110127,0x4371dab51008,0x21bd643b58a,0xd0035252302b,0x16023062334f0],[0x4ed53cae1919032c404a05f020a2,0x41ee5a5a602847404a361063c20a5]),
(0x403f268208247101e18b0231f78000,[0x41219c51816f,0x83115e670181],[]),
(0x458da18202670103780280e6049781,[0x1031288f70027,0x1477244828de0,0xe87a44a00dcc,0x10f51c2918182,0x1c219d60534c8,0x627114859ded,0x1e819c2c1112a,0x1660144d611d0,0xc062d2521dd0,0x1835255b144,0x1ab010b019822,0x1646c00618981,0x1ab338822c060,0x1c70246828946],[0x35f072cc75250520c410303a42485,0x41ee6b16a4a0e6290620806d82c80,0x41ee6b16a4a0e6290620806dc2c81,0x8830052d7158783d6a3202745301,0x41ee6b16a4a0e6290620806ecd101]),
(0x458da18202670103780280e2341781,[0xea4246f70820,0x481b8803bcca,0x1471bdc800921,0x10f3806262889,0x627216053487,0x14772029115e3,0x6591c263510,0xa00a96d3c1c9,0xea7a44808dc0,0x62401ca79da4,0x1ab20803305d0,0x1ab20cc2081d0,0x147481c80bc65],[0x2e0f1a807410c24b9a56043c00445,0x21cf4ac8a614d00b46201c6740455,0x160f5b9a901c4c190283283b40855,0x4ed53cae1919032c404245f00c42,0x41ee5a5a6028474046523063c0c45,0x41ee204a2430675012b6981e04845,0x360f330a2020eb204697282685205,0x120f00da229c29629667202e85301,0x41ee6b16a4a0e6290620806e48442,0x41ee6b16a4a0e6290620806e8d101,0x21a33918e0a8c9040a25bc6b4d201]),
(0x458da18202670103780280e2249781,[0xee5244800cc5,0x624288073da7,0x1077a44a60dc0,0xc0591c263510,0x1c2190e85a8cd,0x14313da03b828,0x1077246a309e0,0x205946d61150,0x10772989119e3,0x16d0082474066,0x624388053d67,0x807844362170,0x1e8389861a48a,0x1646983010d80,0xe80194260dc9],[0x8834192c715a083d4b09c27c08e2,0x4ae4bc82419833c00d5a85d80c44,0x21cf0b4853a849800c35b06780c62,0x31cf514262086d800eb4a01b42462,0x31cf5142620c4d800eb4a01b024a2,0x41ee6b16a4a0e6290620806e08444]),
(0x40e722622025c101e60c083180331e,[0xc209de50290e,0xa0b8c56bd22],[]),
(0x458da0c248270102f401806230e1a9,[0x1461850f68920,0x4879c0c51883,0x14819ccf70920,0xca78443021a9,0x474106e0296c],[0x1520728225a1f06b0673103d44446]),
(0x458da18202670103780090e2341781,[0x1ca3a44828cc0,0x4e1b50a01ccb,0x1077a44a60dc0,0x1ca4186249da0,0x624288073da7,0x4e1914859ccd,0x2c024902ade7,0x1ab0404428cc1,0x14e118e868d20,0x10a3a44e00ccf,0x6835252314b,0x2061c8f2c069,0x1e02304808cf0,0x43438803bd6a,0x1ab20cc2801c1],[0x198b1808a7352583ce810431428a2,0x21cf8018a08cc921ca25b46b42ca0,0x98a004887352b83ce628c3085300,0x98b004ca7352383ce82143105320,0x9cf0060b219476350548c650d120,0x40082156f4a8e1634433386dcd200,0x40082156f4a8e1634433386d8d220]),
(0x4587a18203270101f800c0f2941ec0,[0x223a06f7008a,0x1ca41cc9100a1,0x16468cd008182,0x417b50a19dc4,0x16d190b0080c2,0x41721603b48a,0x14772428289e0,0x10a3b80913cc1,0x2220d0f680eb,0x1077a44a605c0,0x16d00cc513a04,0x225a0643b5ee,0x4170d475a1ed,0x10614834bda6,0x2251da07b868,0x1075052f70182,0x227a47039168],[0x9ac00607799681a9242b85002451,0x9ac006077acc3425442b850024a1,0x41ee021a5628c75a4831046702c41,0x41ee021a56194b391231046702c81]),
(0x4599a18240a70104f04300c431b2c6,[0x1c41a96d40027,0x1e85246711180,0x1c3390ab401aa,0x10f3a48a60c40,0x8e50c2d38168,0x1ea2202218127,0x1071b14f01125,0x206035225b025,0x1ae58c2429940,0x8a40c403bdae,0x144181e869c4e,0x1033bdca0148c,0x1071a8a02392f,0x8d7194858c41,0xd0030222b52b,0xd0035850a562,0x4f4814164088,0x4f50d3020588],[0x96e43c66510a081d2c68444820a8,0x96e43c66510a081d2c68444420e8,0x96e43c66510a081d2c6844542260,0x308201d095b4237a9c58184f82261,0x354230c01620ee83d2522c2882270,0x96e43c66510a081d2c68445822a0,0x354230c0161d0e83d2522c28022b0,0x96e43c66510a081d2c68444c22e0,0x360f20d6201d255050e33028c2341,0x19a5089e383807531245a04282360,0x21cf801860a8644944d59c6c023a0,0x354381007289ee3212c0ac2b832a0,0x15f0728015a12d188e433028c4449,0x1cb641471a4a279888684458c00c,0x386a618a8025ed21c500ac2b8c00e,0x1cb641471a4a279888684454c048,0xc442bd6a4382c3a5a08184f8c049,0x1cb641471a4a27988868444cc04c,0x1cb641471a4a279888684448c204,0x1cb641471a4a279888684444c244,0x11ee6a425608680195059c6c0c40c,0x1cad22a0c7a40610dc15a0428c448,0x384a2c18f0250d184e622c280c80c,0x384a2c18f024ed1850622c288c848])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_28 : List (ℕ × List ℕ × List ℕ) := [
(0x4599a18240a70102f04300c221968c,[0x874398650163,0x1c3534e402161,0x6e390ab401aa,0x20835e25a545,0x10f5248710d80,0x144308e8839ed],[]),
(0x458da18202670103702280e6049781,[0x10a7a467089c0,0x4351dae4016f,0x1c23ad43021a6,0x10f184ea20920,0x1e8184ea2092c,0xea7244800de5,0x16d008a61c1c4,0x43734ea2200b,0x1ab3080e21470,0xc55b9876c120,0x20c02566790a1,0x1cb388a61b1a8],[0x19a5089e38380a3a18922c42808e2,0x2022581cf4a867634c52406b00cc2,0x31cf514262086d800eb4241b420e2,0x1da5838047ad814244332850c21e0,0x35f0331c9520e020c225943c44062,0x4080304aa7a167635c31246144162,0x883005ca42d90398ad7a428c4446,0x19a5790208386b3a12c1284284862,0x3e0e0a86603104594e968816848c2,0x41ee68085628c85a46209c6444c42,0xc228308a4bd0d72ce62804348254,0xc228308a4bd0d72ce6280424c444]),
(0x4587a18203270101e88280b2941ec0,[0x225350e01d63,0xea1206f70520,0x4142d4e21da0,0x223bd6853883,0x1471a44f00505],[]),
(0x458da18202670103682280e2341781,[0xea72468009e5,0x4e1a1ab380ca,0x1471a02f70122,0x1077a46a009cc,0xea7a44808dc0,0x62521ae78167,0xd5c06428826,0x1666820523982,0x1474246f0082e,0x6813dc702d44,0x4858d84719e7,0x43401cb511af,0xc094904bd67,0x8b3080d4406c,0x65a0ae2352c,0x16430a086b060],[0x21cf8018608d4921ca26ac6c008e2,0x41ee6a42461d053014312c6b80cc4,0x31cf5142620c4d800eb4241b020e2,0x9ac006067ace34248572850421e0,0x9ac006077acc34248572850023a0,0x98a380c37348b83d282842e828c4,0x4024601ee6a8625a4e82986bc2cc0,0x404149cca78d64635c801463441a2,0x35f072cc75250020c226143a442a2,0x41ee0a069030c4514eb6881c048c4,0x9e530d69504ed711904006e48442]),
(0x4587a18203270101e08280b2861ec0,[0x1023ade10288e,0x4153da340087,0x414114f59c60,0x483ade00a88e],[0x41ee68406628a75a4821a066c0cc1]),
(0x458da18002670102f80280e6149b41,[0x1c250cad38168,0x1487a467009c1,0x10f1314720d20,0x18e01d6541849],[0x19ac51d691406f2142043866020a4,0x19f0180813ac497314869404428c2,0x15f0600613244d7290759028c2c82]),
(0x458da18002670102f80280e6049781,[0x18e3012759502,0x10f184ea00924,0xa672d2c01e0d,0x1ab0186480445],[0x41ee6b0e2028cb404654906382c82]),
(0x458da18002670102f80280e2341781,[0x487314730de0,0x1471bdc808920,0x1c2034ea5a066,0x1e811c0c51123,0x1a05946181146],[0x41ee6b162028c74046522463c2c42]),
(0x4599a18240e70106704300c2313684,[0x12c1183003ca8,0x835382743d60,0x83734ea0202b,0x1e909c4c1c10a,0x1227c1000a8cc,0xa00ad2c1c0ed,0x271b14f59125],[0x41ee220c908d8a3896d0141d44849]),
(0x4599a18240e70106704300c03136c4,[0x833850a5b9e0,0x107181ea71125,0x83534ee0a160,0x1e1029891c047,0x4f4850a60090,0xe879543491cc],[]),
(0x4599a18240e70106704300c221b684,[0x8a1bda140047,0x10f3a48a60c40,0x8a438403bda3,0x6e2296d400a7,0x10f508e448d80,0x1904982513d60,0xe0720a622d2a,0xab6820130d8e],[]),
(0x4599a18200670106704300d6113685,[0xe372d4402025,0x14821c4e78123,0x6441c0153d6e,0x10a3a48f00c4e],[]),
(0x458da08a482701037401806310e1a9,[0x6a438c23bda1,0x10a185e670920,0x1421a0063b5ee,0x68119ca79c20,0x10a3892f180ce,0x10a300624bdc1],[]),
(0x4599a18200e70106704300d2313684,[0x8a088ef68d00,0x1441a02f71c40,0x10f51c4920183,0x233ad442bda0,0x8372d470202d,0x670b08f5a905],[0x29cf69c2232d90424640142140255,0x3c8050c28138ab6a58681c1b44055,0x41ee3a0290118a1156d1981bc4849,0x404620cac4342e4a96079c448c049]),
(0x4599a18240e70106704110c601b684,[0x1e80886460149,0x1e9608e880141,0x12c104d0400af,0x10f105444806c,0x10f51c4920183,0x8351dae78168,0x165334ee83060,0xab6c0061b981,0x647054859ded,0x18981c4f28506,0x165301cd64067],[]),
(0x4599a18200e70106704110d6113684,[0x67405c40296f,0x8351dae4016f,0x874382353d60,0x1487a467111c0,0x830ad0703dcd,0xe372d042a820,0xab685c3018f0],[0x2dd069c243212f5158200c1b400d5,0x35f0331c9520e50886b01034c4055]),
(0x4587a18003270103e88280b6940ec0,[0x41535e371c80,0x413a06f5008e,0xee42989080a2],[0x41ee6b16a4a0e6290031046dc0065,0x41ee6b16a4a0e6290031046d82061]),
(0x4587a18003270103e88280b2941ec0,[0x417a883381a8,0x413b86a43da0,0x1471a42f28900,0xe87244a605e0,0xe872989119e1],[0x21cf8018a08cc921da512c6b422a1,0x8814192c715a383c0a59c26828c1]),
(0x4587a18003270103e08280b6960ec0,[0x413ade872880,0x41790e802963,0xe87a42a609c0,0x225390703d6d,0xee5a0cc11521],[0x15f0600223246d728883ac2bc2451,0x4024601ee6a8625a4c74146bc24a1]),
(0x458d808a482701037421806310e1a9,[0x43534ee32160,0x10f518e910183,0x10a1b9e2098e0,0x6e1280d3ac28,0x1483244f00ce1,0x1c3534e20a165,0x1433410f688e1],[0x883004c83ae0e7b5854a8204424a,0x3e0e4b4ec314831050b02820448c4]),
(0x458da08a48270102f401806310e1a9,[0x10a3044303dc9,0x142198e8039ed,0x1c23ad43021a4,0x10219c0f7198a,0x1437080d404c7,0x1481bc2033922,0x1e833062028e9],[0x41ee304e26a4605216c2141e4424a]),
(0x4437a60249246101e4044032f1e020,[0xa20ad441bdc0,0x4523d6153860],[]),
(0x450ba18202270103780280e6149b41,[0x1ca4044349da0,0x1031288f70027,0x1487844349dc0,0xea139e800d25],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_29 : List (ℕ × List ℕ × List ℕ) := [
(0x4599a18040e70106f04300c2313684,[0x1441a02f71c40,0x670ad4403dc5,0x1ea4248700c22,0x1440b4e313dc0,0x6e21dab400aa,0x8a438403bda3,0x1860256513a08],[0x416069c223398a424647942100255,0x3c8050c28138ab6a58681c1b04055]),
(0x4599a18040e70106f04300c221b684,[0x1c321dab400aa,0x6e3ad44021a5,0x1ea2202238123,0x8a181e869c4e,0x1ea4086401c29,0x1c0390cb531a8,0x1e83a48a60c40,0x20835e25a545,0x1cb29da360086,0x200095e95898d,0x404983043dac,0xa662c103a5ae,0x1864c00541d62],[0x41ee3056a01c656a08913069c0354,0x156e83409618e8088647a84402270,0x35f072cc7521240044c1943e84054,0x3c2938d66201426160e4344f04154,0x35f072cc7521240044c1943e44254,0x3c08511872c123699c25845444454,0x41ee38183208c85a8a90b46384c48]),
(0x450ba18202270103702280e6149b81,[0x1ca184e868920,0x14838d2e1002f,0x687844a01dc4,0x1e81b14708924,0x433b80a5bda8,0x1434082e381af],[0x41ee6b16a4a0e6290620046e420a2]),
(0x442ba60248246103642c0063d36009,[0xa3239ea58820,0x14f194c110124,0x6a70445691e0,0x432296e795a0],[]),
(0x4599a18040e70106e06300c631b284,[0x1441850f01c4d,0x1c740d8b500a4,0x1e83a48a60c40,0x833b82a43dab,0x16e19c0543584,0x1ea208e800d21,0x16e39483321ac,0x834296e781a7,0x1cb39483021ac,0x10f51c4920183,0x4102a09699e4,0x4978590020ca,0xe8239eb50d80,0xe342c0e228af,0x674296e790a9,0x283da14988c,0x10330225b5e5],[0x20ea4b9f059062098a06b024c048a,0x2dee831aa0a1241880639443004aa,0x2dee831aa0a5032004539843020aa,0x258d02dd078c4731481520154228a,0x90573c834a960331a78042a822a0,0x416a089ee3110048ced2b068422a2,0x90573c834a960331a780429822a8,0x182f6a54061d1010c855b86c82320,0x400e4b54158c8611d0563c6c82322,0x182f6a54061d1010c855b86c42330,0x15f0600223246d720eb2282bc2350,0x4a048de4735823ad468203f02382,0x4024601ee68d4b11d053246bc23a0,0x20ea4b9f059062098a06b0248248a,0x3d6a0060e19ca86988c1241c824a8,0x352a301f07104c1ac274144204154,0x20ea4b9f058c82014cc6842484254,0x1e0f60ca04256d0914e308330448a,0x2dcf1040a28cf06110d324690848a,0x1c37b48c5a922320e580448cc044,0x1c37b48c5a922320e5804484c04c,0x921730855c14f198076a04f0c054,0x18a883d2c2296208da071c2a0c144,0x35cf200412a9703a069330634c40c,0x35cf388804a9100ac662b061cc444,0x300411dee28d700a9064b4614c448,0x35cf388804a1500ac662b0618c484,0x300411dee2ac700a9064b461cc488]),
(0x442ba60a48246103640c0063d36009,[0xeb7150103584,0x655388203d61,0x432296e281af,0x2b3b4a073068],[]),
(0x4599a18040e70105780300c231168c,[0x1471a02f70124,0x1ea41c4918024,0x10f3a48a60c40,0xa102d2c19e0d,0x67730882a9e0,0x18128d27041eb],[0x41ee6b16a4a0e6290620806f0440c,0x41ee08047430c452d2568c1c04845,0x41ee6b16a49d0530c801046b84c05]),
(0x4599a18040e70105780110c601b684,[0x1e81854461c40,0x165641c6181a1,0x14041c4973cc4,0x1ab088a080cc4],[0x41ee6b0e2028c858ca90906440c85,0x2e0f08046634e9190aa72036c4815,0x3e0e180876b0c25a5055041684885,0x21cf4ad8a694c480c403846b04c05]),
(0x4599a18040e70105780110c2313684,[0xef1a02c50124,0x2023da23ae03,0x10f5246711180,0xab685d019980,0x16068e0170984,0x1071b14f71120,0x23296d4c088,0x14801122719e7],[]),
(0x4599a18040e70105f80300c2313684,[0x6723dc802981,0x14f41c4918024,0x8a3b82343da0,0x14f3912140043,0x1447a067105c0,0xe878c0c525c4,0x241b5ea59c40,0x643b82a63da8],[0x360f51967710a20212c1842b00255,0x360f51967710a20212c18426c4055,0x152072cc753d0d20c4183035c440d,0x41ee5998768c45225410202184845]),
(0x441fa60048207111e1890131f9b000,[0x8313dc50818a,0x6453ce910181,0x225186f010ad,0x832bdc10094c,0x64094ee7a982],[0x41ee6b0c30a4a012d4441c62c2095]),
(0x443da60048646113630c0062b36009,[0x143114cf2002e,0x8e288e01b10a,0x1e52246a60820,0x437296d280c4,0x8553dc300989,0x14f1848530920,0x143118af69020,0x83a5b022ccc,0xe00b1ab4c1c5,0x16d3203000ce2,0x6a718a2091ed,0x18749504801c1,0x16d438c280067],[0x25ed30cea839041058b01447c0055,0x3c082296718605624ce6881980255,0x35f072cc7514834a0410304180415,0x19a552dee21c2260d204404280455,0x41ee391aa02d01118654b06440c15,0x2022740ea2316033ca36a46b01055,0x41ee00d472888d62cc94041c41215,0x40067ac8a3a1892b8620b466c1251,0x3e0e004ac52c4d4a0e61901901311,0x41ee6b0c30a4a05a88838862c1341,0x39af20cac426061054b01c44c2055,0x39af395065b209104830284842251,0x35f072cc7514834a0410303e42415,0x360f5196771483105280302742815,0x25ed41801391c552c4c80c4704415,0x41ee18087689453258b4041c04815,0x41ee6b16a494c041c831046bc4c05]),
(0x4437a60049246111e3044032f1e020,[0x416a86602dee,0x416a86672de5,0x222a86f200ce,0x1442b9200bd02,0x16d30d10080e2,0x77310b2b604,0x857058011dea,0x22514cf70064,0x22518af0106d,0x855052f1018e,0xa47242a389ec,0x1e1115632198a,0x1874257023860],[0xdcf59d468250d111810142900417,0x21cf4ad8a69200298e31046c00455,0x41ee391a502d011192a1b06480c15]),
(0x443da6004864611363041062b36009,[0x627296d280c4,0x1e520d8052422,0x1c250d0d28164,0x1421b48e01506,0x2030d2f5c0ad,0x4a20d0e781a5,0xa023cec1b822,0x1870120970505,0x1874a03021560,0x16009c6d619d0,0x4a191ae78105,0x4a1bdc503486,0x62538c023d65,0x1870203072d24,0x16803587141c6,0x2049cd02bdac,0x4a1b8056bc86,0x12f0048532990,0x16d4400670827],[0x41ee301a1624a45a86838863413c0,0x19ed4ac0150d903a0822b8494448a,0x98a339692820f1910d09c2e8488a,0x41ee6b16a4a0e6290620806f44c02,0x41ee6b16a4a0e6290620806f84c82]),
(0x410ba18240a70106704110c601968c,[0x2093a9860144f],[0x3dae390c32c14c5a1220805848268]),
(0x4599818840a70105782300c611328e,[0x10750c2e78184,0x10a79c4920023,0xc5641cb481a1,0x5639211c0eb,0x6e215075a98d,0xe81b14e79020,0xa683581025cb],[0x41ee6b16a4a0e6290620046f020a8,0x152072cc753d0d20c4164035c28a1]),
(0x4599818840a70105f82300c6113286,[0x10a79c4920023,0x148385e470c40,0x14438c2e021af,0x1077a48a00c2c,0x8a4002e19daf,0x10a09c49201ee,0xe820c0e7858a,0x10a0a487339e2],[0x41ee6b16a49d0530c800886b820a9,0x41ee6b1030a8a7588c901066c20e1,0x15f0618870246d7204a0ac2c82251,0x21cf4ad8a694c480c4009c6b02261])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_30 : List (ℕ × List ℕ × List ℕ) := [
(0x4583a18840a70105780300c611328e,[0x1cc2846758106,0x1075392118184,0xab641c6185a0,0x16d70cc520600],[]),
(0x4593a18840a70105f80300c6113286,[0x8e5046d40167,0x10a3912170043,0x8a40c2e79da0,0x8a3b80343da1],[]),
(0x443da60048644513630c0062b36009,[0x436988a5b9e0,0x4a235e3714c0,0x14f28443010c9,0x1ae11168500e3,0x1ea1848500926,0xec0160122d2e,0x12c03cf02a024,0x10320295bd8d,0x10325687b4e1],[0x3e0e0048c6ac4a3992828c1881308,0x41ee0acca015a920d071306bc1348,0x3d6a80da66050071c851241e43248,0x3c07808a85b42a7192c20c188408a,0x3e0e5a0450b06051c866a41e4481a,0x40247b4472816970d0a3306bc488a]),
(0x4437a60049241d1c60644182fc0c20,[0x4178c8562809,0x4f0a98928c04,0x1237c02c008e6,0x8e5150d10161,0xec1a57008102,0x227a8692b004,0x227a98928ce4,0xa4538c013d61,0x2f1248a1950c,0x227118029dea,0x417b0a41a9c9,0x12c3c043405e0,0x187020695860e,0x16d400c43b8b0,0x417c0a4629a3,0x16d4120e01ca6],[]),
(0x4437a60049245111e3044032f1e020,[0x416988a039eb,0x222a86f200ce,0x144700a2685e8,0x227988a015a3,0x6821e968d4b,0x416c1445b9e6,0x227156053464,0x4a23da12b8c0,0x41019ca595a3],[0x3d6a811074b403719811141bc3049,0x3e0e581876a483519011141bc4819]),
(0x4437a60049241d1c60ec01837a0c20,[0x1e20a48a1940c,0x1e20958352404,0x4a08dc54900f,0x415106f724a0,0x4f0a4aa61060,0xaa0bda41b8c2,0x857296d100c1,0x12363d10100c1,0x2f115232320a,0x417918928cea,0x1452182f68860,0x14110dc54910f,0x227b145491c3,0xe062c4e80488,0x414a8e07b1c3,0x221b92c2bcea,0x1e11158352564],[]),
(0x4437a60049241d1c60ec0182fc0c20,[0x1420906f724a0,0x1e2095832240a,0x430a8e92b00f,0x697c04c004e6,0x611314f39520,0x1420bdc449403,0x4a08dc54900f,0x2253dc419409,0xaa0906f708cd,0xa47296d080c2,0x1893c023409e0,0x4119d4563dc9,0x4178c8560149,0x415112f70d85,0xaa2182f0086d,0x6913c0c51e01],[]),
(0x4437862048240d1a60ec01837c0c20,[0x412298f70125,0x4128dea71120,0x857a966081a2,0x6a005a5119c9,0x14128de27112d],[0x41ee6b16a494c0190283886bc2095,0x12483ccb1b4ac521c111c3b88015,0x5cb7b549415901880639043cc011]),
(0x442ba60048246113630c0063d2e009,[0x14370485009ed,0x6e134aa0102b,0x143134ae31020,0x14f28062090c9,0xa413cea1b920],[]),
(0x442ba60048246113622c0063d36009,[0x14370485689e0,0x14f1848500926,0x459c6e608b0],[]),
(0x442ba60048244513630c0063d36009,[0x143239e50082d,0x8f289201b20a,0x6a79882095a0,0xec020a18392b,0x1870a5682ba00],[]),
(0x442fa62048240d1a606c01837c0c20,[0x412314f0152e,0x411a4aa039e7,0xaa110600b8cf],[]),
(0x458da1804267010771030062341781,[0x14f1a02710124,0x43411ca79da0,0x1ea40d2410027,0x6a2350203dc1,0x62539e8010ed,0xea40d2f1002e,0x65b04e2b510,0xef5200910583,0x1ea220291c0e2],[0x41ee6b16a49d053008310469c0255,0x360f004c76208b10ca97282b04445,0x41ee380c54308250d2b6841bc4845]),
(0x44c7a0c061258141f001403c0c50f8,[0x2258cc76b9e0,0x2251d0f3006e,0xca3b92013c81,0x2238dcb019af],[0x20ea4b9f05b4c520c4103025c0447,0x416a089ee31504481833b46840455,0x41ee6b16a4a0e6290620806fc8421,0x2dcf1040829867831aa22468c8445,0x41ee6b16a4a0e629062080700c021]),
(0x441fa30024243141f005013187fc00,[0x81195425b9e0,0x64138a153d60,0x41215c30296f],[]),
(0x4587a18043270105f1014032941ec0,[0x2279c034116a,0x10a2242f008e6,0x4141c8f72860,0x41411ca79da0,0x417350a59c80,0x224296e21daf],[]),
(0x44a9a0186025814c7080318c019cf8,[0xa77186a201eb,0xa43296e01daf,0x1e7324aa0106c,0xae234ea59860,0xe6510054bd6e,0x20062de612481],[0x2dcf1040a298e3411306346902055,0x41ee6b16a4a0e61040520c6fc2221,0x2dcf10408298e35113063468c2245]),
(0x44a9a0386025814c7000318c019cf8,[0xee2986b2018a,0x226c1cb40d80,0xe55186e2016f,0x16d7088019601,0x41641cb00da9],[0x41ee6b16a4a0e61040520c7002221]),
(0x458da1084227010771030066149b41,[0x6a111c879c20,0x148185e470920,0x14811c8f1812e,0x103111ca79c20,0x4e38cab501a8,0xa062de732450,0x1802ad303bc2e,0x6a2350203dc1,0x10a20cc17a5c2,0x624296e21daf,0x10a20c017a5c2],[0x5807c125734623916a3202702381,0x360f5196770c45205280302c82885]),
(0x4437a22220220d0c6064498c0ddc20,[0x4170d4549100,0x1422bdc141120,0x1c42a96d080c2,0x1c4514cd10161],[0x2dae83d093b083314410280482107]),
(0x400fa60242243d186068c306759300,[0x227a86929006,0x22790a64a803,0x1841a1e90060b,0x4f0914661409,0x1c5518ed08162,0x4179460331ca,0x10599842a1ed,0xa6501ae78970,0x417a4ca19404],[]),
(0x446f262242201d1860688346758220,[0x227a98931005,0x227998452405,0x1c519cca009ab,0xaa3346e008ef,0x18904044405e7,0x227b0c049464,0x417958051066,0x4178145499cc],[]),
(0x443da6024864610342b20c02b36009,[0x8e12968180e5,0xa35102f1012e,0x1e54844361140,0x1e34940121942,0x651292f70024,0x16801c4d619c4,0xa32292f70820,0x4a191ae2810f,0x6223c09714ca],[0x905724647980152d8d3c03cc050e,0x90500464799c96354b3c03cc051a,0x35f072ce95050c21443018344428a,0x41ee6b16a4a0e629062080704c280]),
(0x450ba08a4827010358d2018310e1a9,[0x1e9118f040183,0x1264304f00e01,0x103788ea301c9,0x1ca1350321c20,0x1e74899018088,0x6241cc953d6e,0x1ca1b4e202081],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_31 : List (ℕ × List ℕ × List ℕ) := [
(0x441fa28248243101c1f10c03f1f000,[0x83128a1025cf,0x415348e30ca0,0x41228ae181af,0x647040a11de5,0x644bc220154c,0x64125c1028af],[0x950004c37b5cb21ca84b02ac0515,0x19704240573dac5044321c1c02415,0x54b635ee80d28010a63881e08115]),
(0x441fa28248243009c1f10c03f1f000,[0x440a543039e5,0x835302f38920,0x225348e00ca6,0x647280711581,0x4128dae20149,0x64495800bce2,0x170035862a507,0x227a483328a0,0x411a8ae781a4,0x61225c27a8a0],[]),
(0x442ba6024824610343d20c02b36009,[0x1e41160950183,0x14e29c4400d01,0x1ca1880d28504,0x1e9140a430d80,0x1e91848500986,0x1100358711166,0xaa1902e100ef],[]),
(0x402ba6024824610343d21c02b36009,[0x8a120ae00cf0,0x12f1988201601,0x2083ac0d628c4,0x144708e828203,0x205b52673067],[0x35f072ce95190c29062004348818a,0x14b4a1ee8098d398a408c1c8c10a]),
(0x45e1a02a4227011855101060c71b89,[0xe5428267a5c0,0x1065148f3812e,0xe533dc800549,0x1063b9e502541,0x1097b0c721420,0xae3040d42967,0x253acce4a1a0,0x620414d6388b,0x2b041cd4946c],[0x41412898e791033b5660246c400ad,0xdca08980599074b6057901541131,0xd7008900710c53a5af5301e020a5,0x1970424057044321daf5301c020c5,0x41602058e79d26434a350815c28c1,0x214b635ee80824180e62a41c48131]),
(0x45e1a02a4227011855101060c71b41,[0xe62a5c87a820,0xc8490ef01541,0xe82b92603c2a,0x10f310e951580,0x1e83a5460148c,0x14571c40435e6,0xc83a5412b88f,0xc83b9e50a540,0x20c005e458923,0xa63b80a4bda8],[]),
(0x45e1a02a4227011855101060c69b81,[0x10933c2438185,0xa63a5c80282f,0xa83b92603c2a,0xc5704e80292d,0x1e4030c882922,0x21b98b540ed,0x1063a92f71480,0xa6521ae78027,0xe54392053d66,0xce4054549da4,0x1097948033027,0x1a302d42091d0],[0x21cf4ac83694c251d808046b400ad]),
(0x45e1a02a42270018d5101060c71b89,[0x253acce021a9,0xc879c092902a,0xe82a826025cf,0xe6405e572920,0x2572cc70212d,0x10f4998428147,0xa67200a3b5e1,0xa73040943d6e,0xae334e152162],[0x19706b00570c8111d0f5241c022c4,0xde0205aa5a4e8330b07081542ac0,0x3e0e1058a014e4334685a41e04252,0x2d4c099ed020892c0677082cc5230]),
(0x4599a08a40a70006d9901306113685,[0x881854703dc9,0x1e85306711120,0x6e390a1401aa,0x1e84886401d4c,0xe323dc800549,0x883b9e302541,0x6e510ad40027,0x6e095070114d,0x68385444bdc0],[0x154b6b06f0251011cc171015c228a,0x154b1046f024f06a0cc71015c2ac0,0xd6a634af718f00a12201015c4254,0xd6a088af7191061d2d01015c520c]),
(0x44c7a0a260258101d070418c0c50f8,[0x224a0ef19940,0xe23392153c60,0x22325c70286f,0x802b98b540cd,0x2238d4e019a9,0xe64804f6054b],[]),
(0x4237c301811c62c0006834430ddc20,[0x227a0a9191c0,0x2228d2f61100,0x1e922c4050505,0x12f2896022901],[0x410e28cc7510415a40f6344a4c009]),
(0x9a08870718040d0c131e01806c50e6,[0x417b98952c04,0x1875b52618900,0x2232e0061d49,0x227b969230ea,0x18732c0d4a061,0x227a92b230ee,0x417916c724ca,0x417816c724e4,0x14e7944418600,0x227952c72cea],[]),
(0x980a87071804190c131e0110cc45a9,[0x1875b52608900,0x18313ceb49820,0x6f5a9220b1c0,0xec30d005b429,0x16311dec32420,0x16c13ce301829,0x16c180e6789a9],[0x14c284eb438496c1e6190080052a,0x21c04b47063d6a118872840602146,0x2dec6a0e00986e81142494610490a]),
(0x8a0a930478101933431801822c45a9,[0x12343ceb11820,0x16978503008ec,0x10232c803c1e9,0x16938d02099e0,0x16f1a5c110188,0x2046b140299c8,0x90509a670105,0x2040344a438cc,0xe61010952da3,0xe930da05a022],[0x1503024ce79d62241416340d004aa,0x15e13306d129c08250722c608408e,0x15ec6846641dc08244a22c608418a,0x19ec6a54b3a1c08086409460c448a]),
(0x9a20870718040d06119d00c06670de,[0x413298b825e0,0xec5a5a508106,0x12c5bce229820,0x1874a166289a0,0x417a92b030ce,0x12c09deb308a8,0x18b0bce9018a2,0x227a98b724c3,0x22518107b8eb,0x225a92f331c0,0x4b499e103147,0xec5a46533501,0xc7609004b60b,0x224ae0679d4c],[0x19e958c823940e0c18a4346a40145,0x15e1309091ac0e2418a3b46e80445,0x25e132c821940e3c1aa4306200525,0x35e43954932dc0641031046640545,0x35e43954932dc0640221a06640825,0x25e132c821940e3c1885346200845,0x15e1309091ac0e241a75306e80925,0x19e958c823940e0c1a85306a40c25,0x3dc7514c44adac804031200502143,0x19e958c823940e0c18a4346a02145,0x2dec69d045146e4c0011186104905,0x2dec69d045140e4c0221986084c05]),
(0x802e9c0460d061cc488036088ddc20,[0x4178d650112c,0xa25bd2102064,0x4148d65011ed,0x885c0a930940,0xa2225e102c68,0x25225e258068],[0x158d804603a44e7914642c0b404a9,0x2dec6846603a04509274146084429]),
(0x8228901c60d0610dc89806088ddc20,[0x415c0a402548,0x4122150281ab,0x1644802279608,0x412a543401a4],[]),
(0x922887071804610190fc4033019cf8,[0x855a54f301cc,0x1874a166015a3,0x12c215075986f,0xcb21d50601a5,0x857a98b024ce,0xc76348b41600,0xa978c8c72ce0,0xaf239890ac6a,0xa978c8c0acee,0x16563cc401d49,0x8b499e583147,0xa4499eb03147,0xc75b20d48105,0x1895bce521860,0x10d0418708cc2,0x20d021660a8e2],[0x19e958c82395c0520306346940129,0x15e9590614180e51c506346940149,0x15e1308e91ac0e428906346ec0451,0x2de131c44515c040d306b06ec0549,0x2de131c44515c040d306346ec0831,0x15e1308e91ac0e428906b06ec0929,0x15e9590614180e51c506b06940c31,0x19e958c82395c0520306b06940c51,0x200d30a09728232916f61c54c2129,0x280d3404b220612b92f61c54c2149,0x2de1328443940e40d306346084c09,0x19ec69d02195c0510304ac60c4c11,0x15e1309491adc041c906346084d01]),
(0x4999d8000cd33261e003c3c618001e,[0x1641a0cf71407,0x418194d2a40f,0x835a0cf3940e,0x64599c02a18f,0x201135e6500a9],[]),
(0x48b9c88080d1b3063006063a60401e,[0x642b9493810b,0x647a8eb418a0,0x833216f01d4e,0xc70048b10dec],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_32 : List (ℕ × List ℕ × List ℕ) := [
(0x45b1601c41030c5a788233801000f8,[0x1e819cc550089,0x223b0690220e,0xe85152373c04],[]),
(0x458760a440036051f80382309010f8,[0x413b9e81a8c0,0x227b4ea02066,0x2251c037b5c8],[0x41ee618a812881681671a46842055]),
(0x4e0dc300261c1ac003098410cf5409,[0x14e1ad81100e9,0x14248cce7818b,0x6a5844e7a580,0x857a608181a2,0x1c602d874b542],[0x41ee6b16a4a0e629062080708c202]),
(0x458f60a440036051f80382301010f8,[0x413b9e81a8c0,0x223bc6a039a8,0x225200f1b4c7],[]),
(0x5c1986184c383019a60c30f79e0000,[0x417208b38c0d,0x1441bdcc30165,0x1441accf7140c,0x2e12da8200e3,0x64780a65a84c,0x8a1b0cf5940e],[]),
(0x42a9f02020c5e0f023783003019c20,[0x412b1e41a600,0x854984f3840e,0xa923dc611c01,0x14e1ac07694cc,0xe5225407986e],[]),
(0x4e29c22020dc62c0006836030ddc20,[0xaa7116960de0,0x414a08f01603,0x857a84058589,0x4143c60834a9],[]),
(0x4aa1c0e020dd82c0006930cc06701e,[0x413b1e602605,0x12679d4b081c2,0xe932c4f504ae,0x83640ad53900,0x642a18d03a0b],[0x41ee6b16a4a06201cc52047080125,0x41ee6b16a4a06201c242987084045]),
(0x60c73062601070363c15003260401e,[0x4171807695ea,0x22329ed01d8e,0x415398b680a6],[]),
(0x60d9288200de03300181c63a60401e,[0x1e603542204e3,0x41395ed59980,0x4159c05341aa],[]),
(0x442b444c4003191b61cc0306140601,[0x437a4ca39480,0x1c32044a018a8,0x740d6e0b0a9],[]),
(0x4761602c100c18d44e008418c41b89,[0x1c35882c48144,0xc553c284b9a0,0xcf2a5a051c88,0x14571d26621e1,0x1093380453d65],[0x4003131677112a434257986882225]),
(0x4761602c100c18d44e009418c41b81,[0x6b7082c48204,0x10e4996450025,0x1e62b5283a880,0x10679149695c0,0x6272cec4aa04,0x625a5802414e],[0x41ee61523428e4589a0304624202d]),
(0x4551402c4003197878206300041b89,[0xe80a4ca1b9e0,0xa643c2a3b9a0,0x10a71486081e7],[]),
(0x4763602c100c18d44e008408c41b89,[0xa6485e8029ae,0xa6500297a1c7,0xc82b52f0a880,0xa67a9a748028],[]),
(0x47616034120c18d44e008408c09789,[0x149718a8105e0,0x1450b9e9620c0,0x12e0a96340045,0xa8484cf029ae,0x10f3352502824],[0x41ee61924428e35840d1146304305]),
(0x4761602c120c18d44e008418c01b89,[0x2a2b8ec40066,0xa8500c17b9a9,0xaa31dc10218f,0xa131dca0218d,0xcf4148d500e9,0xc57a9a740029,0xc5429a1700e9],[0x41ee494c32200a389ab0b06b80265,0x41ee428895b1a73144100c1c40271]),
(0x4761602c120c18d44e009418c01b81,[0x81040cd1a0eb,0xa65200f71da9,0xa708a9621e3,0x1c31308b52427,0x2c0346b2ba07,0x804bc6232e08,0xa6429af480ee,0x1610346c23a08],[0x41ee61924428e3585a0288630006d,0x41ee494c32202a389ab0306f0012c,0x41ee498a419c4a405ab0306f00264,0x8c120d25428ef5820d6386542025]),
(0x4513618c108cc1c54980041e003286,[0xc509d6c53a00,0x10450c4f025ae,0x444354f0a4e0,0x1e41a9a748048],[]),
(0x470d6144104cc142c8c0849e001b81,[0x24034d041d63,0x12e0298542cc2,0x43429af480ee,0xcc2acf070089,0x1e0520e1495a2,0x1c62ace162889,0x1e101d032b550],[0x260e51ccb0148c6bc620a0554024d]),
(0x470d4144104cc142c9c0049e001b81,[0x6853dc201121,0x870406d3082c,0x1e34082d500e9],[]),
(0x440f6164100cc1c1c860844e840ec0,[0x2272064501a9,0xcb23a09600a3],[]),
(0x440f6164100cc1c1c86084ce800ec0,[0x2272883400e9,0x18629d6303890,0x227a0ed4808a,0x2812480535cf],[]),
(0x420f6164100cc1c1c860c48e800ec0,[0xcb1948c03a09,0x18621dc382ca0,0x417a5a041c6a,0x8b63a001b506,0x18321d666b8a0],[]),
(0x414d61c4100c61c348c2060b0085a9,[0x12a70823021e4,0x12a78443821c0,0x624354f024e6,0x1610312e6a0b0],[]),
(0x414d61c4104c61c348c2060b0005a9,[0x1414c06f2a0e0,0x6f120ed4802a,0x1434882f020ee,0x182de96290d,0x18559030700e6],[]),
(0x16646610f190e819018c30018001e,[0xc5581e11a844,0x834b4f042d80,0x833a588581b0],[]),
(0x9231001c9814633000698e006dd026,[0x16303e084b8ea,0x1e80106c5b4a6],[0x3e0d62d4941cc520c410381304494,0x41ee6b16a4a0e62906208070c44c4])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_33 : List (ℕ × List ℕ × List ℕ) := [
(0x920700c498140f3003083e030dd026,[0x4172d89015e8,0x416212e79160,0x6042d8f8352e,0x224bdcc59500],[0x2d8a311272a1af70e010085b844c4]),
(0x923100349814633000c98c10cf5409,[0x2803570638ef,0x1eb025053048a,0x2000adaa40cce,0xd0a90f1b0d0,0x16f024e622145,0x21a5aa240cc,0x1667a90049207],[]),
(0x9219001c941433280068cd0067fc00,[0x10f014cd5b0e4,0x1603250e7c08a,0xb06a90708162,0x644ad8e78900,0x85c1e5311ae],[0x2d8a311272a1b0784031385b844d0]),
(0x860ce007018c00540a289708c41781,[0xd06a0e5201cb,0x110239a602ca1,0x10e798242a600,0x208694860adc0,0x10e23e06480a1],[]),
(0x9231003c9814633000e98e00effc00,[0x430a60a63404,0x620b4ac8380a,0x8573168101e9,0x620b9b02a809,0xa44ad8e00d0f,0x411a60a734cc,0x41224036154e,0x620b14d2400e,0x1256100e08d62,0x221b48c538d0,0x411c08e6b0ca],[0x41ee6b16a4a0e62904100c70c002f,0x2d8a311272a1af081c31405b8003b,0x2d8a311272a1b00806273c5b82921,0x41ee6b16a4a0e32144101870c2928]),
(0x8660e0070c0c00460860dc242632c4,[0x1b0410e258023,0x2e790e248203,0x1c408c5078109],[]),
(0x8606602700cc10540e0a8708621ee0,[0x22524ef1808b,0x41591496b1e0,0x1a0820e55b1e4,0x22629a7581e3],[0x1d8a4960e219af5a0231005505068]),
(0x8660e0070c0c04461868cc2606168c,[0xe20b1ea038d0,0x1e1724ea008a3,0x1c23a00f0a890,0xea088ac780ce],[]),
(0x8606610700cc804c0b0985887050e6,[0xef0106e6a8a2,0x1a7030821bc30,0x6803e0d72ca9,0x4151d6c019af,0x22618e053489,0x10e00c90798a9,0x2080106d72ca6,0x100234d07b965],[0x41ee6b16a4a0e1314831007185054]),
(0x86306107060c804308c8546b1015a9,[0x18522ced50029,0x1e0720e20a9a9,0x1e101d0e6a465,0x4e020ef32870,0xed0b1e580c80,0x1855902d300ea,0x200134c81b967],[0x41ee6b16a4a0e1314831007145045,0x3e0c590674040d524462b81185051]),
(0x86306107060c804308a8645b1019a9,[0x14561d240ade0,0x18521cca0242d,0xa451d6c7a5a0,0x2d3c1e30150c,0xe17a9a500d8e],[0x41ee6b16a4a0e6290620807105045,0x3e0c5a9262840d41c441b810c5051]),
(0x8660600f0c0c04461848cc2626b285,[0xc551d6c785a0,0xa6629a7581e9,0xcc51447081a9,0x295a860615c6,0xe26b1e602150,0x16100d89228b0,0x2041810d72c41,0x1a23c1e061888],[0x24e51290b1982f241ac038628002b,0x40d8192f20947415cb1b00b01428,0x360103c8648947415cb1b00b04128,0xc093950a111666360f0b80d85054,0x41ee6b16a48ce52204101871050c4]),
(0x86306107060c804308a8546b1019a9,[0xef039a151462,0x20839a7431e6,0x20d008274306b,0x8551d6c7a5a0,0xef129a4700a3,0x1c07882852607,0x14a1867960e,0x10082dc61052d,0x10139681b4c7],[0x41ee6b16a4a0e62906208071c5045,0x40c5952d220e33284f8380f85051]),
(0x8606610700cc804a0b0945487060f8,[0x1a7031e220c30,0x1a301d1012caf,0x2251d6c799a0,0xa4b1e4138eb,0x1a08306b3a044,0x8741e41a5a6,0x33204b705b0],[0x3e0d7254b61d05208610187145054]),
(0x8660e00f0c0c08461808cc0066168c,[0x18a584c5124e0,0xca6240511deb,0x18a09d2512cc0],[]),
(0x8660601f0c0c0c460988c4ce01b31e,[0xc561d2a02ded,0x224adc830205,0xc5531e7081a2,0x415a149819c0,0x149114060adec,0x14c494060ace2,0xcb1140c0a5aa,0x169504022b106,0xca114090b1eb,0x1823040b4aa05,0x224adc830e05,0xc551d6c7a5a3,0x225a149831c3,0x41038ca43130,0xc5628675b5e1,0xa603d6968947],[0x41ee6b16a4a0e3118a10107180037,0x35cf82d8951d01010662887140135,0x41ee6b16a4a0e6290610087140217,0x41ee6b16a4a0e6290620807200315,0x3e0d7254b61d01010662887140435,0x41ee6b16a4a0e520c460047100515,0x1d8a4960e219a313d0102c5500534,0x41ee6b16a4a0e520c4600471c0615,0x39b07a92c5a0e53104100c7140714,0x39b07a92c5a0e6290610087140817,0x39b07a92c5a0e520c4600471c0915,0x1d8a4960e219a313d610205500a07,0x41ee6b16a4a0e428c203087100a15,0x3e0d7254b61d010104530c7140b05,0x39b07a92c5a0e6290620807200c15,0x41ee6b16a4a0e53104100c7140d14,0x35cf82d8951d010104530c7140e05,0x41ee6b16a4a0e3118810147180f04]),
(0x8780e007c0030016026251a54ac00c,[0x1a5110300306a,0x61798ae4a200,0x8e30c4f81ca0,0x50b5e21b950],[]),
(0x8660600f0c0c0c461848cc0626b284,[0x490a88e301ec,0x49505ee60086,0x1460a40512dec,0x1462a4ef6004b,0xcc5240259c25,0x4e0051049c8a],[]),
(0x8780e007c00300160262a1c4ad400c,[0x3714ef09950,0x20d28022230c3,0x1cf3002321ca2],[]),
(0x881782022c0cc105d60408b8122f06,[0x148010cf09462,0x6c025107b4cb,0x22239ea5a007,0x2090298571cc3,0x14f4180309125,0x22220ed7b80a],[0x316839925189a47aa0103811c428c,0x3165221474982d7ba031005b842a4]),
(0x880f82022a0ca103d5040878181fc0,[0x430b5483900b,0x4309de47200d,0x430b9ea3a00d,0x430ad4f71007],[0x3e0c4adcd428871984101470c42a8]),
(0x8602e007c04300160342c1a56ec004,[0x23691262ade0,0x1a608c4458209,0x4569141831e0,0xa20918d7aa00,0x2d6156a02482,0x6d300815a4b0],[]),
(0x8782e004c04300168362c1a54e4004,[0x2f414ea1a440,0x2f3890a324a0,0xad008646402a,0xa203daa2302e,0x1c500c504308f,0xc383da972c24],[]),
(0x8780e007c003081602a2a1a4ae400d,[0x1ee28c440a0c0,0x1ee214c340022,0x1493856c021af,0xa4041e26a1c3,0x100b9851b446,0xc0684901adc9],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_34 : List (ℕ × List ℕ × List ℕ) := [
(0x8682e006c04300160362a1c5ad4004,[0x2291100b1cf,0x660116e09e0d,0xf094c21a48a,0x1a50402362882,0x1c61be0022c47],[]),
(0x8780e007c0030c1602a231a58e400c,[0x412c1ee620c0,0x1ee0886628088,0x1c578c4122200,0x2e30c4f01cb0],[]),
(0x8780e0064043081602a231a58e400c,[0xae7886442a00,0x8e30c507aca0,0xe85a84e601e9,0xe85398b0244f,0x10762401509eb],[]),
(0x8780e00fc00308160382b1b58e4006,[0x4162205581c7,0xc209c8e041eb,0x10209c0e615eb,0x412b988800e4],[]),
(0x8780e007c00308128342a1c58ac00d,[0xce7902338202,0x8e118b078067,0x6d8156101944,0x1c4794c201e03,0x230156d71950],[]),
(0x8780e006c203041303a25164cf6001,[0xa480443035ec,0xa412a0d00d8f,0x5068c062adc4,0x12851c8f5802c,0xe042c2e63cca,0x1e1410054b867],[]),
(0x8780e006c0830416036291c54e4006,[0x1e1110e6025c5,0xc1010ef125d0,0x51a20e7902a,0xc079c6e49162,0x1270890c3014f],[]),
(0x8780e00ec08300160342c1c54e440d,[0x14c0a4ad4004b,0x2d5c14c024a3,0x18a4056929da0,0x1c382ca120106,0x1c302ca833c30,0x12a0b4ec0204b],[]),
(0x8702e006c08300160342c1c54ec405,[0x12a584e86b1e0,0x10a0bd892ace0,0x14c5840869ca9,0x832c1ee004cd,0x12a3896c7a1a0,0xb184cd4412e],[]),
(0x9806862730040c1a608a33831c00f8,[0x414198b19de0,0x413ac68624c0,0x187425a00ad42,0x7051c096b905,0x41581073306f,0x4149dec40163,0x2838a03624cb],[0x18e86912c7c00a138a158c5f40055,0x2d2d729ec818a2410e100c25c00a7,0x14460bc0c40ced5c1ca22469800b5]),
(0x9818868730043019a20bc23071801e,[0x834192559dc0,0xa68390013481,0x57408910ce1],[0x408c699c2795000ad4349c6600055]),
(0x9822860730046013600b8260d281a9,[0x105230cb38029,0xac4a1e138164,0x1cf080a650c89,0xab4198409de0],[]),
(0x8690e006c203001283c26165cac009,[0x12a4058b79da0,0xd2b0702044a,0xc021c627b5c9,0x2050044d4306e,0x57a06e50a01,0x5131d020d0d,0x1d0094c042c43,0xc08342b1b922,0x1e03392719102],[]),
(0x81869804c0d303e001614282941ee0,[0x2238d49021af,0x16570c103992f,0x1ee5986541d84,0xab1b9b07a4c7,0xa1248d38608],[0x1dd0795884a96d0106111836c4055,0x358b73d2604147120612144f04815,0x3460215885256783dc111836c6045,0x1c6243d268014d5b9812144f06805]),
(0x81869804f0102f8198014282941ee0,[0x4149d63501e8,0x4138d490216f,0x656c1ec49dcb,0x2223d48580ee],[]),
(0x81869804f0103f8198014282941ec0,[0x414112a01d6f,0x224a86b38088,0x8602d8f521d0,0x1ec68cc43a1c5],[]),
(0x818c980cc19303e001c30286049781,[0xae32d9078027,0xe05bd2832845,0x806c186089ca,0x208112d7146c,0xa6041eb61dcd,0x434112a61daf,0x10a4844359c90,0x1e03986272185,0x801194d60e0f,0x624112a79da0,0xeb020ae519e9,0x152c904b5c8,0x2d0406a62485,0x12a00d6869c22,0x77ac4830d25,0x43021aa3a48f],[0x35905bdc20a504280e61a85682489,0x3dd05b5873250520c410285686089]),
(0x818c980cc19303e001c30282341789,[0x624112a79da0,0x12a384435a1a0,0x1c6041eb620a4,0x143134e902024,0xae03e0c384cb,0x20d03121228a6,0x186041e4689c5,0xcf731042ac40,0x102029e439869,0xae5982f01d90,0x74ac4808de5,0x18d0404408cc5,0xa1040eb6a5cc,0x43021aa3a48f,0xf718e862c45,0xe0425eb138aa,0x867b16e1220d,0x821a1af530c0,0x43350283d4c,0xae0316131e0f,0x2050182d5a58e,0xce0148f8218b,0xcc0148d78a0e,0x12a19c0113568,0x1cf590a141d86,0x12a01da34082b],[0x1dd07958942d4068c2231036c06a8,0x8ef3240d58c28628ae8106900855,0x41ee6b16a4a0e6290620807241132,0x41ee6b16a4a0e629062080728220d,0x118d2bcc881dca12c2048c3482688,0x30243a1e5119404adae80c6b4280d,0x10a97ada20b947300688306042845,0x159079dc11296d0192819036c4055,0x1825141ca21c6c5a40f6a06984815,0x190d791c219c0b0c12c5146c04854,0x3ccd29181038e25251058c3486045,0x1825141ca21c6c5a40f6a069c6805,0x2201735e05b0e2224a61a861c6844,0x240f308e57046c441ab51069082a8,0x41c51182078ceb635444a06988628,0x11cd79909600e15a8438146c086a0,0x21e43b02d728c9040a258c6b4a209,0x2da9790a3429c63c041030604a288,0x41c51182078ceb635444a069ca608,0x35e17220531d8410c0b4a861ca680]),
(0x818c980cc19303e081c30286141b41,[0x10a09c834804b,0x1434882869c80,0xeb425c053ca1,0x6a0a1a438049,0x10a384437248b,0xa0740eb33d2c,0x206710a062da1,0x143121a44b027,0x10a4844359c80,0x1494044359db0],[0x21a63b8a15c00c10c897a85f40065,0x1825141ca21c6c5a5e043469800ad,0x358b73d26041471202428c4f002a9,0x406635e7415225ba0322826c208d]),
(0x80f01c04780862cc4c006060a315a9,[0x2b03e0d72465,0x18103e0e3a86d,0x1e2039ac59864,0x4d041ec4186b,0x3002d8e6a869,0x2e0316f8146a,0x4b03e0d2206e,0x1a061a0278d07,0xb8092873483,0xb7120228d0f],[0x41ee6b16a4a0e62906208072c5405]),
(0x890d82024c08a54366040c15071b41,[0x4f520832a560,0x1c35a08168142,0xd3956863850,0x1e35100112169,0x1c31208a5802d,0x24031507b8cb],[]),
(0x81e0181cf000cf981860c0c186331e,[0x4a304092a207,0x107298227a920,0x26414024a9c7,0x141488e8814c0,0xe8088ca624a0,0x12a29902584e0,0xa20992871d40,0x1283a82669440,0xe83240a089a5,0xc503c485a8ee],[0x148e6c1e31316a4990101c7180057,0x3e0e690a3131610190a49c7180075,0x3e042b9a31040c5990a49c71800d5,0x41ee6948c58c4a4990101c7180117,0x10ae6be0c58c410190a49c7180135,0x41e5239ac5a9231190101c7180147,0x41ee6b16941cc520c4a00472c0155,0x41e5239ab62543118e10207180174,0x10af839ac584031190a49c71801c5,0x41ee6948b60c49518e102071801d4,0x39a42be0100c4c5990a49c7180315,0x39af810a1031631190a49c7180345,0x148e6c1e312d89518e10207180354])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_35 : List (ℕ × List ℕ × List ℕ) := [
(0x890b82024c088942e6040c2606328d,[0x1ea4840329106,0x1c85848303547,0x1400990f48c45,0x1c8684833814b,0x685bdc123540],[]),
(0x908d180426111a4c6009831c0899a9,[0x260418d73d4b,0x16f01d0320446,0x1eb21d0230065,0x1eb40c82280e1,0x1a0219307a145,0x86bd240c045,0x2002192d5a145,0x10082d240b445],[0x41ee6b16a0a507314831007304431]),
(0x908d180426111a4c6009138c0c19a9,[0x6e6082752560,0x18e4a827180c2,0x16f0106229d06,0xee5006262566],[]),
(0x9087180426110e4c6009438c0c0ce6,[0x1eb00c88388a6,0xc30316e6c0ef,0x8f5a0c5101a1,0x1eb41065080c2,0x1b0020c44a8a3,0x2203dcc228eb,0x2202d2e230ef],[0x3e0c5b9a8225473144100c7304434,0x3e0a194496b0cb220e10381084464]),
(0x908d180426111a4c6009138c0899a9,[0x1eb00ca811027,0x2603570638af,0x20d01028524a6,0x1647990028a07,0x10f5902510da0,0x8b03e0539902,0x1000be0d1a4ab,0x806bd462c0e8,0x1006bd2124065,0x2002214d2992b,0x104112d58545],[0x41ee6b16a4a0e6290620807344431]),
(0x8919820a488cc14662242c0606168d,[0x10b209cd00cef,0x1c81856d510e0,0x10d59c6e01022,0x1260308f2a850,0xb0024e153986,0xcf491801156a,0x881bdab0384a,0x20c015a748826,0x1255182f80d80,0xb00b147038c9,0x1a871c8b00c41,0xec8080669561,0xc26256f01c90,0x663e0559d42,0x12503e0c504c3,0xa9004cc1be0a,0x205004cc524ee,0x4c01de68256d,0x1260148f8094c,0x1a80384b190e1,0x5825c131c6c,0x10402d43139ed,0x1c8035433902b,0x103039e40ad4d,0x168035e438c4e],[]),
(0x908d180424511a48e009838c0c19a9,[0x166041e121cae,0x8f03568608a6,0x2802db07a4a3,0x1eb00488188a7,0x10335640b90a,0x206a5e851470,0x1825685146d,0x43316e6c04f,0x1a6041e4530a1,0xc102db07a8a7,0x1e0409a41958b],[0x2dae7b207121462840920c7344431,0x1065098074bd101314d5b80fc4461]),
(0x9119101c4c12329840730c0607bfc0,[0x221914e02189,0x14e4306239020,0x834096063d2a,0x415120063523,0x83039eb5250c,0x220410e4b14d,0x6e410225b140,0x181509046b860,0x1ca1046482180,0x8c1a0417b940,0x8302c4e7b109,0x6403c4c4a90b,0x83025c25a82f,0x4a2040c1b9a8,0x83414417b92b,0x8810c0e0b16a,0x2e2280262203,0x8170c024312a,0x10408c0c709ea,0x4150da564128,0x4a4040e1920c,0x18450c08709e1],[0x41ee6b16a4a0e6290610087300097,0x3e0c5b9a84a8e628404188730021d,0x2d8a3112e7960d384031205b80293,0x41ee6b16a41cc520c490047340295,0x31644a8c57ba0d38c410205b8029c,0xc45725aa819e44316101c7140817,0x35c512466829e44040c59c714081d,0x41ec424eb2a88670c410347180893,0x20eb729a0090437b0a64c071c0895,0x41ec424e6114237114b03471c0a15,0x20e9831eb2a88668c410387180a1c,0x869695c6829e43840b6207140a91,0x39a91944a819e43ad810207140a94,0x39a91944a819e44316101c7142017,0x869695c6829e44040c59c714201d,0x20e9831eb2a88670c410347182093,0x39aa42ce0090437b0a64c071c2095,0x20e9831e6114237114b03471c2215,0x41ec424eb2a88668c41038718221c,0x35c512466829e43840b6207142291,0xc45725aa819e43ad810207142294,0x3165428e47ba0d48c410185b82813,0x41ee6b16a41cc5088604907342815,0x2d8a3950e7920d484031185b8281c,0x3e0c5b9a84a8e6104032147302891,0x41ee6b16a4a0e610c810147302a14]),
(0x891982124c0cc14660242c0066b6c4,[0x6a7a0242a5c0,0x6472968035e1,0x837a968081c9,0x90a850230cf,0x12f5142331180,0x90be0c188a4,0x20201d2c704cd,0x6a2212f004ae,0x837212a585ed,0x4c800e60a56d,0x1ae2090b08ce0,0x12f014833054c,0x90c06a63ca2,0x1a272c2704184],[0x24a04356a1b201399c413c6381c14,0xc056c18f128274116e3242c0440a,0x10a20994038e095b90d63c604442a,0x198d3c00353d0122c454b84e84c08,0x3a021858532de83a9240344ec4c0a,0x11c1101684a9ed61cc580c5444c0c,0x18455bc6a74188005276904fc4c28]),
(0x891982124c0cc106e4242c0466b2c4,[0x14f19429410c0,0x1ae2090b00ce1,0x1ea4948330500,0x1ab41c8e60c40,0x1ab7204720183,0x12a0986f810a0,0x8353dc808169,0x647a02a5a5c0,0x10b1b4ac23cee,0x12f004a61b144,0x2635303982b,0x56190f3ad50,0x290186f11150,0x64429ae02c2f,0x1490988f28c10,0x1ae1056438070,0x2020058671d2d],[0x217001c64609cd33d412a44401025,0x94671c2b60068795b0224354150c,0x24a481d6a1350070ccc7846ac20e0,0x41ee6b16a4a0e62906208073820f0,0x3520505ee3c048190ac32c45022a0,0x212f3956250d81834067104ac22a8,0x3520505ee3c048190ac32c44c22b0,0x2d476112e3010d088702bc6c022e0,0x1daf4c0056186172c885082b84428,0x8ed5b02a4160f48dc0218690442a,0x1c8b4994f088a8730700344dc450a,0x39e1100e42993062d436a0570490a,0x18454a06a641cd005e75904584c28,0x1c4428e0e0818f4254b6985044d08,0x21b001ca27118f325411ac4e49105,0x248d2b16851a0f1380138c60ca0d0,0x16a2888f3b8c8625b008c558a284,0x21605052c3c04f190ae334504a290]),
(0x891982124c0c454666042c04462686,[0x14f1a12521820,0x20c308a968027,0x1cb6a04718024,0x1a2038d05b0e4,0xc5041ea60d27,0x143010c9415ee,0xcc014474b60f,0xc90314f10cb0,0x830296e7b509,0x6803dcb53485,0xed0416e62046,0x1ab02047231c3,0x2060144753589,0x1ae020471c164,0x6f0212559944,0x14503e0919828,0x1490148f30c30,0xa97982c50203,0xec008b06982b,0x4c041674b426,0xaf0298919828,0x12f0148a30c2c,0x207031c233425,0x20201d2c6982e,0x1c40204b53423,0x10e010eb53423,0x1640204e1b42f,0x168010ee1b42f],[]),
(0x891982124c08854666042c144632c6,[0x8872963035e1,0x4763430019cb,0x16470468135e0,0x16e4342718044,0x1045846e7b540,0x47839810196d,0x20263427019c9,0xe20b990599a0,0x16e6890400c27],[]),
(0x890d8302460c4542e3060c040361a9,[0x16e40ce1100cd,0x16268103339ec,0x687082a681eb,0x201a8ce7ae09,0x1ab700c240d87,0x16671c4d00d81,0x6b405ae008cf],[]),
(0x890d8302460c4502e3060c042361a9,[0x10d12c8c700e3,0xcb71c4d08d80,0x1cb69c6640820,0x1ab408ec700c3,0x18392a39466,0x188008e4595af],[]),
(0x891982124c0c8544e6042c044632c6,[0x1cb2090d08ce0,0x1032354073cab,0xed0399059448,0x8870c2a581ed,0x1ab70ce020988,0x6f0148862d49,0x185024f01b4cf,0x16e41c8d08c40,0x885846e0354f,0x83039ea6a50b,0x1804c06513da6,0x207019c22b42c,0x1cd008643a170,0x68039ea6948b,0x1497942601203,0x12a780c508e04,0xc3956d30870,0xa07b1034a9a6,0x1e90188a28c2c,0x1c402d4810c2d,0xa08314969867,0x1a05b103110a7],[0x31a83854658130291cf10c68802e1,0x1d4d0052458a0c7b90530c62404e1,0x1e0e6ac201a8cc2892f410500050b,0x1e0e6ac400a8cc28d2f4104e4210b,0x505035cf228f04984b60c6644063,0x8aa430ed5853030dcf0106b840e1,0x10e61254b0b9106940f60c6644261,0x25cb51d86094028348f1a03b042c1,0x2d247140f629b00a0e610c6884423,0x40d240af4b1c23ad461a03b04443,0x2d237182f11cb06290d0106b84461,0x2e0e43c453a54c0b40430c62444a1,0x15cb5258811c23834cf01034044c1,0x4c34954f38a0c5b9a04104e4a209,0xcc24954f3860c5b9a0410500a281])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_36 : List (ℕ × List ℕ × List ℕ) := [
(0x891982124c0c8504e6042c046632c6,[0x16e2090d08ce0,0x6823dab0398a,0x16d4398718044,0x686b08b2b9e0,0x1681b1cd010ef,0x1ab7090718184,0x1490148f80466,0x1cd010e21c168,0x1ab4398400c47,0x1497942601203,0x7131cb80506,0x208392a39882,0x14f0250331481,0x1497980129203,0xc9014306094f,0x1c042d4438c2d,0xed62e08015c2,0x1a862e07195c4,0x9785862144a],[0x8ed5b0aa406097b8660106880ce0,0x2d2629d446bd8880c4e0046780d06,0x2d2629d446bd8880c4e0046741906,0x2d0d4c14f004ac1b84431c4f41d04,0x31a702dcf088d0228654a06ec4862,0x40a641c4320a27a4eb68c4884c02,0x15ea48c463820c5b9a14104b04c06,0x1847156f48db00a0e61286844c22,0x40a641c4320a27a4eb68c4844c42,0x2d237182f11cb06290d0106bc4c60,0xe0671d844aca16810a7886384ca0,0x82b238af3b4c3029904a03d44cc0,0x31a7419c05a93010c850bc68c4d02,0x36063852873d450086c22c5604d04,0x1569239a70a8028206c7982f09806,0xe2484667ba0542d8d510598980c]),
(0x891982124c0c8506e6042c0466b2c4,[0x1437a024025c5,0x16e2090d08ce0,0x645bdc80b540,0x6a2212f704a0,0x1ab41c8e00c4c,0x1490be06180a4,0x1ea4948330500,0x835b9e16a548,0x835202f6a56e,0x16e688643a020,0x837050b535e0,0x837a02a5a5c0,0x187688b0400cb,0x10b68d8571de4,0x1802b53039848,0x1802c0c93bc4d],[0x25cb51d8601102834af1843a8110c,0x3500305ee640454a8e458c4a02294,0x866604a441e0d7816972862024e0,0x4c340885639b04ac0f3a86204261,0x408635cf32ca221d4980c4a0440b,0x39ec681421acb041cc1490560490a,0x18f1b84a6a605098e8590560b014]),
(0x891982124c088544e6042c144632c6,[0x168205ae00cef,0x16e22041180ed,0x1cb41c8d00c41,0x8870c2a581ed,0xd1a185724e4,0x1402990f48c30,0xc0804aa125e7,0xa4988f80c25,0x1a01918959448,0x10119c149d4c,0x478340e60566,0x200399c12894c,0x1256006f8194d,0xac024f0799a3,0x12c01450799a3,0xf2990a48c2c,0xf4988a60c25,0x1cb69c8810c20,0x1c82416d08cea],[0x106863820688c579d6a82451814d0,0x10686382079d4568966824518150a,0x1ccc5256e835e3090a800835c3094,0x10226390068cc579d6a82451430d0,0x10226390079d4568d66824514310a,0x1ccc5256e09103834af00835c310c,0xd420960f59dcd625060103acb208,0xd420960f624cd59d0e0103acb280]),
(0x83c07005e021800b02c0d161caba01,[0x18941c2b51880,0x8099af5a4ac,0x12b330070a888,0xd5152812df0,0x10b32829031a7],[]),
(0x83c07005e021800b02a0e161aaba01,[0x4403e0d3ac6e,0x4d041e52206b,0x30010ad6286e,0xf3b906224a2,0x8061e0e58449,0x20330ae53e09,0xd52cb040449,0x1e5035c111868,0x22c10d1bd6e,0xe114ef810c3,0x1c02c0c113d83,0x40839641b4e5,0x5839411b4c2,0xe80984184e5],[0x41ee6b16a4a0e62906208073c500d,0x3e0c5b54941cc520c410381045109]),
(0x8606e02610cc00540e0a8708621ee0,[0x225914900ded,0x6d0402c28968],[]),
(0x83c07025e02190098260b13169ae26,[0x18b49d4820cc0,0x10a198eb2b120,0x6c31d6972900,0x10952c666b0e0,0x18b1a8c881d20,0x12831d6c78d40,0xc75a0091a9ec,0x14c30c0b49e08,0x10b6280938da6,0x18a4ac0331e08,0x1693200a3b1a3,0xcc48c07429cb,0x1065a407629e3,0x16a40c0c49a07,0x18740c065a9c9,0x16c38c0a32209,0xc85a4071b1ea,0x16c3a8034a206,0x12b1a80831dac,0xc919c085b1ea,0x12b3280838dac,0x16919c0c4188a,0x10661c0952de3,0x6659c0c4a1ca,0x1491ac0861da6,0x12a3ac081b1a6,0xe86180950deb,0x1434ac0c3a206,0x686180a49cab,0x10660c0a5a4a7,0xcc49c035a9c8,0xe64b0035a9c8,0x1433a0064acac,0xe91b00b32888,0xe65b003425ca,0x6b3300a42607,0x664300752dc9,0x6b3b00a32209],[0x4507b0aa22560734c341c71000e5,0x3e0e6a8855b0060892341c71c0165,0x3e011148a581867352341c71c01a5,0x3e0641c430254e091856ac73401c5,0x82e6a88b2b12683c0341c71c0265,0x20c120c403a9cc6ad2583c73402c5,0x39a11180a591857c1233a071c02e1,0x20c408869730ea6ac0583c7340325,0x41e20a12a394c47340362c72c0345,0x2da8308ee530090906583c7340361,0x44f815865808a7352341c71c0385,0x35cf8158b301491048341c71003a1,0x39b07992a2918b104033a071c03c1,0x19107b98718920205456ac7340465,0x190409dcc1a4406ad4583c73404a5,0x41ee6b16a4a0e62900310473c04c5,0x41e8325ca61c62204055b473404e1,0x8307a0c43952a7340362c72c0525,0x1901238ea100696ad857c07340545,0x41e20ad862a48a734033a071c0561,0x190d5a8ee10c09091857c07340585,0x41ee6998b2912a104033a071c05a1,0x41ee6998b29149104033a071005c1,0x39a20a9262b08b83c0341c71c0625,0x2da6438624818a204e57c07340645,0x41ee6a928398a4104035b072c0661,0x3e020a5453300b6b8833a07100685,0x44e699855900a7c1233a071c06a1,0x20cd5a46271d8a204057c073406c1,0x39af828065b0850892341c71c0705,0x20cf80809538ec090656ac7340721,0x8307ac8a2a586734033a071c0741,0x8307ac8a2a5867340341c71c08a5,0x20cf80809538ec090655b473408c5,0x39af828065b085089233a071c08e1,0x20cd5a46271d8a2040583c7340925,0x44e699855900a7c12341c71c0945,0x3e020a5453300b6b88341c7100961,0x41ee6a928398a41040362c72c0985,0x2da6438624818a204e583c73409a1,0x39a20a9262b08b83c033a071c09c1,0x41ee6998b291491040341c7100a25,0x41ee6998b2912a1040341c71c0a45,0x190d5a8ee10c090918583c7340a61,0x41e20ad862a48a7340341c71c0a85,0x1901238ea100696ad8583c7340aa1,0x8307a0c43952a734035b072c0ac1,0x41e8325ca61c62204056ac7340b05,0x41ee6b16a4a0e62900308873c0b21,0x190409dcc1a4406ad457c07340b41,0x19107b98718920205455b47340b81,0x39b07992a2918b1040341c71c0c25,0x35cf8158b30149104833a07100c45,0x44f815865808a735233a071c0c61,0x2da8308ee53009090657c07340c85,0x41e20a12a394c4734035b072c0ca1,0x20c408869730ea6ac057c07340cc1,0x39a11180a591857c12341c71c0d05,0x20c120c403a9cc6ad257c07340d21,0x82e6a88b2b12683c033a071c0d81,0x3e0641c430254e091855b47340e21,0x3e011148a58186735233a071c0e41,0x3e0e6a8855b006089233a071c0e81,0x4507b0aa22560734c33a07100f01]),
(0xa230601f00c9808c4c098e006dd026,[0x2202d5021989,0x220312d51166,0xad5a4030a1e4,0xa44b5cf0810b,0x1a54ade308102,0x1ee4186721540,0x1a522de848062,0x1e871065381a6,0x140331c713e01,0x1a0590684b1e2],[]),
(0xa10c70078004604323061c042361a9,[0xc13b99002d2f,0x30614c702dc9,0xae7a4e40a200],[]),
(0xa106700780045041a3064c0481e0f8,[0x673399002caf,0x20548c8c028ee],[]),
(0xa118700f8004c44626062c0446b285,[0x6152125201cb,0x83439417ad20,0xa93399078403,0xd061447081c9,0x1032342b7b940],[]),
(0xa10a70078004c04626262c0446328d,[0x1c509d2f40cc0,0x1cf4902301502,0x1e508cee01909,0x1250b1c653e00],[]),
(0xa00a70078044c04626062c0466328c,[0xe20996c0360f,0x209031c2290ca,0xe1619a22ade0,0x4c3c0265b520,0x4c099674b600,0x1ee2a12301887],[]),
(0xa118700f8004844626062c260632c6,[0xf0131c6584a0,0x1c11408032127,0x20c0a4e6008aa,0x20661d25101c1],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_37 : List (ℕ × List ℕ × List ℕ) := [
(0xa118700f8004844626062c2606b2c4,[0x8808c4e581ea,0x886894b00c2f,0x881bd6d0284e,0x644002a7ad2d],[0x11474b580315d0105e35a043402a1,0x2d2c534830a0d02bce2038690202b,0x40619d8a7b6024956e22027c208b,0x607731283006b228457b4430a00b,0x1825508886381048ced5bc684a083]),
(0xa230601f00c9808c4c1846036dd026,[0x12d2ade310101,0x225408061566,0x222354059989,0x1a958c85009e8,0xd0531c710101,0x41596006b144,0x125235cf58061,0x20662907081c2,0x41619a082c8a,0x10301d6c7b60e,0xa4035cf1292b,0x1ab00c454112c,0x128235cf59861,0x342de9838ac,0x261360c4a904,0x1ee0290728cc4,0x4122cc06aa05,0x1c07a146490e3,0x412016d2a58a,0x22829653248c,0x1697408119448],[0x358f7412438c4532d010285840143,0xcc5110ee63d696a1410404600153,0x8a619c885a98d4b9e10404600163,0x254f6b9046160311cc102c4600458,0x19ac29e0a201eb1b92112054810a9,0x254f6b9046156311cc10404601143,0xcc5110ee63e096a14102c4601448,0x358f7412438d4532d010085841458,0x8a619c8d4bd4c72e0102046014c8,0x120030de5431ae3a54112c0882129,0x39b07b142284e3220c902c58c2181,0x28ae3a0c3101640b60f6240a02189,0x31ab5250171a0520c4703c6a021a1,0x320f7356749942190a10204602458,0x120008da81396a398af6240a02581,0x1a02195e92358b720e10280842588,0x39a228d5033c8862ce10247144a44,0x35ea4a1c759982190a10404608143,0x394c39523401a433e0112c0888581,0x14462046972e0c521a703c6a0a181,0x2d201a9c7231e62c1a1120548a411]),
(0x98600e0f3004c406e00a30c1853284,[0x109088a681d80,0x16c308e8795a0,0xe54b02851960],[]),
(0xa118700f8004c44624470c0446b285,[0x1250986e601f0,0xae4c1e030ce1,0xb061c26025cb,0x20c4a8a101962,0x1cf01c68310a2,0x1903082901547],[]),
(0xa11270078004c04624471c14463286,[0xe17144643d80,0x1ee0988238125,0xae7a4e600603],[]),
(0xa00a70078044c04624470c0466328c,[0x4f005c9690c7,0x12103d821a8c5,0xa03c1ee620cb,0x5001889629c7,0x2072b1c65a040,0x53add00990c,0x1ee2a4e01a046,0x1220309033941,0xc54b1e1800ee],[]),
(0xa20660c706098081cc083e030dd026,[0x226a50f201c5,0x414bd6d71100,0x850304b805aa,0x1656906c10201,0x417992073488,0x1900186852ce4,0x1905106530167,0x1cf300223a12a,0x16d0106c120a9],[0x1d0e5b58f4c0833144102871448c4,0x356f6410951cc520c410380d45884]),
(0xa23060370189808c4c098c10cf5409,[0x1ab28d0148184,0x12403c4570da6,0x430308b825aa,0x1ee404c029147,0x190080e852cc3,0xca041ee624e2,0x6b1158d20029,0x21a889634d0,0x12403c6d708a6,0x1a54ade418102],[0x2dc5428c11804d490ef8300c02015,0xc1033cae1348862d4938472048c1,0x356f6410951c83314410380e05881,0x154b4392d7c04131c830300c08488]),
(0xa10a70078004c04325270c05071b41,[0x124704433014f,0x2f0208e3a46d,0x40a9c963e0d],[]),
(0xa23060370189048c4c098e00cf5409,[0x1ee41c0131544,0x10e7982701604,0x856a50f581c3,0x854b5cf1010b,0x620360c4a964,0x1a02206b3258f,0x15b12381548,0x626a5802ad44,0x20c0082b3206a,0x3061c0a40dcb,0x204b96550d0f,0x1cf01ca152506,0xa44aded10103],[0x20ef6416e534612140612471c48c1,0x154b4392d7c041398830300b48491,0x408c334a951c415bc68038658a00c]),
(0xa20660c706091081cc083c430ddc20,[0x416ade820065,0x414bd6d71500,0x221ade82b9a0,0xa46a58012d41,0x20c51c0321506,0xa32584740af,0x20c1ac053a888,0x415a50e68de5],[0x35c3489675208f61a0101471448c4,0x643c12c795ab419c11280808485,0x408c334a951c4140c0b7b8650a009]),
(0xa218601f00c940864a08cd0067fc00,[0x646a50f581c1,0x106290612dc5,0x1502b1c7080c2,0x416296083525,0x1ee018a8510e9,0x220308d2a56a,0xd590c8131e9,0x1cf3a90530c09,0x644b5cf10101],[0x20ef6416e534c428c4102471848d0]),
(0xa11870178004884626051c02263685,[0x2f714833a5a0,0x1ee484c5200e3,0x50618074adca,0x13061825501c2,0x1e12b52303887,0xd0124ee500ac],[]),
(0xa118701f80040c4626070c0606168c,[0x30139874aca0,0x1903982202d25,0x20c118274aca0],[]),
(0xa11270178004884626071c16063286,[0x272b5cf0190c,0x1c7088a643e00,0x1c07a4e520603],[0x1581780e9719626a0705100b42063,0x394c498851bda20a0e05c039020c3]),
(0xa11270178004884624270c060632c6,[0x12e0188f28c30,0x41011894194e,0xe0634c1589e5,0x2e7990748044,0x1c9780c520e01],[]),
(0xa11270178004884622270c06062686,[0x1c928c2f80086,0xd071d2510d80,0x187014466ae01,0x607408933d45],[]),
(0xa11270178004884626271c06063286,[0x1c17990728049,0x2e7988938045,0x126088ae63e00,0x12e790c119440],[]),
(0xa01270178044884626070c06263286,[0x14b208680b600,0x270196c7b445,0x500218a72567,0x403add00990c,0x2070190262dc5,0x2c398055b522,0x2023acc863940,0x1870996513600,0x24a8d023981],[]),
(0xa10670478004a041a6054c02859ee0,[0x412212e501eb,0x416a06f581ca,0x2278c0d72169,0x209331c051065,0x41439447ad20,0x140590418350c,0x1cf488c009503],[0x11474b580315d012d0178c4340311,0x24e57894830c2d8398b010618a105]),
(0xa10c70478004a04322270c06071789,[0x432200e525eb,0x1200c1ee50cac,0x20601d2e590ac,0x1ee018274a0a2,0x14b010488346c,0x68129ed58024,0x206039842ad27,0x1036880f585ca,0x206610a9581c7,0x120829c161464],[0x106e7ad0931d856c0410283dc210d,0x25a8730c71a8902bc4102c700a088,0x24e57890a32c2d83803610614a105]),
(0xa10670478004a041a2870c02859ee0,[0x22229c958068,0x34898a7c1a1,0xb22901609b0,0x227a12e00c8d],[0x24e57890a30c2d8398b01061ca105])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_38 : List (ℕ × List ℕ × List ℕ) := [
(0xa10a70478004a04324270c06071b41,[0x831250a72c20,0x1432044802da9,0x1ee0a50019c46,0x481adc053c8d],[]),
(0xa01670278004d041a6068c05038ee0,[0x221a12e501eb,0xb071d2600d88,0xb04a9c30190c,0x2273c0820da9],[]),
(0xa04c70078004604326258c071301a9,[0x1c1040c943ca7,0x12f7144008c86],[]),
(0xa01a70078044c04326068c05231b81,[0x1e44b826100e3,0xe1619a42ade0,0x181014874b4ca,0x1e4708e0499a3,0xa081d4c72428,0x20224ec1acaf,0x81619a74ade0],[]),
(0xa01670078004c04624670c0626b284,[0x12178c4e01885,0x1ee1202402467,0x2913986780a4],[]),
(0xa01670078044c04624470c06263286,[0x4f0188e3a121,0x41019ac4a8ef,0x27008ac6accf,0x1cf48c4401905,0x1870980512e0d,0x1e90188e08c45,0xa081c6e5a5ec,0x1ee4886431500,0xec0940658a0d],[]),
(0xa10c70478004a04326141869181789,[0x1c70246f80824,0x6d59d02029e1,0x1cf08c0839449,0x906012732dca,0x14058a046b0c8,0x401a08a6accf],[0x358b5244381500091c63bc640a045]),
(0xa10a70478000a043261418e8181b41,[0x64139683a820,0x10d13d6302825,0x1a358827501e8,0x16410c074402a],[]),
(0xa10670678000b041a61408791a0ec0,[0xd01b98522920,0x203610a6581ca],[]),
(0xa128710781008c4c20740b881190f8,[0x41522061b1c0,0xa45a00d51de6],[0x1446784e38112e5200b6b06980295,0x2dcd0b20a781093148219c4f01285]),
(0xa150702780001c5821740b48058ee0,[0xc542dc3500ed,0x4152203031c4],[]),
(0xa28860c705080cb040778803619c20,[0x1a53906b02586,0xad38c8b49980],[]),
(0xa150702782001c5820740b48058ee0,[0xc85148d02de3,0xa669d4b7a060],[0x1446784e381128501cb6b06900295,0x1446784e38112a401cb6b068c02a5]),
(0xa00e70478203404baa0e087107de00,[0x430ade82380d,0x620948a7b408,0x1cf2a127080c2,0x8d5a8cc08122,0xae43e0718121,0x430bc8d2ac08,0x620a08b7b40e,0x411b5cf2212a,0x221adc8694ca,0x221aca823e0d],[0x3dc581daa5b0684984101070c1e40,0x3e035b9a9628a732041010140200f,0x3e0670d895b4e85144101070c48d0]),
(0xa4184e063004c1063993002231168d,[0x1250b99019cc0,0x14d23ce302022,0x2096182541dc0,0x15b14d2bcf0,0xb04b1c638161,0x130608a131dc8],[0x41ee6b16a4a0e6290620807408241,0x24e578a01729066ac6c010624a601]),
(0xa4184e063004c1063993003231168c,[0x4b784ce5020d,0x1ee0944b1a8c0,0x2b141ee028ac,0x20c488a141d66,0x14f68c4102dc4],[]),
(0xa4184e063004c1063991102601b684,[0x834054d49dee,0x20c498223a165,0xe8025a362890,0x881b42052447,0x74b08828da6],[0x41ee6b16a4a0e629062080744a00b]),
(0xa40c48c60e07010323dc0212bc1809,[0x1a65156103d84,0x14f68d61119c0,0x1660360c5202f,0x265b14d83ca0,0x43500a47352f,0xad2186a60820,0xf5a90e31c4d,0x849d901116e,0x1a1515661bd80,0xee4257078022,0xad5102618182,0x2a78ccd72ca0,0x1e15b5c031c6a,0x1c700d6f12029,0xe8701707a582,0x4019c897150f,0x20c400c45a4a7,0x20c015664a024,0x42a59019902],[0x2d41140c34348561d207b86c00855,0x1da3219654880a6220e7845681055,0x106869a0c7952e1056a01c2ac1815,0x10a943cee8196c1046a0346041845,0x25c66220d794835a84101c2ac2215,0x8a0186047a4e66ad8a7203742231,0x1cc1202037a445629ab7203745805,0x20ac190ca801626a4e173c6488055,0x14628d64488ed839887845688215,0x10b0184c24356a481877b86c0a015,0x2d8f724e8818851a841034604a211]),
(0xa40c48c60e07010323d41202bc1809,[0x208031c732d24,0x27039907ad23,0x18682c01415a4,0xf538cb1a022,0x1900202b49cc4,0x1c8389607c149,0x30624072adc6,0xee02c61825e8,0x1c748c02821e1,0xa4680623292c],[0x10a943cee8016c089433346001842,0x2d8f724e8818851a841034600a210]),
(0xa40c48c60e07010322bc0203d89809,[0x14d22c62015e6,0xa4025a28286c,0x432014d495e7,0x14d191e610565,0x1aa18485788c0,0x190310250212b,0x1904a0a1200c7],[]),
(0xa4184e0e3004450639930026112686,[0x3062d2511dc0,0xb04982c01d6e,0xb062566081c7,0xe943060810a1,0x88385aa80c49,0x104504671352e],[0x9605052e790a71c1886985740251,0x1461710cc424106acea788588a103]),
(0xa4184e0e3004850639b300261132c4,[0x130098ec020ae,0x10708d8954004,0x20162446401c7,0x1013918954003],[0x41ee6b16a4a0e6290620807480261]),
(0xa40c48c60e070102a2bc0203d89809,[0x1a412caa60cc0,0x441a5a53a980,0x17254383ca8,0x1aa191e610565,0x4a19da47156f],[0x25d02bccd40c4052d8409c2c8160a]),
(0xa40a4e063004c1063993002631328d,[0x1c128d6f49940,0x8a68c4f381c8,0x16f0a8ce0144d,0xe82352054183,0x1cb7944032a01,0xc50b1cb3be09,0x6a235cf40027,0x1667145078181,0xa65b1c183d20,0x1aa23c023a163],[0xcc120a055a12773d4d0305902681]),
(0xa01a4e063004c1063992102611b2c4,[0x4e5a82f81880,0x1620b5cf0194c,0x1ee0916219940,0x8a68c4f381c8],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_39 : List (ℕ × List ℕ × List ℕ) := [
(0xa01a4e063004c10639931026313285,[0x2e2bd2358086,0x8d53ce302022,0xcb2c1ee60440,0xce5c02513d20,0x1cb7954008a06,0x1c5325e182c60,0x2e7988028d2b,0x643a920405cd,0x1aa03ce31208b,0xc82162399a9,0x1003c1aa48c4c,0xc50a56e03e0c,0x8a6bc021a1c7],[]),
(0xa01a4e063004c1063993102631b284,[0xae0a5661be00,0x4e5a82f01890,0x4f0b5cb01944,0xa65b99078121,0x1041b5c13a44a,0x8a6bc021a1c7],[0x1dcc4aded818a2090604280f42123]),
(0xa01a4e063004c10631b3102611b284,[0x2e010cf49443,0x8d40c41501e7,0x6453d0d71c20,0x1a01054f42c6c,0xe04360c52563,0x25b9867c02a,0x1ee088a020d66,0x1cf080c510d64,0x881854d49c40],[0x2e05530e97b9a209060418530210b,0x15e1218e34b8106214d12c6202123,0x110c0a4ef6c002714cb50c5fc4068]),
(0xa40a4e063044c1063993002611328d,[0x6a23ced72020,0xe82254383420,0x14d23ce312020,0x2d51d6043d83,0x1aa40c44081e7,0xe82306d4a830,0x25c1ee3288c,0x1a1521621bd87,0xa65b99078121,0x10708c096b08a],[0x1404405873246d73c4a82c2680255,0x41ee6b16a4a0e6290620047440261,0x358b5242520870038c77a06400651,0x2d2540a077b5417006c21874410a5,0x25d02bccd4296208d8021c28c1641,0x25d02bccd42d4208d8021c2841681,0x41ee6b16a4a0e62906208074c2640,0xcc120a055a12773d4d0305902681]),
(0xa41a4e061044c10639930026313285,[0x8a439a301de2,0x64505077b520,0x14d1a1e438440,0x1aa204401a16f,0x834014d49dee,0x830a9277810d,0xe3205c96a0aa],[]),
(0xa40a4e061044c1063993002631328d,[0x6a6bd0409dc0,0x883a543035d0,0x14d23ce312020,0x18029d61499b0,0x64439aa49de0,0x883aa0e1a44d,0x64538e80352f,0x1620194f835cc,0x8a40c4e381ed,0xa65860c7012f,0x54986161df0,0xc808e8325ab,0x740d895402d,0xd51c4809183,0xcb2b98078450],[0x39860a9301346742c857806e00268,0x39860a9301346042c8579c6e010a4,0x10b0184c24240b6b0ef7286c0212c,0xcc120a055a12773d4d0305902681,0x220c6a84b3b86979426010698602c,0x100651d2b70585809af1a026c610c,0x3403311e7705058092b6285706114,0x1891b4a71289033d015b86846128]),
(0xa40c48c60e06050322bc0203d89809,[0x4d22c6a395e0,0x18681564401a1,0x8219d4d01569,0x170e09520af,0x1903200159524,0x6a115e06b824],[0x186a011686c12f61dc5088604844a]),
(0xa41a4e061044c10639930016313285,[0x14d1a1e438440,0x8d1bd0a09c40,0x14478c4e68101,0x1a45202303ce2,0x64439aa49de0,0xc29d61819a9,0x1aa7886458500,0xe794833292b,0xe320520520ad,0x2d51d601bd84,0x1aa1bc0141d64],[]),
(0xa00a4e063044c1063993102611328d,[0x1441b5cf38048,0xe86848362920,0x1071a54403601,0x144688e800e0f,0x1045406703522,0xa1025663bd83,0x1607b4c151582,0x1603044f2b9ac],[0x16c440e9310a30a9ee6885b00254,0x1b07b02572923391065885b01640,0x10ed63c2b100c91a1d051463880aa,0x2184381a683c657092b0a85608158,0x39e0540ec31483135614a034c818a,0x114f73466821690818239463881a8,0x41a9620c4184470156a7b851c8250,0x20c70d266bd4742c452047448260,0x41e85a40251487305836b851c8640,0x1b07b02572923391065885ac8644,0x1dae82c83405e2600c92a85f88650,0x2020491c3588c56bcf06285608682,0x1b07b02572923391065885b48684,0x3cab5202e018e21b52c81051c8a50,0x19025012b715a38118f09c2bc8ac0,0x3c4c5056518207219a84b85ec8e40,0x16c440e9310a30a9ee6885b49058,0x16c440e9310a30a9ee6885ac9250,0x182060a0d791634954e41c2bca248,0x3d216b090418a7581431385eca250,0x3e084ac67635c20994029051ca640]),
(0xa01a4e061044c10639931026313285,[0x64685070292f,0x1446886879dc0,0x643854d4a1e0,0x104538e303522,0xc2ace1325b0,0x83b14d81049,0x851c506b983,0x14d00c4f42c87,0xe7a8c222e03,0x83439aa49de0,0x4b041ea635c6,0x12acec325af,0xc82162399a9,0x670352151488,0xd21c480a983,0xc4991029c41],[0x41eb6a8ec7212209060298400010b,0xa0028d467b5cc21d090ac4bc0254,0x3ca1321301904752dac7006e40268,0x3ca1321301904052dac71c6e410a4,0x4c513d89181075b5d022862420aa,0x340932d0208cb03bd4463863c212a,0x2d8f724e880d4430820694604212c,0x400e5a444095433b5867a035c218a,0x1804395c86892c80d4f0ac72421a8,0x36001b02e5a925408e679046c2644,0x220c6a84b3b8697942601069c602c,0x406661c25011424b56e7a03a4610a,0x80651d2b71183815af0a02bc610c,0x2401589ea73083834a74185606114,0x148b425806b9500886679c6e86122,0x1c01321654a8506bc6c2386406128,0x86e82c8d428a7600c97845eca214,0x3e084aca4639a20a860398540a604]),
(0xa4184e062084c1063993002231168d,[0x1250b99019cc0,0xe30a92e69480,0x12e280e330490,0x20c298e90050b],[0x3cc448582181075b5d0514624a241]),
(0xa4184e062084c1063993003231168c,[0x1e15b9aa28860,0x2a68d6f389c0,0x1aa13d040806b,0x25041ee38d6c,0x14321dee4002d,0xa14b99019d6f],[0x140661e0d7a82922c437202ac2245,0x1401419c76892c80d4f590724a241]),
(0xa430481e08c5110a237c0202f1e020,[0x4150c8503526,0x22625a4800a6,0x410254563464],[]),
(0xa40c48c60e050502a3dc0202bc1809,[0x446b06542920,0xa78ccd0acae,0xa40314d30c50,0x205b94f39870,0x18428a090190d,0x1208048573067,0xa41314d48cc0],[0x8e80c1e3331206adc551068c18c2,0x44471c668352562c087a8638218a,0x182c1b4a712e0e511e04a068c48c2,0x1a08094097316f1a9a720864850c2,0x158658e0a780ee089096903705882]),
(0xa4184e062084c504b9330026113286,[0x871a1c95002d,0x1444086d01de1,0x883b42052443,0x8a788600b90d],[]),
(0xa430481e08c4110a237c0202f3e020,[0x222a5a41a980,0x806b0a142847,0x200330614092b,0xb30d10531cf,0xb78cee52206,0x1a05b14643c47,0x41625a4800a6],[0x8e80c1e3325807148d5a86981849,0x8e80c1e3331207148d5a868c1889]),
(0xa430481e08c7110a22fc020371e020,[0x222254563460,0x415188d19580,0x2228daa490c0,0x1446bc455840e],[]),
(0xa58048660b04414839903200780cde,[0x83299304018a,0x6451ca869920,0x1462bc68591a0],[0x302471c06829a3788a85a46b41245]),
(0xa4184e0620c4c10631b3102611b284,[0x20561cc9585c0,0x1900a0a9018e2,0x643a5a80282e,0x20c304024ad05,0x83684e80292f,0x1441bd0d71c40,0xa9818ee0806c],[0x41ee6b16a4a0e62906200474ca00a])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_40 : List (ℕ × List ℕ × List ℕ) := [
(0xa4184e0620c4c10631b2102611b2c4,[0x8d1854879c40,0x1041854d01c49,0x8d5086801c2f,0x147010ae42c6d,0x20c02566408a1,0x14321dee400ad,0x25b1ed32830,0x160788a65398d,0x1306180541dc1,0x833a5a80282e,0x10d204e302982,0xae59c0a83c66,0x1446ac677a1c2,0x206031c50a562,0x1c502d30798ea,0x4d028287b08b,0x1900056649448,0xe04314d49170],[0x110f525651b607098027305ec1854,0x41e8138811b5853ad4602426c1ac0,0x194b3b888188256a5f00303b480ca,0x41ee6b16a4a0e629062080754a00a,0x14296ad88728e680c80788754a04a]),
(0xa58008e60b040d4839903200780cde,[0x643b14d4a0c0,0x1aa33c8800ceb,0x10a218ed00de5,0xe8511c06bd23,0x8d40c063958a],[0x41ee6b16a4a0e62906208075000a5,0x40815818a699cf1950249c6500215,0x31a128208219c37ad4249c6580225,0x3e0849d65219cd60c41028050184c]),
(0xa40648c605070101a3744202fc1c20,[0x22225a50286e,0x412b403525e4,0x16643d80541ae,0x416bc8a195c0],[0x200449cca785d05b1a21944ec2189,0x11226350b285ea838e01983702289,0x30807250383c47284cd5a8690a109]),
(0xa40640e60b070101a1fc0103f64c00,[0x222b9aa011e7,0x19002d2629107,0x1aa03ca23102b,0x20c498e818164,0x19041cc928c0b,0x83624a133450,0x834982060950,0x1c7415215bc50,0x4173c6a395a9],[]),
(0xa01a4e0620c4c1063992102611b2c4,[0x644054d49de0,0x64684e87a920,0x8d53d0311c20,0x1a440c41381ea,0xae018e978e0b,0x1808190929c2b,0x67539042b520,0x1c58014b399e9,0xcb008b00b98f,0x10d00c4153087,0x11190c7b52b,0xc05942c7092f,0x7520b06b984,0x1c5829270186b,0x833a5a80282e,0x1a113d0b03064,0x1208190c71c25,0xc8190959c22],[0x400e5a4440a8a3331a879c35c1254,0x2965811a1425ee3300311c6801e04,0x186f4916d429cc388208144a8224a,0x3d216b090418a7581437085eca20a]),
(0xa430083e08c7010a237c020373e020,[0x412314d494c0,0x412a5a41a980,0x8553c4d3840e,0x20859c6e3012c,0x14d30061788ab,0x223314d80c80],[]),
(0xa01a4e0620c4c10639b31026113284,[0x8353ced72020,0xe14a00c195a4,0x1a440c4a381e1,0xe342924685c0,0x8d0886801d4f,0xe8235211818a,0x1a83918152443],[0x34204998f410477146a82c3401055,0x320f734235a925408e601046c1445]),
(0xa01a4e0620c4c10631b3102611b284,[0x8d1854879c40,0x64539070352f,0x88684e302922,0x643b9aa021e9,0x8a6bce3021c2,0x6441c09505cd,0x405b4cc7c02a,0xc088a66a568,0x5338295b06f,0xb81c4c519ae,0x1e0588a66b82a,0x8a68d6f389c8,0x26b1eb428c1,0x88684e31292c],[0x114d09d3063c60714cb4085e002a4,0x3a063b5487ad840044928c5241054,0x3a092b1aa3a043205667805e01068,0x320f734235a925408e601046c1445,0x1149331b03bc627040542c5f81454,0x240f3c02c219432b56e4083401644,0x4003111cd405853ad467a42b016c0,0x11073358f4c0627040552c5f81854,0x41e46392a41cc312da101434018c4,0x41e8138811b5853ad460242b01ac0,0x1deb240ad429220b8603305241c44,0x3605439277b16418820328528210a,0x300b705aa78d25408e681046c5844]),
(0xa18248c60e0419603b105200d019a9,[0x10d315e1200ea,0x10a3bc8d014ce,0x1a530488028ec,0x1053848d028c9],[0x2d2c534a7221ee10c300186e0104c]),
(0xa418419e1c060d0607f833ce078000,[0x480c08e48c0c,0x41820cc4940e,0x414408e60c09,0x640a90e309e5,0xa60b60c208e3,0xa62002250e0d,0x64300226950a,0x500a4cc4140e,0x224248e60c10,0xa6201aa08ce2,0x411a4c54118e,0x201124cc414ee,0x20c0952b320e2,0xa61b14d110e1,0x41715101a584],[]),
(0xa460487e00c43118267c0002f59200,[0x898002240ccc,0x20c19c8958900,0x1c40256342a06,0x20349c8c70560,0x8e78d0951a0b],[0x19901bdab710e9520a1008090a10c]),
(0xa18848c60d040d603b107200700cf8,[0xe828d4d491e0,0xcd53ca80106b,0xa4534063c188,0x1a8315e3200ea,0x14821ccd715e0,0x4102d2c7c06e],[0x110f124ec818ae6814158c5d81049,0x10ed28602029cf30d885a46781055]),
(0xa460403e01c62118267c0046f58220,[0x6d0314259427,0x89041ee61902,0x413352019185,0x1c97a00721606,0x120805c4620c2,0x41030ad4a864,0x1ee2200b328e9,0x1cf0148a3acc9,0xeb0206c7360f,0x1a01acca389ec,0x1a3030c259427,0xa0329a178c4e,0xa668dea081c2],[0x24e2415ec8196a734610107304988]),
(0xa40649c606068101a7744002fd9020,[0x2248c85019ae,0x45235210186a,0x226a86f281c4,0xe429265c04f,0x20c020a659127,0x41299a44a80e],[0x41ee6b16a498a141c041887480149]),
(0xa40a48c60e07010323dc0213d89809,[0x2d315ea62c60,0x6a135cf20025,0x2f5b9aa01868,0x14d304857806b,0x1aa33c8259461,0x1613214f635c0,0x44194e95020d,0x20702568231c2,0x1aa790261aca2,0xcb0350c5402f,0x14d78443300ab,0x1278080473068,0xf5b9aa41847,0x2b019cf6290d,0x2074810c1116e,0x8512a001a4cd,0x2a78ccd02cae,0xe9009901a08e,0x78096e4a1e4,0x2d52ca078d86,0x104a08c714c7],[0x1d6f685441812c740c22a02d00095,0x20ac190ca801624b4277b86480195,0x54f2398b10ce5340096a03e40895,0x314f7190380920595a121c6940994,0x54f2c18d120e4338035a4414160a,0x1cae5bd8410c2a024d06a03e42095,0x24061bd0e8098a6856521c6942194,0x41ee6b16a4a0e62906208075841a1,0x1c400998f7350b2a60351044850c2,0x30e84adca2bc2d10e0031050c5442,0x216678181734e280ca951044882a8,0x5ab521c92bd878004331050c8628]),
(0xa40a48c60e07010322bc0203d89809,[0x1aa12ca400ccf,0x2225433b4b0,0x207591c260128,0xf05b1c820920,0x6a6882f281c4],[0x186a011686c12f61dc5104604144a,0x320f734295954831c43010438160a,0x25e4429606c0c371587104604860a]),
(0xa08a5c066018002324c381863c01a9,[0x1a349cc1101e8,0x623bd2d720c0,0x675082e481e8,0xcf708a3205a0],[]),
(0xa40c4706380445032cd188030c45a9,[0x29041ee38cac,0xe8301aa80c4c,0x4d519e038c88,0x12070e01794e2,0x1cf4902010d65,0x1900940941c8b,0x201014ec7212b,0xa90c1ee60c87,0x1cf0ad2028c8a,0x20c4848539960,0x9810e673045,0x1ee0102b4a8a2,0x1421a00d33cee,0x10768d861020a,0xe83400c53422],[0x41ed7304a4ad0720cc50040640145,0x36053312773d6a20c410200d02145,0x3e0d72cca41c43284092307344911,0x158d3412f71c4120d6a0200d08145,0x2d3043c23019aa1388561c750a082,0x41eb4242600c85139aa61c750a220]),
(0xa0a85c066118002c270230347190f8,[0x10951067015b0,0xe54106d481ea,0xe5229a972060,0xa469ccf481c8,0x1092a9a321d80],[0x24e5789ae5206c580900986141095,0x24e5789ae5206c5809009861c10c5,0x144921d801ad4d439f009861c1115,0x24e5789ae5206c580900986181145])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_41 : List (ℕ × List ℕ × List ℕ) := [
(0xa4184e067000cd0619e33336183300,[0x227188f28c10,0x1041a4476840a,0x4181dc561868,0x4e0986f810a0,0x8819d4d12401,0x417408728d06],[]),
(0xa0684e0631040d0c371270007180f8,[0x123330a8100e1,0x18301cc96890b,0x883a5a5828c0,0x2260c0b341e9,0x1053a4041b4ca,0x1c07a84b20605,0x10768c8562920],[0x4c0131c3520eb7a48d2c02bc0135]),
(0xa01a4e063044c10338d29006141b81,[0x624114d01de9,0x240190c7b52b,0x1051d6543982,0x4353d0d71c80,0x1812200d4ace6,0x18122d20320ad,0x2462c06425ed,0x16503d867402a,0x18149c88301a5,0xe80282d13070,0x1003a5a28288c],[]),
(0xa4504e06220419183e106080a71789,[0x1c50a9277c0c0,0x2093b1c141460,0x1466bce5021c4,0xc53b9aa021e9,0xaa6bce6021c1,0x1ea6940122dc6,0x190480620a167,0xa6539077b520,0xa74982e04148,0x1801216448db0,0xa74850e01950],[0x15000ac622352e53d878185002641,0x2d2541027309ca03e0c68c6086105,0x406661c2d0288b2bc497203cc6111]),
(0xa4504e06220419183e106090a71781,[0x1aa23d06080ab,0x1aa0948f02cc7,0xe5339aa02029,0x16478da112980,0x2f5388b03465,0x2b20d4f635c0,0x1e15388b2b403,0xc1216448db0,0xe542546835c0,0xe5540c80b52e],[0x11800a5622c0c3729e869c3902641]),
(0xa4504e06220419183e105080a71b41,[0x4e0147052d2f,0x1c00a5633be06,0x1300202c28ce2,0xa071dea809a9,0x14f0148d12cce,0x202025632b1c8,0x8b7882053583,0x12082027138cc,0x1eb20061535c2],[0x41ee6b16a4a0e62906208075c9410]),
(0xa4504e06224419183e105080c69b81,[0xc553d0d71c20,0x1466bce5221c0,0x1053a5a602830,0xe801a096b0aa,0x405c14e63ce3,0xa6684e80292f,0x14d021e42acc7,0x20900d0c11c2e,0xb131441bdb0,0x20961c2810ca0,0xc53a5a872820,0x19048c013a162,0xca035c521de8,0x20c00d0959c22,0x25b9837912a],[0x1c0c1350608caf5120b4b8638012d,0x3080725038142d5a84f31c6900135,0x2a002a1212386b6b04f31c6984035,0x82f019876b943216095a06a4410d,0x40092ace3219ea0b90c6886b04115,0x1c0c1350608caf5120b4b86444125,0x1c6f2c02b0114d6184972039c4129,0x40015892a711856bc673202c84131,0x1825509275900373e0c6a06946105,0x8292b170719a053ce440c5ec9411]),
(0xa4504e06224419183e105080c69781,[0xa742546835c0,0xa6539070352f,0xc75390503522,0xa63b9aa021e9,0x10d010aa61cc1,0x2023d0d5b0a3,0xe801a09530ad,0x1466bce5221c0,0x1630044f8388c,0x100a5632b1c8,0x1904882302167,0x1aa03d0521ccb,0x8b784401a98d,0x98144e08cc8,0x1431302146d,0x8f02cca089a3,0x1006958139126],[0xe01289467b5c8381845a44d8012a,0x4ec1120500cce5350b4bc674012e,0xe01289467b5c8381845a44c0016a,0x3403490c2620277c0ae5a83fc064a,0x2d263818868c8a73e0209468c086a,0x35873116548c4f50510038678092a,0x3941321a78086f4aca02305600962,0x5af4c0eb22982195003384e00a42,0x2d263818868c8a73e020946900a4a,0x40e3581cc6914f299281045800a62,0x56f2b4c7139804260450c6040e42,0x312f02c23438c253604394664410e,0x38af3a861019825c0884b4534412a,0x20f06bc230388952c4561853c8a42]),
(0xa4504e0e220415183e106080c71b41,[0xa741a09681ca,0xe909a08030ae,0x106504a703524,0x1466bce5221c0,0x1306204038ca1,0xc72b90a4b420,0x1074b0a0099b0,0x1c50254613cf0,0x130021c5608e1,0x1aa0148f3acc8,0x45b14d1bd02,0xe042a012b1cd,0x8d0284b431e6],[0x406e524ec32c8d2bc410203dc6121,0xde0540eb7044d61925410364a241]),
(0xa4504e0e224419183e106080c71741,[0x127821c5080cc,0x10161c8d48150,0xc5539077b520,0xa741a096b1ca,0x20c0a56340047,0x1904844338168,0xe86c0c562921,0xca6bce5021c4,0xa63b9aa4a1e0,0x1a851c8128186,0x10708130530ad,0xe9440c5601c1,0x1c531c4953e00,0xa67254703d02,0x8d520017ad86,0x16400da17a982,0x6b031c20be04,0x620408b4bd8e,0x4078cae2192b,0x8d52d000998f,0x1631018473c30,0x625c00c7912e],[0x5c3230e5129e0819a85a446801a4,0x220c6a84b38dc1281e921869801ac,0x31c6805005bd4520da71244680245,0x583238e512920819e86ac50409a2,0x5c3230e5129e0819a85a444c09a4,0x41e86b88b1882c500a732439409a8,0x2a002a1212386b6b1e23986982245,0x41ee6b16a4a0e6290620807685014,0x2a09589863b86d291e00a06105412,0x31c6805005bd4520da712444c8245,0x3986805006a54520de712c5048641,0x39e0540ec3044b6a0a41a4394a241]),
(0x84524e06220415183e106080c71b41,[0xc75142e68128,0x1466bce5221c0,0xc72a92e4002d,0x1076a9802c026,0x8f5b42a00cc2,0x8b7844353580,0xc7404aa035c9],[0x2a0013cc34ad87734a40a05ac1640]),
(0x84584e0622041d183c903080658fc0,[0x1076c0c50292c,0xc7521c32812d,0x14d2bd0659c80,0xe640caa4b5c0,0x41031e482c69],[0x41ee6b16a4a0e62900310475c0291,0x41ee6b16a4a0e62900308875c1061,0x8292b170719a053c672205ec2245]),
(0xa0524e06224419183e105080c71b41,[0xe8335212818a,0xa7540c80352e,0xc72a5a872820,0x1a642824381e5,0xe82a5a602830,0xc1a48182d02,0x1aa010a859ccf,0x1c203e055a543,0x81030cd5bd03,0xcd510e879420,0x1e40344b08d46],[0x31b03016548dea139070906b4029a,0x206f2c00c4916d538473043f81640,0x1deb240a33292e6a04103053c1e40,0x382c1b4063894f2910b4c06789640]),
(0xa0524e06224419183e105080c69b81,[0xa64054d01de9,0xcd510a879c20,0xc5684e80292f,0x1053a5a602830,0x1a64054501de4,0xc1a48112d10,0xe0541a81198e,0xd521642bd87,0xa63a5a80282e,0x620408b4bd8e,0x5072ce052583,0x4072d3079d83,0x8103d0d5b0c3,0x8b009af1854c,0x12080d0c11c2e,0x16478c0153582],[0x11812b5664886a7b9003c0674026a,0x382c1b406388af5110b4c06749610]),
(0xa01a5c066018000b32c602190aba01,[0x6513d0d72420,0x8102c6f535cc,0x65135480242f,0x491a8a803604],[]),
(0xa0584e0623040d183c907080658fc0,[0xe5321c95020d,0x1456bce65a1c0,0x1a838d4661480,0xa7521d068126,0x83030cd0bd02,0x1462bd0d71c80,0xe5440ca4b5c0,0x1073352350185,0x4100e0c22d2f,0xca69de0291c8,0x22031eb4b890,0x220248373d90,0xc868ca722920,0x220406c7112b,0x220256e63e03,0x4162c10225c3,0x415818473c70,0x8f02ccd08d42],[0x41ee6b16a4a0e62906208076001b1,0x41ee6b16a4a0e62906208076402a9,0x40696ad88728a6391e20807602261,0x3dab808c551d034b9810102906124]),
(0xa4184e067000c502f82300c611328d,[0x1a41bd0a01c4b,0x10a3a48d00c41,0x8d508e878d80,0xa0740615bce6,0x1a83a48a00c4c,0x1cb7944601203,0xb0005663b1c9,0x26120b699c8,0x1904980511d68,0x1aa4086401de9,0xe1194f8102b,0x1cf02d4330485,0x119dc553e08,0xe80342a60d24],[0x248a5b10d814227b86601c69c1322,0x256523c2e1291060c0d31c6a44123,0x320f7354941062098e02ac4704303,0x10eb53d8048c50415c169866c4322,0x15904bccb1844d021477103b85110,0x180d7b16a4a0f0290620b86bc5122,0x2201339ac50162214e978c61c5222,0x25d013c8d02d45385861a02b05302,0x302f50960719a7216081a45eca08a])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_42 : List (ℕ × List ℕ × List ℕ) := [
(0xa4184e067010c106704210d611b2c4,[0x1ee1942b010ca,0x241b5cf42c40,0x1a83a98918044,0x8a68c4f381c8,0x41031c643e0d,0x18980102399a5,0x486a42c2020a,0xa081dcb61869,0x74246a810ac,0x8f1a82e6ac40],[0x1dc369a0c7ad4928820410360208b,0x31a6381687a85020dc92846104823,0x3a096214b79cc3114810344e45803]),
(0xa418460e7010c106780300d6113685,[0x14468c4f081c8,0x14d41122081e3,0x1440b5c3381e8,0xe86b14149200,0xe00b14d28d30,0x10d09c0a20d2c,0x1cb280d01844f,0x83505ee68168,0x8a08c0d71de8,0x61038ea2b48b],[]),
(0xa4180e0e7010c102f82300c611328d,[0x1aa3a48808c40,0x10a3912d18440,0x1a851c4920183,0x1a74102a62460,0x1270c1a802985,0x1441b5cf38048,0x14d208e878d20,0xc5839805a5e1,0x14d400820a5e7],[]),
(0xa4184e0670104506780030d6113684,[0x16e09450780c3,0x1cf2a82302c86,0x2b2c1ee60c40,0x16e1182f810a0,0x16f088a020cce,0x1c558cc07c141],[]),
(0xa4184e067000c504f82220c6113286,[0x1139307a0c4,0x1300944602187,0x1904944032167,0xa6039305b02f,0x1cf090aa11860,0x2029dea83889,0x13001441620c7,0xd0008ac72d21],[0x320f7354941cc520c4102c43c5102,0x31e42c1664a0e30a9a203875ca084]),
(0xa418460e7010c106780220d6113685,[0x6a0b9a42a1e0,0x143685e4381c8,0x23238ea5b4a0,0x18981c48019a5,0x1076852c1820a,0x1cb285e330090,0x190498022a167,0xe585e480945,0x4062566441ed,0x271b4a042984,0x1a740c0a0a48c,0x6a0390429c2f],[0x120030dc75bc2d2a12c1280880455,0x41e96382b01c822a9a61a00600855,0x16a0b9872892d83cc440c08c8055,0x16a0b9872892d83cc440c0888251]),
(0xa4064e0670105101f800c0f6141ec0,[0x2243464381ea,0x16e78cc520201,0x417914d5810e,0x16470cd010181,0x411a1e43ada0,0x19028ccb38089,0x1641bd80740c2,0x2056186059dc9,0x8c4be033216d],[0x225c1236a98571d0f3100880c0d,0x86f54085625676b9010180844c0c]),
(0xa418460e7010c106704300d6113685,[0xec0a0b06ad20,0x8a68c4f081c8,0x14d410020a5e3,0x8a1b40f43841,0x640a96e401ed,0xe11b4a022d88,0x27412001b16d,0x1a83a48a60c40],[0x120030dc75bc2d2a12a1300880255,0x30ae3a8015bccd8092341008c1055,0x406b101417250d61de531008c80c9,0x284e634a02050f3412b38c7688251,0x154b438670244d219f00b008882c1]),
(0xa40a4e067010c106682300c631328d,[0x1aa38483021e9,0x1441b5cf38048,0xed4298918024,0x14d4086449de0,0x83035cf42d47,0xe80248a80dac,0xa00bd8672563,0x1cb7948600a03,0x12c818e510028,0xb2c1ee60c86,0x102ad2c71d06,0x10021c506ad83,0xa00a5c63be0c,0x1cf0048332d45,0x1a851c4919180,0x14d21de800923,0x8208ea80d2b,0x12c00507341a5,0x1aa185070112f],[0x248a5b10d814227b86601c68c1322,0x15e1119235b8106290d21c6ec2123,0x8243ac68034ac538cf8244d42302,0x29e85a5cc810a2098e01b44f42303,0x118b5242e68c48818a03bc6782322,0x400932d8a68ca83bc447046a84122,0x19a219604429e76040e5a47384123,0x3c8b7282d124063b0688144284322,0x2566184a27a9106380d21c6ec4823,0x44a6adee230663a4088144285122,0x220c6a92b238627942601c68c5222,0x320f7354941cc520c4102c4385302,0xc0b410470b8cc534af8244d45802,0x3a096214b798e2090a01b44f45803,0x5a972c8a618a880c403bc6785822,0x34207c08a388a858cc96386745c02,0x10f0501af08cc8588a9638674a302]),
(0xa4180e0e7000c506f06300c6113284,[0x1aa4086401de9,0x8a0886871da0,0x643a96d401e1,0x8d50c0f40967,0x1013a48a80c40],[]),
(0xa40a4e067010c106702220c611b28c,[0x1ee0944650163,0x12c099022b600,0x189808e0315a8,0x16011190718ef,0x1a84a98100867,0xa1a0a123d27,0x1437b5c121500,0x12c4081009ccd,0x10d3a80923023],[]),
(0xa4124e067010c106682220c6313286,[0x22035cf4988c,0xa0306097b0ee,0x1cb7886021606,0x1e40046e12d4d,0x12c13608080e6],[]),
(0xa40646267010c101f8028076141ee0,[0x411b9aa021eb,0x226bc6a21dc0,0x4153d0d01c8e,0x1aa3802248de8,0x1902ad2601c83,0x4123d0d7014b,0x1902980959c83,0x41710685a9af,0x16e7802229066],[]),
(0xa460486643100d1867803037ff8000,[0x832a4466840a,0xa61b9aa111e1,0x41301cf21563,0x861952a13401,0x1ee02ca241827,0x20c02c6239028,0x832c1a909982,0x222020c30d65,0xc5511c06bc43,0x1a9510e301586,0xa133c6d110ee],[0x254f6ba0c4148101cc312c4640530,0x3dc96aa08614873040312c464060c,0x352e7b17051483104073204641530,0x398d7a56a8148100c47320464160c,0x320f735495948311cc10204642530,0x3dac7414b4948730c41020464860c]),
(0xa4184e067010c105704210d611b2c4,[0x1ee1942b010ca,0x1a45086801c2f,0x1a81854461c40,0x10d5086449c20,0x1c15920079843,0x1e470542181ab,0x102a5c662c47,0x2f2096e68cc0],[0x21ab71d4628e0f48820610390048d,0x1dc369a0c7ad4928820410368208d,0x10291bda83098571d700285145805]),
(0xa4184e067000c505f82300c6113286,[0x8f1296d0806e,0x836a96f381c8,0x1440a1e2039a7,0x14d4086401de9,0x1a83a48a60c40,0x1cb780c219205,0xc5041ee4ac2c],[0xcb43c8349d506382d2886104123,0x41063ce51b5624914e3203c84303,0x48513d6a40dcc3a5b00184e4808b]),
(0xa40a4e067010c103702280e6149b81,[0x1cf2044302d46,0x6f139aa58024,0x6d4114201de1,0x8e5986f80820,0x6253d0d71c80,0x1ee22c2010ca6,0x141035cf49468,0x1cb7984428e00,0x20062d072a446,0x107029891c1a2,0x2f72883299a0],[0x198d19d4e4a20f22c41014368208d,0x4ee219e0615a85a4438287584129,0x10a63856a7a0706340e4886084829,0x320f7354941cc2080a41ac4445109,0x3a096214b79cc2080a41b45005809]),
(0xa4184e066050c105704210c611b2c6,[0x10d208ea00d21,0x14d208e800d2f,0x6a3b9a4021e5,0x67010ab6b1c8,0x1a85112218027,0x1441bd0d71c40,0x12c820c7095a0,0x2080966431e9,0x2060256513981,0x10d4854201c8c,0x12c80101299a7,0x71ad0c2360e,0x8f0086e0ad4d,0x1cb28cc77c080,0x16e0148333cf0,0x1a41296f40467,0x200488a60b1c8,0xe01950a6352b,0xe3010ab6b1ca],[0x3e0d718033b1655244141059804ca,0x1cce5bc2442983015b04883d404cc,0x40323165329c27a5b041c5181350,0x1e0013c2a335cc424645944e41854,0x320033d095b5c50a8e220c50c1c44,0x15e1010c28254c435c359c4ac23c0,0xe61bd6a411c2625b028453880c8,0xe61bd6a411c2625b028453482c8,0x406a794283396d480e460872484c8,0x406e63ced009493056829047888c8,0x40f73526594702284c3a063ca0c8,0x20301b8e4309ac5a40f514670a248,0x40f7348a394704984c5a0638a2c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_43 : List (ℕ × List ℕ × List ℕ) := [
(0xa418460e7010c105704210d61132c4,[0x271ad0c03604,0x10d1854401c4c,0x107634091c141,0x10d5246711180,0x6a21dc043cad,0x1110ce6c168],[0x40623a0d28d225310f59c4045804]),
(0xa4184e0e70108505704300c61132c6,[0x1486a48710c20,0xe10220c22d2a,0x8a68c4f401c7,0x20c498e102165,0x16500e0c798ee,0xe86046483549,0x20c3ad21020c5,0x14740464835c9],[0x2ca41a92e6082f41a0069c39480c9]),
(0xa418460e70108505704300d61132c4,[0x613ad44621c0,0x14468c4f401c7,0x1aa41122181e7,0x676b14829020,0xe14308382960],[]),
(0xa4180e0e70104505f04300c6113684,[0x233ad442a1c0,0x1486912218027,0x8a4086d01de1,0x1483a48100c4d],[0x40017348a394484986c7ac6740255]),
(0xa01a4e066050c105780310c611b284,[0x1a819c2c50124,0x6453d0d71c20,0x1a85086449c20,0x16f08c44281c6,0x1eb09486189c0],[]),
(0xa01a4e066050c105704310c611b284,[0x10d19c2c50124,0x72390a5b603,0xab60e07301c1,0x16e28cc70408f],[]),
(0xa430481e40d2110a6068098c0ddc20,[0x2250c854b500,0xa403c4d4054b,0x416240d41150],[]),
(0xa4c048664302412863880e0061cc1e,[0x14d03c67110c1,0xa08204e205e3,0x83395aa41920,0x22681ea5a5cc],[]),
(0xa4064b0651120101ec0848330c50f8,[0x226bcca01dc3,0x4172146580ef],[]),
(0xa430481e40d0910a606a0382fd8020,[0xcb70c8f820a0,0x1cf3206b214e0,0x41619a4800a9,0x4128daa31120],[]),
(0xa4064e067010a101f800c0f2941ec0,[0x1cb7986400a05,0x16470cd00818f,0x41791a01a90e,0x411bced70144,0x416a96f40dc7,0x416a86f381c8,0x2006186521dc8,0x20c2ad2331c80,0x10702989141a1],[0x35c34888a6196783d010140844c14,0x3dc96a868309902916101c4606114]),
(0xa4064e067010a101f08280b6160ec6,[0x203610a6025c8,0x19029c690190b,0xc51b9900256f,0x8e5be0610061,0x1a742989100a1,0x2203ced2214b,0x410288e42de7,0x14d020a313d27,0x1c07948b18a0a,0x2a6886f415c7],[]),
(0xa430481e40c2910a60ea03837d8020,[0x41299a41a980,0xa46a96f081c2,0x412194563460,0x416a4aa0106c,0x1eb710e02a1a6,0x1ee1a0063956a,0x1c3781063960a,0x60729077c125,0x226240d81146],[0x248a5b10d83c471b80509869c00b5,0x106e5260c794e61040b6a03942035]),
(0xa40c4e067010a103702280e6149b41,[0x6203ced5a144,0x430288e42de7,0x1ee1148b50cc0,0x1cf18564008ca,0xd0610ab0a5c0,0x14d40127088a3,0xed520a910183,0x18980101399a5,0x18981420321a7,0x14d4044301de9],[]),
(0xa40c4e067010a102f02280e6149b81,[0xa1025c653e0d,0x2191a879d8b,0x1c45986f00830,0x1ee5806229146,0x219c8b4398a,0x1ee200cb088a3,0x1ee0a88301845,0x8e7ac2610203,0x14d020a13bd23,0x1a83a46a60820,0xd02b1c058489,0x8b0186f609d0,0xa6801c15a5ec],[0x30af838ed488680994402c5985022]),
(0xa40c4e067010a102f02280e6149b41,[0x4f70caa581a4,0x1aa4044301de9,0xed1314828d20,0x1c45be0618022,0x2190e85a98e,0x1a7520a910183,0x6203ced5a144,0x1ee2004b098a3,0x1cf2044302d46,0x1aa19de0104a8,0x200620c44ac27],[0x10600a92233105835677b85182252]),
(0xa40648c645128101e3024232fd8020,[0x222b4c3201ea,0x41718045a8af],[]),
(0xa580483e40d0515064018c031a0cf8,[0x4141c6b5018d,0x4148daa60110,0x20c1a56008885,0x1904942300964,0xb71e0479588,0x1aa408c00bd27],[0x2201329e571d8d208605a461c0495]),
(0xa48248c64610195064206c00b361a9,[0x1a53a98140124,0x8542da782980,0x9306035098d,0xa43b14d5a120,0x5002cc3225cc,0xed504850218f,0x14d43ca731020,0xcf70500509a3,0x1aa2a020224c7,0x1e670503509a0,0x43039307b0cb,0x14d298e8091e9],[0x21ae395e68316a0888048c52c108a,0x1841025a85b1cf29e041a860410aa,0x198d38068805e4488ae52c3bc118a,0x35e05208538cc170a0962c640508a,0x390758024331422b4707a42bc8298,0xc4e285267b54c040e442c5eca290]),
(0xa40c4e067000a502f82280e6141b81,[0x436a96f381c8,0x1476a46828820,0x1ee22c26100a3,0x401ad0d21d8e,0x20821c449867,0xe86a46a60820,0x2053240c72ce1],[0x41ee6b16a4a0e62906208076ca042]),
(0xa40c4e067000a502f82280e6141b41,[0x1ee2044332d40,0x1a21bcea5a0a0,0xed5150248d80,0x401a1646b987,0xe85340918582,0x106112859c26],[0x820731653288379d2d8205142252,0x41ee6b16a4a0e629062080770a052]),
(0xa40a48c646128103622a0263df0409,[0x4658e04780ae,0x1aa1848578920,0x43799445b4ae,0x1cb7a04638e00,0x1a52246a60820,0x8228e065016d,0x1e37082a301ab,0xad5102910183,0x1667406243c80,0x6f128ce02c2d,0x43234c02adea,0xd05808c120ae,0xc3c1a94048b,0x2a681e72a5c3,0xe1025ea439ac,0x14d080653a44f,0x20658984700a8,0x189014e1821a4],[0x1909610232bd62038f05342a000b4,0x248a5b10d83c470946e01868c00b5,0x226296783da44a06e29817408a5,0x6462cc8735222c02f51c48c08b4,0xc856200b6b8f00894f324444150c,0xc857200d7b0f00894932c5001c0c,0x1cce5a20d79483628410243902035,0x1909610232bd62038f053429820b4,0x29c00ad82794834a2073342a02302,0x29c00ad82794834a2073342982312,0x2a05325826b96820de101c48c2342,0x41ee6b0ea321692906208075841a1,0x31a5100814c1cf3996a1a05684825,0x2566184a27c18d41dc022860848a1,0x184101dd063d0d2912a1ac5005442,0x184101d907350b291ea1a44445482,0xcc72384f824012b54b620568824a,0x15095b5847c147105c30181748342,0x10e82b06d83c2232c0e4a86088348,0x44382d4943dcd618853807588388,0x14c811632bd0d718223a4390a212,0xa1409677c18d511c349868ca302]),
(0xa418460e70008906704300d61136c4,[0x1a43ad430a1e0,0x833a96d005e8,0x2b392001b1cd,0x1ab19c050bd84,0x1441a1e00b84d],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_44 : List (ℕ × List ℕ × List ℕ) := [
(0xa418460e70008d06704300d61132c4,[0x643ad4d0a1e0,0x20c49cc800825,0x144405a710c0e,0x19002d01288e6,0x8a00c4e6bc28],[0x40619dcb42982815af22427c044d,0x2d2d7b0e3098a8828407106780c49,0x35207ac22814c820d477306c08445,0x11422ae090b0663b8086bc4288449]),
(0xa418460e70008d06704310d6113284,[0xab81dc161860,0x201608a602dc8,0x1a71810a2912b,0x19032565004e2],[]),
(0xa40a4e0670008906704300c631b28c,[0xab08d8d780ee,0x1a50b06b03ce9,0x165331e1039b0,0x8353ced0216e],[]),
(0xa40a4e0670008906706300c611b28c,[0x14d1a0013bd24,0x6d2280f42c27,0x1904980541d62,0xa0785661b98d,0x80521c23be03],[0x31ab524c379d10138810146981115,0xa0e79c6432969034a86045705015,0x11422ae090b0663b8087b44285111,0xe172183208d05a8a96bc6445811]),
(0xa4184e0670108905702300c611b28e,[0x1306040829c46,0x25031c66be09,0xed40d2c200aa,0x1cb0186f110b0,0x1c27980b51201,0x1cb780c520e02,0x1c203e0622c2a,0x6403ced5a14e,0x20c29c2959903],[0xc057a20b628c4488ee6840d04131,0xc057b1c741944689704840d04831,0x40e7a8645a502614e66c03945111,0x40e7acc752122694836403945811]),
(0xa4184e0670108905e82300c6313286,[0x1ee098822a960,0x1e470c2a009ab,0xe800d2c541a4,0x4e0988f82960,0x1ee12d4400466,0xe96b02550208,0x1a74248a60c20,0x16e7980520e02,0x8a68c2f401c7,0x8f50c4e68560],[0x4c513d2e220706014d59c6084131,0x3a0a2bcc30ad874088903450c5111]),
(0x518598110813430801ac19c4066845,[0x2c239e800ced,0x647b0a0441c1],[]),
(0xa4184e0660508905702300c611b2c6,[0x1aa204e800d2f,0x1aa4046401de9,0x833b9aa5a1e0,0x1cb0186f110b0,0x1090a98d100f0,0x403056f4b890,0xab0406e33cec,0xed1b14829120,0x18903605098e8,0x148204ed10d20,0x29009a883146],[0x40e524cc42ca28348379c3c404ca,0x82e524cc42c83834a079c34c04cc,0x29e03a448818ac5b9a408c4c42340,0x3a015b4cc788683a9240144c42342,0x110200d8a4c1a7714cb0bc5ec2350,0x29e03a448818ac5b9a408c4c023c0,0x18b4c1471b8a27988d40445c80c8,0xc8573d6a4082c3a5b00184fc80ca,0x38e178045811a91a96861856c8350,0x507018ac135cf20e0a5a42ac83c0,0x248d3a9cb7940810e0c09842c84c8,0x386d3c10f00969504cc2902fc88c8,0x220d284807a5865b86251c428a0c8,0x1c2e7c1a3608a85a8c04906c0a2c0,0x52d03cce12190214ea1ac604a340]),
(0xa4184e0e70100d05780110c6113684,[0xe36a0ac2002a,0x30031cb388a8,0x1093c14063441,0xec495010406d,0x272a067ad24,0xec40d21040ad],[0xe046292b2b8c17a00d11c6382055]),
(0xa40a4e0670108905702300c611b28c,[0x6502dac704ef,0x1a81a98120127,0x37ada42a8ee,0xa1035cf61869,0x1c20194f59030,0x94060c11caa,0x83a48a8344c],[0x15e71416e0292c1b4264105045015]),
(0xa41a4e0670108905e82300c6313284,[0x1a1195470112f,0x1440b44f3b803,0x6f7040522daa,0xed0a48a00d05,0x1ee20562500c3,0x1aa205071812f],[0x1c462b80342d90491af0a84a05015]),
(0xa40a4e0660508905780300c611b28c,[0x6a6bce40a1c0,0x1a33b14829020,0x1a341c0c204aa,0x10d5246701181,0x80508e87360f,0x2741445bd06,0x1cb7808219a05,0x107691201b20a,0x128029870c1a2],[0x2968494e6185ee2418d008704048c,0xdeb38186829250b5c440850c5015]),
(0xa41a4e0660508905780300c611b2c4,[0x8f5382313560,0x1436bce4021c1,0x1441b82f03447,0x10d504e920183,0x1e40ad43035c2,0x6d204e85018f,0x16e780c510e04,0x141234081892f,0x1015360918984],[0x24e15110c101f02b56e30c344048d,0x15ea139893400d1a0eb09040c5015,0xc086b8eb314228298f2242685805,0xe61b5ee8244553168090598808d]),
(0xa01a4e0660508905780310c611b284,[0x1a71b14829120,0x1075360918184,0x16f090a3301c2,0x6d204e87a980,0xab005c61c1ec,0x18128d2d3010b,0x120406026a8cc],[]),
(0xa098700f80044446244704ce013685,[0x8342dc1500ed,0x1a440c0f508eb,0x88185ee5804a,0x20961446029c1,0x16150d85440e4,0x6459d016a9c0],[0x20c021d8a4adc2815af18427c208d,0x44a6ac6c7a6063b8082904282185,0x400972cc56082820d477b46c02189,0x34f07b128208ab1a806704430a085,0x3ca15888849db000dcc518684a089]),
(0xa460481e40c2311461684346778200,[0x222b14d19920,0x1ee30c045a905,0x41524ad01984,0x7431eb839a9,0x1cf1a0ab218e0,0x412b60c50d26],[0x1c81135ea2a1cc1c0095984dc0435,0x106e5260c794e2080cb6a03902035]),
(0xa09270078044c046244704ce213286,[0x8d428025bc23,0x122800cc4282e,0x1a4508680ade0,0x1228194c70028,0x1220194c7c02e,0x1601b60a3a184,0x1220402c4194e],[0x3c86714090a20b3b44c1a8430402b,0xa15090458d30638ed33c690410b,0x120f7354931ca20b10058c480500b,0x3c65698480a60b3b80c2284305023,0xc2704e3591306290d2bc6905103]),
(0xa43048362191810c50c60e030f5409,[0x14d19025125e0,0x145239a900c2f,0x1aa0a1230144f,0x1a31250c2802a,0x1230b14d59450,0x2d50ce84bd85,0xa14a96e6c1e3,0x1aa200627a505],[0x320742dae7a483104c50280a81511,0x352b71d887c083314410280a88305]),
(0xa46048364142211461cc0306d68241,[0x1a22b14339920,0xca139a500de4,0xca6bc4508dc0,0x2096044041c83,0x2096082338088],[]),
(0xa460403e40c23114616c0346778200,[0x41224ca80da0,0x662b84a0048b,0xca1b804089e5,0x14620dee080a2,0x225152d18186,0x22311aa19530],[0x15904bccb1b4ea438820803b80255,0x4061b1c9509a583c883ac26c0435]),
(0xa460483e40c0311461644306f58200,[0x4160da5480d0,0x4130da522980],[]),
(0xa4284b0651020d407c003183019cf8,[0xed524a619180,0x853340a639e7,0xed2a98320126,0xea324ad01068,0x4103d287406b,0x187024ad31070],[0x34245380f3c0a230d885a46740855])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_45 : List (ℕ × List ℕ × List ℕ) := [
(0xa08c70478004a0432227046e041789,[0x6d4082f500eb,0x6243d6d728e0,0x2f71467481a8,0x8b50a001b0c8,0x1cf3880330505,0x4b190e0534c8],[0x3ccc0806a120ab810ee4b46bca085]),
(0xa42248364182211461ac0306d70601,[0x1a32844a61920,0x62311aa01530,0x1a512d4660de0,0xaa33c6d0082e,0x43336092918a,0x1003c1ee4ac8c,0xe7990b51e04],[]),
(0xa44248364142211461cc0306d70241,[0xad030c33a84b,0xca184ad009e4,0x1eb3940d404ce,0x187581a182125],[]),
(0xa08c70478044a0432607046e041789,[0x1a343d620a8e0,0x14b2406860820,0x6d13d483ac20,0x1481848b68a0f,0x2a42d3068183,0x20961486081ca,0x1616954838e0c,0x163435c2510e1],[0x4c7234ac5244b7810e80c1b00385,0x4c7135234308a8016e7942081381,0x296d0a4e8110b033c607306c8a085]),
(0xa46248364142211461ac0306d70201,[0xa66ad4f005c2,0x14d19801125e5,0xad5044378186,0x2d19cc54a9ec,0x462b86a5b480],[]),
(0xa4064e0622105101f800c0f6141ec0,[0x4138da80288e,0x224340438dea,0x226bcea221c0],[0x144e5248c1ada783cc10202902047,0xe01389487b5cc2240532c4f02055,0x4ae610c74240b6bd421c06c0a045]),
(0xa4184e066090c106704210d611b2c4,[0x1a45086801c2f,0x1cf1942b010ca,0x833b9aa5a1e0,0x2478c4d7010b,0x1a8128204b064],[]),
(0xa40c470658106102ec0808630c45a9,[0x14d38443019e9,0x14313ced0182e,0xed1880850586,0x16e780a418a01,0x1c05946122150],[]),
(0xa40a4e062250c103780280e6149b41,[0x1a85044349c80,0x1a35082f40087,0x1a3121e450027,0xc2060642d2d,0xb001d6e61849,0x7141a870d85,0x14d4044361de9,0x1c50256653e07,0x1a83a98910403,0x92b147839a6,0xb2186f805cc,0xcb040242bd8e,0x1423b9032b40f,0x47534af43983,0x1808248642c27,0xcb0148c7060f],[0x158f5402e0248241da332c5401852,0x300f814695850d538473103ec2486]),
(0xa430441e40d1110a6068098c0ddc20,[0x415248d19580,0xa4401a25854e],[]),
(0xa40a4e062250c103702280e6149b81,[0x6d521e110087,0x436bcea221c0,0x1a342881381e2,0xe21a1c06ae0a,0x1a8384434a88c,0x10d51c0910583,0x623bd0d7288b,0x16023e06131c3,0x4353d0d71c80,0xc241a858526,0x436ad477a1c4,0x1a81a98111127],[0x1968234a770d801402f4a85e402a2,0x4001589ca41183398ad7a42c804c6,0x1968234a770d8a1402f4805e41064,0x41e82b84a0b583399640242c818c2]),
(0xa48848c626100d305280387c019cf8,[0xc922d47835c0,0xad5212419d80,0xe6538897b560,0x1a52298830069,0xe64b9aa595e0,0xa44b14d81900,0xea6bd26015c3,0x89380ad5a986,0x85699003aa09,0xa44b40a3990c,0x8c2a4306a167,0xc9515c021e0d,0xe6691e04a965,0xad430c40a923,0x6a6a5e12a1c7,0x12b310306b987,0xce3a42b53e05,0x1a5380891998a,0x1a521809430ea,0x14f38c8d71901,0x90484aa6190b],[0x3e07285c4198026a9885a47580059,0x38c121de51c1aa009885a47580071,0x1ccc53a0d03ca4188284ac7580079,0x4105208c34b5ea005676387380151,0x400932d8a0b44f28dc83906a80155,0x8a61b60f0ad49201076387380229,0x2e02521a92142078cc76387380231,0x220602ca17b52a20c477307380239,0x1c2f2c1cd13143200c85a47580249,0x19cf030226c06a214e84ac7580259,0x2d2c536021b9e1314083906a802a9,0x2d2c536021b9e1298083906ac02b1,0x60c13cc06b8851a8e85a47580309,0x90b541af01864484a76387380311,0x31ab52605080c313dc83906ac0315,0x34a84896a241e3080c77307380331,0x39906bce51048050cc84ac7580349,0x416d7984309480525077307380351,0x20c339231342f2a9683906ac0951,0x416d7984309480525076387381029,0x39906bce51048050cc85a47581031,0x34a84896a241e3080c76387381049,0x90b541af01864484a77307381069,0x60c13cc06b8851a8e84ac7581071,0x2570281867b861509a83906ac10a9,0x19cf030226c06a214e85a47581121,0x1c2f2c1cd13143200c84ac7581131,0x220602ca17b52a20c476387381141,0x40092ad8a0b44f30dc83906ac1145,0x2e02521a92142078cc77307381149,0x8a61b60f0ad49201077307381151,0x4105208c34b5ea005677307381229,0x1ccc53a0d03ca4188285a47581301,0x38c121de51c1aa009884ac7581309,0x3e07285c4198026a9884ac7581321,0x16d0a5c3530c578a083906ac1429,0x35200adcf3404a195883906a81449,0x35200adcf2c04a199883906ac1541,0x35901396f30023515283906ac1849,0x35901396f28023519283906a81941,0x25ae1b006140aa0bd683906ac2151,0x2c0e7c1a23314508d283906ac2231,0x2c0e7c1a22b14608d283906a82311,0x31c0341257ad42185a83906ac4229,0x41cd1316a1a4c5784083906a85029,0x41cd1316a1a4a6784083906ac5049,0x39891b40152de2316083906ac8229,0x3a0b781a132465129883906a88231,0x3a0b781a12a466129883906ac8311]),
(0xa406470651106101ec0848330c50f8,[0x226bcca19dc0,0x22321a772860,0x2273d0a019ab],[]),
(0xa4184e0620d0c106704310d611b284,[0x190088a642d20,0x205598ee0812c,0x10d51c4918184,0x8a1b40f3b848,0x8d1a82f38048,0x10d3a48a00c4c,0x1653040f8386c,0x190305222810b],[]),
(0xa40607864c013121ee08083180331e,[0xc541d9008122,0xc50b4ea10128,0x416a96f301c5],[0x31a4714c2005ea5c0e81a46340255]),
(0xa40a4706581061036c0808630c45a9,[0x14313ced71820,0x1076b04600e01,0xed1a90133002],[]),
(0xa00a4706581061036c0818630c45a9,[0xe6141a850d80,0xed4182c18122,0x1cb01461821e4,0xa13ccd19d2e,0x160704851bd88],[0x31a71860e03d4642c45490674a242]),
(0xa09670078044c046244704ce203286,[0x2d3918b78142,0x8f120ed0046e,0x8f38c4d0050e,0x1e23980173524],[0x3cc2704e3611b04810b2a860c4063]),
(0xa026470654103101ec09083186701e,[0x223a8ad321e0,0x413a1462b5c0,0x1a112907014cf],[0x2d2c534ef33862040242a06f80055,0x2d2c534ef33862040242a06f40245]),
(0xa4404e0670106103740110631899a9,[0x900144b61dc9,0x2058d907150f,0x62500e87360f,0x1cf28c8a59841,0x85031cb33e09,0x20b2080773065,0x20459ca01392c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_46 : List (ℕ × List ℕ × List ℕ) := [
(0xa4404e0670106103740110623c19a9,[0x204031cb408a9,0x1cb80c82015e1,0xa1031cb4be06,0xe5848f808c3,0x17000c8e39441,0x126601040954d],[]),
(0xa4404e0670106103740110531c19a9,[0x67141a80282b,0x1076844362a00,0x20159c032b90c,0x107141a34a820],[]),
(0xa4404e0670106101f40140731a0cf8,[0x4178d4d7010b,0x4140d4d81de0,0x1cb1940f08890,0x1701b98510081,0x16e7944300604,0x418390019d4b,0x10d498ea60403,0x1a800ce23282c,0x10d51cc910181],[0x100b48466809ac79d4e4146188095]),
(0xa4404e0670104503740180531c19a9,[0xe81c14203521,0xe21c1485b520,0x128680e262a06,0x1ee0a80332c45,0x1071414303429,0x11b90a79ccb,0x20b08c0773045,0x1c07844332a05],[]),
(0xa4404e0670104502f40180631c19a9,[0x1071414363420,0x1071c1a20a980,0x401ada77218f,0x1ee2882a59864,0x1cf0082a59864,0xe81a44d82981],[]),
(0xa4504e0670101908f1006300c71789,[0x1a83a98608089,0x14d414013a5e6,0xe85152103606,0x10d3298428127,0x10d4b147204c0,0x14d384c5021e9,0xe80b60950185],[]),
(0xa4404c2670106101f40140331a0cf8,[0x2241c706816a,0x4159c707b900,0x1700106e608a7,0x2281dcb40de0,0x128618e01c14d],[]),
(0xa4404e0e70104503740180631c19a9,[0x109098ec041aa,0xf00a16360049,0x1076a46a0082c,0x1486a46700826,0x189310250220d,0x2c81509580c7,0x1286342734144,0xe80c1434804c,0xa4031cb4be06,0x21b56f3b88a,0x1090b1463b9b0],[0x1e868c26129242b0ee82c50ca085,0x2dec3b48a281c980443320608a111]),
(0xa4424e0670106103740180623c19a9,[0x14d4246730820,0x1aa3a029180c2,0x6a13ced0202e,0x1a74246a0082c,0x623b560441ea,0x80589907150f,0x623a9606c1c8,0x202ad2c718ef,0x4301dcb6be08,0x126601a121548,0x9002d2c720a2,0x1cf5902500cc2,0x80331c543e09,0x12c3050d290e0,0x1cf0146b20826,0xe208cf59550,0x12c018e8241a5,0x4331c543d69],[0x3dc82854681d8d1100b48c6180351,0x11e7100c18254362dcd4144f45805,0x3587792030994042c454b86b45c01,0x15e111923581c4831476a06e8a111,0x1871192e68d4b8048543c6f8a300,0x1871192e68d4b8048543c6f4a301]),
(0xa0424e0670106103740110631899a9,[0xf0510624a160,0x471a9704008d,0xd4044361de6,0x1335cf4146c,0x1a849ccc0044a,0x8e008af8196a,0x1076a44a60e00],[]),
(0xa0424e0670106103740110623c19a9,[0x5050c8e40167,0x43538f07a160,0x1266348801541,0x110389801a48a,0x12bd865a5ae,0x1e070cc1115ab,0xe86a44a60e00],[0x5862012e68d4b8150713c6bca308]),
(0xa0424e0670106103740110531c19a9,[0x4a8250720da0,0x10d3b149088c0,0xe8136091818a,0x47828034ada8,0x1486a44730e00,0x1096898039a0a],[]),
(0xa4424e0650506103740180623c19a9,[0x623c148035cb,0x1aa185070092f,0x14d38443021e9,0x14d4246730820,0x1e072cc519022,0x1266340141544,0x189004856c0c7,0x1e0305c55116d,0x43440077356a,0x62538e87b600,0x1286898451a07,0x5231eb4b830,0x1c0208cf59550,0x126605050114d,0x1893202d214e0,0x4381dcb6bc08],[0x31a7101637a8c9805c5220644038a,0x3569404c013983828e579060410aa,0x39e88354c598a4189270806e01112,0x4c542a0f19c026a5cb230724188a,0x3e0458cea0092e695016183c018a2,0x41e86992c710a01894b09c3d418c2,0xd90508040b5684b9e531c570228a,0x2c0e285846a1f019d493085ac5882,0x2c0e285846a1f019d493085b45884,0x3a0d780ea0986442c454b06b4a380]),
(0xa4484e0631100d0c7400314071e0f8,[0x1a850d2628187,0x10d3a983200c5,0x1286b08702a06,0x10d19ccc2812a,0x1072314d49470,0x41700c97c18b],[]),
(0xa4604e0614103101f400c133960c1e,[0x41439aa01df0,0x413a965401ed,0x226bd0a01dc5],[]),
(0xa4144e067010c106704210d611b2c4,[0x1ee20c0a088ab,0x241b5cf42c40,0x14d410021a5e7,0x8d53d0311c20,0x1cb08cd0780a4,0x6f7282402da5,0x1ee5988128c40,0x20501dcb61869,0x10d48c4153087],[0x21ab71d4628e0f48820610394048d,0x198d19d4e4a20f20820594364208d]),
(0xa0484e0651106101f40140329c0cf8,[0x2241dd06816a,0x416bd0a01dc3],[]),
(0xa4144e063050c106704210d61132c4,[0x833b561501e8,0x1a1208e800d8f,0x10d51c4918184,0x10d3912a08043,0x1cf010ab51862],[]),
(0xa414460e7010c106704210d61132c4,[0x6122d070360e,0x71aa056ad28,0x10d51c4918184,0x8d42802185e7,0x1e07144a59126],[]),
(0xa4504e067010191471006300a71789,[0x1456980f385c8,0xa74314d01830,0x10d524a701984,0x20b60443381c5,0x2c3a5700146d,0x2b2b99079c60,0x40712037ad26,0xec80509581a5,0x10d381464948c],[0x2e0828ce47b9aa498410305185811,0xc856a20c02c4a0bd277183608251]),
(0xa4504e067010191471005300a71b41,[0x45041ee62968,0x1ee5980508943,0x161041ee3986c,0x190588e300525,0x1a8524a721980,0x8a01928709af,0x19002167484a2,0x14801c89289a6],[0x2e0828ce47b9aa498400b05105810]),
(0xa4140e0e7000c506f06300c6113284,[0x67041482902b,0x10a21c4168123,0x14d208e878d20],[0x10e1721aa018504946c7ac6380255]),
(0xa4504e0670101904f1006300a71781,[0xca2b5cf40087,0x1aa3a4c801481,0xa63b560531e8,0x5384ca5a1d0],[]),
(0xa4504e0670101514f1006300c71b41,[0x8a0a1e64b9a0,0x1cf32c8102865,0xca6a1e438025,0x10a385a601489,0x1483a4cd09490,0x1cf588c028483,0x1cf20cc112960,0x1ee0ad46190a0,0x1093a8016c08c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_47 : List (ℕ × List ℕ × List ℕ) := [
(0xa4504e0670101504f1006300c71781,[0xa74303068166,0xc53b560431ea,0x1483b42928086],[]),
(0xa4504e066050191471005300c69b81,[0xa63b9aa5a1e0,0x1a5304e80298f,0x1072b14d01930,0x20b61407089c3,0x1a8304e522980,0x1706144700dc1],[]),
(0xa4504e065050191471005300a71b41,[0xaa439a611de0,0x190588e300525,0x146435c4381e5,0x16918979c66,0x541dc66a96c,0x10012989741a4,0x14d301072152f],[0x25661bd84028ee4360209469c0a92]),
(0x518398110c130390016511c6463006,[0x1a28152602824,0x2c2150f100ed],[]),
(0xa4500e0e70101514f1006300c71b81,[0x10a09924281a7,0xa7040c85a82c,0x10a6a4a721820,0xc501dcb53c28,0x272c1480192b,0xa132d0772a00,0xe86a4aa0182c,0x253c0c85a80e,0xc50a96e441e7,0xca6948f381c8],[]),
(0x518598000953079002cc29948c6031,[0x2f2c1041b160,0x1ec0a06720045,0x1790cb29e0c,0x203518a1681e9],[0x216e208672b4090b1e654026c4815,0x156470e0643007129af4844dcc015]),
(0x5185980009130a80828c59840c64a5,[0x8e2a14c03441,0x8c2a14e7b440,0x1c4508ac5b500,0xf3b103304a2],[]),
(0x5185981009130380828c49840ce4a5,[0x242a90e68170,0x1a18248a015c3,0x8a72ca103602],[]),
(0x5185981009130780828c49840c64a5,[0x1c40214563422,0x2b029e472209,0xc01a58783c4d,0x1627250a010c7],[]),
(0x5185981009530790828c49840c60b1,[0xc159e097a860,0xc98280d08c4b,0x12b0082a740c7,0x12608d503ada0],[]),
(0x518598100c130790034d09c4063445,[0x1841b8a80bc40,0x682040f6156e,0x103081ec590ae,0x1887900519c41],[]),
(0x5189980108530b90028c59840c28ad,[0x2f29903030f0,0x10c3bdc218081,0x1882b82323ce0,0x1077886c205cb,0x2f1a0c061567],[0x544008f058dcc7a4cd2a0648c091,0x246c029b0415c4784c712c644c811]),
(0x5189981108530790028c49940c28a6,[0x812c10f0316a,0x188239e500462],[]),
(0x5185980108130a80828c59840c64a5,[0x1842a14e0344f,0x1c5230286806a,0x18e2a1441b440],[]),
(0x5185980108530b90028c59840c60ad,[0x61794d0601a8,0x1076082f70d60,0x1e1041055b066,0x42a90e8304d],[]),
(0x5185981108130380828c49840ce4a5,[0x20122daa79520,0x1c56906c50101,0x1c40350553022],[]),
(0x51a198810a13031200648875038ee0,[0x41541036b9e0,0x224314e00daf,0x6152202735e0],[]),
(0x51a188a10a13039000e4c835818ec0,[0x64689300980c,0x227286d43200],[]),
(0x51a1988108930790818c28c406328d,[0xc98082b028ed,0xcb09e092a840,0x295a8e5019d0,0xeb3044f48105,0xaa035661852e,0xa149d4b0190e,0x2065a8400bda9,0x166488303a9e0],[0xce04296f619c5241a14881bc0235]),
(0x51a1988108920f80818c28c406b6c4,[0x640058e53510,0x4f004e823170,0x12b040e651441,0xec021a5119cf,0x1c50314d42467,0x640058853dd0,0xad038c71b12a,0x201029e44886b,0x126028eb688b0,0x1aa014834c1c6,0x6e0148a405ac,0x1e20220b61827,0x1490160b684ce,0xa7038c962da8,0x10c03dc311487,0x14d0246e310b0,0x16279e0030528,0x407983061127,0x483da312981,0x1c3201aa404ac,0x4b040ef0a0c9,0x182c6f51109,0x669e092a84c,0x830350c53dd0,0xe60144b63d2d,0x30011621a5ea,0x1ae2a98348087,0x10c039e438865,0xa04adc753506,0x64005ae7b150,0x8060c4f6a20e,0xad728e9600c3,0x8103d4313a08,0x64c0eb695ea,0x4f02d88810e6,0x4b0182f3a209,0x16648947015f0,0xe514234910d,0x1ae19d502912c],[0x30292a9e7040685b4c22386040495,0x1a83ba0f618a14914b10c68c0591,0x24ed00d901388f584a83286bc0615,0x41cf320675a5840894d01442c182a,0x2c43835017b8c50112c3a85ec210b,0x29af43123590e5004468386042183,0x389008105489e76356a30c68c2191,0xc2c7a5a459a0011d057286bc21c2,0x41030396a4bda5104876184ec2491,0x382b2c06d131404a0e47984ec2581,0x21ed540ee284cb48c80608774310a,0x40675a1a64b1ca2bc040887744434,0x34882ac6601c30789897285ec4494,0x18074406e105246b16f2a86404834,0x180d5c14e2a42c3910f10c6445824,0xc8f399c50205052c2d6244285828,0x408a619a1389cb281e848c644902a,0x4183218e9695c8101eb0a8640910a,0x348c3c06e505e22a169018678980a,0x31ee2844b3281069c694106849822,0x4e2831c06a16533d235106849824,0x244b41d44095c06b2037986c09828,0x41031358f281c75112b098678c824,0x20c551da972e02005e460c42cd024,0x196e80de2530a7011a1424428d028,0x1d8a0256e6bc88088702986c0d820]),
(0x51a1988108930710818c28d4063285,[0xa102dc850ce6,0x1c32a98d08088,0x80635e272203,0xd811221998a,0x4033db05a487,0x6e23420520ac,0x8300588539f0],[0x310d2b9f00914902cc710c6840235,0x18072848e1c1226b16f4286440495,0x1ca102a08499ec239a258c6c00615,0x22037016f6a927104856184f02611]),
(0x51a118210a13139200648835018fc0,[0x8683d2b00ced,0x6a82c4030509,0xc95400d59483],[]),
(0x51a1988108530b90018c285406328d,[0x2502d8830cea,0xe2020cb625ee,0x801c10f6b04a,0x14d038c9240a3,0x10c00cee788a4,0x16603d503a422,0x1883bc011146e],[0x3c4d399411a5cb2820861062c0295,0xc0d2ad225208f838e16186b40495,0x35cf3ad30228266080828c6340615,0xdea694ee4a164100c16405ec0691,0xda2524eb79a01621c029062c0871,0x11ee4a8e66ac102a02260c6341071,0x254f3a1a4194ce605601405ec1831,0x29a04a0af1ace26048e8186b41851])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_48 : List (ℕ × List ℕ × List ℕ) := [
(0x50a998810a13039000e4c835818ec0,[0x412358383dc0,0x417340a1a20c,0x221b9ec69100],[0x80e40e06634292bce452c698102d,0x80e40e064b42c2bce452c68c110d]),
(0x51a1988008d30b9001ac28c426b2c4,[0x6d538242c180,0x12682daa004a2,0x830b14d041cf,0xc952c302b440,0x6d2298e080b0,0x8183da312980,0x206089490356f,0x149696060056e,0x1aa094834c1c6,0x3068864329e9,0x1500bd261b564,0x1aa838c9204a3,0x1670144673d28,0xeb008a97b8c8,0x188039e438865,0x18800c4f71c85,0x14d81860090a9,0x640b14d7c1c8,0x12651e015b445,0x1aa81120099c3,0x14d82460091c6,0x6d2298e820a1,0x3050cc06a5e4,0xd0484e252ded],[0x1949390686880c72e0f2844201161,0x41030396a4bda5104873304ec1861,0x160d400677888c72d493044b81921,0x2868339702bda9390220304ec1941,0xdac408a70c0ce481eb2286cc210a,0xdac408a70c0ce481eb2286c4250a,0x212b1944401a0f685cc3a86c4290a,0x1d8d208a3740c15bc094286cc4034,0x1d8d208a3740c15bc094286c44434,0x11693944879a006382d1a86c44834,0x1dcf30c855805053589404420828c,0x192e38c085104b6b1f02844b8860c,0x40e20358a22de1195283384ec8684,0x2847335900ade4424a30384ec8688]),
(0x51a1988008d30b9001a438c42632c4,[0x640320d4282e,0x4f0050782d86,0xc902db038542,0xae028e86b163,0x1aa0246e310b0,0x1670144673d28,0x10c01c6e110af,0x2010344623d23,0x126040eb6944a,0x12039426589ae,0xa06b8c9628e3,0xae0298849c6b,0x443d4313a0c,0x2785672212c,0x1a05189028c29,0x30010c21a5ed,0xf8086458506,0x1803a02f70865,0x1ca0356522123,0x64029886bdd0,0x8303a0d60548,0x18400c4f7050d,0x1c500ce852d8d,0x10e281833a88b,0x64635e14020e,0x166008a97a8f0,0xb1250783dc6,0xd048162685ea,0x609da97c0a2,0x1e20190783161,0x126028eb688b0,0x16931d45801c2,0x1c0634e51a124],[0x39af40827602054914b30c6980951,0x40a1439e44986c035623a86b41035,0x8b6be092b10638c417284f01851,0x85818e14b90f6356a10c6981911,0x306643930381ab290227a84f01941,0x41ee6b16a4a0e629062080774210a,0xd2b310ee2a2026802c7a86b4248a,0x3e05635683a92270066090774250a,0x31c67ada10254381c45410774290a,0x19ac19c8f041014944b7286b42942,0x20863854b2c1ae4bc436007744034,0x24e35202d831e6038a25907744035,0x28024850b73d853c0c36907744234,0x212b704462400a6b0af38c6984688,0x20a2625cf2340119d668284f08688,0x200283dc768ccb2a5812286b4c224,0x418a01cc26a1cb225e508c698c608,0x34e1041ee1a182214cb4a84f0c680]),
(0x51a198810913239400644074818ee0,[0x14482420589c6,0x16449e06429e0,0x4103dcc1b510,0x443dc25a827,0x37c0225b1a6],[0x31ea6c00e28d674a0811186040689]),
(0x51a1980908930b90018c28c40626c6,[0x20725075316d,0xf141845a066,0x150684c900d64,0x188790a3381c2,0x650350c33dca],[0x392d520cf585850107011c7540681,0x25cd428c163d7010c8501c7540690]),
(0x51a1880908930b90018c38c40626c6,[0x1e5020cb1a8ec,0x2061dae41122,0x1a023a0a60d21,0x104b44132c8a,0x20a335e04ac83,0x41c10f6b04a,0xc502c6a4b5e7],[0x3c45399011a5c46b20a02c61c4294,0x116a116084b02d399c078c6404690,0x40c3086573c8d5a60a41c6bc4834,0x39af5256561207088680186384870]),
(0x51a118a10a133386006c0834019ec0,[0x8a82c4348406],[]),
(0x51a1988908930b90012c28c4263286,[0x29519c5680f0,0x1aa80464301c9,0x2d7112a61600,0xaa698600b969,0x12682daa004a2,0x14d0a406740a4,0x1cd2850c50c89],[0x1b0185624154f4b8cc39035c1831,0x3c2e49cca20e0502d8d4085b44231,0x3c2e49cca20e0502d8d4085ac5031]),
(0x41a998810a133386006c0834019ec0,[0x1641a5e7520c0,0xcb4c0e0215ea,0x414308f00e0e],[0x320e7a123118ab6a80121c4ec030d,0x380c78ca83a92d59a040884f0060d]),
(0x51a1880908930b90012c38c40632c6,[0xaf02d8830cea,0x206c18433849,0xf5a1433c082,0xc959600509a7,0x806046d13a08,0x640314d7c1c8,0x120334e1509d0,0x1a08246a311c1,0x1c50350c49c6a],[0x39af52565612070886801863c4870,0x306a00a09205a541deb7186fc5070,0x1c101954f091a24312e5986fc5850]),
(0x51a918a10a133394006c0834019ec0,[0x4119188039ea,0x10c708e0095e3,0x226346e0214f,0xa702dc833069],[]),
(0x51a1980908930b80818c28c40626c6,[0xc01a9e58316d,0x571d4963568,0x80621ae10c2f,0x16203d30384c8,0x14d0246e810a1,0x14d80c04305c9,0x1e8608a020d67,0x801c18f6a04a,0x10061c8e10c2f,0x15895042487,0x4b3bc0642601],[0x346c59928829e40b8023946740634,0x39af59d2a602050906612062c0970,0x308128c468280b69dcf4a06bc1170,0x18074406e105246b16f5146401870,0x31ed424cb0086121e0a7146741930,0x40c3086573c8d5a60a3a06bc4234,0x3e0e524eb199a12898022062c4434,0x1d2670e085bc0d228416146404630]),
(0x51a1180908930f90018c28c40626c6,[0x1e5021a359987,0x6d010d063d4e,0xf808643350b,0xa6c1c430c29,0x169028e6088b0,0x1111704254c,0xe25bc2642580,0x167125e60a0a0,0x184021a30b9e2,0xa03a58e5a1a6],[0x41ee6b16a4a0e6290620807781902,0x34014a8e622df0638a21a06344434,0x29638110031d857a4227345ec4494,0x298d3416e184e02892f2206145850]),
(0x51a1188908930f80818c28c4063684,[0xf241821a0cd,0xa1028eb72123,0x56a58e30cea,0x2006bd2622843,0x10088645a9e9,0x403418f59c89,0xa049da60a98e,0xae0814919da8],[0x1455a48e7b4483060361c7240495,0x14c4a1b0291c133c4359c6b80615]),
(0x51a1180908930f80818c28c40636c4,[0x1e08188d58d82,0xad0314e7a466,0x208246a591c2,0x830058e8350a,0x12b028e6088b0,0x5734ec4a0ca,0x1623a5e602201,0x1671180f4a0a1,0x640418f521a1,0xc959600389aa,0x1438471ad24,0x169328e080825],[0x41ee6b16a4a0e62906208077c0614,0x40887b121009c33956d5185f84494,0x2067844b2346c3a0a972865cc490]),
(0x5189982104530788054c2293144125,[0x18623dc203501,0xcc121ae0106f,0x4623dcc03510,0x1a6728441b200,0x4069584839e9],[]),
(0x8243c04019981a0b0d1500e3a0c001,[0x43228b031d60,0x107031e68092d,0x205009a41b8eb,0x18d311070a600],[]),
(0x8345c0001b18160d3c1500c381404d,[0x18641c014a86d,0xc778d2122180,0x2a02d8e7a203,0x26428ec7a460,0x76b0b041066],[]),
(0x8345c0001b18160d3c1500c381440d,[0x1093bda60b040,0x513dc92342b,0xa0b86b63e08,0xe069a0461469,0x53bda41c041,0x206387041d6a,0x1407882b40dc6,0x14303e0123166,0xa21a037ad82],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_49 : List (ℕ × List ℕ × List ℕ) := [
(0x80cdc008781a22880ca560e2c44209,[0xc1621a750d20,0x1a31158771820,0x6d3882c299c0,0x14821a0c7ac20],[0x400728909090c36354e7ac6780a25]),
(0x80d9c010781e02880ca5a0c2a0480d,[0x61628e6035ee,0x87694c3131e0,0x673102d030af],[]),
(0x8d8308c0318ae2ec04d062101001a9,[0xe8591ea48405,0x1455b90401cc1,0xc050485621cf,0xe85902a2bc09],[]),
(0x8e0302c0619e62ac00c462083015a9,[0xa43216a03930,0xab728e130124,0x16a4bc88014c1,0x8571d4b81920,0x16a29928011ee,0x16a220064b9e5,0x12b2a02321dea,0xa4521c602e09,0xa45a1c602a09,0x16571d440992d],[0x198f104e81c004495ae52c2b004aa,0x30c36b925791503a04102c2b00ab0]),
(0x860d86030620c5e054011380d301a9,[0x6253da933960,0xe87414d02481,0x434bdca5b4c0,0xe86c12e22820,0x20831c62a06b,0x6795440890c,0xb7952160ce4,0x80831ab29c46],[]),
(0x860786230620e1e0540143407180f8,[0x416ad49039e3,0x2270d2d32960,0x10768d2e82805,0xe87414d2a403],[]),
(0x80372c0018c66ec1c30476088c5020,[0x412bd04024c3,0x2242ca901066,0x414940322de8],[0x41ee6b16a4a0e6290620807801091,0x41ee0316a4a0e6290611347801109]),
(0x8306c1000bd8302e361430c99000c0,[0x496a0e1301ec,0x647acaa38202,0x4101d8d7a12b,0x414b0e06bd68,0xc1101ac22123],[]),
(0x80372c0018c66e83c30636088c5020,[0x2228d0979160,0x41418a45a5e0,0x14e4c08819580,0x22424eb29864,0xa82258a13801],[]),
(0x80372c0018c66e83c30476088c5020,[0x4128d0979160,0xa4425ca0b002,0x41418a4025eb,0x8542841625ee,0x18a721b0280c4,0x882854c4b8c2,0x4132c8043d27],[]),
(0x80f12c0006c552cc4c01b030e19c20,[0x14e440e969860,0x1ca3a58330208,0x14671dac481e8,0xc74b8a80118a],[0x41ee6b16a4a0851040730c78002c1,0x41ee0316a424a4089a730c7800321,0x41ee0316a424a4089a719878020c1,0x41ee6b16a4a085104071987802121]),
(0x80372c0018c45ec1c30636088c5020,[0x224ac88014c3,0x412812879163,0x104009c50a926],[]),
(0x803d2c00198456c3430666082c4409,[0x482192369560,0x62414c722de9,0x1457102c401e9,0xc26bd6022067],[0x144e4982a19e0c2200f6ac690128a,0x2dc93b585541e80188110c4ec12a8,0x182a4944e2220c19c0f6ac690308a,0x2dc913585829e3300243a04ec30a8,0x2dee041ac5244641c642844803288]),
(0x80a73800330a8fe00461c2c210401e,[0x642ad8d3be00,0x835c0ad01d88],[]),
(0x80372c0011c66e83c30636088c5020,[0x22418a45a5e0,0xa4428496040e,0x14c715a0441e4,0xa44054c139e9,0x882b841524cc,0x222bd04024c3,0x222192879560,0x605a5b009d42],[]),
(0x8e050380631ec2a88184c00840168d,[0x12b504c57a0e0,0x1654a8e6401c1,0x1655182e400e9,0xe00b56e81443],[]),
(0x818780a3c0282061916f0a80861ec0,[0x4168d0e01c89,0x1c83802233485,0x20b4b5851a8c0,0x413a5cd7a060,0x2270ced22120,0xc50410e61dab],[0x15095a8f030d807348f1042081115]),
(0x818b8183c068246311cf0a80041b81,[0x671212f6802e,0xa73342b70128,0x6243da703924,0xad31e0b4012e,0x1cd400a611e03],[0x19831148d59d10485e053834c0155,0x15474accf7202c834831007486440]),
(0x8077380036045f8c046c4a00719020,[0x412192a281cf,0x417940323126],[]),
(0x836102318c02b8bb30b46088040609,[0xa940443018ef,0xa61256041de3,0x434b8c839480,0x14b034cf810ac,0x69114083b826,0xe3138a981820,0x43438a9818e4],[0x1c8c441a933dc31054502c63c0295]),
(0x831903818304acbe361700082100c6,[0x4f0a9246010b,0x1ea62d0d10061,0x4a0b08f82d00,0x16a0be0c209a0],[]),
(0x98301c33662e000340c186082f5409,[0x18b2bd040a4c0,0x18b23d2502026,0x16523d2c6a020,0x691020a2a024,0x882b04058cc9],[0x41ee6b16a4a0e6290620807848580]),
(0x98061cc360ee000c428036088ddc20,[0x41225a54006b,0x4162c6f481a8],[]),
(0xb0603866cc003e06066c3c379e0000,[0xa663d4d12401,0x4e0c1e8200e3,0x12a200a680d8b,0xa6624205088d,0x12a3348060d65],[]),
(0x83c1c00180d8320e3c1500c381cc1e,[0x414958d0220f,0x10c4b5c609c02,0x2269509831e0,0x10d4b82c308e0,0x2243da9030aa,0xe6724081b5ec,0xee33409430a3],[]),
(0x8c19060600db328600703c06183fc0,[0xe8111801c141,0x10321dca08162,0x1e902c2430865,0x6402c28788e9,0x14b710a341de0,0xa64816f73550,0x881ac277080a,0x1900350231c25],[]),
(0x9218161b332b0001e060cc06183fc0,[0x22221201b547,0x64121a00a567,0x833a56c0a1e2,0x107012026282b,0xc54b1af0396a,0x1a01bc49585c4,0xa67b1c90354b,0xa6741ed0256a],[0x41ee6b16a02507314831047840055])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_50 : List (ℕ × List ℕ × List ℕ) := [
(0x8307c3006318320e3c15000201cc1e,[0x64494c77a200,0x64428e67a600,0x83541e6020eb,0x22501e85b12e],[]),
(0x828dc009e008e22c04c4638b1005a9,[0x2d4406c5a5c0,0x6261928735e0,0x624bd883b4c0,0x1a30b0ee48048,0x1096040d50963,0x100124cf60d4d,0x626a407439ec],[]),
(0x1e6607bc0fc0c781e0cccc0003300,[0x1076988e78c05,0x220114c42563,0xc53bc2970948,0x1ae411e019a07,0x225912c3a803],[]),
(0x8299c011e018c2380184c11e01168d,[0x18d41023481c2,0x923d883b546,0x102629a981160,0x500316a6990e],[]),
(0x8299c011e018c2308184c30c2132c6,[0x1a44886c021c1,0x100624aa241ed,0x8d63923020e2],[]),
(0x8299c011e01846380184c11e013685,[0x884b1e31002d,0x64405ac025cf,0x14b7a00909845,0x1665012f114f0],[]),
(0x89b1011e06030e6004657bb0901020,[0x4128d07611c0,0x8541cc27840b],[]),
(0x5185980005122a80848c5a82144a65,[0x1e102c68218f0,0xee0212163562,0x4b03d27238a8,0x72b1621a50f,0x1807a0a720c46],[]),
(0x5183980805922b88048c6a82144e22,[0x4778d6560128,0x293b8ab0094d,0xa25bd2700470],[0x19c35840c2892f221aa81c50404c3]),
(0xd80000dcc0030ce2540143831c0c26,[0x4172d0760125,0x415b92728104,0x4051c8143209,0x20110128228e5],[]),
(0xd80006180f30cd80600cccc618001e,[0xc1129854ac10,0xc508a0a5a40c,0x6c590cf400a7],[]),
(0x5381b20003461b0311330096149b81,[0xc50316d7c1c1,0x12e0304732d05,0x240410f6b06a,0x62029e85a490,0xac024263b5ee,0x167028ae125a3,0x10202483729e7,0x8f020c11c182,0x6a040e222161,0x1a6041c523161,0x105a8cd19482,0x1e04a0cc19482,0x300346433d45,0x1c702d095304d,0x1cb0344732545,0x62ad896bdd0,0xcd0056523a0c,0x16e3b52a008c5,0x1c93a0ac100cb,0x18603dc50b524,0xad3018e0acf0,0x1c7581a552582,0x12e01cc512d88,0x1e400d8181902,0x2005b46a28826,0x2010194478da5,0xf4b06828826,0x6803ce20a924,0xa6c1cb21c41,0x1406c0eb23861,0xac325af704e0,0x201228cd180af,0x86248f70447,0x10063ce923861,0x8178206431a3,0x8f0820362046,0x7521ae1ad82],[0x24e66b15043cae1116100c5d40055,0x39af408ec0412452ca130c69c0ac1,0x35cf120103b12452ca130c69c12c1,0x1c0b641c8688c12bd4448c69c18c1,0xeb831a2720c12bd4448c69c1a41,0x41e2521a961dc532c8008c5d4202a,0x1c06409cc6c16a2242578c69c2a88,0xe6121b07316a2242578c69c3288,0x39a9640e8009e50988a58c69c3888,0x35c9830023a1e50988a58c69c3a08,0x20413818e834af490cb50c69c4514,0x204573587800265a9e920c69c4522,0x90101e0d638af490cb50c69c8514,0x9056ba0061c265a9e920c69c8522,0x3204735071014b3052f28c69cc114,0x320a3810e134897956608c69cc122,0x41846b84041d4b3052f28c69cc414,0x418a01c4d438897956608c69cc422]),
(0x5381b20803861b0311130096141b41,[0x147584437010d,0x16b1c722906,0x2b6814783866],[0x4a63ad232204a6020e7b45600645]),
(0x5301b0400586190a9434028a075a09,[0x20a58da510024,0x20a2346b008a6,0xd3ba0b3148c,0xb01856a789a0,0x16a23470708a0,0x625808a2c109],[]),
(0x90198811340b4158455013c192808d,[0x206029ae28448,0x1a102dd061923,0xe882965125e0,0xaf3208a00ce1,0x1e02ac833a988],[0x39e111c044c18d2a96819857080b1,0x30ee688c5405e35820922842c9031,0x8ad22ce9329ee03068804428a031,0x2d45624438340e21d0133c698a0a1]),
(0x90158801144b4158455003d1b60085,[0x61541e501166,0x1e0328a120ce2],[]),
(0x902d88013209455444b002e2d34209,[0x14678443411c0,0x1ea2206638820,0xc3139ea69020,0x13c189515c8,0x20801cc44b54b,0xb3c189415a4,0x1850246e58827],[]),
(0x900b88013209415044c082e2d34049,[0x1672a5ec81020,0x62794ca601c4,0xc28d6411daf,0x206b9691a186],[]),
(0x902d88093209415444b002e2d34209,[0xc35082e201af,0x62511c0315af,0xd3391011123,0x107829640a5e0],[]),
(0x903d88093209415044d08262b36009,[0x6c2b88203da1,0x169234ec01428,0x12c2848b71da0],[]),
(0x90398809340b015041b102a1564485,[0x1a460c4e280c1,0x612a48c435c0,0x18968565700e3,0x1c30b544480cc],[]),
(0x903988093409095041b102c1564485,[0x1a11b10570124,0x1a56246159100,0x256246d39100,0x2c694091b8e4],[]),
(0x903b88013409095041b102c1564485,[0x6463dc12b540,0x1a11b1052012e,0x25634e918104,0xe9580a81402c],[]),
(0x90398811340b0150459112c152c08d,[0x2d6396901603,0x16561c290350f,0x1654b107681e1,0x2503d2b43583,0x101292772d06,0x1e041cca58c85],[]),
(0x938190010440d81b18c8e0d6140601,[0xe84bdac13820,0x18869c01711e9,0x43720c43c1e0,0x880306f6882e],[]),
(0x908390014c00d81b18c8e0d6340201,[0xa64bd4b14020,0x4323dc8340e0,0xc5809691a9e0,0x18d090ee5a900,0x1ac3a42a03968],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_51 : List (ℕ × List ℕ × List ℕ) := [
(0x938190414c00d81b08ac60e6340209,[0x1aa6008b72601,0x189680e15a9e8,0x1534a9718f0,0x14b010a66a60c,0x1ac701040a967,0x1ac4112e59d40,0xa60092b829e3,0x4303dc8290e6],[]),
(0x938190414c00d80a98cc50e6140609,[0x4c010e833dca,0x2079d69195a8,0xb2a60a099af,0x440320640d4e,0x8a838cd12d80,0xca5949060049,0x14b011268158d,0x107030624b9ed,0xe6c0e12206a,0xcb51580811e9],[0x41ee6b16a4a0e6290620807880252,0x3085081e9535c24416619c68408aa,0xded700825a0ac3a43032865c2a12,0x30500b4ab1a48e31c087a863c2a42,0x342e33088795504ac0718866c482a,0x3c103b5427216332424614678488a,0xe0e331ea02d01495a720864448a2]),
(0x938190114c00f01e198cc0a231048d,[0x1416c12b030ae,0x12f2ace100d86,0x1c0411a23b203,0x6808645150b,0x18902cef5202d,0x2a6c12b1b0ae,0x6401cc5741e8],[0xdcb29010519a813c2c49c5000315,0x2dc380085520466bc2c49c5001145]),
(0x9119980024c18ca9ab86c80c00401e,[0x834b4ce01d85,0xc748041241ee],[]),
(0x938190414c00d81a98ac60e6140209,[0x11b8d041547,0x4f015073306b,0x1ae0290c09c90,0xa67ac2900d42,0xef40d21100ac,0x43018ef220b0,0xaf30d21100eb,0x6203dc8310e5],[]),
(0x938190414c00d80a98ac60e6140609,[0x263dc8590e6,0x20a034cb71481,0x20740e36a0aa,0x1ae0320a40487,0xcb032047a849,0x27990c29c8b,0xcb5418522440,0x1202a8e15bda6,0xc05c1e52246a,0x4303e06390a8],[0x1cc04920c7854b2a1cd1886c008aa,0x24c13ad0d730a4141e050c6480c8a,0x19021a42a030e46bd707146b048a2,0x90530483031696bcf07286784c42,0xc3605e942c8a116076b84284c82]),
(0x938190114c00f0169988d0b61180c4,[0xcb041250bd42,0x220410e3348b,0x12f01cc562c68,0x187020a9729ed,0x64041e509cce,0x1c801c246086d,0x16a0418d32445,0xa603d4b24123,0x202028267116d,0x240086673e08,0x1e50198919d64,0x18d0392a42ce2,0xe8039e36a48c,0x640190f29c30,0x1cd0220262827,0x12c3b4a053d68,0x4e6a0016408a,0x2011166441ee,0x2402202199cf,0x83020c13c1ee,0xd0014245086b,0x1aa11d666412e,0x1e3020a9218e1,0x1a05892c82901,0xa903d4b39983,0xa0530cb3c1e9,0x14b008a66a60c,0xb328222c1a9,0xf4990359c25,0x2020b96d30144,0x62ac7051029,0xa6b20b708a7,0x18d01c4a4adc8,0x18a034a911d6e,0x1e301cc4484a8],[0xd000b1453c162711af4986401185,0x3dcc818026956a21c690a06841581,0x192d71c4b6010f8048550c6b02254,0x22690705a0c53a9ee4b04282258,0x28a22056f3b600624c870c6142858,0x4c07a1275088572dac80c6904483,0x3a0443d27608050b56a30c6904581,0x392b605457c0021b487418640488a,0x102b340024958a78ced7206844c82,0x14c973603221875bc205084308254,0x2969736022310733c2028c4288258,0x18a86ba0203127505e458c428a214,0x2d4c6ba0302127285e4308430a218,0x1d26234707204503d4b0b0428a244,0x41483b84b281af3102c48c6b0a248,0x24ad42c10638ef08d44118648a250,0x31d00916f434405192728c614b044]),
(0x938190114c00a41e198c90b61100c6,[0x6d015078392a,0x2020396a219a1,0x2043c4c23967,0x16033c412c189,0x12f015075b066,0x14d5b200495c2,0xef43069080a4,0x16a68205624c2,0xa3028866be09],[0x1c4e2b40182ccf4a18322869c1384,0xc412a54e33204681677a06903054,0xe60bd248158d439635086789054,0x25d00314f32d0313481394644b044]),
(0x938190410500cc19986c30f2941200,[0x4181865201ee,0x1502186b034ae,0x22339e8200f0,0x20a59006195cd],[]),
(0x938190414180d81b150f0300a70609,[0x1690a9e36004d,0x206c0ee5b0aa,0xe410a669e0c,0x12a5b44008c8c],[]),
(0x938190414180d81b150f0310a70209,[0x2b0418d29d43,0x43028b049964,0xa602062741e7,0x1ac01d494116e,0x879987125c5,0xb629e909c6d,0x1ae6102a01e08,0x62024af2196a,0x18d3b96140149,0x46a60a63848],[0x5cf22170688ca2a4e060c66c0e05,0x382d411867a600388aa58c66c1451,0x320e2a4c758d420808f6a06044c05,0x418b495aa700ef20c223206049411]),
(0x938190114c40f01e198890a6118086,[0xa64a82b03e03,0x2b019a22b20f],[]),
(0x938190110440f01e198c90b6110486,[0x1ac4a90e59c40,0x10770d89035e4,0x206028835b8a2,0x18869c01709e9,0xc500d6a7a604,0x10588a66a881,0x188385cd0244f,0xa02182f81d63],[0x11275814f614c11360372061821a4,0x25ae32d9013d4140c8501c74429a0,0x86c315b038161229e97206182b20]),
(0x238649980fc8f16619f030c6180000,[0x835410f29c06,0x490b4cc41407,0xe82002278d2a,0xc52002280d2a,0x2248ca643087,0x22480e82b486,0xe80bd2d189c4,0x8353cd041407,0x8a1bcd041407,0x490b10d31c05],[]),
(0x90c18881034a31464a102e02257485,[0x640ad5001509,0x6482961025e5,0x14323ca1040e8,0x2044a02359542,0x170224020a1a3,0x700ad4401509,0x162011a94320f],[]),
(0x90c38881234a29464a101e02057085,[0x2b0310f490cd,0x30bca743544,0x63a98e4344f,0x1047ad4208203,0x1a54b0600c0ee,0x12d2b82c18170],[0x3a0742d43101e1634c92905ec1485]),
(0x90918881218a19434a108e0302f849,[0x12d604ae59200,0x1a97048c81560,0xa44b84068cec,0x605be0122542,0x1cc024cd29c24,0x733dac4388a],[0x2127515ac80dc0311e20ac2089501]),
(0x90918881238a19434a108e0202f849,[0x6b141e849020,0x16878cc110204,0x1027a96301207,0x20a00cc12b902,0x622250b2be00,0xc18200b735ea,0x161741e66b109,0x18d024ce29c24],[]),
(0x90d1888921883942cb100e03035809,[0x1c509d2d54180,0xa9034706082e,0x30480ae5b543],[0x2d002a82d3b1c9808861bc42c0255,0x292568c2c5a20e780c72085702251,0x152a5846c680c72220e7885708215,0x158873c506a8243812b30c4dca211,0x14107092b5308d3982f1a0434e200]),
(0x9091888122c81d41ca908e0281ec20,[0x6a814ce100e1,0x222250b03e05,0x4182ca940c80,0x658380a088e9,0x41541e818165,0xb04b84368540,0x805bdac124e8],[]),
(0x90c38881230835454a100e202670c4,[0xc25050f01d6e,0x881be0a59440,0x4a3850f3008e,0x160186046244f],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_52 : List (ℕ × List ℕ × List ℕ) := [
(0xf02011604b1300e0a4b421054e408d,[0xad5302e181e4,0x14460d6069606,0xc3690295020c,0x861b1205404d,0x2a194086c1c6,0x23ad307188f],[0x34e662c820aa0f724604141e01225,0xd0502cc7485a27918e82865c1261,0x10ec515664a20f70c4103463c3221]),
(0xf0201160435300e0259421054ec485,[0x14c690060b865,0x1411a18583560,0x14c198ad205c0],[]),
(0xf6431a78380c0c3f154030e01020,[0xa72344648408,0x223b08601543,0x12d78c85020f0,0x226286b31dc0,0xe7916a2c02d,0xa7324444040d],[]),
(0x3d84c6260f070303c75300200401e,[0xe1325e2680a8,0x41795a701930,0x4141d89300ad],[]),
(0x7e43e26338c001b1f4c30e018000,[0x821a4c169408,0x6429c49305ac,0xa63b1cb18144,0xa65398b080e2,0x643b1a930105,0x622050d325e5,0x411ada92a1e6,0x226a1cf48144,0x834b587400a1],[0x41ee6b16a4a0e3104052185cc4503]),
(0x20d8069c873200b1e06e09c000401e,[0x470a126035c5,0x64335077aca0],[]),
(0x5461a60000c8ce61a61c003294121e,[0x12323dcc834a0,0x12371c8d03205,0x8c72923335e0,0x124730061a1ed,0x1a41ad2e83100,0x8e1b02a4accd],[]),
(0x5461a6000188da63261c0062340629,[0x12e01d854182d,0x20b4346720820,0x1457980c185c2,0x12d71c880b200,0x1cc4982523540,0xcf2b04a48c80,0x1c96b0040a0c7,0x1c9634a1200e6,0xaa3306f70820],[]),
(0x523193010094633010a98e0045d0e4,[0x6871c2d2b200,0xd08dc851990],[]),
(0x523193010094633010298e0045d0e6,[0x1840b9e9408a0,0x6801d8583dcd,0xd0a90e13070,0x1246144f0056e,0x1e44b0050ad02,0x8c79429009c8,0x1a60a150708e0,0x1468340712dc1,0x150300ed1046b,0x12f2140b0886c],[]),
(0x523193010094633010a98e0041d0ec,[0x6e0a50c534a0,0x10e6b0e009883,0x61625ae7a140,0x1037300509ded,0xcd0c1c8100ea],[]),
(0x523193010114633010298e004514ec,[0x10d0ba0700ccc,0x14d0c1c2180c7,0x1011b0ed7c1c0,0x1a83b86134180],[]),
(0x523193010114633010498c2084d873,[0x1c1011a662909,0x1478184d00dcb,0x1a0141881b82a,0xed140081b8ca,0x60595474c04f,0x1ec2900910c28,0x10073024299e2,0x1cc410050892d,0xed1290e19810,0x1a7541c618102],[]),
(0x5231930100d4633010898e006554ac,[0x12f6144408163,0x1a782143005c6,0x12f2ad8100c44,0x1aa3983000c4e,0x600b52c83dca,0x20a688e130d60,0x205a4ea2c06f,0x1857a123205c0,0xf0534060ad03,0xac48c0e79101,0xed1a150004ce,0x30b4ac3a50a,0xac1b9e940480,0x1e9088ac00c8b,0x1500ada710cc0],[]),
(0x520d930024141b3012188500a2d631,[0x16e3254221c60,0x1cb5082338126,0x407a16960cc5,0xe67114b68a00],[]),
(0x52199300241433301218211125f086,[0x16e010c951c43,0x410316f7408d,0x10029de38312d,0x41a9e55b02e,0x1201a1677b8cc],[]),
(0x52199300245417301218350185708c,[0x224a1667820c,0x2f6144802603,0x1226102f0216e,0xc78014b685c8,0x297ad02030c3,0x12f60c4122160,0x206385a85a840,0x1a0395ca41890],[0x19435a50c134ef240017145000523,0x18ab425e36a84c8040e21c514c403]),
(0x521993002454373092182501857085,[0x83795610254c,0xea32c0e0b470,0x2b029e432470,0xf0534262ad00,0x1247886b005cc,0xe68280d5a1c1,0x1245bdc208183,0xf00a905581a6,0x891b16f70440,0x14758403838a6,0x640952f52d80],[0x1d4f199a07202b810ac4885140545,0x397030d253b08a784086885148609]),
(0x521993002454363092183501857084,[0x169090c2181cf,0x12f1302442c60,0x1e41b16900445,0x2f22ca010e09,0x1241b82b03c4c],[]),
(0x520b930024141b3003381581c37801,[0x8554062681e7,0x6c0a4af0104e,0xf06a90031564],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_53 : List (ℕ × List ℕ × List ℕ) := [
(0x5219930024542b301238250182f08d,[0x280418f324ad,0x1470356e290d0,0x162024e6241cf,0x6c01025735e9,0x1a50298182067,0x206021670a84d,0x1e90082c58d04,0x8e00ceb4894c,0x16e0188a48ce2,0x25035e854183,0x1ec0152820823,0xe6028506a16e,0x8302d8f5152e,0x122039ec5a086,0x10013cf0498ac,0xa1b82d594c4,0xa1035ec50d10,0xe602db01214e,0x1e960c4440161,0xf03290d100ab,0xc7041ca42da2,0x164039e950867,0x16e008643a926,0x1cb01d2450c46,0x20625a8194cf,0x1a10406533148,0xf0028466a165,0x11001c2533da2,0x18f0152408868,0x1aa01c2530e0e,0xc48d0173da4,0x602b14d785c4,0x2d281501a0cc,0xad0c068030ea,0x404198983dc7,0x60515646b9e1,0x8e58c4a01d89,0x223ceb63a09,0x45bd434b8a2,0x207a608614c3,0xa078e0162144,0x1029de86844a,0x86998181527,0x2d0206582986,0x2070344652d05,0xa8156769881,0x807aca34b142,0xd305ca41c70,0x604b82c5bda4,0x96390223cc3,0x1ec48064408a1,0xc0709a74a90b,0x9730c222d03],[0x1468518ee83c8912dac0046d40521,0x292b310ee83cac1350100c63c0525,0x34814a8f05b80513d833206240625,0x290329ccf5b8024c18d2046d40858,0x196951c8f6b8026402828c63c085a,0x242469d4e7c0c22ac6c02062408d2,0x1d265914e0c0ac68c0f4086741125,0x391022c032892d385ea6185ec1858,0xd6083dcd53049398a40a064c20d2,0x1468518ee83c8912dac0046d02121,0x292b310ee83cac1350100c6382125,0xe1221cf4b162694d01a876021a1,0x292b310ee83cac101a140c6702521,0x292b2c00e23d863a1a110c6742858,0x292730825191eb041ac72064c2892,0x3c45598034b0e1235d052062428c2,0x28102ad2f438473102d60c6782921,0x100a0a12d1bcd0615cb11c6043121,0x387063da70190b524242886403124,0x254b01504605b01b8c778864031a0,0x2c498008c534e8195ee3046d03820,0x10c74304d28530029cf58c6783821,0x15a248d70219c13818f4287603824,0x2c498008c534e8195ee3046d43840,0x15a70a58f72968810620185ec3848,0x10c74304d50609595cf00c6743850,0x4c820a1334eb4a9ee20c6703860,0x344c800a1320eb4a9ee20c63838a0,0x344c800a1320eb4a9ee20c63c38c0,0x1590188cb0b92a011ed41c6043920,0xdac0a0af5814649e0e2086743980,0x290329ccf5b8024c18d2046d04058,0x196951c8f6b8026402828c638405a,0x400b1b9ec334274a88512064c4225,0x10270390c2bc6d126065a87604258,0x16005256e23d863a1a110c6784458,0x15695020f438473102d60c6744521,0x2ca2780cc68d440a60e3a06244605,0x18e950444815c058d8d7a064c4624,0x196951c8f039026402d28c6704858,0x2cc93a8901b90d605e0288674805a,0x12087016208d876954f4985ec8521,0x31e95048d5a1c230e072805fc9108,0x3203735e649caa58081408640c01a,0x5402250f2b44c80d6e31c604c058,0x16a4a0a1711e3830e6688640c218,0x41225900d2b0c3429cf3846d4c401,0x41225900d2b0c3429cf3846d0c410,0x41820150d50489599cf38c670c411,0x244d2ac6604107091ec728760c412,0xe0c2984e22d00505af49c604c418,0x20e6209812b40b4a9ee80c674c421,0x20e62098153560815ee48c678c450,0x4ed2b12a23c10438435985ecc501,0x41826940850489599cf38c63cc601,0x58d195003bc8932dd0508674c608,0x41826940850489599cf38c638c610]),
(0x520b930024142b301238350186708c,[0x1220b9ec32080,0x18f48483400a2,0x4043cd061d69,0x2c7a00548da2,0x25621cd10cef,0x207021666a845,0x2c48d0f708a0],[0x2d283286c134ef240017145042123]),
(0x521b930824142b3012382501867085,[0x1aa395c181860,0x2e0352c31067,0x891ad8e0044f,0x1473402d5b8a0,0x404412f3b166,0x64615c17a540],[0x41225900d2b0c3429cf09c6d4204b,0x18ab425e26a82c80c0e3905182249]),
(0x521b830824142b3012383501867084,[0x122719810110b,0x891b9eb0804c,0x1c1625a020cc2,0x122621c1010cf,0x1832040573da9],[0x41826940850489599cf19c63c204b]),
(0x526196000314c3600190c41631328d,[0x14e5a027115a0,0x2a5ba07301a5,0xcb72425029e2,0x1c1515a031d8b,0x4e0254863566,0x4b020c953dd0],[]),
(0x5213930024142b3112381501867086,[0x1c6105474ada0,0xe61054e42da0,0x1c6385620292d,0xe6508107350b,0x602a9e48316d,0x162338ea4c080,0x897856c00dc2,0xe6141ca02da8],[0x38af14068399444840b634624204b,0x3c604256c134a40b8ea81859c2053]),
(0x523196000194636000d06a023c19a9,[0xce5102542d80,0xed8200a185c2,0x6133dcc5b530],[]),
(0x538190300c17030302330056d40631,[0x14e5a06720820,0x1ca3844342da0,0x1e961cc801165,0x184039e90990d,0x1c70206a4882b,0x807c1015b146,0xf590e882426,0x5335ec1a422],[]),
(0x523196000194636000d05a031c19a9,[0x166039e54102a,0x142cd03b5ee,0xe86a83000d62,0x1a78282810dc0],[]),
(0x526196000314c3600150c41631328d,[0x16128d477ba00,0x2e515a031d8b,0x14758510281ae,0xf01850d0114b,0x1b03a88808c40,0xa10396730d4c,0x161500c53b9f0,0x1ec48cc020825],[]),
(0x52619600031487600190c82611b2c6,[0x225c1ca79900,0x16e5142638920,0x16a0ba08300e2,0x1025343072c80],[]),
(0x522396000314c3600150dc06113685,[0xe30ada801205,0x2960dc52016f,0x1cb2a8203a506,0xe882da351020],[]),
(0x5219930024942b301218250182f04d,[0x204bccb43a0c,0x541d826bc90,0x16011d2483dc6,0x2e018696b16a,0x1403b8ad2406b,0xc7041ca13568,0x18903dc311028,0x18303dc123525,0x2e00ccb6a54c,0x12c79023121c0,0x1020418f3a4a6,0x2063a1620282d,0x1cb0048a49c66,0x1607188950c47],[0x196919c8f439412c18d0086b44521,0x10e9131a02ad0e786033286304605,0x2cc98280c0b4e828dee2086b48521,0x1c890a0d070d857880b6a86308605,0x24c36ac2a230e82b9f0008770c401,0x284f811016340649d6e28c5f8c405,0x24c36ac2a230e82b9f000876cc411,0x1dd0799216b164428021945ecc421,0x38f052c60208cd43c2c4945ecc501,0x94f380ab3388c4c02d40c5f8c601]),
(0x5219930024942b301238250182f00d,[0x1425a6641cf,0xb3b8462412a,0x250320d1a90f,0x480418f3a4a6,0x1a1029053320e,0xb71d2430c4a,0x18903dc341022,0x8303dcb2a92c,0x2069608519e3,0x2d28c0a641c8,0x229de483168,0xf124a82402b,0xc7041ca13568,0x256a070029ec,0x6c024a1735e4],[0x20c07ac29690ea6160e10c6b84215,0xa03715e8399444840c6ac624c015,0x41836b9e1321243a8a058863cc211,0x24c36ac2a230e82b9f000876cc411]),
(0x5219930024942b3012382511867405,[0x2a28ced241c0,0x1a7518300150e,0x1830b9e469520,0x20838825335e0,0x8f1a4ac58440,0x1050bcf063440,0x1841bc090b845],[0x19435a50c134ef2020e2845000259,0x19435a50c134ef2020e2845048219]),
(0x520b930024942b301238350186700c,[0x28030e2498af,0x18f48d01008a4,0x18578028209a3,0x457a170610e1,0xa1634481bcee],[]),
(0x5213930824942b3012382501867006,[0xe60a14d03a02,0x1a732910080ae,0xad0060a40cec,0xea3402d038ab,0x8c48c40784ae,0x6023d4b4ba0c,0xd0b14e41865,0x1a7518100950e,0x22794c8624e4],[0x284f811016340649d6e1945f8005b,0x212b78c0c134a40b8f051859c0453])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_54 : List (ℕ × List ℕ × List ℕ) := [
(0x521b830824942b3012383501867004,[0x18908864439e0,0x891b16f70041,0x181195246b840,0x83595215398f,0x184195217b840,0xc702d107344a],[0x94f380ab3388c4c02d1a05f8005b,0x41ee6b16a4a0e62906208078c2049]),
(0x520d930026143a3412388500c2d809,[0xaa0320d19c22,0x12313dcc2002b,0x1419896bdd0,0xb208c77c1c9,0x2063a90d59020,0x181281e853523],[0x398d4a15079c4302ca409859c0615,0x34a0830485048958dc63bc63c8215,0x358b83dca4a0e62846400878c8604]),
(0x523193002194633010d0681c0c45a9,[0x2073286d58820,0x1a3120f00182c,0x430418f3a506,0x1a7328700082e,0x70120ed79820,0x124039ec308ab,0x1a78180a105c3,0x1ec40ca209120,0xe60356e12543,0xa40316e4292f,0x1cb500c409527,0x1a78280130dc2,0xa00ad8f7212a,0x1b019d0600941,0x64ac4770e04,0x43035ec32507,0x80599e97144a,0x807a16562542,0x4609c9794c8,0x80719895944a],[0x29854ad1079883105cd01c5340545,0x24ac521667c1cd1048301c5340945,0x2568530b079883105cd01c5342145,0x290b495867c1cd1048301c5344145,0x350b4bd4e830c7284432007909110]),
(0x538190c00996830c00d26182bf0409,[0x461c18f2a404,0xa46c1ca18162,0x6233c9061409,0x2b029272bdd0,0x6231180825a5,0x1e9618e818162,0xad8100a185c2,0x461bc9061409,0xc31418f2a404],[]),
(0x523193002194473010d0680c0c45a9,[0x8902d8f308ae,0x208216a79ca3,0x18f4144408123,0x16e518a700524,0x46b14e418a2,0xc7041cb1a542,0x2b01ca953dd0,0x1e100ca982d88,0x184014484b5ee,0x47314d49905],[]),
(0x523193002190473010d0681c0c45a9,[0x1a230c8980187,0x2082d0f38caa,0x1221b0cd79c80,0x16a7182720205,0x18f40ca201121,0x4d1b0c941c80,0xcd49c8e10143],[0x41ee6b16a4a0e6290620807909110]),
(0x52319300211463301098403325d4a4,[0x16e22926080e2,0x14b7080121606,0xc01348a82dc8,0x23139eb6c0ac,0x1c65a907225a2],[]),
(0x5231930021146330109840326cd832,[0x14b708c129200,0x2a5984e015a4,0x22731656a9e0,0x412b14e1adaf],[]),
(0x5231930021146330103840324cd832,[0x1cb01caa49046,0x22034ac53dd0,0x4b014ea7c1c3,0x2020286b6bce1,0x4e014ea63561],[]),
(0x5231930021146330109842226d542c,[0x4a72c2023606,0x4e2814b604c4,0x14b100ae30490],[]),
(0x5231930021146330105844132554a5,[0x16e218aa004e9,0x161280ea7ba04,0x2b2a86770204,0x1415ba07201a5,0xea5c1c1015a6],[]),
(0x5231920821146330105846030554ad,[0xae0a54b61c80,0xea584d0281ae,0x161395035412e,0xed804ca181c8],[]),
(0x5223930821146330105846030550ad,[0x14772da628600,0x1ca098ab01c8d,0xca5c027239a0,0x1466ba0208087],[0xa0b715ea3b5040b0061a46242521]),
(0x5231930021546330107842330dd024,[0x4a091a6041c5,0x2c13da820065,0x14683567101c1,0x10d80c4101987,0x1a651c500050e,0x1ec28c4149100,0x1b0304e81006a,0x1e52242c58860,0x85638224bd40],[0x19415a50c1b5e7800452384e41213,0x11415a5053b5ec800c313850c8213]),
(0x523393082114632110b846024c5831,[0x2e030ed4a8c5,0xc75341072d01,0x12c220a17b860,0x1c15348031587,0x680352c83c27,0x4b0292583dc7],[0x92d594643b80f41a0c5047602141,0x260222c0a19cae3358f0a06d02143,0x4121328eb2806d239ec1206d02145]),
(0x523393082114632100b846026c5830,[0x1c50a92413160,0x1c1618a46a540,0xea13a0b680c1],[]),
(0x2780e0c7018081e054018380b305a9,[0x14943da270067,0x10a7a402719a7,0x12a0b5e71b900,0x12a40cef1382d,0x12a785071b9a0],[]),
(0x2780e06700c080a85401c2c271c01e,[0x412c1ab3258f,0x16d01c49184a4,0x412c1ab0258f,0x1656848349e02,0x67850a13990],[]),
(0x218c98c7c000806c170c5a601005a9,[0xe34044d7816e,0x1c879cc200c81],[]),
(0x21b0981fc000806194654b809010f8,[0x221c1a971d40,0x226a86901e08,0xc0405ee51202,0xaf7106740166],[0x2c85734cc38e0f489000a83481055]),
(0x218c98c7c000846c170c5a601001a9,[0x6f404463b980,0x6f7082732160,0x1c879cc200c81,0x10e18406788a7],[]),
(0x21e0981fc000201985654a80e59220,[0x12d1ac453840c,0x1671bda50250c,0x416954619009],[]),
(0x21b0981f41008061946d4b801010f8,[0xa740c8f6b960,0xe322022282f,0x10531c6485eb],[]),
(0x2780e06504c081685400c3c071801e,[0xa66a04a185e4,0x64415c63820d,0x60234c53c10b],[]),
(0x2780e06504c081285400c3c271801e,[0x226a4aa581ec,0x228158b301af,0x64830ab301ae,0x22641ab324a0,0x83635c8598e0],[]),
(0x218690e7c0008066178c3b3018001e,[0x412b1c66a1e0,0x6532904839a0,0x83434c503947,0xce415e120043],[]),
(0x21e09837c000241b05c71a80a70201,[0xce2850f01c83,0x1c67940839041,0x16961c016c0aa,0xce28de111c80,0xce090ef19500,0x1e13b99032c85],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_55 : List (ℕ × List ℕ × List ℕ) := [
(0x21e0981f41002019856b4a80678200,[0x4148c106a885,0x2230c046ba05,0x16d4b06051507],[]),
(0x21e098374040201b05cb1a80c68201,[0x1a93958b12820,0x169634013c0aa,0x1e8304e503964,0xa7439a07ac46,0xa67090703da3,0x1ab61c28500a9],[]),
(0x21629837c040201b05cf0a80c68201,[0x1a90a8a35804c,0x16c49c2d82900,0xc8784e5239a0,0x16969d4c00605],[]),
(0x2168981f81002019856f0ac0678200,[0x10530cef6b960,0x412b8664b480,0x104a8415b88c,0x22339a520d20,0xc1bd4b23608,0x569967125e1],[0x2547588d061103701a12bc69c1415]),
(0x61809833c000c01b05cf0a90c68241,[0x81735e801983,0x817b1c8819a0],[]),
(0x218ce0c4c440818344cc0a031c05a9,[0x276a123581ec,0xc0711e262150,0x6778448039a9,0x67435e20b920,0x1a90296511023,0x1c03208c1416f,0x121035ea5c067,0xe31250f0382d,0x9095ea68e0b,0x627b8063a909],[0x2de069cc520c41729884c07902114]),
(0x218ce0c48440818344cc0a131c01a9,[0x1033844f6b8c0,0x1e3724c23a140,0x437212733da0,0xee43d6013123,0xd4906259d45,0x1e3329c20a120],[0x2de069cc520c415390c8247902034,0x3980818e50886452d0f6a47902114]),
(0x5231930021d4673090d842230d5020,[0xc75343072d00,0xa97900c08dcb,0xe682da00a1ca,0x854b82b63d40,0x103804077b522,0x6878409130f0,0x1e200c8583028,0x268096a41c80],[]),
(0x523193002154673090d842230d5021,[0x1640a92533dc0,0xca3b82b0408d,0x1257808b605c3,0xc782da00a1ca,0xca81c4d581c1,0xa9201e172c6c,0x1e908c8542d80,0xe008d5042da9],[]),
(0xc186e0040e0c106c168c3a301200f8,[0x22438c33818f,0x223b80b7b588,0x4172167181af],[0x40e8688c960dc0095e452c69c4225]),
(0x101e21f930dc321800053a33960000,[0x41418ed5b0a0,0xa62002272da3,0x834954e030cb,0xa60356271030],[0x142b781ae53109818e21907904015,0x142b781aa72190498e21907904025,0x142e6020a5a1ed498e21907904405,0x41ee6958b5250730c410105cc8430]),
(0x106621bd0a0c0e82180f4a80658220,[0x222b16600c8e,0x411adc930145,0x10769603601c6],[]),
(0x1186261e36108e1060054b809010f8,[0x226206752560,0x18d38c854a1e0,0x225a0673018e],[]),
(0x11b0268e3190e210600c6a601005a9,[0x1076082303564,0x1071ad820b480,0xec684432a009,0x1ea4920e034cc,0x107135601902c,0x1076146123560],[]),
(0x11b0268e3190e210e00c6a601001a9,[0xc0589c4195f0,0x10713164680a3,0x14f481d0634c4,0x202ad2e42a07,0x21c18d5a1e6,0x1660807043845],[]),
(0x105621bd0c041f80180f4a80658220,[0xa33090c59c01,0x22638a321920],[]),
(0x238f70387e38e0e0381c0000001df8,[0xc523d904a808,0x127401e5190c2,0x620b58e42809,0x18b02a051988e],[]),
(0x4cc188c22038043102c98e20ac5438,[0x231154e81d20,0x614ba050304a,0x1e75096618101],[]),
(0x4cc188c22078043102c98e208c5438,[0x201195e260109,0x20128983425e0],[]),
(0x4cc188c220b8043022892e208cd033,[0x24430cb28150,0x20560c89105a0,0x200431a50906f,0x1258100d08dcc],[]),
(0x4cc188c22078083022891e10cc5838,[0x6283d2c09540,0x20560488101a3,0x2036242013da5,0xa3809a0605c9],[]),
(0x4cc388ca2038102123092e008c5833,[0x81718ad0250a,0xc15a1c7029ac,0x1c1690e648145],[0x24c26848e3816f42a0c19476c2411]),
(0x4cc188c220b8103023092e2084d073,[0x1eb430e201861,0xe65810253dae,0x1ec5844040e0a,0x1a40c1c0418a9,0x8d041c129928,0x20560888181a9],[0x100a6bd03830ae305671246040c89,0x35cf5a13029862610270284384c81]),
(0x4cc1888a20b81030a3093e208c5038,[0x16710ccf02141,0x1a0440e129844],[]),
(0x4ca1884a20b848302188ce0205f046,[0x4c09149400b0,0x190121240046f,0x9048c4c0050d,0x1625198f09500],[]),
(0x4ca1884a20b848302188ce0225f006,[0xac128895840f,0x16a118af0b0e0],[]),
(0x4ca188e220b808302188ce0202e84d,[0x23824cd621c0,0x646c0a943980,0x1a30a12583886,0x77154b69844,0x30431a379920,0x6d80026221c9,0x1675184f71500,0x20863c61100c4],[0x3e0162cc7201a870d2a11478c0c14,0xa03418a7224205a9cc6bc6240c85]),
(0x4cc188322238203002d80512c75609,[0x183814820a540,0x4361530511a0,0x1687900c30527,0xc04adae408e4,0x70131a520029,0x1e101d882c16a,0x141280ef1b16e],[0x3d906a9c042c67324a40885a80b05,0x189538c5411a20bd6780c7240e05])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_56 : List (ℕ × List ℕ × List ℕ) := [
(0x4cc188322238203002d81502c75609,[0x13060d01101a4,0x1831153051020,0x628148c0254d,0x691359071020,0x1901a40121502,0x10b7902c38126,0x1eb41c0661141,0x65a1c77a9a4,0x1c0514c71ada2],[0x3d906a9c042c67324a40885a80b05,0x416e685073144c4bc035105f80d05]),
(0x4c4388c221380431215846032cd0a5,[0xca02c8e78827,0x4d03a093a086,0x12501070731a1,0x1c4024c22a9a1,0x1100358313d27,0x6c0050f2c169,0x16f00d4139988,0xa1031c45a923,0x470354683dc8,0x203030e84b5e5,0x1c0518a4585a7,0x1a2021c6810e9,0x460390723daa,0xe8040cf6ac43,0xef0186854162,0xe6029025b5ee,0x742da6789c3,0x1a2024e821a0e,0xf3a14b11990,0x20803da21a4ec,0x1830256143cb0,0x120230500b505,0x1300358321502,0x605a02c79527,0x140091e662c45,0x12500c8d63a01,0x12500c816b990,0x14602c4e090ef,0x2b0286c715e6],[0x588514cf4b48259e0303872801a1,0x21836802a22ce548a0e7986441454,0x280d1b2082bd243b8225986442454,0x20418386a5912f3b1a02986443054,0x3527830af2380a598620a04303414,0x34c5188ef711610260c5204303444,0x29d0089a8794eb4806c2186443450,0x661158b539a479d300a04304a0a,0x406f3398511161029a74a04248250,0x1c60634495954f441c12186448a0a,0x25ac00dc77910b50450298644c20a,0x2e0961c40091ae794c3520430c80a,0x1e02704092ad0450d8d798644ca02,0x242e1418723d4543403598644ca08]),
(0x4cc188c221780830033846130550a5,[0x10c1a5f058440,0x10f08cc760170,0x2016150303da4,0x704242c6bca0,0x10c825e310560,0x243b58532a08],[0x38cb4b0af12a0121da81805fc2881,0x14407a9c9330e40c10d58c5fce004]),
(0x4c8388c221380830231846030554ad,[0x1eb0a90760cc0,0x1eb404c71814c,0x12d2860371100,0xeb784ca181c8,0x1e818167804cc,0x271b5e872c05],[0x1c81580a6721ed60d305085a82c81]),
(0x4cc1885221380030a33846032550a5,[0x1250907073580,0x20968c4828181,0x124808ad005cc,0x256c0e01b9e9,0x1a548dc0090f0],[]),
(0x4c8588c221780830231842134cd821,[0x18178070520ab,0x16f1882c3a140,0x700b58803d25,0xa40414c68829,0x1eb40c0761841],[0x3870415e03892462d413346400c15]),
(0x4c8588c221780830033846134c5821,[0x10362c2f040e9,0x2030950c6bd20,0x30035e833064,0x2081840d624cf,0xeb0090f7186a],[0x3549190c802ce1839ec28856c0817,0x38ac7992a03562090f040c4d04807]),
(0x4f0382ca083808c20b034527120833,[0x1c809d6a6a440,0x872b1c103550,0x12858c2e029af,0x85098ed63a00,0x8d299c181d20,0x10b5092e0046f,0x10e51d2112da0,0x813b54073125,0x200288c3635e7,0x24599c9629a5,0x10e288275b543,0x1e05984c4aa03],[0x46253c8c6b910595270185e82411]),
(0x4e0582c2083808c20b034497520465,[0x30020871b1af,0x613cac4920b,0x1ca0208758829,0x1e058d8640a09,0xe401542831cd,0x10e0b5633812a,0x1010416f6a867,0xa03358418a09,0xe42b1b01002e,0x1eb0218a18829],[0x41ee6b16a4a0e6290620807942429,0x3d8d1056871d26190a08286742609,0x358e7a209314625116101c7483025]),
(0x4e0582c2007808c20b034497520465,[0x12332dae79500,0xad710663a600,0x207aa0858cec,0x203c14c691e8,0x87009a5541cc,0x16f00869620ca],[0x41ee6b16a4a0e6290620807942429,0x11e57098909c0b69870428688242a,0x358e7a209314625116101c7483025]),
(0x4e0582c2007808c20a23458752042d,[0xce0248269563,0x663cb059062,0x20435e982867,0x78048c4154d,0x1407b1015a4e2,0xe52087489ab,0x1803844a291f0],[0x41ee6b16a4a0e6290620047940113,0x11e57098909c0b698705206882132,0x25805b5c440605328e313c7788488]),
(0x4cc188c220238300a0c98c10cc54b1,[0x2d28d6e81140,0x1c06a88b484c2,0x1c05a8ad39126,0x6d7242550202,0xad23a090806b,0x100618a43c16f],[0x5883c04f5b4865240e1947242055,0x192c6914373d07104105942ac3015]),
(0x4cc188c22063830122898c2084d873,[0xc1011eb4a90c,0xb0035841a122,0x4301da5541cf,0x16a03dc20b4e6,0x18803c9039426,0xef0290613163,0x89031a50ba06,0x1cd028a959062,0x12d0106e828a1,0x47039eb1a145,0x65009303b1ae,0x2401a095b588,0x1e802d813c0c2,0x20c0212578c81,0x14e02c6d32447,0xcb01c28511ee,0x91c14d2b82c,0xa19d2e7b4c2,0x16013daa43827,0x406aa03595ee,0x85844f21e06,0x1804c0c1191e5,0xf0a14b8184c,0x100a5ec2206d,0xa7ac6209da6,0x444161619a5,0xd80c2929142,0xc063d2139148,0xa02351073049,0x1c02b4e248d64,0x63a1cb7a88c,0xe38cca12d25,0x604b985540ed,0x35092d7ba07,0x405b90753cad,0x1a013a0558c8a,0x16041c86785c2,0x9614c4185d0,0x2079a0c5212b,0x1811e86b169,0x1e0518670898b,0x10694241a502,0x8218ac5c0e1,0x802a50c740cd,0x733dca42c6c,0xe072ca230d0a,0xc32124384af,0x570c893b582],[0x2da983d07710661040c51476400da,0x410f5a5a411cc37002a6147640325,0x5883c04f5b486524032b8724049a,0x302231c837412d0214f59463c04d8,0x3569391d043c41199805147640874,0x30287b56714149218602b87240964,0x5821c1c621c084b5ea59463c0970,0x1c2d72cca13e05231234005fc0a0a,0x344c3914080ccf5850e49463c0b05,0x19018080a6bce32b12b2387240b24,0x31ed58064429223ba0131463c0b44,0x39af5202902c903304339463c0b60,0x4ed53c4e32c8c814694005fc10a4,0x220f21c4b6a5c030d41614764140b,0x9ac00e075116133dc849463c1483,0x1ca41adac024d0429e20b8724148a,0x3d8d2290b180ee4883031463c1492,0x35cf4ac0a0a0cc2406239463c1498,0x3d6d6203021d2a10cc50387242078,0x38cb3b42f228b0125881805fc2085,0x1d446b043581e68202971463c209a,0x2c60635ea39049441c609463c20b8,0x40023050f2a8676a5845b872420d8,0x282873dab326040098719463c20f0,0x1dc46a56f1c022430ca0147642168,0xdd0089874990023dab51463c2170,0x38e47c06d5a50c089460147642438,0x3870399216088f4016d51463c2458,0x19697ba01521a71006461463c248a,0x15ea09860809044b5676387242498,0x19cb7a8870b4492c10c1805fc2803,0x5485a4ce6bc02810ec19463c2858,0x28e41816d132087992171463c2864,0xd60510ec7b510124ce09463c2868,0x2027a8a6405a919c8c5b87242870,0x1a1730ca80c881256f39476428d0,0x2cc90a14f8384069c8361463c2924,0x3caa00a011992d410eb6387242960,0x2a036840c2392233d075947642b20,0x41436388d004cf488e85947643488,0x1c500a18d53cc4581251b87244305,0x18876083000da97290b79463c4324,0x416e6858253ce8199242805fc4510,0x1d2674062405e462c0a69463c4924,0x3c70710e90b5885a8403147644944,0x3e0e32568104ed50c0c21463c4a05,0x4662a9e24808882dac3b87244b04,0x25665110569dec1ba011005fc5030,0x901498f07b96c1a88d01463c5205,0x242d1c1e46394b381061147645301,0x284f0b4eb8398430ca84805fc8248,0x24e61050e1c18b7914069463c848a,0xdf04b42e3916a620023147648492,0x2e0e13d4d604663a0892805fc8540,0x41ee404465a5433b58021463c9083,0x2041839e93986a5b1a401463c9203,0x8f06bd4162160310a91b87249403,0x10c780c0c089ca6a56879463c940a,0xc26101257aa0b2218d3b87249482,0x52d239837c0e052cc81147649601,0x8874acc883daa03983094764c007,0x203131a431c2b539e941463cc203,0xdab390a94320603d41138724c205,0x110a7b5804adc71844681463cc301,0x240b6bdc82298608e0711463cc304,0x308e80d414b5e601c4b414764ca04,0x346b4b1072900f8182a138724d003,0x400321cc26b14e0ad2f41463cd005,0x118e0b53050c0779962414764d082,0x9201982a215707b1076b8724d201,0x208a02d2f6346171cc281463cd401,0x12b4288d73c23618f011463cd402])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_1_57 : List (ℕ × List ℕ × List ℕ) := [
(0x4cc388ca2023830122898c208c5833,[0x1c1599a450127,0x1c90a8ad01066,0x125690700818e,0x14b3882e019af,0xcb3840873c8a,0x1252359070061,0x1c15b4ca21d25,0x29714c72298d,0x102a062235ec,0x1e7008c81b16a,0xe60a14b039ec],[0x8874acc883daa039832847642051]),
(0x488d838020621b00a50f0c51041b89,[0xe6184438d25,0x12ae0d39948,0x140784905a5a3,0xb19d4113da8,0xa6031ae424f0,0x4303cec2390a,0xd02a12c0808d,0x184008c97c1c3,0x2004a8ad79824,0x1c200d243a98b],[0x3d8e484a25c1a81a8e4018794002d,0x302d740605bc472a124518674282c,0x38890b00a3ae062a04f68c6bc2864,0x9456b06e4bcf00996022061c2868,0x1dc48014d40dec4acc11146b42912]),
(0x488d0b8220231b00a50f0851049b81,[0x8d541c9780c1,0x2d53a0403ccb,0x123cd01b50a,0x2d239ea34160,0x124041ca309ac,0xd541614bca4,0xa6021b062427,0x620314f42c87,0x10061c4333d65],[0xdea011014b04d740ab31c5f8202d,0x1d887ba0952da2080a41986fc204d,0x30e84ad4f839a520c410186fc2069]),
(0x52c190c12132110c2878318c0a6c26,[0x224412f23005,0x223b08e4b40f,0x1ae3a844004a6,0x1020bc9061409,0x1220b1ae41c0f,0x41430854c1cf,0x413912f7310d,0x4909d0f7418d,0x413a48d641cf,0x12773041035e6],[]),
(0x5219930124324021a1582511a67484,[0x1470b570014ce,0x2070b56a014c2,0x1430916569d8e,0x836140a4b82f,0xf05a8060a1a5,0xc7801a25a1ca,0x1807a568194c4,0xc0121c93b590,0x1a27182701209,0x1aa0ba0722cc3,0x2a29c8e80dab,0xab50e0101dec,0x1657b20300548],[0xc266a20a79444038eb4b050c2605,0x3970010ca2bce868c414b050c2641,0x1903105c92bdab3c00453050c8219,0x408e3ac6979401119a853050c9209]),
(0x5219930124300d3021982511a57484,[0x8c08c4e78125,0xe58342a42c60,0x25029eb1b207,0x2419895bdd0,0x1a0724e622903,0x75357070503,0x832a9816bdc0],[0x15a8088807ae0c4b86651c4e40855,0x380b3406d6204f5148149c4e40c51,0x881415a3619cf5400b49c4e48219,0x40665b804784ac489a851c4e4c019]),
(0x5231930120f21130231844330a6c26,[0x223b51022c0a,0x4f0acac81008,0x417ac8c81408,0x2263d0b21e05,0x41821a77a88b,0x4b0c18f3950a,0x41230ea2b56f,0x2282daa414ef,0x223b570221ea],[]),
(0x5431861948348062428a31b31c1026,[0x415a08683007,0x415988c400b0,0x41619c059504,0x2282da041c86,0x1c56a84400583,0x20b32448784e0,0x22434d03acae,0x225a0863b0b0,0x2b119b061d04,0x2233a0862ce5,0x41340a4431ab],[]),
(0x4c19c180600630a63617003801968c,[0x226216a839e0,0x1c26016a68486,0x2a12d0f6006d,0x2a5bd8203503,0x14b1048f6006e,0x1c25b0800a8cd],[0x3990398622902a5a1ed4807902103]),
(0x4c19c18060c630a63617000801968c,[0x1020b13053cc0,0x22831e80254d,0xe0718642ad2d,0x10f110290406a,0x287a403128b0,0x9804e579862],[0x3990398622902a5a1ed4807902103,0x3980398622902a5a1ed4c0790e080]),
(0x4c19c18040c630a6361700082132c6,[0x1e20a54402d10,0xd0accc541c2,0x1647a8e3081c2,0xd06202203525],[]),
(0x4c19c18040c630a63617000821168c,[0x14b0886f6808c,0x18d104d0500ab,0x708da57c1c9,0x8119444bdd0,0x7484d0195af,0x834089289ec],[0x2900398622902e5b1ed824790e040,0x290031c432848b73d906a4790e080]),
(0x4c31c300018a628c1c160060c315a9,[0x2e4292501d6c,0xa93902e02166,0x2972d0519ded],[]),
(0x4c19c18040c932078e0337c7e18000,[0x22219e01ae05,0xc53ba0c201a3,0x645bdca100e1,0xc5111a00c1c3,0x64308e00b9e5,0x415bda920203,0x227ae09201a3,0x4148da57c0cb,0xa66c1cc100e1,0x83505c579ccb,0xa6604e36b890,0x833b9ea30165,0x6123ca71190b,0x2512e0d19904,0x6112cad79904,0x2322cae79902,0x412bdb021923,0xc51c1c709182],[0x41ee6b16a4a0e6290620807980095,0x39ac52d097c0e3104052185cc0b03,0x310e3adaf4c143114810185cc0b0c,0x218e6bceb4c14520c410185cc0b30]),
(0x66661e0f3330d806000000618001e,[0x415b0c5381c8,0x1424850033ce5,0xe302d248290c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g16_1_0 : OK 16 L17 (d16_1_0.map (fun x => x.1) ++ (d16_1_1.map (fun x => x.1) ++ (d16_1_2.map (fun x => x.1) ++ (d16_1_3.map (fun x => x.1) ++ (d16_1_4.map (fun x => x.1) ++ (d16_1_5.map (fun x => x.1) ++ (d16_1_6.map (fun x => x.1) ++ (d16_1_7.map (fun x => x.1) ++ (d16_1_8.map (fun x => x.1) ++ (d16_1_9.map (fun x => x.1))))))))))) :=
  ok_append (bat_ok (by decide) d16_1_0 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_1 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_2 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_3 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_4 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_5 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_6 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_7 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_8 (by decide +kernel))
    (bat_ok (by decide) d16_1_9 (by decide +kernel))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g16_1_1 : OK 16 L17 (d16_1_10.map (fun x => x.1) ++ (d16_1_11.map (fun x => x.1) ++ (d16_1_12.map (fun x => x.1) ++ (d16_1_13.map (fun x => x.1) ++ (d16_1_14.map (fun x => x.1) ++ (d16_1_15.map (fun x => x.1) ++ (d16_1_16.map (fun x => x.1) ++ (d16_1_17.map (fun x => x.1) ++ (d16_1_18.map (fun x => x.1) ++ (d16_1_19.map (fun x => x.1))))))))))) :=
  ok_append (bat_ok (by decide) d16_1_10 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_11 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_12 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_13 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_14 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_15 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_16 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_17 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_18 (by decide +kernel))
    (bat_ok (by decide) d16_1_19 (by decide +kernel))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g16_1_2 : OK 16 L17 (d16_1_20.map (fun x => x.1) ++ (d16_1_21.map (fun x => x.1) ++ (d16_1_22.map (fun x => x.1) ++ (d16_1_23.map (fun x => x.1) ++ (d16_1_24.map (fun x => x.1) ++ (d16_1_25.map (fun x => x.1) ++ (d16_1_26.map (fun x => x.1) ++ (d16_1_27.map (fun x => x.1) ++ (d16_1_28.map (fun x => x.1) ++ (d16_1_29.map (fun x => x.1))))))))))) :=
  ok_append (bat_ok (by decide) d16_1_20 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_21 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_22 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_23 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_24 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_25 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_26 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_27 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_28 (by decide +kernel))
    (bat_ok (by decide) d16_1_29 (by decide +kernel))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g16_1_3 : OK 16 L17 (d16_1_30.map (fun x => x.1) ++ (d16_1_31.map (fun x => x.1) ++ (d16_1_32.map (fun x => x.1) ++ (d16_1_33.map (fun x => x.1) ++ (d16_1_34.map (fun x => x.1) ++ (d16_1_35.map (fun x => x.1) ++ (d16_1_36.map (fun x => x.1) ++ (d16_1_37.map (fun x => x.1) ++ (d16_1_38.map (fun x => x.1) ++ (d16_1_39.map (fun x => x.1))))))))))) :=
  ok_append (bat_ok (by decide) d16_1_30 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_31 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_32 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_33 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_34 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_35 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_36 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_37 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_38 (by decide +kernel))
    (bat_ok (by decide) d16_1_39 (by decide +kernel))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g16_1_4 : OK 16 L17 (d16_1_40.map (fun x => x.1) ++ (d16_1_41.map (fun x => x.1) ++ (d16_1_42.map (fun x => x.1) ++ (d16_1_43.map (fun x => x.1) ++ (d16_1_44.map (fun x => x.1) ++ (d16_1_45.map (fun x => x.1) ++ (d16_1_46.map (fun x => x.1) ++ (d16_1_47.map (fun x => x.1) ++ (d16_1_48.map (fun x => x.1) ++ (d16_1_49.map (fun x => x.1))))))))))) :=
  ok_append (bat_ok (by decide) d16_1_40 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_41 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_42 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_43 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_44 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_45 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_46 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_47 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_48 (by decide +kernel))
    (bat_ok (by decide) d16_1_49 (by decide +kernel))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g16_1_5 : OK 16 L17 (d16_1_50.map (fun x => x.1) ++ (d16_1_51.map (fun x => x.1) ++ (d16_1_52.map (fun x => x.1) ++ (d16_1_53.map (fun x => x.1) ++ (d16_1_54.map (fun x => x.1) ++ (d16_1_55.map (fun x => x.1) ++ (d16_1_56.map (fun x => x.1) ++ (d16_1_57.map (fun x => x.1))))))))) :=
  ok_append (bat_ok (by decide) d16_1_50 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_51 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_52 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_53 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_54 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_55 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_1_56 (by decide +kernel))
    (bat_ok (by decide) d16_1_57 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c16_1 : OK 16 L17 ((d16_1_0.map (fun x => x.1) ++ (d16_1_1.map (fun x => x.1) ++ (d16_1_2.map (fun x => x.1) ++ (d16_1_3.map (fun x => x.1) ++ (d16_1_4.map (fun x => x.1) ++ (d16_1_5.map (fun x => x.1) ++ (d16_1_6.map (fun x => x.1) ++ (d16_1_7.map (fun x => x.1) ++ (d16_1_8.map (fun x => x.1) ++ (d16_1_9.map (fun x => x.1))))))))))) ++ ((d16_1_10.map (fun x => x.1) ++ (d16_1_11.map (fun x => x.1) ++ (d16_1_12.map (fun x => x.1) ++ (d16_1_13.map (fun x => x.1) ++ (d16_1_14.map (fun x => x.1) ++ (d16_1_15.map (fun x => x.1) ++ (d16_1_16.map (fun x => x.1) ++ (d16_1_17.map (fun x => x.1) ++ (d16_1_18.map (fun x => x.1) ++ (d16_1_19.map (fun x => x.1))))))))))) ++ ((d16_1_20.map (fun x => x.1) ++ (d16_1_21.map (fun x => x.1) ++ (d16_1_22.map (fun x => x.1) ++ (d16_1_23.map (fun x => x.1) ++ (d16_1_24.map (fun x => x.1) ++ (d16_1_25.map (fun x => x.1) ++ (d16_1_26.map (fun x => x.1) ++ (d16_1_27.map (fun x => x.1) ++ (d16_1_28.map (fun x => x.1) ++ (d16_1_29.map (fun x => x.1))))))))))) ++ ((d16_1_30.map (fun x => x.1) ++ (d16_1_31.map (fun x => x.1) ++ (d16_1_32.map (fun x => x.1) ++ (d16_1_33.map (fun x => x.1) ++ (d16_1_34.map (fun x => x.1) ++ (d16_1_35.map (fun x => x.1) ++ (d16_1_36.map (fun x => x.1) ++ (d16_1_37.map (fun x => x.1) ++ (d16_1_38.map (fun x => x.1) ++ (d16_1_39.map (fun x => x.1))))))))))) ++ ((d16_1_40.map (fun x => x.1) ++ (d16_1_41.map (fun x => x.1) ++ (d16_1_42.map (fun x => x.1) ++ (d16_1_43.map (fun x => x.1) ++ (d16_1_44.map (fun x => x.1) ++ (d16_1_45.map (fun x => x.1) ++ (d16_1_46.map (fun x => x.1) ++ (d16_1_47.map (fun x => x.1) ++ (d16_1_48.map (fun x => x.1) ++ (d16_1_49.map (fun x => x.1))))))))))) ++ (d16_1_50.map (fun x => x.1) ++ (d16_1_51.map (fun x => x.1) ++ (d16_1_52.map (fun x => x.1) ++ (d16_1_53.map (fun x => x.1) ++ (d16_1_54.map (fun x => x.1) ++ (d16_1_55.map (fun x => x.1) ++ (d16_1_56.map (fun x => x.1) ++ (d16_1_57.map (fun x => x.1)))))))))))))) :=
  (ok_append g16_1_0 (ok_append g16_1_1 (ok_append g16_1_2 (ok_append g16_1_3 (ok_append g16_1_4 g16_1_5)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1ff03fe0ff87fc7fcffbffff000000000,[0x109214c718402,0x8110d2751905],[0x41cc520c418c1ee6b16a48000001ff]),
(0x407fff0000001fc1fc3f8fe7f7ffe00000,[0x87808c5081e3,0x18e6a9714810f,0x12c5b9aa43e20],[]),
(0x9f80c00003f81fc1fc3f8fe7f7ffe00000,[0xa4888c708203,0x18d7ad0903a0a,0x67118b088404],[]),
(0x8f80e00003f81fc1fc3f8fe7f7ffe00000,[0x87314221c220,0x14c5a5ee401b0],[]),
(0xf8000f0003f81fc1fc3f8fe7f7ffe00000,[0xa4118e30c011,0x1af5300e5a608,0x16a681097b22e],[]),
(0xf000007e01fbf03f001f87e3f3f7ff8000,[0x1698310753e20,0x8530dcd88022,0xa413a261802d],[]),
(0xf8000f803e000fc0fc1f87e3f3f7ff8000,[0x851982203e30,0x12b6a9070322e,0x16a4ba28680ec],[]),
(0xfc00003e00f807cf81f07c01f1f3effc00,[0x85136235840c,0x149321f08b807,0x64614416ae20,0x1093aa0e03cd1],[]),
(0x98e04e01f80038007c0f83e1f1f3effc00,[0x65141c40c40f,0x648bc412ba00,0xed5a0cc0260a,0x10d61d4682d20,0xa41bdd180022],[]),
(0xc70041c040fc07fc007003e1f1f3effc00,[0x652358104051,0xa364022045a4,0xe85980e7aa29,0x14b3bc0972206],[]),
(0x9e0003c1cc0198007c0f83e1f1f3effc00,[0xa410e2e8040f,0x622422103dc5,0xea6980b425ec,0x452422f1802e,0x1ac3a80b32608],[]),
(0x8c60870080f76009800ac30061e2af5409,[0x506916c180c5,0x828386533620,0x828b4a303a08,0x14f3850971a20,0x1883244b53da7,0x12f3850a0322b,0x1e8524c78b160,0x446c065045cc,0x6d8140112e24,0xef4a9060ad80,0x1867a00b52447],[]),
(0x8d80840682a700ce002a4c01878a819cf8,[0x12242d417b060,0xc46c227615c0,0x2253d0903171,0x1b02acc401d83,0x18912c080aa0f,0x1d13a886015e3,0x868b8e50360f,0xe568c90019d1,0x1e862d4100924],[]),
(0xa460870080f2057181c0430061e2af5409,[0x448306503626,0x10a4ba2d38086,0x1901ac82094c0,0xe93296f0202e,0x12f72d4741820,0xce4a8483ac8f,0x12a7c5c809da0,0x448b46543200,0x10e7a48a599a7,0xe97b80b50506,0x16671c5078188],[]),
(0xb0608431e0004182153c5c106c130315a9,[0x1e43254501e22,0x857196d3812a,0x1c732a082002d,0x1e5544c409d20,0x16c804430262e,0x1226362b00c90,0x1824c22332d0d,0x2221bd6903088,0xea284ce0350f,0x4982ccd1808c],[]),
(0xb0608431e0004182153c58306e030315a9,[0x1ae2ace602a04,0xce3c0ad01168,0x1228918b78da0,0x14f29e2130104,0x20b130cd181c9,0x6c8216202621,0x1ea3950130224,0x2291ade560482,0x8b2a4cd03851,0x711250f5802c,0x8531dcd7ad40],[]),
(0xb0608431e00041821528dc106e030315a9,[0xce3c08d42980,0x169808236822c,0x20c13506481cb,0x1ea2982024507,0x82601316ade6,0x1ac589d0480c4,0x1473380823c2d],[]),
(0xb0608431e0004142193c58306e030315a9,[0x1904b44b00dc1,0xc52296e7b407,0xaf2293130027,0xc7720aa011f0,0x438a12c02e0f,0xa6235e75a80e,0x18b125d0881a3,0x183484508ad00,0xaa78487899a0,0xc42b5e75a80e],[]),
(0xb00384c1e0004502613190f1483c0c50f8,[0x147309cd7ac01,0x2244bd8502d06,0x417351050066,0xb148c8c02d0f,0x184595d048111,0x1904b48b015c3,0x22523d8902c68,0xed72c2650920,0xc75096e7b401],[]),
(0xb00384c1e00045026023d071483c0c50f8,[0x4178cc7429a0,0x18b83489714c0,0x2252240f6206b,0xb14b1e058d04,0xe2535e171860],[]),
(0x901c84c1e00044c20c2e519138cc01cc1e,[0x12259621031f0,0xce5362c38164,0x222a13002d8f,0x14433dc33b500,0x1690c0cc2c5a2,0x6473410320aa,0xc76a96e20223,0x415c22c48105,0xc71b9ea6922b,0x6a21c0f720cd],[]),
(0xb0608430630341a2150c50306e030315a9,[0x1e46a54513a20,0xe622dcd02a05,0xaa7848e034f1,0xee32a0868025,0x1236045102df0,0x16d308a481d20,0x1a521dee5a806,0x22f4902510d40,0x22f1902a120a9,0x1238b0015be02,0x14f7048503628],[]),
(0xbc008430630059870483303e0180cc45a9,[0xc21a5b08ac07,0x4d1adea30090,0x145231ee5b420,0x1c562901581e4,0x461c2276a40b,0x8f514117090d,0x8d5098b794ce,0x8d5140f609cb,0x20611dab18189,0x17b92854605],[]),
(0xbc0081307800d188942284c98314dc01a9,[0x16c225cd01608,0x1223a9b088183,0xaf7048803626,0x20a118e362420,0x147804430262b,0x10523d6e03031,0x1c86bd6503024,0x18d5c08972040,0xae620c4681eb,0x10e2bd8402da1],[]),
(0xbc00813078005148982304a91384dc01a9,[0x18e22cca68205,0x1278044302a2d,0x8e799a502182,0x22748443429e0,0x10d231e54b82b,0x1423c223724cb,0x1ab425cc39200,0x200605464b86d,0x1a861401725eb,0x7113d2702826,0x16c7355040124,0x1057b8206c584,0x887354b7b0e5],[]),
(0xc4603301108e6011810c430061e2af5409,[0x22368445011cc,0x7072c82015e1,0x20e2286500826,0x22d220620158a,0x1e662c0712608,0x1e85b00911da6,0x1c58848350a00,0x43680856460f,0x10f61809134eb,0xe6781098314b],[]),
(0x3f007e01f8003c03c07801e0f0f1e7bfc0,[0xc72c5687a810,0x440ba236c00c,0x1f18148230c27,0x1cd030645082b,0x10629e304bc0b,0xc83956a78131],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0xb0189802063301a099e05401e3531c0009,[0x1476a42803a30,0xa4130061c1eb,0x10e6860a024c7,0x651196c80024,0xa412ccc041e3],[]),
(0xbc00800619800f00f1e07800c0c679801e,[0x225b1ee2b406,0x1496a04e80407,0x462862a5a40c,0x18b3160408c02],[]),
(0x800fc020330660018c29b07130c3867000,[0xaf035c488869,0x2239509741e0,0x112b4eb7b949,0x106830e950a20,0x1064c60760940,0x645b1c0695ea,0x14c6a17000cd1,0x10c8a92d03e06],[]),
(0xb060910018c30622618350c60e002315a9,[0x1cd504434c1e0,0x4e1b50f500c9,0x1421a5116808e,0x1a1481c35a9f0,0x20e4b4020a8c3],[]),
(0xb060910218c30622618350c60e000315a9,[0xa432d0c01e30,0x149704430422d,0x6d4b802541e1,0x43729004be30],[]),
(0x801ec0426600f18a998344a183823c0009,[0x1024ac7002887,0xae219ac02c2f,0x18d72c31200e5,0x43440c4380aa,0x16c23510280ee,0xae6b1e1580c4,0x20238d680248a,0xeb8350960a25,0x18d5c4ae01027,0xeb4c60868980,0x3169c0963d4e,0x10b3898084489],[]),
(0x80633c01c30180c46c4c22898e006c5026,[0x414a88f0416c,0xc75b10d501c1,0x1f1025041acaa,0x8283cc148165,0x18d51d235c5c6,0x6e01e2c825a8,0x14c59e2d08066,0x22598a453e0c,0x821a2b73db0],[]),
(0x801ec0426600f18a9982c4c18383188009,[0x18428970334e0,0x1ab21dcc01630,0x10951c3118162,0x1431192801c2f,0x16c3c48d041c8,0xf0591036244d,0x19038964534a8,0x2210394f5a4cd,0x1ab011277460c,0x1ab642272b920],[]),
(0x801ec0426600f18a9982c4c183823c0009,[0x443150c78203,0xeb8b12d00608,0x14919de180222,0x1c56bd8402cc1,0x18b23510280ee,0xf0b4c588c89,0x2214bd6d51dc0,0x1e53102e101a3],[]),
(0x800f3c01c06180c58c682a0e08c06670c0,[0x646a14b73005,0x224bd8a38170,0x1c8814c718224,0x22f0250652ce5,0x1a41a9c56200b,0xd1039e84acec,0x229039e5628e6,0xae8212718224],[]),
(0x98600c31c0c19804184320c8698c0c45a9,[0x14c6902b31ca0,0x6f3882904226,0x856a14b0322e,0x1e98082331e20,0x16a2362560026,0xec025aa82cc1],[]),
(0x98600c31c0c198040c41a068398c0c50e6,[0x18b6906a01ca6,0x227c60901dc8,0x41711208c0c8,0x1f03802249903,0x16a6140469a23,0x14d58c8c018a7],[]),
(0xc0f01e6079bc0fc0c781e0cccc0003300,[0xe86988e88c05,0xa63c4494054e,0x220246c3116a,0x1c83b62619404,0x64600227ad10,0x149600227acd0,0x149100a65862c,0x1f00456a6b12e,0x67221817096d],[]),
(0xb01890421e03c028806314c052631c01a9,[0x4838d51680d0,0x1ab4940121df0,0x4e1be0d31c80,0x85029e64b990,0x8b4940d641ea,0x1698288503587],[]),
(0x98600c31c0c19804184320c8691c0c45a9,[0xcc525a722e00,0x18d0c14702cce,0x14b0bda7030d1,0xad2310e5002b,0xab245aa43020,0x16c6848a398a0,0x1e93806254226,0x2093806263dc6],[]),
(0x98600c31c0c19804184320a8698c0c45a9,[0xe65a84f6012d,0x121831e770d40,0x18d59caa31020,0xa45b408545cc,0x237a13001dd1,0x22870823215e0,0x2037882849dc6],[]),
(0xb018904018303182984a97cd8b80108009,[0x20741496ac65,0xf0008851b509,0xc2044a35110c],[]),
(0xb018804c6600f00a818c47005260d281a9,[0x18b145a33b820,0xad4be0401dc1,0x85424ca381f0,0x1700a1ac038e9,0x1ac70a00584e3],[]),
(0xb018804c6600f00a858c47006250d281a9,[0x16c7044383620,0x4b69c6c03a29,0xaa21a0801c2f,0xe942cb0011b1,0x892b550020ef,0x4e1b4cf5808c,0xa43a9a9341e8,0xe941162845a5,0x18e58c020b4d0,0xa98100a6a1e7,0x18b888201a1c7],[]),
(0x98600c31c0c19804144320a8698c0c45a9,[0x14761829681eb,0x6f0a13001c51,0x238212f01e2e,0x16d510e62804c,0x2033a122799c1,0x20203dc83b469,0x10e88c0111604],[]),
(0x980c0c07c019830540702a0e083181cf1e,[0x83335305bd80,0xf04b9e601105,0x225439e710121,0x14c58022234a3,0xc74c22e18104,0x10e034a234430,0x207798a8201c9,0x22f025062acea,0x1300148f718ec,0x1c8894c708202,0x226156a0362e,0xc0435eb8448e,0xa04b22a83c4e,0x111098ae788eb,0xf4922a31570,0x20e02125330ed,0x130790a331d80,0x1c888402395a6,0xc983dc720e20,0x1c6386038a5a8,0x1c93860329991,0x225409e101d4e,0x1e53a4311a150,0x1e8384c38c165,0xf02bdc8184c9,0x1103982e195af,0x2263a06f72561,0x13138ca13394f],[]),
(0xb018804a6600f00a818c47006260b301a9,[0x16c121b0038f1,0x1276ac9001501,0x627196c7b620,0x183119ae02c31,0x18b6b8e018602,0x6112287314f,0x1248140a6a1e7],[]),
(0xbc0080701e003182998c462062631881a9,[0x1a922d4e39600,0x1a472d49794e0,0x12451dcd89560,0x14d74089094e0,0x1c50b4cf4b08a,0x1442c5a9038e6,0xa47192a7b620],[]),
(0xbc0080701e0030c28d8c468032331a00e6,[0x1ae1a59050165,0x12a1a1b08b8e0,0xcf89065101c1,0x12d8296770083,0x1c56bd43224c0],[]),
(0x98600c31c0899804184320c8698c0c45a9,[0x16a311ac79ca0,0x1ac229c53002b,0x16d5048c018a7,0x13038d81101c6,0x628212f71e20,0xc7489807aa03,0x407c088345c9,0x20278c09419c7],[]),
(0xbc0080701e003182998c462062531881a9,[0xeb809a94008c,0x624196c01df1,0xae6a9e1480c4,0x1271209158150,0xe9409518008b,0x6c40806805e7,0x6261cc05be28,0x1678344962083,0x1c56a9e14b0c4,0x8a2c5a9038e6],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_2 : List (ℕ × List ℕ × List ℕ) := [
(0xc4032230c42700c9808c1c1836030dd026,[0x225c08f014cc,0x854adcf68141,0x226ad0c20205,0xca71c1179190,0x2b4b40223d85,0x1888180708e22,0xf050cce63d0b,0x4122c0f29a09,0xea70cd003d91],[]),
(0xc460220cc40f18086083131e0110cc45a9,[0xe67ad23809a0,0x1221b8cf02c91,0x205539812010f,0x1040460c498ae,0xc7181ab7a582,0x14e242202882f,0x1a74ac0612183],[]),
(0xc40c2206c487030980819c18c50067cf00,[0x415a54f181cd,0x834bd0658201,0x416a4b1581c3,0x838196f60128,0x417a54e1822b,0x147831c62be20,0xea831c62be2b,0x49234015be23],[]),
(0xc460220cc40f18086083123e0180cc45a9,[0x624b96f01d51,0xe67ad2280da0,0x20a231c55bc20,0x623b40933e2b,0x1010399089ca9,0xc76ac0c12209,0x8e542202890f],[]),
(0xbc0080681e0030c28c8a470072329c00f8,[0xf05b12d08142,0x14924228680ee,0xcf1c5c510081,0x1446b80c2c0c9,0x414456733060,0x85519ae8a5e8,0x14c821c40b4c7,0xeb800224b068,0x74c56353448],[]),
(0xbc00804e1e003502e181c46143807180f8,[0xe82422a2812c,0x18b241ee281a7,0xcf88c8508182,0x1a9538f010161,0x223300222bd28,0xeb44069281ac,0xeb1a5880960d,0x1a97402a588e0],[]),
(0xbc0080621e003142998c470052631c01a9,[0x1670a4686b200,0x6c0996801c4f,0xe80c5634b040,0x8e51446681e9,0x2b6350778d20,0x1030996c01c51],[]),
(0xe60000f0470241b9800c20c85e030315a9,[0x1227a87003584,0x1a18392f40ca0,0x1cb23ce551820,0x1226920f88d40,0x10c01c713082b],[]),
(0xe60000f0470241b9800c20a86e030315a9,[0x4d4c60303d04,0x14e23ce559820,0x2d8212303e2e,0x1221b4117b090,0x1a3125118002f,0x296960f88d40,0x203131e903428],[]),
(0xe60000f0460a41b9800c20c85e030315a9,[0x496c60303d84,0x16a7b8c5810e0,0xa459c0653e2e,0x1677214609580,0x49829af00c8c,0x1455bc0471d26,0x706a1220bd80,0x206c5c84c0e5],[]),
(0xe60003c0484a05be003002c0d161aaba01,[0x205131a353c20,0xc77b90b6a920,0x10b4a8e6039ec,0xe84994b8b9e0,0x706844503d84,0x1851422052023,0x10a7240b3bd86,0x1b10044429c66,0x12b720803058a],[]),
(0xe60000c6443a46380c302289483c0c50f8,[0x904bd8a68165,0xc773c2a68960,0x8969a0f01551,0x416214b881c3,0x6860a00895c1,0x1e651ca9711ab,0x14b380227998e,0x2238d6e01911,0x902bd006b169],[]),
(0xe60003c0484a05be003002a0e161aaba01,[0xe67b90a02d2d,0x70110ad63c20,0x1683240a3bd8e,0xa36883178190,0x14e4ac2039a08,0xc849d6e8a9e0,0x30010ac6a86e,0x440422d59c6c,0x1a31422478025,0x90035820ac6e,0x2032844d63c80],[]),
(0xe60000c6462245398001a3094e006c50f8,[0x8d8212573e20,0x142785c64ace0,0x413b8605c5aa,0xce080eb1290f,0x714b58510101,0x904a9af615c0,0x188010708aca6,0x716a50508182,0x223aa2030d2b],[]),
(0xe60003c0484a057e003002c0d161cb3601,[0x1067a9c702d25,0x1c74240b33c8a,0x2026b8af20d40,0x12859d817022a,0x1a229a0f00dd1,0x2032844d63c80,0x432b59178090,0x656845003d91],[]),
(0xe600033041c209b860c008c25464bc01a9,[0x12b53cae01028,0xf0129af60dc0,0x1a71220f00dd1,0x1b01bc01399c2],[]),
(0xe600033041c209b860c008c25454bc01a9,[0x1ee5c10a024e1,0x149591e82804e,0xa45a4064322a,0xed1460343c20,0xed80c0113a2f,0x6d0c5e704046,0x233b1b003cd1],[]),
(0xe0180f00610a097860c008c26454dc01a9,[0x1c87a88939560,0xa452c0973cc8,0x7011ccc7802d,0x894140b538cf,0x6d3845003cd1,0x1a21a4ef341d1,0x1a2018f08b869,0x1b1004463a468,0xe3831a20be20,0x1cf22602501a5],[]),
(0xe0030f0061220d380cc00b0345471180f8,[0x1c17890a82560,0x415a46673008,0x4b0b1ca32403,0x22d00c86424a7,0xa43c60d63cc0,0x6c342200ace2,0x10912c0a73e21,0x415a1837180a,0x1ee5240409da2],[]),
(0xe300108c22342611164c6009138c0c19a9,[0x20f6a4ca011c8,0xe16186e8a560,0x1046c60503d62,0xd0780a45356e,0x2054048f034cb],[]),
(0xe6000306413a0d380cc00a8385471180f8,[0x1c95a08f501a2,0x1a53c6041bcc0,0x18334605100e1,0x10a480227b86b,0xcc88c8510201,0xb038c8d03ccc,0x4140d6a03991,0x10e53c09089ab,0x86035904acb1,0x6c018f08a8a2],[]),
(0xe300108c223424509a4c60098314dc01a9,[0x18a305c3788e0,0x1af4243021540,0x4672d8322a20,0x6e1300732d2a,0x1f0220c02b82d],[]),
(0xe3001016225c1c102e38600b0649602f06,[0x440ad2e8b007,0x4122a2762c0e,0x1ed4247001945,0x820b0f14ac0a,0x20642da303ce5,0x110799c368165,0x2221d2a8b00b],[]),
(0xe003123024a49814633000698e006dd026,[0x227a48c538a0,0xcd500f013d01,0x1844940e13d01,0x6802d91734b0,0x22b02906490e3,0x2066a90778161],[]),
(0xe300104c223426109a4c60091384d881a9,[0x1cc30de11012a,0x1a88048503e29,0x1861854e889e0,0x20822da503c27,0x18e5192301c4f,0x8d43ce02c550,0x110281af0912b],[]),
(0xe300104c223426109a48e0098314dc01a9,[0x4660c917016a,0x14e618e30242f,0x1c33882b600ca,0x208694047a561,0x1f00a90d0152e],[]),
(0xe0c01260318402d4c2059810bc01662f06,[0x1c363d4801a09,0x1464146c03a27,0x222260f8b40b,0x440b5718240f,0xcc2ba2950067,0x412460d5bc09,0x2259600490f1,0x10c3b9af50065],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_3 : List (ℕ × List ℕ × List ℕ) := [
(0xe300100e227c1a101e34600a8708e01fc0,[0x1a82b20f01931,0x430a9676440e,0x43091895a807,0x1102ada603c8e,0x18a724af081a3,0x9159d06181a2,0x1b07a8c54a0e0,0x1a58290f01987],[]),
(0x4bc0c03ca10dc023020c00c15263d2e009,[0x85144ee6bc03,0x6e118b10102c,0x2b6a4d004505,0xea4918f5a040,0xa4144ee6bd63,0xa410cef6b931,0x2084a82b380cc,0x16a4c00d410c7,0x432022d714cf],[]),
(0x4bc0c03ca10dc023020c00c15262b36009,[0x1c21b08f31500,0x127628304016f,0x20a598e80258d,0x1e8508e4025cc,0xa3139b178024,0x10f6392712880,0x22d28443010cb],[]),
(0x4bc0c03ca10dc023020c00c15253d36009,[0x826a465545e0,0x85708ef18131,0x20861cc14816a,0xad22c7100829,0x1505992801d8d,0x14961c4f80088,0x1a58920b10523,0x432440e6bcc5,0x1883c1c14bcca,0x2232844e010cd,0x10a4b17001ccf,0x62718b1011ac,0x1b128443010cb],[]),
(0x4bc0c078a01dc0230218018152a2b5048c,[0xa370491019a7,0x10a608f022560,0x16a4093001da6,0x1a5184d101169,0xc42c50e1bc4d,0x127531701a02f,0x10f530c4381c9,0x1e43206e51582,0x18e01c88189e1,0x226208ad00d6e,0x209585076a980,0x18f3b94802483,0x1ee20d0c280e6,0xd1688a458dc0],[]),
(0x4bc0c062a015c00306188183c2a795008e,[0xe95a0a1801ea,0x6e2158f300f1,0x1506244d38168,0x2267144118164,0x1278206c501eb,0x10a58527141e0,0xc42b9b100c4f,0x91688a680dc0,0x1e70a5c550068,0xd12144d1816e,0x642b4117ba06],[0x8c1ee6b16a4a0e629062080005a0c0]),
(0x4991c08a9104e02062307021846c0c19a9,[0x1a75187100961,0x1ec2b90402441,0x1421a22d01e0c,0x1282860c0114f,0x17171867009a4,0x167139b120ccf],[]),
(0x43c18072a015c06302188183c2a7950086,[0xec4c1e8029c3,0xe90ad0a03e05,0x1a62144188163,0x1883b9507a440,0x14b8244d38028,0xc51bda474427,0x862be23035c1,0xa61b5e48b820,0xa6181b17116f,0x6e8b0c4815e0,0x14b4092101db0],[]),
(0x5246c930490e485261236429846c2c19a9,[0x20d5184748c01,0x1c85946f88804,0x20132a296b007,0x8b43d8574402,0x1cb40a2479403,0x29334ac8440a,0x22c4850531170,0x20d0a4ea60c46,0x6279d0b6b80a,0x1cb4146f208f1,0xc9604856c410,0x12c89026441a5,0x6753c2d1400e,0x1eb708a438103,0x1912a56809006],[]),
(0x503cc780601f00cf001e6600c0c679801e,[0x1e62914e6a403,0x12a8a04c3840e,0xa66905078403,0x4162d518240d,0x1e3239a6380a8,0x107744604916a,0x500b56c34405,0xa66bc4020543,0x1498b1070b802],[]),
(0x481ea7812100c620795018c052623c0409,[0xe97850d62a20,0x82320a3541e0,0x20c195c120162,0x85328625c1e0,0x623389001588,0xac1849078960,0x622310f298f0,0x1858100b10523],[]),
(0x5330d980007ccc330019866c3c31863300,[0x838898e0ac10,0x1aa4989078c05,0x4183483345c5,0x1c83c5ec0ac02,0xad341ea10121,0x1c7445ec08162,0x1496c0a623c03,0x510ba0440c07],[]),
(0x481ea7812100c620555018c062631c0409,[0x43230d0781c5,0x14d8a4cb38088,0x1074bc0d54441,0xac22c7048820,0x1901848570960,0x1e14b10702865,0x43230d0015cf],[]),
(0x481ea7812100c620555018c062623c0409,[0x6f61c8201501,0x1a83894f72480,0x12a3bc016c4a8,0x46191c8801a5,0x19028c0122dc2,0x432bcc40410c],[]),
(0x48cca6612018f0233198078050a231048c,[0x1e820d4660127,0x12f29cca03503,0x4e0b411640cb,0x20c42c6701022,0x1b12854971960,0x1ea4950768086,0xcf28d4923500,0x10f198e403149,0x14f29cc903504,0x1627341164141,0x2e141b1580ac,0xca8a488689e5,0xc500d49245ee,0xa9018e3505f1,0xb1484cd1a9c7,0x672020c2a02f,0x2041b0ce39448,0xc4020a3539e2,0x6821ccf60130],[]),
(0x481ea7812108c620555018c062631c0009,[0x1496ad1101c24,0x62638b0390c0,0xa3130d078024,0x12a46c540eb,0xe84c40d0bdca,0x8580062599ec,0x1493bc0d44481],[]),
(0x48cca6612018f02330888780d0a6110484,[0x10762c700102a,0x64618ef020ae,0x162705908810d,0x672150f0b120,0xa9518ef8806d,0x22d5b940124c1,0xa64b4608bdca,0x4062cce511a8],[]),
(0x4836a7812048c1a055441e030280c70601,[0x10d3b95102486,0x12a3b4314016f,0x1b152164381c9,0xc21bc802c1ac,0x10719642c44c],[]),
(0x4815a7812100c620795018c062623c0409,[0x203638a2010c1,0x14d386290216f,0x46191c828230,0x19028c0112dc4,0x1a93c42a03d68,0x8053cc82c449],[]),
(0x4836a7812048c180d5449e030290c70201,[0xac31c6f70920,0x245a9d11c100,0x4962de369540,0xaf49c6c408c0,0x183280504996f,0x2e8c10059ca4,0x915b94d80101,0x247197044460,0x1e9115a81a8ec,0x4c2c12333d60,0x626197078085],[]),
(0x4825a7812040c1a0d9441e030290c70241,[0x1822a60379960,0x22a4ad0d01c82,0xe8895a9729e0,0x27799a8029cc,0x1862b87038820,0x125788e01a22c],[]),
(0x4825a7812040c1a0d9441e030290a70241,[0x1e661c4500d01,0x20c19961101c5,0x2283b94d02485,0xed520208bdc9,0x6c2880983d66,0x1a7501110a5cf],[]),
(0x4025a7812040c1a0d9449e030290c70241,[0x1077b4c1481ca,0x6c2880983d66,0x2033118209560,0x19102ca981c4e,0x14d386280248f,0x185308e083a23],[]),
(0x4825a7832040c1a0d9441e030280c70241,[0x10789549035ee,0x1236082b2814f,0x1a8545e720520,0x18f2992300827,0xe8534014bdd1],[]),
(0x48cca6612018f00315888780c0a611048c,[0x293956a1a220,0x4b734310414c,0x867158d189e0,0x1e9515073006d,0x1620a9d1041a8,0xa951cc00b46f],[]),
(0x48cca6612018f00115988780c0a631008c,[0x2929e2a01963,0xa608d49745e0,0x12a0acd1015a7,0x1462b4310244f,0x1628050073151,0x1510aca9119a0,0xd10a9c2281a9,0x18821db078963],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_4 : List (ℕ × List ℕ × List ℕ) := [
(0x5a30898d0846019300e061045302341789,[0x18d7854501a03,0x1462b1d06808f,0x1071ad31789c0,0x1248a20e10143,0xe38a02b481e2,0x1e35882c401a7,0x6811d315900f,0x14d8192460045],[]),
(0x488da6432010f02331980780c0a61180c4,[0xe32150f83120,0x12a89da5599e0,0x1aa3442228169,0x10c3917078043,0xcd2a9d14804f],[]),
(0x4889a6432010f02331980780c0a61180c6,[0xe37958402209,0x2d329c24816f,0x1b151962281c9,0x643b0b0401cf,0x1414accd43c40,0x10c3917078043,0x2262b94d1a450,0x1a68a9c228029,0x204638e3020a2,0x4e5b401830d1],[]),
(0x4885a6432010f02331980780c0a61180cc,[0x14989da5019eb,0x12f328612810d,0x8381507731e0,0xcd8a9c228029,0x6861c2f80124,0x1e341126384ac,0x188391701804f,0x1265142f8b460,0x2262b94d22450,0xc96942f02871,0x8e800a38b0c2,0x1b13092a2156e,0x1414accd43c40],[]),
(0x5ac0883d090606101a80d4118062bf0409,[0x1a7505100312f,0x657902b1022c,0xa43247168960,0x223115cb30024,0x22b28443491c0,0x140339b043022,0x851ad82899e0],[]),
(0x5a30898d084601930280c5106c02341789,[0xca221ac741e0,0xe343e2b60820,0x1457858d39a00,0x4c191e869cc0,0x20d2a5460b080,0x683c58203c8b,0x62411ec01db1,0x14d6141079026,0x1c1024e582971],[]),
(0x5ac0883d090606101a8094138062bf0409,[0x62344a40316e,0x853245100d6d,0xea7850d5b200,0x11069cc9601ca,0x437900c2a8cb,0x827950c180cb,0x207535c14012c,0x851458303ccb,0x16388445711e0,0x1a7520300312f],[]),
(0x5ac0882b090606101a8094138063df0409,[0x627b08502cca,0x862b44c00e09,0x6b88485709e0,0x1a75402863d20,0x831196563e20,0x1a75200163d30,0x10d8254733020,0x443446503170,0xea839a85b022],[]),
(0x5a0c89e108163010c280c19c0300a5168d,[0x10c33c44381a5,0xef2b023301a8,0x82519ac0410e,0x7069029601ca,0x16539831781c8,0x8d1255003068,0x1436858f010b0,0x826b168824ca],[]),
(0x5a0c89e1081e3010c28140bc030185328c,[0x12e110300446b,0xa67a14c58027,0x18f68d07200aa,0x203235c96002a,0x1063857160045,0x14d6103078043],[]),
(0x5a0c89e1081e3010c281403c030185328e,[0x4e4ac31040c4,0xa77acc803223,0xc50a90c71de0,0x1ec68d07200aa,0xc56200f3a961,0x1053ad86885e0,0x2282a2e024cd],[]),
(0x5a0c89e1081e3010c28140bc030185168c,[0x12e110305c460,0x18f3148a38068,0x23539b003125,0x107595313002f,0xe5345885bc20,0x14c68c01240af,0x1228122e0056d],[]),
(0x5a0c89e1081e3010c28140bc0300a5168c,[0xac3bc2330148,0x30539a313120,0x1e8399ac2808b,0x6d510300312f,0x2011a92e6004d,0xe53322042c2f,0x1b00a54313080,0x498ac2e24008],[]),
(0x468cb2610217800230262605145e00168d,[0x10f5b08a00d21,0x8a7a56800c46,0xad604d1024ef,0x2262a4ee6804c,0x18a6a5623010f,0x68582047a9c1,0x12c3154d009f1,0x2035a00151dc4],[]),
(0x5a0c89e1001e3010c281403c031185328e,[0x107604a603e2d,0xc50a8ec021ee,0x1e32258d028eb,0x15069022601c3,0xeb424af89860,0x18a68c20240af,0xe62ad88005f1,0xd15a1c238025,0x1c20102a49a0b],[]),
(0x5a0c89e1001e3010c28140bc0310a5328c,[0x1e369d4c010a9,0xa66050703e2a,0x906886a4b1c0,0xc54322702c2f,0x1836bc27200aa,0xc58850702d8e,0x6c534af090f0,0xa7445865bc20,0x22b308e871520,0x6c6bc2a040a4,0x143095ac741e0,0x168399208bc45],[]),
(0x5a0c89e1081e3010c28100bc130185328c,[0xc55b8f10202a,0x4e4ac31240c0,0x18d78d072002a,0x300086d8b12e,0x8d1a9306004f,0x1053c58603c2b],[]),
(0x5a0c89e1081e3010c281003c130185328e,[0xe8604c503e2d,0x2262ac2e40047,0x414a1d1040cd,0x1e56186a38168,0x1072ad86885e0,0xc57b0e802c2a,0xa659d4f40191,0x2006a5430b1c2,0x143231c07c0ad,0xd140562281c7],[]),
(0x5a0c89e1081e3000c681013c1301853286,[0x1662b91151c40,0x1063b165045e1,0x204535c260123,0x904886d0814e,0xeb434af49860,0x907086a481a1],[]),
(0x5a0c89e1081e3000c68100bc130185328c,[0x18538ccf02141,0xe85a4b10182d,0xd1088a801d6e,0xc55b91101c2a,0x22141922381c5,0x14403c4d64163],[]),
(0x5a0c88a308163010c281c19c0301a53684,[0xd1408ab01dd0,0xe543e2b0182c,0x8a1b9a103c50,0x1a3241ea48580,0xef2b023301a8,0x8d506021812f,0x1a4508707b121],[]),
(0x5a0c888308163010c281c19c0301a536c4,[0x6f69d4c090a0,0x1063b22502e0f,0x70539a403125,0x1717192200505,0x64839aa03029,0x202021c66aa29,0x1713a02928046],[]),
(0x468cb261021f80021426260704cc40168c,[0x2a5a04c80123,0x163440040bcea,0x477103004566,0x12d33c4c2c540,0x229139a60b0a0,0x148581ec20530],[]),
(0x4605b261024780021822a607046d201a71,[0xc9686247b1c0,0x10258d8f800aa,0x20243963028f1,0x8668629031c7,0x2292b98603488,0x7011d4b0202e,0xd169d242b1c0,0x1a921941601f1,0x4878d4b03205,0x6b1281041c2f],[]),
(0x5a09894308163010c281419c030185b2c6,[0x18538ccf82140,0x8a0898d73e00,0x1e83b16669420,0x2046a922601c3,0xcb2a1d178047,0x706a544031c7,0x22b408a601dc9,0x1a381c8c4a9f1,0x490a1cb0122d,0x144682037b1c1,0x166408b109dc0,0x203515ac710e0,0xa743e2062c66,0x225b5ca41889,0x1c20992b0122a,0x1446b04078603,0x18f204aa68cc8],[]),
(0x520d898308163010c281c19c03018536c4,[0x143815ac711e0,0x1a179c8302928,0xa66450703d70,0x8a08c4e7820d,0x616a54403dc7,0xa63c40b43dcc,0x1206a20209227],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_5 : List (ℕ × List ℕ × List ℕ) := [
(0x520d894308163010c281c19c030185b2c4,[0xa76450683d60,0xc85bce50c580,0x9050c4e6812c,0x706a544031c7,0x10732c112b12f,0x70515ac010ee,0xef2a06c581a6,0x906886a031c9],[]),
(0x520d892308163010c281c19c030185b684,[0x1430948f0358e,0x6d8254403027,0xe68b165021f0,0xa85be2609d80,0x905086d0312e,0x8168c49501cf,0x10532c0f3b031,0xc82ac113b04f,0x83839aa03029],[]),
(0x468cb261001f800230262447045e01168c,[0x14822d2f80183,0xad31d917a420,0x1826a42a88106,0x12613991034a4,0xc5881a9731e7,0x1ac33c402c549,0x4f4b1c85102d],[]),
(0x468cb261021f800230262447045c40168c,[0x18d4a8af01962,0x464b9b1030e4,0x278960e0086d,0x16381d01228a0,0x1ec2ad2d01948],[]),
(0x468cb261001f800214262447045e01168c,[0x1015087002dcc,0x6159d102a9c0,0x12d609e601491,0x1e96b08a28106,0xcd644054bce2,0xd14b5c5600e2,0x2030adc750088,0x6b81d04029e1],[]),
(0x468cb260001f804230262447045e01168c,[0x18d8a42230145,0x14882c4120183,0xc589d8d725e0,0x1af62cc5024ea,0x901a00e59c4a,0xa67b9a93b223,0x1e15954c3a1a3],[]),
(0x460da243021780023026a44704cc6032c4,[0x1a9128cc045e1,0x1685306f010b0,0x464b5c1600f1,0x466c427601c9,0x6b43d442c020,0x1e85306b010a9,0x18d488a603e2a],[]),
(0x92c0c24040f105507b6024118062b36009,[0x1c83292d03ce2,0x1c83a5af028c4,0x4b20d1088145,0x224115cc58123,0xcd7a4014298e],[]),
(0xc13070010461809a3222a60704cc40168d,[0x10a8048302e29,0x11150d84581c1,0x2389d4b72200,0x170228e2401e3],[]),
(0xd01847014031183181c040c18668ac45a9,[0x513298341dc0,0xcc11c9018171,0x8f42da502606,0x854b56f0220e,0xab7903048188,0x2235080e38586,0x1a87240a289e4,0x884b80d2bc4b,0xe688d6c50202],[]),
(0xd0184701403118318180c0c18668ac45a9,[0x623b151819c0,0x1e559030401a9,0x12d7a02a281c4,0x6a8882e381a6,0x882b58e78049,0x1868096418107,0x1e56c10402561,0x1a92a02e78144],[]),
(0x9211c240463131531b08a41c00631061a9,[0x683b03012c11,0x10312cd13b010,0xe28906c5a200,0x1af514c170124,0xad2292f83820,0x1113892c180cb],[]),
(0xd01847014031182982c043006668ac45a9,[0x466406724560,0x468ad8341e00,0x22c38443019ca,0x20b184c7689e0,0xa94354e79020,0x125229af72020],[]),
(0xc106700130402c18a228a0c46709c01789,[0x1650c22a3a0c0,0xd1510ab620e0,0x2b89d450220e,0x2265910a39580],[]),
(0xc106710113010611473030098780c315a9,[0x1ac1248f70103,0xd13b888515a0,0xc72460b28148,0xab804c70122f,0x12d1300e1a90f,0x227584850190a,0x18d138891bd00],[]),
(0xc106710113010601473030298780c315a9,[0x69785ac009d0,0xe62c60b20148,0x1a21ad8f0248a,0x12e605a340940,0x1226a9e33320e,0x1ac138801be29,0x626ad2a63a0f],[]),
(0xc04670411c01061247c008c3845c0c19a9,[0x18d13dc700cc4,0x1c268d2a60107,0x12822c5028151,0x2255902640189,0x8b49406845e8,0x16428229820cf],[]),
(0xc4c0704108c08188788aa3dc0202bc1809,[0x20220d09500e5,0x445460361520,0x1883bd6d138c0,0xa38048900a2a,0x1ae41ccb4b020,0x2251848a488c0,0x16f6354638028],[]),
(0xc04670411c01045663c008c3805c0899a9,[0x10b828a901221,0xe2541a3039e9,0x1cc69e2618082,0x12822c5028151,0x1ac1bdc7088c0,0x620360a720ec,0x1a33818f7082a,0xab49a04021f1],[]),
(0xc1147101101918011f01b08e06330c50f8,[0x1897b468281c4,0x8d5452e0158b,0xaa4c1a403963,0x10689dac081e2,0x4140cc774600,0x47341015c460,0x1ac499c479628,0x170308803bd41,0x223460b41d40],[]),
(0xc40647014304063019c04c01878a2315a9,[0x22621d0d2814c,0x481bc0b53889,0x2052358779820,0x187884c50120e,0x1231296e7a020,0x1600bdc32b110,0xc43c40d64105],[]),
(0xc43070050e00830b30c2b993002601968c,[0x1862b9ed3ac40,0xe48a9030260c,0xcc13dab238a0,0xe44c22800d46,0x1438048801e2f,0x1ab71822601e5,0x250360f48d6e],[]),
(0x8c30e0047800e30930460981170c40968d,[0x1095422359020,0x1cd13d668b0a0,0x1862acf06814e,0x2b641a54b900,0x103804892aa20,0x1c6134ef600ab,0x8a89d2312200,0x128805430122b,0x7123d2802827,0x2023116a7b127,0x1091855001171,0x144424cb1c051],[]),
(0x8c06e0107800ec0984580e006458a41a71,[0x228299af50089,0x1304284b30185,0x16c7104d08d20,0x18b1c1a203921,0xd12a8074bc28,0x10651491825e0,0x149340882c567,0x62734ef600ab,0x12a811065962c,0x1a21aca873d2c],[]),
(0x8c30e0107800e189144308c3061e041a71,[0x18b6992570204,0x22243d43024ed,0x624c22a2a0e0,0x10a8240b10483,0x7111d0a7a420],[]),
(0x8c30e0107800e189144308c3051e041631,[0xa66bd8e12ce0,0x109129b180083,0x1305098042cc3,0x10a8a40418562,0x143146083a420,0x1a65b804625e5],[]),
(0x8c30e0107800e189144308c3061c241a71,[0x18b219417020d,0x8e0bd8602db1,0x1028a5ed500a3,0x18b7142669200,0x10348811829e5],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_6 : List (ℕ × List ℕ × List ℕ) := [
(0x8c30e0107800e189144308a3070c241a71,[0x12a8844322200,0x1681354904085,0xc561dae02df0,0x628a00f51ca9,0x12a8082358228,0xce231e1580ed,0x1438850900a07,0x8b6b1093014e,0x1c601d6c0b4af,0x4a44223024eb,0x488152b1a9a0,0x22f00da839041],[]),
(0x8c30e0107800e189144308a3070a241631,[0x2295104808da0,0x1a43218b0392f,0x18672ce52020d,0x504006a5a4e6,0x1ab6180472505,0x22a1850938880],[]),
(0x8c30e0107800e189144308a3061e041a71,[0xab6b0493020e,0x6a804483a620,0x1114888d501e3,0x2221a00f51da9,0x18b3360570124,0x1488852320a00,0x148142235a420,0x701280741429,0x1c661da50ade0,0x111125ed1808a,0x6a884483a600],[]),
(0x8c30e0107800e189144308a3051e041631,[0x11150c81101e9,0xcd610ae02de9,0x14381d220a220,0x12d5900830a2c],[]),
(0x8c30e0107800e189144288c3061e041a71,[0x1488242b10083,0x1cd23d66030b1,0x14281d030262c,0x18b6992570204,0x501a4e550188,0xce5b424601e5,0x1111bd220a9a0,0xc561dae82de0,0x7150827481e8,0x624c22a2a0e0,0xce6bd642b020],[]),
(0x8c03e01078006509c04a0e007438641e38,[0x14982cc80148c,0x225320ef50069,0x884b4d1029eb,0x1cc58940690e1,0x411c1ab28187,0x2261dae82de0,0xb14180f50ce9,0x868b92a7a180,0x149830a62200b],[]),
(0x8c30e0107800a149184308a3061e041a71,[0x1a43382f6022b,0x22343d420a4ed,0x202195093a960,0x20351d220a0a0,0x916a42873d40],[]),
(0x8c30e0107800a149184288c3071e041a31,[0x4a4c223620e0,0x1cd618045a5e5,0x1c5634e0589e6,0xcd2b82f6008b,0x624460a024ef,0x1ae3008c2ad2f,0x9629a45ba30],[]),
(0x8c30e0107800a149184288c3061e041a71,[0x317a0e368144,0x18533a076804b,0xcd23d6e030a1,0x1ae6112059626,0x4351d308a0a0,0x1ae3156c79120],[]),
(0x8c30e01078002149184288c3171e041a31,[0x12a5c1cc41040,0xa65b030680ee,0x1c219d2a2c58f,0x1247456a0310d,0x1a459901701ec],[]),
(0x8c30e0107800a149144308c3061e041a71,[0x18659430680ee,0x711280743c29,0x222425ed501c3,0x1504242b10183,0x624c22a2a0e0,0xae6bd8612ce0,0xcc580ae0b4e4],[]),
(0x8c30e0107800a149144288c3071e041a31,[0xa65c1cc0b4e0,0x10a8844302604,0x1ae5a4ac21840,0x4a81d2362220,0x1ae3100f5962c,0x14381d2202221],[]),
(0x8c06e0127800ec09c0580a206468a41631,[0xa640950024ef,0x895218b881a6,0x1e18b8a72006d,0x1cd23d608b041,0x6c11dae82c20,0x1484956689200,0x1464240b2c091,0x1a17322403d23,0x1694280483586,0x436aca873e0c],[]),
(0x8c05e0107800ec0984580e006458c41a71,[0x14882cc909480,0x2254a04d301ea,0x18b7044303604,0xa689d0a0260f,0x1043052a7c560,0x6c141cb3b420,0x626bd8e2ace0,0x14649411810e8,0x1112b4c90288f,0x10452cc9045a1,0x111499a5201ea],[]),
(0x8c30e0047800e30124460982370c2132c6,[0x18609d6e008b0,0x148824ab181a4,0x914a022181ea,0xa671d6c0360f,0x1036bd312a880,0x224425e21802a,0x143024b089d04,0x18b7194513601],[]),
(0x8c30e0047800e30924460922270a212686,[0x1ab6192270105,0x20a20c27400a9,0x914a002185ea,0xe58182c1a9c0,0xc562cf07006d,0xe50a9f18386c],[]),
(0x8c30e0047800e30924450983061c2132c6,[0xad62c693010e,0x12812c8a6c600,0x15021d2302181,0x111134897a860,0x1c6588ad0b1e0,0x185341ab3b920,0x13040d652018a,0x8389d2a7a200,0x8848c51829e5,0x91508e1401e9],[0x8c1ee6b16a4a0e6290620800092b00]),
(0x8c30e0047800614930450981170e01168d,[0x22343d440a4e0,0xce6bd8502ce2,0x13040d612018a,0x233b22083d25,0xe01bd850c1d1,0x22451d03025ee,0x1444c603720e2,0x1112080f50da9],[]),
(0x8c21e0047800e30124460982370e0132c6,[0x1092283018171,0xa661dae82de0,0x16c7340230525,0xce0b1e7100ab,0x1438a4e021608,0x16c3284d83925,0xc5992d2a84e,0xe02c60a7b08e],[]),
(0x8c21e0047800e30924450983061e0132c6,[0x714a0ad201ea,0x1488242b18044,0x111135490106f,0xcc2ba076802b,0x91520e3101e9,0x128510021ae30,0x1c6605ab39440,0x16c2c1c64b420],[]),
(0xd0304e01260201710598018cc8a631328d,[0xaf4986d50201,0xa9728eb3002d,0x22861c4b181c4,0x20460c4f401a7,0xaf334304806a,0x1467144d581e9,0x14959801745e5,0xe38048c2a220,0x880358371e02,0x678850c49200],[]),
(0x8c21e0047800a24930450983061e0132c6,[0x2241bd483a440,0x1a65b802605e5,0x203524ec200a8,0x8a4a19088c22,0x98a8a313a08,0xcb4b60c1142e,0xe51b1ee844c0],[]),
(0xc4c04070503c81f3001c20fc0380e39df8,[0x620b55183009,0xc52350f53811,0xe872d2c2820f,0xa622e2a7b40e,0x1904804338548,0x418254363627],[]),
(0xc4604430483c41f1810c20f0780f039df8,[0x436c22908188,0x20c4802330907,0x22825a33222c,0xc53916f4a9c0,0x1ca5bca6410e0],[]),
(0xc4604430483c21f1810c10f07e03039df8,[0x438b58940600,0xe65bd9050104,0xa4745ea49da0,0x2264608199a9,0x4160e0942db1,0x438358900628],[]),
(0x878000f13300663860f000e07070e39df8,[0x628382c6be20,0x43646017b9a0,0xaa4900b31d88,0x22831a373e2a,0x1044954679d60,0x628b9ed0060c],[]),
(0xb30088301e0029b3011c04c062531881a9,[0x1871262800d70,0x14921dae0160b,0x1ae50485825e0,0x1883c22348022,0x8971da05944a,0x10c88c0112e07,0x628198869e20],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_7 : List (ℕ × List ℕ × List ℕ) := [
(0xb30088301e0029b3011c04c062523c01a9,[0x48898e323200,0x187142234a020,0x855356e325e0,0x22c384435a1e0,0x1c522daa7a420,0x14e2b56149c04,0xec1422340029,0x1824022381de9],[]),
(0xb30088301e0029b3011c04c052631881a9,[0x1a4519c5025e2,0x12a21dae59600,0x48818e353220,0x12b7314701101,0x43621f1800c7,0x8a49da05944e],[]),
(0xb30088301e0029b3011884c062523c01a9,[0x1ca58525011a7,0x438198869e20,0xec120091c171,0x1cb23149794e0,0xec121c98c163,0x481b0d138090,0xae5900f485aa],[]),
(0xb30088301e002993051884c062531c01a9,[0xe88242a1016c,0x1642ba2f50189,0x43818e86b220,0x1c45958f501a9,0x1cb2a8014bce4,0x1071422303029,0xae22c0a7a42d],[]),
(0xb0188e0006c029b3011c04cc6a501081a9,[0x1023c223230c0,0x12e22daa381e5,0x12a5bcae011b1,0x22c4044301deb,0x1cb4a98f20025,0x401b4f07b086],[]),
(0xb0188e0006c02973011c04cc6a501081a9,[0x1c92adaa011e7,0x1a5510264820e,0x22c42c4708d20,0x1c469450500e9,0x2234044c31de0],[]),
(0xb0118e0006c029b3011c04cc6a501081a9,[0x686422201cc1,0x14b73c8901621,0x1911250700d6f,0x1ae2a801241e9,0x16a4bcae89020,0x1a40414e324a2],[]),
(0xb1809c000f001da1800b0aa4e151c02601,[0x14d4056e2a5e0,0xf0124a620d00,0xc061d7142849,0x22401de262c61,0x1a400dcf82c22],[]),
(0xb0c08e0006c00d70615004c153e0d30009,[0x1805bcb14844e,0x6628810205b1,0x18b8952123ce0],[]),
(0x9e0003c1cc0198005c0782e0f171ebbe00,[0x6274224081e5,0x6279621011d0,0x4188dc52220f,0x4120e2e7a4b0,0x12c6a0e602d4e,0x1075980962a2d,0x22246037b8a7,0x6223dd1004b0,0xe64a16c029b1,0x417949088dc6],[]),
(0xb1809c000f001561800b0ec4d161c02601,[0x2461df14ac60,0xc052225708ec,0x1cd5a40453e08,0xe38148112626],[]),
(0xb1809c000cc017a0e0230aa7846c201809,[0x6221d10881a5,0x12b4388c500cd,0x14d5a1e270069,0xa78102618222,0x20520cc710028,0x6221d10015b1],[]),
(0xb1809c000cc017a0e0230aa7146c201809,[0x62811a838145,0x14d5a1e24806e,0xe58102618222,0xa31422741020,0x1ae4816a821e1],[]),
(0xb1809c000cc01560e0230bc7146c201809,[0x678048568a20,0x14b63d2e021b1,0x6229d10881a4,0xf028c01119a4,0x488348371540,0x1eb028d16858e],[]),
(0xd0184701230201b181c040c18668ac45a9,[0xd111d0a601c3,0x1861422700d64,0x10e2012d59546,0x706082f381a6,0x1ed400851260a,0x673299110030],[]),
(0xd0184701230201b18180c0c18668ac45a9,[0x1ed2c1040a440,0xcc3897088083,0x2275182e10163,0x854ade80358e,0xd150d003b982,0xe31015161830,0x1a97a02a281c4,0x1256902e4296f],[0x605cd8bc1020d493150712c0054980]),
(0xd00c0781218240f401604060c30679b31e,[0x834ace803dcc,0x10748e2b781c4,0xc11140c5460d,0xc58880c52e01,0xe81bdc04b544],[0x881817b56e820e62a9241880041055]),
(0xb03083806183832c0460282f00c0a5328d,[0x1838048a02e25,0x22a1bd8402c41,0xc53b42e02608,0x1c649448381a1,0x20b235821a8c0,0x14c1c60b09040,0xe90bcce89500,0x14458c51031f0,0x10e399ed28049],[]),
(0xb00683806033846c2060310c6302341789,[0x6d3882b4020e,0x1510b1e92808b,0x624b98438208,0x1c86986279c80,0x1021b96d49cc4,0x1c84804379da4,0xab0a9b0600d1],[]),
(0xb03083806183832c0860304610c12532c6,[0x18a1c22402c45,0x22a1bd8442c40,0xe54186d4816e,0x1a67143038168,0x151608644ade0,0x1c629e0d48028],[]),
(0xb03083806183832c0860206610c1a532c4,[0xa64396d48207,0x163510b0601b1,0x14c888644ae00,0x1ae31c012c1e8,0xe84bcae019b1,0x838054c02e2d],[]),
(0xb03083806183832c0820a06f00c0a5168c,[0x1a5740e602161,0x18b190b0880ca,0xe53352e58028,0x1511902f5804c,0x1848096a00e26,0x1c76850579920,0x1517886408189],[]),
(0xb801838061808a84f10621b810279580c4,[0xc41a83028051,0x22a29c83019eb,0x18e4056d49e00,0x223510ef28126,0x1468ac8500e02,0x1cc684e882d20,0xa62460a48d60,0x10e69c2f5812c,0x1ac4384158207,0x1cc59c054412d,0x832a931019f0,0x18e3ac056a608],[]),
(0xbc01838061808f0cc106604c00c2b5048d,[0x18e688e802d30,0x161395ac03a03,0x22432902281e3,0xe1625ae2ade0,0xed0bd8e1ad00,0xc41c22a59440,0x18e688e882d21,0xca208b180d20,0x22a31122281e3,0x151219e218125],[]),
(0xbc00838061800accc106604810c79580c6,[0x1cd38d8b0220f,0x228990903d84,0x18e395ab4a200,0x2062142b1818a,0x6532970891c0,0x227a00d89189,0xee5950c1b520,0x1cc395ab52209,0xee6ad4343cac,0x414a20c799b1,0x1070352f645cb,0x4f091318214d],[]),
(0xb80180e07800e309304509a0362e0036c4,[0x14980d6c200a8,0x1048bd2312820,0x811be083a440,0x1cd5b05028026,0x185329ab03927,0x1498ac8828e00,0x2014b48860c40,0x8880c41501e9,0x68490b1829e1,0x1a02b1ee4982b,0x838bd282a827,0x143224f1800a8,0x1c5618676a9eb,0x1ae030415be05],[]),
(0xac0180e07800e30934450982263e0032c4,[0x14389d0402425,0x1e611db1080ae,0x18b6c0ce49420,0x881c60a78520,0x1e2380ce885a4,0x1c20ade681da0],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_8 : List (ℕ × List ℕ × List ℕ) := [
(0xac0180e07800e30924450982263e0032c6,[0x22351509391a0,0x10a2243018171,0x1c662ce12804d,0x1cb69a0260025,0xcf3ba25081a2,0x69829ac400a4,0xcf11db1720a1,0x13050d6c201a8],[]),
(0xa80180e07800e309344509a2263e0032c4,[0x14381181400e9,0x1ab708a603230,0x1c661427681eb,0x7151007495e8,0xef090c203a23,0x1e7106240186e],[]),
(0xb80180e07800e309304509a1162e003685,[0x10a4ac9000c51,0x640bd283c220,0x1ae588a6031f0,0x1ac2a5cb09a00,0x224520e2481e3,0x1491c22861160,0x224429e2180e9,0x10a8092458e20,0x1c561da60ade0,0x834b22a0a0f0,0x2090a18d18164,0x1c62bd6d03047,0x1cd330402be0b,0x160345851352a],[]),
(0xb801821c6600aa0f011861206300c71741,[0xc58ad4712200,0x10a3c42928086,0x1c26bd832ad20,0x1e41b622024c1,0x20742c2c281c6,0xa74400b345ca,0x12323d81881c2,0xc82a81182c87,0x4478c0d89989],[]),
(0xb801821c6600aa0f011861206300c69b41,[0xa75c4c814140,0x6f23522045c1,0x6c7352158082,0xc83a8108ac25,0x124784430458a,0x1cd1880f604ab,0x107328112ad30,0xc53c40a441eb,0x4e6ac051bcec],[]),
(0xb801821c6600aa0f011861206300c69781,[0x18e11dab00e09,0x4f23523345c0,0x105540e60c560,0x15131c822bd28,0xe68ad0502a02,0x2283992a58085,0x6e6bd8202d21,0x1075c2250194c,0x644882c7a1b1,0xc82a8113ac90],[]),
(0x8306b8001e028380d87815230290c68241,[0x22e2bd0601c2b,0x246a9ec44460,0x495a8a760203,0x20531c6270128,0x10e2c22649c20,0x81799b11b100,0x625bd4c02485,0xe82c52e041a6],[]),
(0x8306b8001e028340d87815230290c70241,[0x1c78a16d30125,0x125808ee02163,0x818a18d03d46,0xe84c1aa2802e,0x4b1a5e5601ca,0x1c54ad0714220,0x6a1320458029,0x43524d0590ac,0xe88242a281ae,0x2d24548780ec,0xe82c52e341a0],[]),
(0xbc0080f07800e809185088c1851b0019a9,[0x8e61da502de2,0x4a4c583040e8,0x1e60b4e504488,0x1ab219c503029,0x8f3b8c5145a0,0x624b22a820e0,0x8579c0e33591,0x1e539801239b1],[]),
(0xbc0080f07800e809185088c1151b0019a9,[0x7143d420a4e0,0x1491a19088162,0x1cd58485031f0,0x1895408b101a3,0x624a9f1820ec],[]),
(0xbc0180f07800e809185008c1851b0019a9,[0x1ab225cc01606,0x1ab7408c09520,0x43429f1480f0,0x877944e30191,0x20a185280096c],[]),
(0xbc00809c78006a09c0540a20d468c01781,[0x22651d05025e2,0x10652e2981480,0x2054a80c405c6,0x18e58062834ea,0x1494157001991],[]),
(0xbc00809c78006a09c0540a20d458c01781,[0x2f8a06401da5,0x12a42e2601450,0x1c36882f600eb,0x1268a88240165,0x1cc6844382ce0,0x1e3391c1881a2,0xc5429f1480f0],[]),
(0xbc01809c7800ea09a0540e006458c01b41,[0x4c6946e4ace0,0x10450626025eb,0xca8952801207,0x1ae08d8b0404f,0xad039307a182,0x1cc1ac0111e0d],[]),
(0xb401809c7800ea09a0548e006458c01b41,[0x144406265a4e0,0x14621d310a0a0,0x6e6882f580ec,0x1498a18530204,0x18d5a5c200cb0,0x1821ae2069d2e,0x22f2184700ca8],[]),
(0xb801809c78006a09c0540e20d468a01b81,[0x18e129ab00e07,0x1e43985108d00,0x10982cca69620,0xa6520f1801e9,0x1e4120f168cc0,0x1a37082f5808c,0x18b6b93010143,0x12a42cb089980,0xb0525cc30028,0x43591cd031f1],[]),
(0xb801809c78006a09c0540e20d458c01b81,[0xef20443345c0,0x12a8acc801602,0x209429ab30185,0x18e1856d00a07,0xc5502088a427,0x1e70062470cc5,0x16c1392a68203,0x626b88f580ec,0xa0705503b10f,0xd12a02f49c8a],[]),
(0xb80880e07800e189184309c1151d001789,[0x2234082f480ea,0x1221922a820c0,0x1cc584c5834e0,0x12a8ac4800e06,0x4419d2a040cf,0x2b2b1007460d,0x18d59a0970085,0x12a1c22860964],[]),
(0xb80880e07800e189184289c3049d001781,[0x12a1422860d60,0xab336296010e,0x1c6690ac02cef,0xe60148c789d1,0x2d02dee810a8,0x1031460a7a420],[]),
(0xb80880e07800e189184289c1149d001781,[0x12a4097088183,0x1cc690a602cf0,0x22250cc7481e8,0x714082f480ea,0x12a8896618188,0x4a1a49088188,0x142610103a466],[0x8c046595834a9ed7008809c0085122]),
(0xb80880e07800e189144309c3049d001781,[0x1091422a00d6d,0x1c6610ad02de7,0x143146083a420,0x1488ac4908e00,0xc56b1ee580e9,0x1ab640a90190e,0x12b2a18d89a00],[]),
(0xb80880e07800e189144289c3069d001b41,[0x228504435a5e0,0x1ae610a682de0,0xce7b4e400585,0x1cc3116d39600,0x22240c0f494ea,0x1c66b1e4580e5,0x18d5c0ce01489],[]),
(0xb80880e07800e189144289c3049d001781,[0x148804435a620,0xab336297010c,0x1c66b1e4280eb,0x186734e42804b,0x18d324822820b,0x714044a7a4e0,0x18d5c0c90144e],[]),
(0xb80880e07800a149184309c3069d001b41,[0x128128b180163,0x1ac7116601430,0x1c6634e4281eb,0x1488a42b18202,0x6a1422802424,0x1cd330045be05],[]),
(0xb80880e07800a149184289c3069d001b41,[0x20b6a18903941,0x20a1310900d64,0x12b2a18d8ba00,0x22343d420a4e0,0xce610ad3ade0,0x1ac5c0ce01489,0x1ab6160903906],[]),
(0x820eb8001e03c180d83095030290a70241,[0x627916c31540,0x100396064b851,0xf1734a809920,0x12c5954288d00],[]),
(0xb80880e07800a149144309c3069d001b41,[0x1706242a7010d,0x1cc59a0d02485,0x1ae8116c024c2,0x71429e1480e2,0x1481a43089162],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_9 : List (ℕ × List ℕ × List ℕ) := [
(0x820db8001e03c180d87815030290a70241,[0x1c63a03088085,0x14c58da148082,0x435116c025f0,0xa67460801c4f,0xe82a5d1819a0,0x1835a9e110089,0xc88140271227,0xa83a4d08b840],[]),
(0xb80880e07800e189184289c0951d001781,[0x14942c5100cd0,0x16d2858e01a08,0xa661dae02dea,0x2234082f500e9,0x16d299117052c,0x18d740cb01524,0x1ae2858b01a0f,0x15142c4928cc0],[]),
(0xb80880e27800a149184289c3069d001b81,[0x257c5a838166,0x111504435a5e0,0xce634e4281eb,0x2024a9cc18088,0x1e7090a6045c3,0x1ab495cc440c0,0x1ab7160960106,0x14848d7110030,0x1c62b1e76c48b,0x1ae3116c0160f],[]),
(0xb80880e27800a149144309c3069d001b81,[0x22a404435a4e0,0x1cc690a682ce0,0x1e70c48330045,0x16d7160933100,0x1cc5c0cd01489,0x481a5e0845aa,0xe60b1e5245c0,0x1ae3116c0160f,0xc57458b7b427,0xe40b1e600dca],[]),
(0xb40280e27800e24930458983062e003286,[0x1e728c310188e,0x6a4b091820e0,0x1a6708ab0302f,0x1482060288169,0x10a4916180043,0x2094280b23583,0x1cc281ab39a03],[]),
(0xb00380e07800e309304589a1162e003684,[0xcc5c5c5534e0,0x8348628029f0,0x1012093078da0,0x18b6a4c583a20,0x1ae3098b79600,0x7121d2a7a180,0x1855c5c6034e9,0x208508640242b,0x223510074b1e8,0x148491601c450,0xa671d6c0362f,0x1862c4075b94d],[]),
(0xb00980e07800e189184289c3049d001781,[0x1a5584ce431e0,0x62429f1480f0,0xa65c5cc4b4e0,0x20a42c4900d81,0x1ae33d6503024,0x1cd5b03030085,0x13bd4371105],[]),
(0xb40880e07800e189184708a2849e001781,[0x148142235a420,0xac32e297014d,0x1ab3392c21600,0x1cc2856d01a07,0xa78bd81329c0,0x4952e2080cc8,0x1895a8c583620],[]),
(0xb40880e07800e189184708a2849a201781,[0x10250d7048091,0x1ae62c3030085,0x22351d020a5e0,0x488994978d60,0xae604cd3ade0,0xa48d9141430],[]),
(0xb40880e07800e189144708c2849e001781,[0xac8a8c938161,0x109129b088163,0x1cd3118b0160f,0xae61827581ed,0x1504ac680082c,0x481a48083daa,0x1855a8c90b620],[]),
(0xb40880e07800e189144708c2849a201781,[0x18a0960b88127,0xa70bd91728c0,0x1046be0012c66,0xe58982c7a9c0,0x7150807485e8],[]),
(0xb40880e07800e189144688c2849e001781,[0x110504435a480,0xa66b1ee480eb,0x7151d020a5e0,0x222524ec400c3,0x18b681258194e,0x7143d42024e1,0x12c6ac5030145],[]),
(0xb00980e07800e189184709c2851e001781,[0x16c325cd89600,0x6249228829e0,0x1ae33d6503024,0x484c483041ea,0x16c0a9b02b920,0x438a4e053c88],[]),
(0xb00980e07800e189184709c2851a201781,[0x18b0b55070125,0x12850971800c3,0x2e6bd8522ce0,0x143140e044429,0x5140ccf480ea,0x12219228828c0,0xa171d6c7b540,0x1e4384ce189a0],[]),
(0xb40880e078006149184708a2968e001b41,[0x1304354b08980,0x15148985180e8,0x4b8392a220a0,0x1ae3118b79600,0x20b4b44862880,0x1038880f50489,0xac32e2a71d2d,0x1e101d048b466,0x1646093b466],[]),
(0xb40880e07800a149144708c2869e001b41,[0x1706242a6810e,0x22a48985400e3,0x1cd640cb01489,0xe103d5133064,0x48182097a9b1,0x16e6992c240a0],[]),
(0xa0388e01860201909b1003085a631881a9,[0xe88b04302e0d,0x1cd494e402a01,0x628a00c3be0b],[]),
(0xa0388e01860201909a1083045a623c01a9,[0x8d5150e60209,0x16103ce91ba26,0xa44b40c53e0e,0xc3a20288c8d],[]),
(0xb40880e27800e149184688c2868e001b81,[0x1491219088163,0xe67ba2520580,0x1490ac6804605,0xa662cea7442d,0xc579dae08191,0x22a11d0362420,0x1ae590a6031f0],[]),
(0xb40880e27800e149144688c2868e001b81,[0x12a0ac6804605,0x6143d51024e4,0x5151d03025ec,0xe53303173d40,0x53456c0b52f,0x18b696093014e],[]),
(0xa0318e01860201909b10830c6a623c01a9,[0x12172caa035e7,0x623ae08030d1,0xaa0b9e64808d,0x892bdaa63a20,0x6742e0013031,0x1103b44c00c8e,0x1a9244aa038ec],[]),
(0xa40980e07800e189144708c2869e001b41,[0x22250ca7481e8,0x208504430248b,0x1cb61a012808d,0x1853456d03927,0x1c66bd8522ce0,0x1030044f54490],[]),
(0xa40980e07800e189144708c2849e001781,[0x1c561da602de1,0x43520f1801e9,0xc56bd8e8ace0,0x1cb640cd09480,0x16c285ae51a00],[]),
(0xa40c80e07800e0c91c45886286cc800fc0,[0xc77946e89180,0x6e21a0b3818f,0x4119c0a7c224,0x1288a9a510161,0x2095218b081a2,0x4182064501e9,0x224a0707a891,0x224a0f1829e4,0x1ac5a4c503a30,0x1a562e2970106,0x1a58980f4a1cc,0x1ab8118e424c0],[]),
(0xb0098700630305a85804f0060151caba01,[0xac8986b40a00,0x14f124b100d04,0x20b110a33b020,0x17018585008c4,0x1ea1880488525,0x622be0b53091,0x622a9707b091],[]),
(0x9302c030461128931382030d021034506d,[0x1ea7048d1a4c0,0x505a4ca381a8,0x1071156964060,0x1cf28da989140,0x14d23c064882e,0x22101deb7186c,0x163a0d89947,0x12f5380322cad,0xc08916f4054c],[]),
(0x9302c030461128931302830d0a9014d065,[0x267adaa01211,0x1c46942f62a20,0xca0b57078044,0x1ee53469200a1,0x188018e221611,0x24c0ac5350b,0xa70250c1c44e,0x18511c0869229,0x1e15106e3022d,0x1ee68c814aa25,0x88ad8719601],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_10 : List (ℕ × List ℕ × List ℕ) := [
(0x9302c030461128921782030d0a9014d065,[0x262454f60168,0x10c894c438440,0xc142c91031f0,0x186208286c600,0x1cf0106a2a431,0x184418a2881a1,0x30c60b7a8ee,0x47035102ad89,0x3133d84021cb,0x14b03e0618829,0xad01c8e4bd82,0x1621d131070,0x20b1a90009cc9,0x1a4009c553d86,0x1601bd1151cc9,0x13071c236296d],[]),
(0x9302c030461128921782830d0a8014d065,[0x1ea0912e00da6,0x12b1a8f078041,0x6e4bce50822a,0x2f5c523329c0,0x1a2028f033124,0x2b1c1ea024c8,0x1ee1a405545a1,0x14b80023125e6,0x1cf510616a620,0xae0107161ded,0x12e8342a38dec],[0x6c2220986a2140c7b9074ac0084512]),
(0x9302c030421928931382022d02103450ac,[0x12b4087021d40,0x163a0d89947,0x4c8350909c86],[]),
(0x38c0c380e18083081581682300c631328d,[0x16d808a6231c0,0x18e29d6d09900,0x8a1be1138048,0x1e74246a71020,0x17028dac01891,0x1c533429580ec,0x14478c1140a07,0xcb8098d895c0,0x1a67098b49600,0x10f51c09209c3],[]),
(0x38c0c380c18882483081782220c6113286,[0x1a62ac306004e,0x6f200e88a9cb,0x20060ccb53625],[]),
(0x38c0c380e18083003481f04210c611b2c4,[0xac59e0d0194e,0x1e44054311e20,0x1702b2233008d,0x1ac580ee31510,0xad598ee8012c,0x6479e204056a,0x1a53816c53a09,0x220450f4b886,0x1856a96783866],[]),
(0x38c0c380e0308c08a084f1005300c69b81,[0x18b11e0d70ca0,0xc5540ec8a160,0x10f5192438025,0x1e40a4d14014e,0xed7216c488a0,0x7012c916802c],[]),
(0x38c0c380e0308c08a084f1005300c69781,[0x20b684432b220,0x1a77216c488a0,0xd180144589e5,0x5060cc06aa2b,0x14f4192428227,0x16c11e0d70ca0,0x12100d0e23db1],[]),
(0x38c0c380e0308c08a084f1005300a71b81,[0x1a260d0e58130,0x2268148a581e1,0x18d588a01c10e,0xc18bd65040e4,0x1ea418042a627,0x1ae1858b008e9],[]),
(0x38c0c380e0308c08a080f1005300a71b89,[0xa679e2150168,0x1a37058b00a09,0x1ab83025100e3,0x1e6544e522020,0xca410af01e2c,0x10f51c89281c6,0x890222270d4f],[]),
(0x38c0c380e0308c08a084f1005300a71b41,[0x1ae59c4c00d01,0x2055c58203546,0x1e851c89301c5,0x1701c5820b4a0,0x14f418443a625,0xac52202381a6],[]),
(0x38c0c380e0308c08a084f1005300a71781,[0x170684432b220,0x1e83a4ca71480,0x2248082350126,0x406b12883943,0xe533d604302a],[]),
(0x38c0c380e0308c00a58471005300a71b41,[0x18b805a3009c6,0x1483952d3004f,0x2026946b0322a,0x6b6045073620,0x20b1b221100cd],[]),
(0x3803c206a420860860c26068418c0ddc20,[0x1032c42058930,0xee3256d0306f,0xf0345ab53060,0x20b3b22530c8d,0x902b22b020ca],[]),
(0x38c0c380a01883083081f80030c6183fc0,[0x283a48268c0e,0x83089703c408,0x413a12e1b404,0x20b032243086d,0x64641ea59e20],[]),
(0x38c0c380e0308c00a484f1005300a71b81,[0xa63bd6150228,0x10d3a9c92804c,0x70588316808c,0x43545b023169,0x1ac808aa58103,0x10f3a9c928086,0x1ac3940b53a08,0x21158cc11148d],[]),
(0x3e00c882c98023021425244704ce0030cc,[0x1634048f628e0,0x52416d89d83,0x40099113bd2e],[]),
(0x3818c2308130a80b0190e7006c00b301a9,[0x1c46144d3812f,0xef221cc51560,0x170145a303028,0x1cf3940122d2c,0x882b0c07a847,0x1e53900e4312a,0x1e74156c201ca],[]),
(0x3818c2308130a8090590e7006c00b301a9,[0x1ee3940122d2c,0x1cd13124180ab,0x853b94f62120,0x2026acc860223,0x18a8c980ca7,0x18b6c1c010ce8,0x10b61c500362f],[]),
(0x3818c2308128a80b0190e7006c00b301a9,[0xa43a9cf43120,0x1a37058b48a00,0xef42cac891c0,0x4d7018b20e09,0x7058831600cd,0x6d12cd06002e,0xef2810a6122e],[]),
(0x38c0c380a0288448a184f1006300c71781,[0x107734cc4bca0,0x1701b621600a2,0x14f4192438225,0x436ad2063a30,0x16c718623b600,0xe5434cc0bd60],[]),
(0x2618dc0002f4600178cc08a26454d04409,[0x1055102758209,0x124594c24020a,0x6e130a701026,0xe380445891c0,0x672894e20590,0xa41c1623b928,0x1af5990962a20,0x902a46201cc8,0x4381cd120185,0x14f5b10d0242e,0x1ed4c54802c26,0x1ed445690a8c0,0x1af5312b0a0c0],[]),
(0x2618dc0002f4600154cc08a26464d06009,[0x855b90a124e0,0x1096c54f02c30,0x16f5312d720c0,0xe102a08744ac,0x12f6c54832c20,0x6e130a731020,0xa780820221c3],[]),
(0x2618dc0002f4600154cc08a26464d04409,[0x1287856a034b1,0xe37080c20625,0x1c3130a701026,0x1ec028cd74561,0x1a60258b889f0,0xe51aa040890e,0xa85048902e07,0x42c162438c9],[]),
(0x2618dc0002f4600154cc08a26454d06009,[0x10551d240ae00,0x109534a402e0f,0xe37082c28224,0x226808234818d,0xa47080b3a923,0x8228d60825c7,0x1eb5312d720c0],[]),
(0x3980e40008a91800390b42b806092b3a01,[0x1c1029242b06d,0xec598907802d,0x622c5300208a,0x1af619c05a147,0x1231148e40030],[]),
(0x3980e40008691800590b42b806092b3a01,[0xae129237a020,0x2448dae83140,0x8070da953022],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_11 : List (ℕ × List ℕ × List ℕ) := [
(0x3980e4100cb11800590ac2d806090aba09,[0x4e490a30214c,0xcb3be116802c,0x1e76ad462022c,0x2848da082dc5,0xef2296d8b0c0,0x18d7a4cb71d04,0xeb780cc8b604],[]),
(0x3818e44002f16001191348c18557d00409,[0x16d4b0c4400af,0xe520d8e80022,0x10f4ad516802c,0xe51902e10190,0x8229a0071d23,0xe57100c10603,0x6229cce80144,0x1af62dc5484c8],[]),
(0x3838e44002f16001152344c18557d00409,[0x169641e803624,0xcd125c40158a,0xa37082720206,0xa780483589c0,0xc27340a28d24,0xcd73c8c0152a,0x433a8ae890c0,0x30596270206c,0xa413a0732c6d,0x1ac21969701e5],[]),
(0xec00018c0e0cc003181b05a352e6140201,[0xa371cc203e21,0x8e33c3010183,0x83145c603c28],[]),
(0xe0c00c60c1444c181a83111c0090a71781,[0x6b7a92270221,0x1862c50d51c80,0x1883c0cd71480,0x1253ada67a220,0x16a7844303a25,0x62545eb03924,0x1ac3a03030085],[]),
(0xe0c00c60c1444c181683111c0090c69781,[0x16a7844303a25,0x10c694803c026,0xc92ada78a040,0x1273090d59600,0x20861c2e691e0,0x2462a0e8a060],[]),
(0xe0c00c60c1444c181683111c0090a71781,[0x1e159c6e2aa00,0x18d410a681e20,0xcc2c50d51c80,0x1c30916a03c50,0x6013a2b7a550,0xc5680e98a16c,0x12743cc503570],[]),
(0xe180183013c4983060f04c180060a315a9,[0x1478982d28204,0x1b03092801dea,0x1617146c03e29],[]),
(0xe180180c53049830180c431801e2af5409,[0x1ee2406540820,0x18b3092801dd1,0x1512346530820,0x16c408e672620,0x1ee2844301170,0xe642da064229,0x20d3292722020,0x85139401c60f,0x407ac8371628],[0x72c0d0c191525073148313c004aa01,0x6862e5b20041d493148313c0055401]),
(0xe00c0cc0f00d048780a8301120c385540d,[0x1ab2154313020,0x14b60e21200ed,0xe833a2a4802f,0x14b6922c184c0,0x18d5048342e11,0x643d4e11c89],[]),
(0xe00c0cc0f005048780a9301110c2a6680d,[0x14c20d0e580cd,0x1ab2098a00e25,0xc77202953e20,0x1e941e02300ae,0x132de7638b1,0x6402e0553dac],[]),
(0xe00c0cc0f005048780a9301110c2a2e80d,[0x16c68543890c0,0x1cf3246138208,0x1e849e023008e,0x107498517014f,0x836416d028ae,0x16d1954403041,0x1835848d32a00,0x100788c783a24],[]),
(0xe00c0cc0f005048780a910312093866c06,[0x1f02a42219100,0xe64a1717814e,0x1832396a834c0,0x1c83bc0132a09,0x14c59883035d1,0x45885276adf0],[]),
(0xe00c0cc0f005048780a91031209384ec06,[0xa28ac2d38089,0x14c690015c5c3,0xe9418517016f,0x8c035d058c2a,0x301110f681c5],[]),
(0xe00c0cc0f0050487802990312093866c06,[0xe87182a78229,0xad22c221c220,0x1832396a834c0,0x418150f680e4,0x4129e0f89100,0x2051112f0806d,0x1067292763e20],[]),
(0xe00c0cc0e00d048780a9301110c382e80d,[0x109740ef09840,0x1a35958402a01,0x1636048d028a6,0x12f389c801a05,0x1c67a06a38189,0x17101d8628542,0xa08882d3ae09,0x6462e006b8aa],[]),
(0xe00c0cc0e00d048780a9301110c2a6680d,[0xe6720297822a,0x6d22e056002a,0x128788c703a30,0x128389cf01a11,0x10f3b84a48086,0x129c6b8b4c9,0x1ee410ca01c70,0x18b1b4c12022a,0x16a601a488c46],[]),
(0xe00c0cc0d00d048780a9303120c384ec06,[0x14c5c48d00c26,0x450a490035f1,0xb023c221b520,0xc87292763e20,0xe67b96340149,0x851416f0806d,0x128740ef01841,0x4523c305b527,0x8c539a30ae00,0x8d80c4560560],[]),
(0xe00c0cc0c00d048780a9303130c382e80c,[0x14c598838b5c0,0x128389cf01a11,0x646416d728a0,0x1ee320603aa09,0x1c64282c3806f,0xab135e489c60,0xa23ac11225af],[0x83dcd221493158b0c44700c0084134]),
(0xe0c00c62c18440d83284905c030185b286,[0x226508a102dac,0xc55ba2a00587,0x1e359c8e4aa00,0x1a861c5030125,0x8a7ac411822e,0x1458b166185c0,0x1076c0ac019c9,0x1c37a8e02418b,0x2260b54502d82],[]),
(0xe00c0cc0c00d048780a9303130c342f00c,[0x1880ba2680143,0x646396a835e0,0xeb13e2628144,0x6c70480429b0,0xef018a271128],[]),
(0xe00c0cc2f00504818429b01120d3a66804,[0xe60ba2a02d0f,0x16a899ac38061,0x458a42702ded,0x836c14c02dc5,0x109740ef61840,0x455b4f120520,0x836396a83420,0x1c601c6a4302f,0x12f41e02700a6],[]),
(0xe00c0cc2f00504818429b01120d3667004,[0xe1598a2545e0,0xa28b42b01c89,0x10e7c0c919d80,0x1ac50c085c604,0x2259c85881e6,0xca3c5c80818b,0xd159d8a10101,0x12871d807c226,0x646416d028ae],[]),
(0xe0c00c60c14442581a83111c0300a71781,[0x4f7416342920,0x16a119ee00cb1,0xac31e2d4002e,0x625a5cf02a11,0x13ada97c225,0x18d410a601e30,0x820255141870,0x10c381a671490],[]),
(0xe0c00c60c14442581a82911c0300a71b41,[0x1883c0cd71480,0xc5601c78a16d,0x6b7844a4ba20,0x45531ee8ad00,0x22100da45992a,0x82046095206c],[]),
(0xe0c00c60c14442581a82911c0300a71781,[0xee2bd8801a0b,0x1886c0c7215c0,0xca888ab601c4,0x16f185ca488a0,0x40831ee40d44,0x16a7146f00826],[]),
(0xe0c00c62c14442581a82911c0300c69b81,[0xd150584581a5,0x1627a54303a27,0xa73216e601ed,0x10d61c9028126,0x1eb5044303925,0xa66b17138548,0xe86c0ac499c0,0xee640a8019e2,0x6a145eb03824,0x2a598602bc91,0xc541c206356e],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_12 : List (ℕ × List ℕ × List ℕ) := [
(0xe0c00c62c14442581a82911c0300a71b81,[0x10c3c0cd0148e,0x6b7a5420ba20,0x1513116161460,0xa6381ac7222b,0x18d410a601e30,0x163145ea4b820,0xa63b56103a28,0x6253e205912e,0x14b7b825100c3],[]),
(0xf8000c0c01b04a5906e005130066b70201,[0xa3608267022d,0x298948658207],[]),
(0xf8000c1a01e048db02c0845300c79580c4,[0x6b890e5081ca,0x18e29c8383540,0x10f504eb13920,0x312096a00d06,0x1a6610021c025,0x16321551004ee,0x1683c5ea4b820,0x22a0a06b110e0,0x10b504ef8b924,0x1678a009195ea,0x1e85b9203860a,0x41036247a8c9,0x64584ad538d1],[]),
(0xf8000f000c305148a23801a4628e041781,[0xaf6ae07704c0,0x236b01049c88,0x486b00e1ac89],[]),
(0xf8000f00046853088e380164c31e01b284,[0x4a63c2e020c9,0x1e5734cb828e0,0x69445a4030eb,0xc5545eb0b8e0,0x1a321d0983160,0x1020c58a03924,0xaf31dcb829a0,0x1e55b4ce3aa00,0x1236a0eb60224,0x16d024af438e3,0x1841a20168049,0x4102a0e430d1],[0x140ec1962e7b481501065a4008412a]),
(0xf8000f000c285188a63801a4628e049b81,[0x1ca7998458025,0x10c48d4168082,0xcf2c14e02c87,0x1024c5830348b,0x1821b490481e8,0x1e5734cb028f0,0xa6545eb0b8e0,0x4968d6760228,0x2440dcc02a11],[]),
(0xf8000c6000a8438a26e001b06306d70601,[0x462ad8d00df1,0x1ca395eb020c1,0x1a21c0cc015e9,0x1e75b50e4aa00,0x4c19a04281ed,0xcd2b16e101e3,0x167445ca4bca0,0x204480617a182],[]),
(0xf8000f0005305188e22884c4631b1001a9,[0x8b2c5ea3b920,0x16e53c202a1a4,0x8a7316f01526,0x255016f8b8e6],[]),
(0xf8000f0005305188e22884c4531b1001a9,[0x1ee584856aa00,0x1021c58933540,0x4369d0983220,0x8b79d454ba20,0x4c434c04aa03,0x122436201a8ec,0x1e57048b828e0,0x1006a42b63a22],[]),
(0xf8000f0005305188e02884a4638b1001a9,[0x18b4a9a8789c0,0x1c57a8205c0c4,0x40246065b067],[]),
(0xf8000d8005304988e28884d05c031881a9,[0x1cb7b54709100,0x48618e353620,0x436c10c49cc0,0x1023c583034ca,0x1c403d6a61cb0],[]),
(0xf8000d8005304948e28c04d06c031881a9,[0x1677208a03e2d,0x1c479e005144b,0x62634d038128,0x14b23a2778105,0x1657848a4ba20,0x1655048f8b920,0xd04882301584],[]),
(0xf8000d8005304948e28c04d06c023c01a9,[0xed4316e101e3,0x18d140e30202e,0x8a2c5cb03d06,0x857a54b03a30,0x1ac38de140202,0x1cf014ea23170,0x1e159c0d52585,0x626a1203c22c],[]),
(0xf8000d8005304948e28c04b06c023c01a9,[0x18d38de140202,0xa452cd17812e,0xa47a54b83a20,0x167728487b620,0xe81316e68143,0x14b221ee894e0,0x1cc6bd0780940,0x1076094e1816d,0x20341451c5e9,0x10b3a84e8b480],[]),
(0xf8000d8005304948e28884d06c023c01a9,[0x1c76a1eb1014c,0x18e6c10279c80,0x121019f08b4a3,0x483b223680ce,0x16a7848503a27,0x18e41c8a101ed,0x10768d6203a2c,0x102190ec335d1,0x1076b16e10143],[]),
(0xf8000d8005304948c68c04d06c023c01a9,[0x16a794e170224,0x1023b223700cd,0x626c10c49cc0,0x1eb225456b820,0x14e79c8b61500,0x834b6228190f,0x153cc564607,0x2026806c238c9],[]),
(0xbc00878001f03182998c462062531c0009,[0xa41193180143,0xe84bc0b50991,0x1cd22d49815e0,0x141045c5434c7,0xc21910083225],[0x49880784e81aa2b695cc1400081055]),
(0xbc00807c1e003182998c462062531c0009,[0xa44c5ca134c0,0x1ae22d4979600,0x1071258b00e11,0x1e68882321580,0x120589a43b8a8,0x208986f51588],[]),
(0xbc00807c1e003182998c46206253188009,[0x2260a86503c88,0x267ba2560d40,0x16743130101a3,0x475a0891822c,0x1cd2a42053e04],[]),
(0xbc00807e1e0014c28c8e45813233960000,[0x83519ae025f1,0x22595077b220,0x64799ae08151,0x418a1e639180,0x832bd2d301d1,0x1807296d33ce8,0x2093ad486c5c5],[]),
(0xd0c0420230910b10b3e00022d1a54e4045,[0x66091317816c,0xed73d480a600,0x1ae404a07a987,0x1cd384407a988,0x1030c4b79ca4],[]),
(0xf80000f80c5053188a30b194530e0100cc,[0x1462c5cb03c44,0x6521d8d881e6,0x1ca5960078986,0x1a3611e5438e9,0x2e02db0321e2],[]),
(0xd0304480380123113398004854ce01168d,[0x30795030316d,0x8c40c11788f0,0x6c43e21800e4,0x18880c4478221],[]),
(0x3cc0e0606600830425052192182611b2c6,[0xac3a5ae1acc0,0x16869c4a7020c,0x1cc325a50ace0,0x67520ad80184,0x2044282238223,0x22f0186512921,0x10a81c4b181a4,0x150208e800d71,0x1cd598ec120a0,0x1a83a9cb03043,0x20821c2b50983,0x16c71c2869a05],[]),
(0xf18980c18c4c1b06060140c0a00b361a9,[0x14b6082901464,0xcf6882344580,0xf0400a48b92d,0x10e3c1f1280c4,0x14c4882b01464,0x2d01d4978e11],[]),
(0xcc6860c6604f020398041230096141781,[0xab335904b8e0,0x4838c0a5a48c,0x1cc32c8228070,0x1071852a609a0,0x1f1035c6510a9,0xe802c301b589],[]),
(0xcc6860c6604f020398041230092341781,[0x683a98202c89,0x18e8116609440,0x1b1784c552600,0x16533590038e9,0x18240cc4581c7,0x1683b44900cd0,0xe3131404242b],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_13 : List (ℕ × List ℕ × List ℕ) := [
(0xcc6860c6604b060398041230296141b41,[0x1674a0ad10203,0x4c1b8eb220a0,0x10c3844382c80,0x20674565231a0,0x16c38a05419c3,0x10351c8148182,0xce2c59002c8f,0xe8504436a580,0x206610ae0ae20,0x1023a9834ac80,0x16561cd0139a0,0x1881856730a04],[]),
(0x28e9e000637300c181b01a30286140641,[0x147424015b062,0x1481248358027,0x22d2c1e60ac07,0x20e3122311420],[]),
(0xa89860c660431bc000301a30286141781,[0x12838d6a03041,0x1d03148c58031,0xc08be0e12c8d,0x10a49d6018981],[]),
(0x9806846124460188a09826dc0012b70609,[0x62510a663d20,0x14579831101c3,0x10e490f088166,0x1e5129a332420,0x1d122926020ab,0x1ac3a1e058450],[]),
(0x98c0840d21863008198458c30362340629,[0x6241ccc780aa,0xd0690ab031c8,0x22e110a600d6a,0x2e02d5180d25,0x1e71b008509a1],[]),
(0x98c0840701a630080c8610e34336160218,[0x22620c03946a,0x1e9510e8581b1,0xd02b9ab03083,0x220150772983,0x1b0494833a0cb,0x12480d6e6aa28,0x890354f8450b,0x12f229a8580f1],[]),
(0x9a01811909178004c03810a4a4ce00b28d,[0x83445af730e0,0x18d4288f00d61,0xb04b9660a8e0,0x1af60c0442ce1,0xc5702018a547,0x2093056a71580],[]),
(0x9e00811909858044c011918c2c2626b284,[0x1af6216718044,0x646850f53220],[]),
(0x9e00810b098380448c38118c2c0606328c,[0x170488a6628e0,0xd70e0541d44,0x2928d6a01991],[]),
(0x9e008151082b82043823160c1c00d81b41,[0x1644b04a00de1,0x1ac2be0a40166,0x4980c0e5962a,0x2021b94902ca7],[]),
(0x98c08419210c7010c098604f00c0a530cc,[0x18a139a40bc60,0x55a0643c5e6,0x18d7a80222023,0x120105ea33630],[]),
(0x98c0840b098620483181780300c611b28c,[0x1a6588b003121,0xb06980959dcc,0xe402988741e3,0x1ea1903140047],[]),
(0x981885810906060b00d057101060d305a9,[0x4d8106c02de6,0x2b3c58f4806e,0x701398b03426,0x22871c6a099e9],[]),
(0x98c0840d28463008148758b08306141b41,[0x8e8a4c110203,0x4e8808928d6a,0x10778da20812a,0x124145007342b],[]),
(0x9e00811303858044c0389184a4cc403286,[0x12b0894679600,0x1830114d441ee,0x17049440530e6,0x14d78d604060c],[]),
(0x9e00811303158044c0389144c4ce003286,[0xb05980748dca,0x1217c54502cc8,0x1c2020c964224,0xa902e2153cd0],[]),
(0x9e00811b03158044c0389144c4be003284,[0x18f40d492016d,0x1ed1ad0c09140,0x1ac4286f01162,0xc54b970028f1,0x60445c9230af,0x6c43e092396d],[]),
(0x9e00811303158044c0389184a4ce003286,[0x13059982501c5,0x1217ae2052045,0x6081d8d2a88e],[]),
(0x800f886198010ff030199805cac2718000,[0x612096f018b0,0x2259549301af,0x64798e81300b,0xec442201bd24,0x416992a2c160,0x229028ed595cc,0x6f5998408105],[]),
(0x4318e60006030620e1e054006250b301a9,[0x211584433b0c0,0x2111196c40c20,0x1833440183d62],[]),
(0x10c6380a98c60c4001e0540062631c01a9,[0x1a14ad0702865,0x1a140d2702966,0x161045a979cac],[]),
(0x3f18661e1bc0c33c661983c3c6180000,[0x832b82778906,0x1078395122403,0x41200e828d46,0xc57b98d22c03,0x64705072c046,0x225016c3a4c8,0x1c41bd1031c05,0xa6111600b1e3,0x107111200aa03],[]),
(0x5086a1c060c6304c018350c189800f5409,[0x2b894e0825ac,0xc079dc94096a],[]),
(0x3f219e981f0300c0a1d064c8c6180000,[0x62091a732005,0xa41996f0b002,0x225212e698e0,0xe803da470871,0x647a16c395a0],[]),
(0x5184cc08411260b808241236011c09612d,[0x2f7146d51d00,0x806be09720e5,0x2f1b4083a8ae],[]),
(0x5184cc08411260b808241236011c08e12d,[0x2033590744a3,0x1801a0c952c41,0xc30392b0b0ed,0x140e0c794cd,0x14103d851c50e,0x104009e54b550,0xc04b59038823,0x166008678b92c,0x18102a11418a3,0x805ba2a788a7],[]),
(0x5184cc08411260b808240236011c29612d,[0x1a708e067012f,0x6e0bcc753560,0xb225c7445e2,0x1910194209570,0x95a0e41be0c,0x182041454a226],[]),
(0x5184cc08410260b80824131411882a4c2c,[0x407a0e952e04,0x65a8ee1c48c,0xa008e0c7450d,0x2f71c6d0152b],[]),
(0x5184cc08411260b808241316018c0a448b,[0x14f704650110b,0x1a82846f01130,0x837354f01506],[]),
(0x5184cc08411260a804241136018c096165,[0x1a770c0f3112b,0x126185a702e0c,0x66025c75b42c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_14 : List (ℕ × List ℕ × List ℕ) := [
(0x5184cc08411260b80824131211842ae0ad,[0x266406902db1,0xaf1a1cd50480,0x23719ed59520,0xa06414888c81,0xc14b563831c0,0x78ac8a709e6,0x1260416c38c2d,0xf6a5c141567],[]),
(0x5184cc08411260980c249316018c296066,[0xe672da388121,0x161325c7145e0,0xe18c16603924,0x2b8a8ee119e0,0x190018a26a229,0x1e4028ee43425,0xaa021cf60c82,0xa08119168948,0x1613be2e01949,0xc13ae098804e,0x1442b8510202f,0xa80106f129b0,0x1ee40c2a2916d,0xac009a888e0a],[]),
(0x5184cc08411260b808241302111c0ae0ad,[0x236bcce28168,0x1050b1e303550,0x1af7102538d00,0x12a03c4b1b0e8,0xe4488107b62a,0x1898b0731ab],[]),
(0x5184cc08411a60b808240236011c29612c,[0x26831a089c62,0x456222a00490,0x1428b08b08105,0x510994c81567,0xe66ba000a623,0x4c3440b0a550],[]),
(0x5184cc08411260980c249316018c0a24e6,[0x223ac914c140,0x81128f1041c8,0x5181d8608164,0xe1238510416f,0x1a803e051b089,0x418aa0459d00,0xad00c8f63906,0x2213b8445c140,0x2020a627010c8,0x2223ac8134140,0x57a9a871183,0x1ca790012ae23,0xc01b92b6b0e5,0x1a540c8f801cc,0x35b1ea33909,0x312384754160,0xad039862406f,0xe28183149160],[]),
(0x5184cc08411260880c209236018c0a60ac,[0x2246156a009d0,0x1ab019ee39069,0xe60c5220416e,0x201a92873c45],[]),
(0x51a0cc4042824238200312306111c6da01,[0x10e035462bce1,0x113b9851414b],[]),
(0x51a1cc4042824278200312306501c6da01,[0xcf491010354b,0x1016a4b078186,0x435c52473e00,0x1066b82f3a540,0x62245eb025d0,0x18a02d07214d1,0xee8a9a53090b,0xc17910953580,0x1644bd8618142,0x43744057b60b],[]),
(0x458dd0c29015030607c00241c60a057045,[0x10b4a9e1810c0,0xef60cc12b960,0xe60a98e03e2b,0x1302096828d40,0x284adca780c3,0x1691860879140,0xec7142f89860,0x838150902ded,0xee33e20628a1,0xec28dcf68031,0x1e9200282adc3,0x109029eb70c22],[]),
(0x4599d0c29025060607c00c0192288550a5,[0x10b2245078145,0x254bc674018b,0x1e67082c41c80,0x1873442e6bc60,0x20b49543201a8,0xce6082f01d11,0x169206057a060,0x277258f198aa,0x1877002f898a3],[]),
(0x458ed0d0900d018623c00a01621a02da09,[0x1e7710a93004c,0x625be09220a0,0x894384f00cea,0x4381569021ed,0x1688286900881,0xee2258f018aa,0x43495707a1a0,0xce6448703d41,0x43441e9590a0,0x26535d10218b],[]),
(0x4d09c4c084170044612214498e00895073,[0x1eb4846a200ec,0x816196f424e0,0x20c225050804b,0x12b83065201e1,0x1a70196a88c28,0x4e00d11498aa,0x89614cf805cb,0x12b6154f20470,0x2c811a8480cb,0x16c48410215af,0x1257b0602384b,0x169214107846c,0x1ea00c274996e],[]),
(0x4d09c4c08417004461031c098a208d5063,[0x12578c8b0320e,0x20c0a12402cad,0x1ea485c758cc0,0x1812192f42ce0,0x1ca1c5e7024c2,0x16c48410795a4,0xc83b5d160041,0x2f4b147238cb,0x20522c024a06c,0xe60a90d0322f,0x1ea4b8243acc3,0x2c32d0d79e04,0x1e92adc361d44,0x1900a1646a4a7],[]),
(0x4d09c4c084170044610314498e008d5063,[0x1816a17038086,0x12578c8b73200,0xe64442d73140,0x1842c16903c28,0x2b4b14f800e4,0xa980d8b011e2,0x2441c469931,0x16c48410215af,0x1696040f81544,0x1844c0c15bd05,0xe60a90d7b220],[]),
(0x4d1984c28417004461031c098e008550a3,[0x8c586057a500,0x2c290e8480cf,0xe66a9818a1e0,0xa97906e0820c,0xa9641e4005cb,0x8c4c02503d0b,0x20b4b060209a5,0x14373c4904567],[]),
(0x4d18c4c084170084250294298e0085d0e4,[0x204488ac02d01,0xab63e0901067,0x1cf0a806490e3,0x1702b52c19040,0x16978c850320a,0x190121246aca0,0x14e1c5e13a4c0,0x1e548d8b010ee,0x182240c8481ab,0x20c208a8581a9,0x22a01c26189cd,0x106004f1235c2,0x165625b078064,0x1ca78cc708229,0x1c11c5ea424d0],[]),
(0x4c12c4c0800f008461221c098e202cd033,[0x1e52250e6006b,0x8c4c1e50ad00,0x1e548d8b0104e,0x1a040cc28b150,0xab83062481e1],[]),
(0x4d18c4c0041f0104652098298a208554a4,[0x190588a40250d,0x6929d6f0b140,0x16f6352331540,0x854859002d0e,0x2046144858029,0xa145a672ce1,0x1c8004c23c485,0x1637b4ac0260a,0x1c0308ea43c24,0x2052056903068],[]),
(0x4d18c4c084170104450198298e008554ac,[0x16c49070795a0,0xa982c23201ec,0x906352b41440,0xa9785630320e,0x6563e093ac20,0x1691bcac54080,0x2045b4ac12500,0x16c29070781a9,0x6410ee6c5ec,0x4a0182e5a62d,0x18b80c85025ed,0x7405b12986e,0x1a03986a64568,0x1c60290279227,0x190595a448103,0x143a022c527],[]),
(0x4d0ac4c08487008431281a08ca1042f04d,[0x20c584830250d,0x8978c4b0320e,0x89115703b060,0x1eb6082648144,0x124608703acaf,0x18b20ccf80829,0x10503a113b464,0x147014cd4c44e,0x2280142e3986d,0x1460082f3b96d,0x891b0b05804f],[]),
(0x446cd300109510487306220602aaa1440d,[0x1e7184cb011a9,0x16621c50781a3,0x1897a02d71e20,0x121615e703471,0x905a8e3018a2,0x1896c4e103ca8,0xcf220eb00dae,0xa4396488869,0xeb30db078024,0x10e0192c145e4,0x8332dc83bd50,0x20359d41200a6],[]),
(0x446cd300109510487302a20602ab81440d,[0x8619dcf8018b,0x1703086401d4d,0x1e71ad21301a4,0x70228eb29820,0x188024cd709f1,0xeb7b46609200,0x703956401941,0xa4a0ae08c51,0x1e63b06402dcd,0x1cc044c229109,0x64581e651dd0,0x1703b48600c41,0x1eb31d0d20023,0xa08ba0a60489,0x1cc020a279229],[]),
(0x446cd300101d18087306022602bb214086,[0x16331d0f20130,0xe4814c302de1,0xe37956449a00,0xd05b48700c22,0x14e014511a029,0xc409a673c31,0x64794c702e0e,0x903046712ca0,0x1e75a483018ad,0xcb241e710da0,0x550c304c4ee,0x18903e2e3950d,0xd8a20260569,0x1e9020ae5b06d],[0x224c7105a303d6e830b15200086828]),
(0x446cd300101d10487306220602aaa1448c,[0x1e6220eb70da0,0x2033848b29940,0x170208e600daa,0xcb7b48740e00,0x67794c44ae00,0x1ca0151118924,0xd8a2024856c,0x12c03c27434ae,0x1663b48f80d00,0xa9045ec51dc1,0x40434868ba0c,0x465a02d2418e,0x12501dc3629e1,0xa4112e5c462],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_15 : List (ℕ × List ℕ × List ℕ) := [
(0x446cd300101c18487306222602aaa1408c,[0x168119c4029ed,0x8a70c4b2a200,0x20719801215ab,0xcf3b48b00d0c,0x12c03e283b5c5,0x408850d530d0,0x1e45b8e3418a0,0x8b1a20671c4f,0x14503a0348491,0x1880244d71a2f,0x20188da6508e5],[]),
(0x4c50c418841704058102918e095005708d,[0x18b4c1e7018a2,0xc78052b431e0,0x8a70c51025af,0x1a508c0a42c90],[]),
(0x4c50c40c80470405810310ae096102da29,[0x28844ad03066,0x45a44a83627,0x10163da534060,0x1c18a8c3021e9],[]),
(0x4c50c418801704058102918e09c045548d,[0x18f31c88480ab,0x1674b02f800a6,0x19059da530109],[]),
(0x4c50c40a80470405810310ce095102da31,[0x18f32c014a0a7,0xe6591e9031d0,0x1674b010790a6,0xe97980e5888c,0x111039a234061,0x1544ad72d04],[]),
(0x4c50c41884170405810510ae09c002f08d,[0xeb7a4803144c,0x1010406c895a6,0x1265bc47041cc,0x17186f8a989,0x1903a1262ac20],[]),
(0x4c50c412801704058106118e099045f086,[0xcf6212702dc1,0x2e890c8501e2,0x1511112e68061,0x18b489e601c30,0x1a15080b89584],[]),
(0x446dd102109518083706024602bb814044,[0xe623e0b00da1,0x64584c7541e0,0x20b14e31228,0x2033a48b29940,0xe61ad8f205b0,0x64828cb29c20,0x6723e0b71921,0x8b3c02303d46,0x1e04052b734ec],[]),
(0x4c50c41880170405810510ae09c042f08d,[0x2878cce60225,0xeb4b010788a6,0x86c590094c3],[]),
(0x446cd102109508883706220602bb81c044,[0x1667910138043,0x64828cb01c25,0xc77b48b60e00,0x703956449940,0x1660886403e08,0x1ca004a38a488,0x28028c28b16e,0x1890150e6be27,0x64395700194e,0xd614c24a211,0x226c5682994c,0x8b1860679c40],[]),
(0x446cd102109508887706022602bb81c004,[0x830bcae028e6,0x16430c503814f,0x1c50c46a61120,0xef5a483019cd,0x1003344c5862f,0x1671992f801a4],[]),
(0x4449d202109510887306220606cb604c06,[0x1e61a0eb711a0,0x2045a8e3018a2,0x9038c4558146,0x1677b46609200,0xd01a0eb891a0,0x2c024e2715af,0x18d02029309f1,0xaa0246e09222,0xf058864018ad,0x410248a6acac,0x10e89923029ec,0x18d024e143c51,0xeb23c41181a6],[0x7460b3846d3308a1212f0140088870]),
(0x4449d202109418887306224606cb604406,[0x16438c2f801c6,0xc3820eb011f1,0x20438c453014b,0x1667a0e369200,0x14e00629220ab,0x189045ee10505,0x16681d0d181e4,0x4c024ed89825,0x6b7a08601e0e,0xaa03a034c481,0x11103470628c9,0x143015708a08e,0x8b1b8ef51820,0x1450248e10c31],[]),
(0x45e0d018901ce011438800a600a2a6680c,[0x14128c514c1a0,0x1426c08808171,0x20a6892808171,0x1aa8920200503],[]),
(0x45e0d018901ce011438800a600a266700c,[0x1a1119500452c,0x1007988c58da9,0x25502224c1c3],[]),
(0x4598d0c09024e01047018c018238a550ac,[0xac4bc67201c8,0x164408af825c0,0x16f2144e40029,0x1702a42320148,0x1e443046481c5,0x1aa0452311e06,0xee014cc1c5e1,0xe1744062bd43],[]),
(0x4598c0c29024e01047c08c0182288550ad,[0x1eb2392502022,0x1104b56451440,0x1ee618a720022,0x169406050106a,0x20b428a911060,0xe3039512b42c,0x1e4408ab025c6,0x1ee33027200a2,0x1092860b79140,0x182235c683e20,0xc2635e403911],[]),
(0x4598d0c0802ce01063c00441903885d4a4,[0x1e82196911540,0xab81061401c9,0x12b7a88801607,0x1823448e03c2d,0x1305a06a201a5,0x1650b904041e3,0x4d018314418a,0x2645e671141,0x1cc7944401827],[]),
(0x4598d0c0802ce01063c00061922885d4a4,[0x20822441581a5,0x12b7a8a801207,0x18e204c22be20,0x1e6111486016e,0x13008c856a160,0x1eb219280154e,0x12522c3078068,0x1a20183154188,0x1654a06021e0f,0x30445251106d],[]),
(0x459990c29024605063c00c0192288550a5,[0x1254060b79060,0x2084adaa20045,0x17028d090114e,0x1042c1eb48440,0x18679c4e09220,0x1694060579060],[]),
(0x4598d0c0102ce01067c00441803885d4a4,[0x1e822446281ab,0x1702852801143,0xab49c8f1a1c0,0x30428ab11060,0x182745e6091a0,0xcf135cc010e8,0x1682c0e90bd44,0x85405eb825c0,0xcc7b5c201227,0x242a1c08304b,0x165485e41a1d0,0x18e008e60be24],[]),
(0x4598d0c0102ce01067408441823885d0a4,[0x1e52392b020ec,0x1100a8ab01122,0x1650b9041c1e0,0x1104a8ab0102d,0xce145ec090e0,0xe3015496356e,0xab43c244c1c7,0xcc79c4e0122d,0xc27a1c46b02a,0xab7a5c720068],[]),
(0x459990c29014e05063c0044182288d5026,[0xab80d09011ee,0xb022c0e40869,0x12b80c85021ea,0x1e158104394c9,0x18e0186713e24,0xab7906e48201,0x1092c02b23d40,0x854860862c4f],[]),
(0x459990c29014605063c0044192288d5026,[0x130428ab0106d,0x88486057ac40,0x2052392b12060,0x1a700ccc50629,0xcd031423a221],[]),
(0x4445d30080c481918302b00686eb004589,[0x167784c370a00,0x1638082a381e4,0xc72386b041ec,0xeb13e0301026,0xeb81025301c3,0x1a02c42a2410c],[]),
(0x4425d30080c481918302b00686eb00c189,[0x1667844301e0e,0xe4808b158186,0x550629835cb,0xec23846881e5,0x22d2915062440,0x1912b9a938104,0x6f5a8c209d00],[]),
(0x4429c302109483118b05b00606ca40c306,[0x67830868ade0,0x166204e2041cf,0x164128f009860,0xe67b08372e00,0x10d011830c5ea,0x162398ae20030,0xb1641270384d,0xc75900f83862,0xcf22d01381c3],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_16 : List (ℕ × List ℕ × List ℕ) := [
(0x404bd300908482510b06302606ca404f06,[0xc3844eb011cd,0x877886b01a01,0xeb1be0471840,0x9059d4230023,0x1ee3316700c48,0xeb80864299e0,0x228035cc524c3,0xc33c1cb6be24,0xa10260269d4c,0x1aa0248888c25,0x1aa011281c430,0x1c01316549e2f,0x205618478856d],[]),
(0x4598c0c4102ce0102fc10c01821884d0e4,[0x1e42b90b62440,0x10b4a89011420,0x13058d05511a0,0x444196f025c1,0xa97b56801207,0x1688114148045,0x445b90f0a4c0,0x2094356551060,0xc0ba03344a4,0x485bd40484c4,0xe0524c21c5ed,0x10b20a0178149,0xe614233c56f,0x12b2144e83c68],[]),
(0x4598c0c4102ce0102fc10c018210acd0a4,[0xab224304006f,0x4849c8f52cc0,0x1e42b92b62040,0x209435650106a,0x445b90f0a4c0,0x20b2a42320148,0x4f419643a5c0,0x22601c2e5098d,0xb022180585a9,0x1c0194ec5c5e1,0x1097b4853ae00,0xe67b44c03a28],[0x308676bd4b4a0a0891d00b000888a8]),
(0x440bc302908483110b06b00606ca40cf04,[0x2041a8eb0184d,0x1e75984e20183,0x1a34448a30600,0x14d0a46801225,0x2063c48362da0,0x8343d4133560,0xef32d8e20043,0x22c020ad3412e,0x16481c021a9e6,0x1ee488cc0a0eb],[]),
(0x419a90c4802ce09063c0046196088cd024,[0x10f4a882014cb,0xa47a1cb48202,0x1692a0702014f,0xe6035ec53851,0x41400a46a586,0x125221825bc30,0x7329cf6b162],[0x305808b5ee3a0824a8b058c00480a9]),
(0x419a90c4800ce09063c0046196088cd026,[0x109811a158045,0x2052392b02061,0x1e2418a40258a,0x88088a9341e0,0x1305a06a201a5,0x487a4ca21da5,0x6634813b911,0x1a01c19149c2a],[]),
(0x419a90c4802ce09063c0006196088cd424,[0xa40a582801e8,0x128115a12020f,0x482240f29941,0xb049061401cb,0x1607a8a931208,0x223035c153207,0x66b1028a887,0x14d01871140e8,0xc7029cf6b162],[]),
(0x4436d30082448c1017109104e2e8b80241,[0x1e65a84508d00,0x1cc3913110103,0x6f138cb0142c,0x166804a3009ea,0x1a80148c54449,0x871858e80a20,0x20330824280eb],[]),
(0x4436d30082448c1017109104e2d8d80241,[0xcb784a350a00,0x4f1b16571920,0xd02b46252c80,0x1c43b01110503,0x16f2a462019ca,0x166184af00950,0x10d0314521931,0x1c76246201171,0x468006522ded,0x8338830700cc],[]),
(0x458cd0c0009ce01037408a01c612457004,[0x1e848d40234eb,0x834b16f021c5,0x20958064120aa,0x1702204148143],[]),
(0x458cd0c0008ce01037408a01c612457005,[0x2041956902041,0x12478c4c400ab,0x1463c5ed02041,0x20b2200918941],[]),
(0x4505d0c08094e01033808a01c22265700c,[0x203a869695e6,0xf428675b126],[]),
(0x4509d0c08094e01033808a01c22a257006,[0x1aa1051034520,0x53c42d72603,0x10b81140189e9],[]),
(0x458d90c28094605033c00a01d22a057005,[0x2084a88b00c4d,0x6122585780e8,0x10b7a86930600,0x2045b923020a2,0x1a7018a152591,0xe609e629d44,0x16882869011e2],[]),
(0x458d90c28094605033c00a01d602457005,[0x1098288b00ded,0x1091be0b01141,0x2045a5c2400a3,0x10b7a88930e00,0x83484055c18f,0x23790ec580a8,0xce03e2c508eb,0x2f41c8302586],[]),
(0x4598c0c21034e01053c08c0182288550e8,[0x2d3bd464c500,0x2082092b0154d],[]),
(0x443cc30212148c1127189040c2a9980086,[0x90198e05b045,0xc51b57079140,0x1e35a4c5711a0,0x1e12808b499c8],[]),
(0x443cc10212148c1127189040c2b9980086,[0xa62060b78d40,0x12c034e37ba08,0x1c01208c09df1,0xc52402b1bd40],[]),
(0x4485d0601844b0141b8085006c06149b81,[0x1e7608a043563,0x433bc0b441cc,0x208184eb20940,0x170404e350920,0x1637880e40527],[]),
(0x4485d0621844b0141b8005006c06149b81,[0x1c1610a603d23,0xc5706296014f,0x16743d401c0a2,0xc1711ec495a0],[]),
(0x403dd10292148c103215483802b9980084,[0x2a2b083018ed,0xc4594501814f,0x6623d455c020],[]),
(0x4a09e1820983832c0018262820c7950086,[0x14c3856f00c89,0x1cd3c42803c45,0x20a4ce4362c],[]),
(0x9230800f26028c330003a61c0076f40238,[0x23288ca3bda0,0x1a1189e5728c0,0x1467948c18201,0x1cb89c8818202,0x2090148d3b8cc,0x130410ac71ccd],[]),
(0x86303083c181904430452188ab0826328d,[0x16533581428e0,0x14c395215806d,0x70039e92a888,0x1d1008696b088,0x1e2046084ac87,0x1c88086431620,0x1111dcd7a189,0x1e082d2a10ce8,0x181024ca8b4e3,0x1101100e7986b],[]),
(0x86603007c30180c4604c22898e006c50e6,[0x2252d2f3008c,0xc76ac4143140,0x4162a29581e7,0x1c04107133530,0x34c22e5310f,0xe66816a6060e,0x1e58106942a2b,0x1247c4050c1c2],[]),
(0x860c3007c06180c580702c0e08c067c3c0,[0x232094c33560,0x1c80360429871,0x22903dc5130e6,0x18b6a88200c25,0x20803dc6590e5,0x1e9014d1808ea,0xa04422e5b52f,0xa903dd1530f0],[]),
(0x86303083c181904430452148cb0826328d,[0xa66adc80820a,0xe1531e928226,0x1e98808338602,0x12f8844701143,0x185585aa018e3,0xea6998102ca2,0x1e91460402867,0x11725021b5ec,0x5003dc851889],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_17 : List (ℕ × List ℕ × List ℕ) := [
(0x8660300dc3018184604c22291e00cc45a9,[0xec1982d101ca,0x465a9ac20ce0,0x10e01031834a6,0x436256a8b5e0,0x1100048f72ca7,0x1310bdc01b085,0xf2460812c29,0x1c88140121e26,0xed62c2013906,0x1c88140409a27,0x1310b00373c45],[]),
(0x818c4c053062607e000e0c01122a05e486,[0x20f095896a0e0,0x10c4ade10404a,0x14b2092870d80,0x1f061c29320a0,0x891a0b05802a,0x1817892804171,0xe67422c6a9e3,0xc700ded5460e,0x1104bc60610c1,0x1f049d0c004c5,0x2090b0a0790e8,0xad03c670ba11,0x18808a0f5a4c0,0xc7035511b1d0,0xed03dc530e30,0x18f404c280229,0x408982f5350e,0xe03306a7b931],[]),
(0x818c4c05102a603e000e0c25022a05704d,[0x1a770cc12c600,0x1095048362e00,0xd1728e113580,0x16453923120a0,0xe60b590881ee,0x6922a004142b,0x168228024bd83,0x18f29c5182cc9],[]),
(0x80f00e031e010c6cc2608180c0a185328d,[0x1e20422d32c8c,0x6c0460f71489,0x4e031b08a08a,0x107585450192d,0x203031ae79c85,0x71031af4848e,0x12a3150b604e0,0x1c30460d61c89,0x1e30460c69481,0x1465a0a901c22,0x64639f0495b1],[]),
(0x91188807130246298201cc1804436dd026,[0x22491eb015a6,0x68039916bcf0,0x1d102cc21a828,0x20c018aa40c89,0x1a513c0b20469,0x2074186e4b54c,0x20c50cc039105,0x608214c6962e,0x186829003a624,0x85105ed0256a,0x1ab788604a1c1],[]),
(0x908c8c0309822324c300a4470c0446b685,[0x168185ea011a5,0x1446bc2b12060,0xf10144c73ccb,0x207031c22b4c8,0x1202b99008c51,0x22e02d2a28827,0x6443dab62820,0x232290d4ade0,0x1c03c2256ad22,0x51039874bcca,0x16f6a02a39060],[]),
(0x8918c108900998106b21109800736cdc20,[0xa4624307016f,0x4151623581d0,0x12c7208f014cd,0x20a584c011da4,0x22f00cc712d0e,0x1ec038c919105],[]),
(0x83c0380378043040b0150382c1a54e404d,[0x1aa6212b29c20,0x16149d8a33500,0x6e046062a48c,0x51039e55b486,0x20f014c219c88,0xeb6a82c02122,0x10c0a56a034e3,0x22f014c31048d,0x16c4a827021ae,0x38b9e660605,0x1e3014d140490],[]),
(0xa01927018c00981061cc4c204228a550a5,[0xcf0a98724220,0x1871c60f684c0,0x2036056e380af,0x12522c204286e],[]),
(0xa40927018c08981061cc44404600cd5063,[0xa9429c402c51,0x705958f01c4e,0xcd3b15102041,0x18f398708ac40,0x6c808ef72e20,0x8e5a60508048,0x89429c50ac40],[]),
(0xa41827058c00909061cd44204600acd821,[0x89439450082b,0x2037958b01dc1],[]),
(0xa40a270188189810618ccc204608ac50a4,[0x8e2ac3048048,0x102229c932da0,0x1b10a80930d07],[]),
(0xa580047182c0819481cc40c4005c0299a9,[0x1c82ada148204,0x12b21d0e01606,0x18101a0e8b56f,0x10f80c0112d49],[]),
(0xa409270188189810618d48404608cc5862,[0x1c52096982060,0x603bc51834ac,0xa8225ea7022b,0x854896e52200,0x18f045663c103,0x173090688c8],[]),
(0xa40a20638380e010311e700013dc468085,[0xa3099117014b,0x16e21446080e3,0x182825c702daf,0x6a215e834220,0x22d29c2052186,0x22a400ad7a4c3,0x20f12d4462460,0x8f1ad5032041,0x10f5241089183],[]),
(0x845127018880835181e0c14100a3866c04,[0x2f5086438208,0xd129d10b104],[]),
(0xa058270188c0819181e441c11052c2f401,[0x1065a5f170147,0x257360c22c60,0x1c75950981880,0xcb71d90495e8,0x1c059509099ac,0x3028d6c039e4,0x5150c0f4998d,0x21c144634e5],[]),
(0xa058270188c0819181e441a10052c2f841,[0xc88ad4f004e9,0x1e13315102070,0x1480b4d123d20,0x1c009190698a8,0x1073240a73c8b,0x402360551d83],[]),
(0xa45027078890815181f0418100c3854c0c,[0x22a235e301822,0x1ea344e818024,0x1c512c8c03609,0x18d208712802e,0x494382d044ab,0x148484c7101f1,0x1075982f70149,0x22d1102a0206c,0x14889829008ef,0x8c00c4d2ba30,0x3510ef89a0d,0x6f0198454607],[]),
(0xa4092701980814902bc10a01c60a267006,[0xac1bdb1800e4,0x613d483ae30,0x20718905304d,0x1907940719824,0x1281ba2d2014b,0x16440c4f4820e],[]),
(0xa4092701980814902bc10a01c60a266c06,[0x12e5a02a181a4,0x20c79883015c7,0x1e58304720223,0x190239e3094c0,0x8b409c978c20,0x22d02987414c9,0x10b7288930c40,0x1e3040ac5c486,0x6b710d0481e8,0x1095a86e111a0,0xa03c4226c12c],[]),
(0x51a0cc40021a6139000d10d094230c5862,[0x1c5011516896f,0x16a01dee894cc,0x604b0af83548,0x1e50356e4a883,0x10050ccf131a7,0x608958a81de2,0x92be035b584,0x56bc432414e,0x18038cca82df1,0xae02c447b62a,0x208b08b3b930],[]),
(0x51a08c04422260f1040c30919403095832,[0x303118702229,0xa145a3621cb],[]),
(0x51a08c04422261b80808b0b184030d5c28,[0x2013b62e180a8,0x684858268150,0xcf0392d5a08a,0x12043d8614081],[]),
(0x803696000630856c1a1811cc0896140601,[0x1a75b83089500,0x1f1205cd5016c,0x1b009c88281cb],[]),
(0x90310e18d985c0003206860c1837950084,[0x1c708d0f04225,0x1c20910f04226,0x20e131e8304e0,0x1c408c0f30a25],[]),
(0x9380c82053001b00a8c62161c60a214486,[0x12f089ae01504,0x60899e43950b,0x12f6950370081,0x82192283d43,0x14c81c0668961,0x10902870111ae,0x220454c241cf,0x638d4b23111],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_18 : List (ℕ × List ℕ × List ℕ) := [
(0x521ac184092a8533009160ca01813c0061,[0xc18112d00dcb,0x710a58780106,0x12d08dc68004a,0x16c040f122025],[]),
(0x5011c980086200f3008641903c06113684,[0x1c3390aa881a8,0x2207116951848,0x14033e2c6c10e,0x129e036248b],[]),
(0x4e04c160800f010c20508d092749008a65,[0x16c1111992b,0xee7984550224],[]),
(0x4c18e0c01031262078700ccf8550c00409,[0x43011c7644d0,0x22e124e650da0,0x6e8882a30187,0x20c124a400d6a,0x22e3346700829,0x20c1954110164,0xe62bc4040dc4,0xa4140e061903],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g17_0_0 : OK 17 L18 (d17_0_0.map (fun x => x.1) ++ (d17_0_1.map (fun x => x.1) ++ (d17_0_2.map (fun x => x.1) ++ (d17_0_3.map (fun x => x.1) ++ (d17_0_4.map (fun x => x.1) ++ (d17_0_5.map (fun x => x.1) ++ (d17_0_6.map (fun x => x.1) ++ (d17_0_7.map (fun x => x.1) ++ (d17_0_8.map (fun x => x.1) ++ (d17_0_9.map (fun x => x.1))))))))))) :=
  ok_append (bat_ok (by decide) d17_0_0 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_1 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_2 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_3 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_4 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_5 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_6 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_7 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_8 (by decide +kernel))
    (bat_ok (by decide) d17_0_9 (by decide +kernel))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g17_0_1 : OK 17 L18 (d17_0_10.map (fun x => x.1) ++ (d17_0_11.map (fun x => x.1) ++ (d17_0_12.map (fun x => x.1) ++ (d17_0_13.map (fun x => x.1) ++ (d17_0_14.map (fun x => x.1) ++ (d17_0_15.map (fun x => x.1) ++ (d17_0_16.map (fun x => x.1) ++ (d17_0_17.map (fun x => x.1) ++ (d17_0_18.map (fun x => x.1)))))))))) :=
  ok_append (bat_ok (by decide) d17_0_10 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_11 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_12 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_13 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_14 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_15 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_16 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_17 (by decide +kernel))
    (bat_ok (by decide) d17_0_18 (by decide +kernel)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c17_0 : OK 17 L18 ((d17_0_0.map (fun x => x.1) ++ (d17_0_1.map (fun x => x.1) ++ (d17_0_2.map (fun x => x.1) ++ (d17_0_3.map (fun x => x.1) ++ (d17_0_4.map (fun x => x.1) ++ (d17_0_5.map (fun x => x.1) ++ (d17_0_6.map (fun x => x.1) ++ (d17_0_7.map (fun x => x.1) ++ (d17_0_8.map (fun x => x.1) ++ (d17_0_9.map (fun x => x.1))))))))))) ++ (d17_0_10.map (fun x => x.1) ++ (d17_0_11.map (fun x => x.1) ++ (d17_0_12.map (fun x => x.1) ++ (d17_0_13.map (fun x => x.1) ++ (d17_0_14.map (fun x => x.1) ++ (d17_0_15.map (fun x => x.1) ++ (d17_0_16.map (fun x => x.1) ++ (d17_0_17.map (fun x => x.1) ++ (d17_0_18.map (fun x => x.1))))))))))) :=
  (ok_append g17_0_0 g17_0_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d18_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1ff01ff03fe0ff87fc7fcffbffff000000000,[0xe51a4c820801,0x24e8adf06014d],[]),
(0x960180635009700860a1880c0f05479aa010b0,[0xa4834e1019cf,0x16a6052272200,0x122431f25006b,0x18958d1102a42,0xaf21e3280066,0xe6241817b845,0x20a4196222420],[]),
(0x10861e0043c0008c92484544c0c2c3c208c5830,[0x924b96a015b0,0x14b225b128192,0x1877b84368026,0x248212603a25,0x1c6805e748184,0x725892502a0f],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g18_0_0 : OK 18 L19 (d18_0_0.map (fun x => x.1)) :=
  bat_ok (by decide) d18_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c18_0 : OK 18 L19 (d18_0_0.map (fun x => x.1)) :=
  g18_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1.H4 :=
  ⟨c16_1, c17_0, c18_0⟩

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1.H4 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1_H4.leaf
