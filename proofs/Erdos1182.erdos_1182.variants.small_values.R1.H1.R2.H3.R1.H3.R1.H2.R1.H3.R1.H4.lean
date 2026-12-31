import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4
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

private noncomputable def pIso (k m : ℕ) (A : List (List ℕ)) (t : ℕ) : ℕ :=
  fc (Nat.mod t 262144) (fun s => fc (Nat.mod (Nat.div t 262144) 4096) (fun x =>
    fc (Nat.div (Nat.div t 262144) 4096) (fun w => fc ((A.getD (Nat.div x 64) []).getD (Nat.mod x 64) 0) (fun b =>
      cond (and (Nat.ble (Nat.succ (Nat.mod x 64)) (A.getD (Nat.div x 64) []).length) (and (okF k w (Nat.succ k))
        (allB (fun i => allB (fun j => bq (ex m s i j) (ebr b (nib w i) (nib w j))) i) (Nat.succ k))))
        (Nat.shiftLeft 1 s) 0))))

private noncomputable def big (q k p : ℕ) (A : List (List ℕ)) (es is : List ℕ) : Bool :=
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

private lemma iso_sound {q k p s t : ℕ} {A : List (List ℕ)} (hk : k ≤ 18)
    (h : (pIso k (mat k p) A t).testBit s = true) : Fits 10 q k p s A.flatten := by
  unfold pIso at h
  rw [fc_eq, fc_eq, fc_eq, fc_eq] at h
  obtain ⟨h1, h2⟩ := cond_bit h
  change (1 <<< (Nat.mod t 262144)).testBit s = true at h2
  rw [testBit_one_shiftLeft, decide_eq_true_eq] at h2
  rw [h2, Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨hx, hf, hb⟩ := h1
  generalize Nat.mod (Nat.div t 262144) 4096 = x at *
  generalize Nat.div (Nat.div t 262144) 4096 = w at *
  have hB : A.getD (Nat.div x 64) [] ∈ A ∨ A.getD (Nat.div x 64) [] = [] := by
    by_cases h : Nat.div x 64 < A.length
    · left
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact List.getElem_mem h
    · right
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp h), Option.getD_none]
  generalize A.getD (Nat.div x 64) [] = B at *
  generalize Nat.mod x 64 = y at *
  have hx' : y < B.length := Nat.le_of_ble_eq_true hx
  have hBA : B ∈ A := by
    rcases hB with h | h
    · exact h
    · subst h
      exact absurd hx' (Nat.not_lt_zero _)
  obtain ⟨f, ff⟩ := okF_spec hf
  right
  refine ⟨B.getD y 0, ?_, Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective), ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
    exact List.mem_flatten.mpr ⟨B, hBA, List.getElem_mem hx'⟩
  · have key (i j : Fin (k + 1)) (lt : j.val < i.val) :
        ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i.val 0).testBit j.val =
          edgeBit (B.getD y 0) (f i).val (f j).val := by
      rw [ex_eq hk i.isLt lt, ff i, ff j, ← ebr_eq]
      exact bq_eq (allB_spec (allB_spec hb i.val i.isLt) j.val lt)
    intro i j
    change _ = edgeBit (B.getD y 0) (f i).val (f j).val
    rcases lt_trichotomy i.val j.val with lt | e | lt
    · rw [testBit_buildE_symm i.isLt j.isLt, edgeBit_symm]
      exact key j i lt
    · have := Fin.ext e
      subst this
      have r : edgeBit (B.getD y 0) (f i).val (f i).val = false := by simp [edgeBit]
      rw [r]
      apply Bool.eq_false_iff.mpr
      intro bad
      rw [testBit_buildE i.isLt i.isLt] at bad
      by_cases hi : i.val = 0
      · simp [hi] at bad
      · simp [hi, edgeBit] at bad
    · exact key i j lt

private lemma big_sound {q k p : ℕ} {A : List (List ℕ)} {es is : List ℕ} (hk : k ≤ 18)
    (h : big q k p A es is = true) : validE 10 q k p A.flatten := by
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
      exact emb_sound A.flatten hk h
    · obtain ⟨w, _, h⟩ := lorL_spec h
      exact iso_sound hk h

private def OK (k : ℕ) (A l : List ℕ) : Prop := ∀ p ∈ l, validE 10 618970019714747783169716278 k p A

private lemma ok_nil (k : ℕ) (A : List ℕ) : OK k A [] := by intro p hp; simp at hp

private lemma ok_cons {k p : ℕ} {A : List (List ℕ)} {l : List ℕ} (es is : List ℕ) (hk : k ≤ 18)
    (h : big 618970019714747783169716278 k p A es is = true) (g : OK k A.flatten l) : OK k A.flatten (p :: l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact big_sound hk h
  · exact g a ha

private noncomputable def bat (k : ℕ) (A : List (List ℕ)) (d : List (ℕ × List ℕ × List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => and (big 618970019714747783169716278 k x.1 A x.2.1 x.2.2) ih) d

private lemma bat_ok {k : ℕ} {A : List (List ℕ)} (hk : k ≤ 18) (d : List (ℕ × List ℕ × List ℕ))
    (h : bat k A d = true) : OK k A.flatten (d.map (fun x => x.1)) := by
  induction d with
  | nil => exact ok_nil k A.flatten
  | cons x d ih =>
    have e : bat k A (x :: d) = (big 618970019714747783169716278 k x.1 A x.2.1 x.2.2 && bat k A d) := rfl
    rw [e, Bool.and_eq_true] at h
    exact ok_cons x.2.1 x.2.2 hk h.1 (ih h.2)

private lemma ok_append {k : ℕ} {A l m : List ℕ} (h : OK k A l) (g : OK k A m) :
    OK k A (l ++ m) := by
  intro p hp
  rcases List.mem_append.mp hp with a | a
  · exact h p a
  · exact g p a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L17 : List (List ℕ) := [
[0x1ff03fe0ff87fc7fcffbffff000000000,0x407fff0000001fc1fc3f8fe7f7ffe00000,0x9f80c00003f81fc1fc3f8fe7f7ffe00000,0x8f80e00003f81fc1fc3f8fe7f7ffe00000,0xf8000f0003f81fc1fc3f8fe7f7ffe00000,0xf000007e01fbf03f001f87e3f3f7ff8000,0xf8000f803e000fc0fc1f87e3f3f7ff8000,0xc70041c040fc07fc007003e1f1f3effc00,0x98e04e01f80038007c0f83e1f1f3effc00,0xb0708700638303f03dc07000f0f1e7bfc0,0x9e0003c1cc0198007c0f83e1f1f3effc00,0xfc00003e00f807cf81f07c01f1f3effc00,0xc0f07801980003c0cd87e1ef0f01e7b300,0xe1c0300e303981df03e0070383871c1df8,0xb30080703e0231f3019c00e070771c1df8,0xc3001980c187c00300078600f0f1e7bfc0,0x3f00e600678003c0cc0781ef0f01e7b300,0x8f0021e1199b33003c19866cccc061b300,0x9e00430e33381e019c33b319860c0001f8,0xb0308106186023c3305f9f8b3f00018000,0x87c0106699e5cc230f80018030379e001e,0xbe00030e33381e019c33b319860c0001f8,0x9f004187998303030c19866cccc618331e,0xe0c00a60700243f7001801f0f001e7bfc0,0xe600200e443a462600302f1e0073039df8,0xe600200e413a1620e0c03b138074f381f8,0xe0c02260318203d03e981810fc01e7bfc0,0x92c0c20241710d90db6021130062b70609,0x9206c20245413c12a303203c0300a71b89,0x9203c20845413c12a301a09c0300e59ee0,0x92c0c20441e10f10f360203300c3b50485,0x92c0c21041b10d90576021130062b70609,0x9218c240422931931b0c243c00623061a9,0x9203c24042a136115301a41c0180f01cf8,0x92c0c24040a90790576024118063d36009,0x93c0900f21c4f0201e1c78038380e39df8,0xb070801e7c03e03e00380e00f0f1e7bfc0,0x1f808c0fcc0186001c038c06078f039df8,0x92c0c20441290f109760205300c79500cc,0x9211c240463131531b08a41c00631061a9,0x8c83a0e060670c020d80480b3f0181b31e,0xb80384e18061500e02c64600333e01b31e,0xb9808439801914098229c198063a66701e,0x98834861c18020c93380098b3f0181b31e,0xa03c9380819d80e7001e1f9f00c061801e,0xa60c90e08c6460e1c3063074330e060cde,0x90f04e011e040c102f981800b0c1662f06,0xa3309806986430f0c066198c3c3618331e,0x9c0c4381c60103088c98461c00c47830de,0xa3309806986033f0cc66198c3c36183300,0x903c4e01138403110f260608343f800cde,0x9c304381c4210c082c85c178430163ade0,0xb98084384c1918d84f083186060a06701e,0xa4c0800e91828c330003a61c0076141e38,0xa4c0800e91828c330003a61c0076940e38,0x80f84e01170406121f4c0c007870039df8,0x99c0c00e31c18e18e31c00e073f7ff8000,0xb8308606478133033e06606cccc0003fc0,0xf00c0e60461930e0cf80018c3c3618331e,0xf00c0e60461b3020cd8601ec3c36183300,0x3f007e01f8003c03c07801e0f0f1e7bfc0,0x9c284381c4410c081c83c0f88300e79fc0,0x860770c1c039800660cc3319860c039df8,0x860770c0f039860660cc3018060c039df8],
[0x8c38e1806038c1cc1d80600c0c071c1df8,0xc30c3860819f030c0061986c3c3618331e,0xc30c38618183c30c0c61986c0c0618331e,0x81879c00033a19f81cc00f07878f0001f8,0x81879c00033a19de1ccc0f07860c0001f8,0x9700c060461930e0cf80018c3c3618331e,0xa60c90e1301a6038c006301403ce060cde,0x8780c0c0c03c81c781f00ce18070ec61f8,0xa3309807078003f0cc66198cfcf0003300,0xc6601231003a26381c302309887c039df8,0xe6000330c03e01de03c00f07860c039df8,0x730007f0063b0e30e1e078007070001df8,0x4b60c03c240ec013820c00c158630f5409,0x4878c60c240e0613838000c51e030315a9,0xc98024c1203cb8246203dc118073039df8,0x700ce180019bc03c000781ef0f01e7b300,0x860f03e0d19c4cd330e6261c000061b300,0xa4c0801691828c330005a49c00b6122f06,0xa4c0801a91828c330006a45c00d6313285,0xa40c80469602b0303011b810c235f803c0,0xa40c80469602a4303011b210c235fe00c0,0xa4c0801691828c330005a61c00b6160f06,0xa4c0801691828c330005a61840b6160f06,0xa460810690c286318041a314483c0c50e6,0xa4c0801691828c330005a49c00b6160f06,0xa460810c90c2863180432234186c0c45a9,0xa40c8106930298303041bc18c13207cf00,0xa4608106906283314041a195083c0670de,0x9260c00a48c12494633000a98e00acd831,0xa4038130930291300c4c28903980eddc20,0x9260c00a48c12494633000a98c20acd831,0x9206c08249412c14c303090a8868231789,0x9203c08849412c14c303890a8838819ee0,0x9230c0844861231433180848cb0838168d,0xa4c08016918285330005a29c00b2941ee0,0x9230c0844861231433180848591858168d,0x9260c00a48512614633000c8ae00ac54a9,0x9230c08448612314331808489a1850b2c6,0x9230c0844861231433180828c91858168d,0x9260c00648c1261463300068ce00664d1e,0x9260c00a48512614673080c8ae00ac50a1,0x9260c00c48c12614633000a89e00c4d871,0x9230c08448612314171808485b0858b28d,0x9260c00c48c12614633000c91e00c554a9,0xa40c8106928294303041aa10c83387fc00,0x9260c00648c12514633000694e006c5c38,0x9260c00648c12514633000694c406c5c38,0x9260c00c48c12614633000a91e00c554a9,0x9260c00c48c12614633000a99c10c554a1,0x9260c00c48c12614473000c9ae20ac5429,0x9260c00c48c12614273000c9ae20a4d061,0x9260c00c48c12614672080c9ae20ac5421,0x9260c00c48c12454633000c9ae208c5429,0x9260c00c48c12614473000c91e00c554a9,0xa4c0801690a285330005a29c00b6141ee0,0xccc0007e01f8f1cf1d83e0e383871c0000,0x5230c98040328c330084261c0062b516a9,0x5230c98040328c330084261c0052b516a9,0x5230c98040328c33008426141062b516a9,0x5230c98040328c330084a61c0062b516a1,0x5230c980401a8c330086261c0032f41e18,0x5230c980401a8c330082261c0032f41e38,0x5230c980401a8c330086261c0030f41f18,0x5260cb00401a9836000a0f198608e01cf8],
[0x5260cb00401a983600080d98c60a604f1e,0x8c60870080f76009800ac30061e2af5409,0x5230c980401a8c330086261c0030e61f18,0x5260cb00401a983600080d98c308680f1e,0x5264cb0840c2983600018d78b60a0040e6,0x5260cb0040c2983600018978b24a0260e6,0x5260cb0040c2993610018978b60a0060e6,0x5260cb0040329876040c0f198608c019a9,0x5264cb0840c2983600018978b60a0060e6,0x5460d300101918e60d367181060a00431e,0xa460870080f2057181c0430061e2af5409,0x5430d18010194ce70d1e599000c618001e,0x5230c980401a8c33008626144030f41f18,0x5530d38010190ce30d1e599000c618001e,0x5460d300101918ce0d367181060a00431e,0x5230c98040528c730482265c208616030d,0x5530d38010190ccb0d1e599000c618001e,0x5230c98040328c320484261c0052d49a71,0x5230c980401a8d331084261c0032740e1e,0x5230c98040328c730484261c0062d41a29,0x5230c980401a89331084261c0032740f1e,0x5230c980403288730484261c0052d41a71,0x5660d700009918e60c363181c60a00401e,0x5430d60002192cee0c1e6183040998001e,0x5630d70002190ce60c1e3184c30818001e,0x5430d18018018ceb0c9e3980c03618001e,0x8d80840682a700ce002a4c01878a819cf8,0x2998ac304c3d81c7833030180000039df8,0x52608b0240329876040c0f198608c019a9,0xc4c0360101e6c01300198783c3c679801e,0xc13070030461809a3226260704ce01168d,0xc444330100dce0118103c06181b2eddc20,0xb180900783010608622a7000778a819cf8,0xb18090318301019806333301e668ac4409,0x5230c980404a8cb3088226184096160713,0x5230c980404a0cb3088226186096160713,0x5230c980404a0cb3088226186096360313,0x5230c980404a8cb3088226184096360313,0xc4603301108e6011810c430061e2af5409,0xc4033301122660100d304881878a819cf8,0xc4c03601019ec01300198663c3c79e001e,0xc40c30611a060c1131c0700033c9980cde,0xb0608407e00046026131d8918e006c50e6,0xb0608431e0004182153c5c106c130315a9,0x5460d300003919e61d307000728a0441f8,0xb0608419e00040c241365c110e0181c0de,0xb0608431e0004182153c58306e030315a9,0xc444330100de41118101836781b2e19c20,0xb0608431e00041821528dc106e030315a9,0xb0608431e00040c21d2a5c103c43019cf8,0xb00384c1e00046025023d071483c0c50f8,0xb0608407e00046025023dc114e006c50f8,0xb00c8407e00054038107d39608c067f0c0,0xb0608431e0004142193c58306e030315a9,0xb00384c1e0004502613190f1483c0c50f8,0xc4283181103c7010c087c0f88300e79fc0,0xc00730c1340618121f800306787c0c61f8,0xb060843063034162190c13086f802315a9,0xc01c3301101e44103101c266063a66701e,0xc01c3301111e60093211c398023269f01e,0xb0608430630341a2150c50306e030315a9,0xb0c08460660343203d184070cc31863fc0,0xbc008430630059870483303e0180cc45a9,0xbc00840663005507808c309c4033019cf8],
[0xc0383301103e48096203c7180074f381f8,0xbc0081307800d188942304a98314dc01a9,0xbc0081307800d188942284c98314dc01a9,0xbc0081067800d608d02a070832769180f8,0xd01847014031183181c040c18668ac45a9,0xd0184701403118318180c0c18668ac45a9,0xbc00813078005148982304a91384dc01a9,0xd00c458148010c34c1604070c03679b31e,0xd00344194281603441064c0130f3e7fc00,0xd00c458148190c3401604070c30679b31e,0xd01847014031182982c043006668ac45a9,0xd18040e1426180f80cd8361700c981b31e,0xd0c040594119c43c4066046ccac07800de,0xb0c0921817814cd8c31819903c0061b31e,0x8f80800e8f01e1f860038c060183039df8,0x87c090068783f01c301e00630301860cde,0x4b06c1e0a045c0201a6006051a80a71789,0x4b03c1b0a105c0001e62030d4a4071e0f8,0x4bc0c078a015c023021801a3c2a1a584c4,0x4bc0c078a015c023021801a3c0b1b504c4,0x4bc0c078a015c023021801a0d2a78584c4,0x4b0cc186a105c000720998093b019e0c1e,0x4bc0c01ea105c02342060061c301f1b0c0,0x4bc0c03ca105c023060c00c15253d36009,0x4b18c18ca10dc0206203180c5a131c19a9,0x4b0cc186a185c020320998093b019e0c1e,0x4bc0c036a105c0031203830173437c0c20,0x4bc0c078a015c00306188183523795008c,0x4bc0c036a104c123020c00e1b232f3e020,0x4bc0c078a01dc02302180183c0f7878cc0,0x4bc0c03ca10dc023020c00c1e252b36009,0x4bc0c03ca10dc023020c00c15263d2e009,0x4bc0c03ca10dc023020c00c15262b36009,0x4bc0c03ca10dc023020c00c15253d36009,0x4bc0c078a01dc02302180183c2b79580c6,0x4bc0c036a125c02302038301b342fc0c20,0x49e0c03cb00d6021820c00d98060af5409,0x4bc0c078a01dc02302180180f0f79e0cc0,0x4b0cc126a105c0007209980c3b019e0c1e,0x49b0c01eb2056020c2260078c03801bfc0,0x4bc0c036a125c0230203830173437c0c20,0x4bc0c078a01dc0230218018192a7858486,0x4bc0c078a01dc0230218018152a2b5048c,0x4b03c1a8a105c0001e62030d8a4071e0f8,0x4bc0c03c210dc023060c00c15263d36009,0x4b60c03c840dc021820c10c158630f5409,0x4bc0c078801dc023021801a3c0b3b50484,0x486cc6060485182073801066ce0181c0de,0x4863c630042518201f8013047e006c50f8,0x498cc0a6b005600072098c18360a06701e,0x4bc0c078801dc023021801a1d2a3b50484,0x4bc0c078801dc023021801a1d0b7950484,0x4bc0c02ea105c00312038301b3437c0c20,0x4bc0c06c004dc023061801c152e6d70601,0x4bc0c052a015c02302180183c2b79580c6,0x4b44c036a104c123020c00e1b232f1e020,0x4b10c01ea104c42302060260f233f9b000,0x4b0cc0c6a405c420327000663e0266431e,0x4bc0c062a015c00306188183c2a795008e,0x4bc0c06aa015c00306188183c23795008c,0x4b0cc0c6a485c420327000663e0066431e,0x43c1807aa015c06302188183c2a7950085,0x43c18072a015c06302188183c2a7950086,0x49e0c8269044e0211209f006013389f01e],
[0x4b40c01ea405d020c2460060f8c8783fc0,0x49e0c838901ce021820e700601c26e4c1e,0x48f0ca18901cb020c28658030f0061b31e,0x49e0c82c104ce021860b700600530b6071,0x49e0c8289044e0218209f006013389f01e,0x487cc28694048c213281ce00c3ce60001e,0x498cc8869104e02032387001c43e060cde,0x4983c8b09104e0200e127000714c03e0f8,0x1798903f330466019ff000e07070ec6000,0x49e0c82c9044e021060b61060051cb3641,0x49b0c898901ce020c221f00304c878331e,0x4983c8b09124e0200e127000314c03e0f8,0x4983c8b01124e0208e0a7000314c03e0f8,0x133c911f2384c3220e386188343e060cc0,0x17e0930f30c478201f0c00e071830ffc00,0x9078130ebf03f8201c0c03e1f183039c00,0x87c0007ef1c78e071ce380e073871c0000,0x80f8860fe00031c31d9c670c0c00001df8,0x5103c1e070074008c007867c00c1e7b300,0x50c3c6186107080c306181ec3a319643c0,0x500fc6606407200cc0078660f83999b300,0x503cc780401e00cf02181983c3c679801e,0xc106700330402c1aa23820a46708c41b89,0x500fc6c06487200540078c61f831867000,0x50ccc660601f00ccc066078cc8f6198000,0x50f0c618601f00cc3078078f0a318780c0,0x50f0c60c604f024c187806c71a80a70201,0x50f0c6066067030c0c78066b4ac0678200,0x503cc780601f00cf001e1983c0f6180cc0,0x50f0c6086047020c0c78066f0a80659306,0x500fc1e068078004c00786733c01e7b300,0x560cc1e0481e00c4c3061e130c01860cde,0x5063c6186487240c303181e5393c067000,0x5246c930490e485261236429846c2c19a9,0x5078cf00403e01de003c0f07867ce001f8,0x518ccc60421e10d8c0c63194c30e000cde,0x518ccc6042061018c0c63194c30e018cde,0x51e0cc18409e04d830f03c1500c381cc1e,0x503ccd80481e40db001e0790c30679801e,0xc106700313010603e33010c98f802315a9,0xc1607021106100c23f061c0838f207cf00,0x5043c6606407300cc0078660fc31863300,0x503cc780601f00cf001e6600c0c679801e,0xc4c0700908188c08ac99a67c0086958226,0xc40340e14c0403300d187004c33e01b31e,0xc04370411c01030273c00262c13c0e4c1e,0xc04370411c01061663c0046384447c10e6,0xc103710113010611533030098540e19cf8,0xc04670411c01061247c004c38454dc05a9,0xc05870411c0100c21fc0068275471180f8,0xc04670411c01045663c004c38464b881a9,0xc10371011301071173303008c5c261cc1e,0xc04370411c01071273c00862c13c0e4c1e,0xc04670411c09060647c008a3846c0c19a9,0xc106710313010611e33030098510c315a9,0xc04370411c010516638204638434fa00f8,0xc11441c1401d802450702f1c4033019cf8,0xd0304e01260203330198018cc8b611b2c6,0xd0304e01260203310598018458a631328d,0xd0304e01260203320511018cc8b611b2c6,0xd0304e01260201710598018cc8a631328d,0xc1147101101918011f01b08e06330c50f8,0xc143710111810301f318380cc3c0600cde,0xd01848c1380200fc006210e54e03019cf8],
[0xd0304e01260201b2051401cc68d6149b41,0xd06048073802053810419306387c0c50f8,0xd00348c138020538107013063c406c50f8,0xd00348193802143440461c01f8c267fc00,0xd0064e01260204722183060f0a80a71789,0xd01848c1380a01bc006090c78e030315a9,0xd0304e0126020172051401cc68e6149b81,0xd0304e0126020172051401cc68e6149b41,0xd0304e0126020172051401cc68d6149b81,0xd0304e01260a01b3011481cc68d6141b41,0xd0304e01260a01b3010481cc68d6141781,0xd0600839380204fc00461065c9cc01cc1e,0xd0304e01260201720d98018cc8a611b28c,0xd0304e01260201720d98018cc83611b28c,0xd00c08e1380210f500581067cb09800cde,0xd0304e09260200f30114016c38b0861fc0,0xd00c48e13a0200fc00781063cb01860cde,0xd0304e09260200f30106016c38b0941fc0,0xd0300e03260203720998018cc8a431b2c4,0xd01c48c1380200fc00681265ce0181cc1e,0xd30048612062303131981060fc0181bfc0,0xd0300e09260201f30114016c38b2941ee0,0xd04348612062a0323019e0043b3818331e,0xd0c0480d38020a382063060458e2341789,0x904c48613a0200fc00581063cb09980cde,0xd30048c12062243241b00060f83187f0c0,0xd0c0480d380202782463060c68d6141781,0xd0c04819380208f80c66060cc8f611b3c0,0xd0c04807380203383061860c30f2941ec0,0xd0c0480d380202702463060c58e6141781,0xd0c04807380203303061860478b2941ec0,0xc0314e0126020173051401cc68e6141b89,0xd0604c072c0205341031831e0030ec50f8,0xd0c0480f38020a382003860c30f6960ec0,0xd30040e1206220f030381864fc31803fc0,0xd00349193802143440460c01f8c267fc00,0xd00c4ce12c0200f5001e0078c30e060cde,0xd1804461206210f10118407800f8663fc0,0xd00c44612c0210f501184064c3cf800cde,0xc0434c61206250313019b004f33e603300,0xa4c0820651828c330c8442903c4614121e,0xa4c0820651828c330c8646103c0294121e,0xa4c0820c51828c331884c2306c02341631,0xd00c0781218240f401604060c30679b31e,0xd30048e1226220f131981064f839803fc0,0xa430838050628333c081407c0310a1b28c,0xd01c49c1380200fc00680265ce0181cc1e,0xa4038218560294303c905410c13271b300,0xa4038230560291306c9044918072f1e020,0xd3404861206220f031a01060f839983fc0,0xa430838050628333c081c07c0300a5168c,0x904c49613a0200fc00580063cb09980cde,0xd3100919201a38300d860c063e0266431e,0xd00c4c613c0210f501180064c3cf800cde,0xd00c4d81318240f401600070c30679b31e,0x9403c0305300f80f82c18f01b182819026,0x9460c00c5088e60e62f003c66060ac4409,0x410facc144001b223081a388fe0201c0c0,0x48cca6612010f0233198078050a231048d,0x48cca6612010f023319807a0d0b6318084,0x481ea7812100c620795018c052623c0409,0x48cca6612010f002351887a0c0b6118084,0x9130c0065860b30b327821e33c0061b300,0x28c328663999cc2f001e1980c0c618001e],
[0x4836a7812040c180d5449e230290c70201,0x4b18a0cd24001e0a607360c41e002005a9,0x9130c0064860730b327821f3300061b300,0x48cca6612018f02331980780c0b2310486,0x5330d980007ccc330019866c3c31863300,0x4836a7812048c1a095441e030290c70241,0x48c6a63121000782991c780052623c0409,0x4836a7812048c180d5449e030290c70201,0x48cca6612018f0233198078050a231048c,0x4b06a1b12108c608985c18cc0a101081a9,0x4b0ca1e12018cc083c59998c083001b300,0x518ccc6042185311c3c00184c30e000cde,0x48c6a63121080782991c780052623c0009,0x4e0ca36102198c1130b83014003860331e,0x4027a7812040c0e0cd461e0302c0678300,0x4035a7812040c1a0d9449e230290c70201,0x4a83a1792200cc2c0c1e11e4c8c8180cc0,0x4bd0803f2100c70ac0179a603231960000,0x4d0ca3e10019b038307806130031860cde,0xc0030781e000330331986600c0c6180cde,0x4053a639210007c28d1e78003233960000,0x80f0980290673000c506215c031185328d,0x80f0980290673000c506215c0311a53285,0x80c39808918700c3111425103c46141ee0,0x80f0980290673000c505219c031185328d,0x80f0980290673000c505219c0311a53285,0x13335986781ccc330018060c0c0186331e,0x80c39808914730001d18251c0076141ee0,0x80c39808914730001d18251c0076940ee0,0x488da6432010f02331980780c0a61180c4,0x4889a6432010f02331980780c0a61180c6,0x4885a6432010f02331980780c0a61180cc,0x488da4632010f023319807a0c0b6118084,0x80c39810918730002d18249c00b6160f06,0x800f9900930703020d302a10c83a07cf00,0x8078990090371802610320b4198c0315a9,0x8063990090c700c3810a22903e00ec50f8,0x5a30898d0846019300e061045302341789,0x80c69810918730003908a23c00e6141789,0x5a30898d0846019300a0e1045306341b89,0x5a308987084600d310e2610c3306140ee6,0x83c098028167c00304160342a1c54e404d,0x83c098028167c00304150382c1a54e404d,0x83c098028167c00304150382d1a54e4045,0x8063990890c718020d0c2316083c0c50e6,0x5a30898d084601930280c5106c02341789,0x5ac0883d090606101a8094138062bf0409,0x5a0c89e108163010c280c19c0300a5168d,0x5a0688f10c061802628090de01802315a9,0x8047990090a718020d0c2296083c0c50f8,0x5a0c89e1001e3010c281403c031185328e,0x5a0c89e1001e3010c28140bc0310a5328c,0x83c098028157c00304160342c1c58d404d,0x83c098028157c00304160342d1c58d4045,0x74309780007a30e03e18618333379e0000,0x5a0c89e1001e3000c68140bc031185328c,0x83c098108137c003201302c2e154aac209,0x5a0c8a61001e3014c281c18c3c01863fc0,0x5a0c8b81001e7010c201c19c3301863fc0,0x4683b261024780020c23a287043a801e38,0x468cb2610217800214262607145c40328d,0x4a0989e108163010c681419c031185b286,0x5a09894308163010c281419c030185b2c6,0x5a09896308163010c281419c031185b286],
[0x520d89c308163010c281c19c03018532c4,0x520989c308163010c281c19c03018532c6,0x520d898308163010c281c19c03018536c4,0x520d894308163010c281c19c030185b2c4,0x520d892308163010c281c19c030185b684,0x500d89c308163010c281c19c13018532c4,0x500d89a308163010c281c19c1301853684,0x4605b261024780021822a607046d201a71,0x4686b261024f800218232606846e001671,0x468cb261021f80023026244704cc4026c6,0x4485b2610247800218232606945e001a71,0x4485b261024780021822a606946e001a71,0x4686b2610247800214272507145d001b89,0x4487a249024780020c23a606c43e000f18,0x468cb261001f80021426244704ce01968c,0x468cb260001f80423026244704ca212686,0x468cb260001f804230262447045e01168c,0x420db261021780023026a46704cc6032c4,0x4686b261024f800218272507046d001741,0x4686b261024f80021826a507046d001781,0x4d30e58000784cc0fd6199e3ccc6180000,0x9f004078e78430c0300781ef0f01860cc0,0x46839069024780021c25a507447d000ee0,0x4233d98088644c080d19a67c0001e7b300,0x4687a249024780020c27a507043d000fc0,0x4607a269024780020c27a507043d800ec0,0x4607a249024780020c27a507043d800fc0,0x860c3007c06180c540702a0e08c067f0c0,0x46879049024780021c25a507047d000fc0,0x5603c198480780070019879300c679801e,0x4433919918003c0fc318380030c061b31e,0x74609318109a60ce0f083186060a06701e,0x8660300dc3018184604c22291e00cc45a9,0x5660c318408704063031b071360a06701e,0x8330980482670c0c08460988545e01168d,0x40cc92e1001f80033007ae0730f6603300,0x831898408237060c804308a8645a3061a9,0x464cb0e1001f90023007a60334fe603300,0x83189840822f060c804308c8645a3061a9,0x8303984082a700cc804a0b094588701cf8,0x83189840822f044c804308c8645b1061a9,0x83189840822f044c804308c8546b1061a9,0x8cc0e04060c085447902a0dc0213dc1809,0x8cc0e00461808944f102a19c00379500cc,0x8c03e04060c09507612238103240f00cf8,0x1e38cf8001f80fc71ce380e073871c0000,0x8c30e0047800e30930460981170c40968d,0x8c30e0047800e30930460981162e00968d,0x8c30e0047800e30930428983070c40968d,0x8c30e0047800e30930428983062e00968d,0x8c30e0047800e309304608a2270a21168d,0x8c30e0047800e309304608a2251e01168d,0x8c06e0107800ec0984580e006458a41a71,0x8c30e0107800e189144308a3070c241a71,0x8c30e0047800e30930428982251e01168d,0x8c30e0107800e189144308a3061e041a71,0x8c30e0047800e309304508a3051e01168d,0x8c30e0047800e309304508a1170e01168d,0x8c30e0047800e309304509a1170a213685,0x8c30e0047800e30924450983061c2132c6,0x8c30e0107800e189144288c3061e041a71,0x8c03e01078006509c04a0e007438641e38,0x8c30e0047800e301344609a2370c2132c4,0x8c30e01078006149184288c3170e049a31],
[0x8c30e0047800a149304608a2271e01328d,0x8c30e0047808e30930450983070c2130ce,0x8c30e0107808e189144308c3070c241a71,0x8c30e0107808e189144308c3070a241631,0x8c30e0047800a14930428982271e01328d,0x8c30e0047800614930428982370e01b28c,0x8c038218960703040d183810f302760f00,0x8c06e0127800ec09c0488e006458c41631,0x8c30e0127800e189184308a1170e041631,0x8c30e0187800e0c90c4188e1470a841e18,0x8c30e0127800e189184288c3051e041631,0x8c30e0047808e30924460982270c2132c6,0x8c05e0107800ec0984580e006458c41a71,0x8c21e0047800e30924450983061e0132c6,0x8431e0047800e30924458983071e013286,0x8434e010780061c90c438863470e060e18,0x8c31e0107800a149144308c3071e041a31,0x8c31e0047800624930450983170e01b286,0x83c0b800017bc30c301186023305fe00c0,0x79800fef3019e007c0f80e0767ce00000,0x80f08e00c064f010c398180050a0a5168d,0x8f00a06006630f3030419808fcc6018cc0,0x8330b8000663c30c304198083c0601bfc0,0x902cc0064c81a41642160072c0358fcc00,0x8c30a380107b33303101a07c030061bfc0,0x80f08e00c064f010c3111820c0b18526c6,0x801b8e00c604c0d0638c04e44242f1e020,0x80f08e00c04cf010c3111820c0b18532c6,0x83188806c604c0d0e20de08c0a037a0c26,0x83038830c604c6108e0de08c0a0291e026,0x83188806c604c0d0e20de08c0a029c0c26,0xb3008058381a30f08d861a0d0a019640de,0xb130858021e203f8307820703c01e78cc0,0x83188806862481d0e20be00c0a437c0c20,0x83c08806816441d30247e0034286160ec0,0x80c68e00814cc15303c081c30286149b81,0x83038838c60487108e07e00c0b01f1b0c0,0xb00c81e03860b03d005e10630b00018cde,0x83c0883081348e13025c60005260b305a9,0xb00c81e03860b0dd007e10630b00000cde,0xb05081183b00a0fc00761260c8c001cf1e,0xb01481c038c0a0fc007c10e44e00019cf8,0xc04333003c61531832260607030e000cde,0x82d08818811c8b1342566000333071831e,0xb01890421e03c028846314a062631c01a9,0x90430f00f01d10c630a60184c30e003fc0,0x801ec0426600f18a9982c4c183823c0009,0xbc0080701e0030c28d8c468032729a00f8,0xe0c030063061431b328600703c06183fc0,0xb0608b00036203f070f04066c0f381c0c0,0xb30088301e0029b3011c04c052623c05a9,0x830c89c0809cb810322e6001383381cc1e,0xbc0080461e203502e183c4e183807180f8,0xf80000e60c605318c23801e4f33e603300,0xb18088600a6203f130d84078c03801bfc0,0xc0f01e6079bc0fc0c781e0cccc0003300,0xb030898009e203f430784073c031e78cc0,0xb0c08e0006c00fb0615084c1e350d28009,0x824c8960c01cac11321e60003c31980cde,0xb0118e0006c029b3011c04cc6a501081a9,0xe60000e68c661318c0c1b074330e00331e,0xe6000398819e4c1b000781f0c03679b300,0xe600003e8f06441830318c6530f3e67000,0xbc0080781e0030c2cc8e458132319e001e],
[0xf8000d8009e04cdc328186033c079e001e,0xbc0080781e0014c28c8e4581323396001e,0xe0c00e18219e0c1f020780033331e7b300,0xe0300398281f8007c087999cc00061bfc0,0xe60000e68a661318c0c1b074330e00331e,0xb1809c020cc01560e0230bc7846c201809,0xb0308380618381a41460303f0080c49a71,0x98c0cc0009e04cdc328186033c079e001e,0xb04c8260606380e40c582813c809980cde,0xb00382386019a42540462190f80c07fc00,0xb030838061a380ec1060310a8030658ee6,0x9e00c0600e6070c730e1a793300618001e,0xb03083806183832c0840b04a10d185b2c4,0x798ccc000f807d9e33c00e0767ce00000,0xb03083806183832c0c60306f00c181968c,0xb03083806183832c0c60206f00c0a5168c,0xbc008380606087043d18207c0301f1b0c0,0x8f80c030433c01e7800c0ce671f3ec6000,0x89c0c018099c80e4c107a1fc000679b300,0x1e18033f00f9e0061cc38ce6760c0c6000,0x81f0780186608cccc107e18c003061b300,0xb03083806181036c0860b04e10d18532c4,0xbc00838061808a84f106213c00278584c6,0xb0308380618b832c0c60304f00c025328e,0xb00382386019342c40462188fe0007fc00,0xb0308380618b806c0c60304f00c185328e,0xbc00820e6600a907510c2310320071e0f8,0xb801838061808a84f10621b810279580c4,0xbc0082c06060a3043d482276080067cf00,0xb01882c064c3a02e003028854030e19cf8,0xb804838060c086c46d11a0f44202f1e020,0xb8108380606083c43d11a2750203f1f000,0xb06082186703a02e000e2185c13261cc1e,0xac04838060c086c45d11a0744202f1e020,0xa8108380606083c47d11a27d0201f1f000,0xe0701c188c1e6018c021b07430c9803fc0,0xb01c82c06463a02e00302c05c13261cc1e,0xb01c82c06463a02e00302a05c03261cc1e,0xb014838061c380ec8060288d8030f01cf8,0xb01c8380616380ec80602a05c032704c1e,0xe0700718e01c80c531c676040038603fc0,0x8f006067f800330330619863c3c618001e,0x84707007f0001c0630a63074330e00331e,0xf810041e2f01e0118f01818600f2664300,0xbc00838061808f0cc006e04c10d7950485,0xbc00838061808d8cc103612c0064b48271,0xbc0083806180074cc106604c10d7950485,0xf840071821998c103f0630043338783300,0x84707006f1806c0630a63074300800331e,0x841c7006f0601b0780a80c6530f3e04000,0xbc00838261800f4cc106604c10c7950085,0xf80401c638c126046c4d88ee3e008c5020,0xbc01838061808d8cc103610c0064b48271,0xb404838061808cccc103e10c0076760318,0xbc01838061808f0cc106604c00c2b5048d,0xbc01838061888d8cc103610c0066b48231,0xb401838061808f0cc106e04c00d7950485,0xbc0482066600bc0f011861003300660f1e,0xbc0080e07800614930460943162e00b28d,0xbc0080e07800614930460943170c40b28d,0xe81001d8381920c47c478b8ece0201cc00,0xbc0080e07808c24930460943062c6032c6,0xbc0180e07800e3093046094304386036c4,0xbc0080e27800e14930460943062e00328d],
[0xac0180e07808e30934460943062c6032c4,0xb40180e07800e30930468943051c403685,0xb40180e07800e30930468943170c40b285,0xb40180e07800e30930468943162e00b285,0xac0180e07800e30934460943051c403685,0xbc0080e07800e189184289c2851d001789,0xbc0080b07800e18918430ca2158c2061a9,0xbc008380606083cc7111e60c0031f830c0,0xbc008380606083cc7111e60c003391b0c0,0xbc0080e07800624930460942370c40b2c6,0xbc0080e27800e149184309c2870d001b89,0xbc00838061800accc106604810c79580c6,0xbc0080e07808e30914450983062e20328d,0xbc00838060e083cc7111e40c0031f830c0,0xbc0080e27800e14930450983062e00328d,0xbc0080867820ec0950540e00b438e41ee0,0xbc0080b07800e189145088c3851b1019a9,0xb40480e07800e0c90c438962854d001ee0,0xb40180e07800e30930468942370c40b2c4,0xbc0480e07800e0c90c418960c689801fc0,0xb40480e07800e0c90c438962c68d020fc0,0xb40480e07800e0c90c438962c6cd000fc0,0xa40480e07800e0c91c438962868d001fc0,0xb80180e07800e309304509a1162e003685,0xb801808c7800ec09c0540e20e458c41b89,0xbc0081a0606007cc3111e40d0131f1f000,0xbc0080e07800e30924458982263e0032c6,0xbc0080e07800e30924458982261e0132c6,0xbc0080e07800614930418982370e01b28c,0xbc0080e07808e30924450982270c2132c6,0xbc0080e07808c14930450982270e21328d,0xbc0180e07800e30930450980343e0036c4,0xb80180e07800e309304509a0362e0036c4,0xb06087006303072870c0700601c26e4c1e,0xbc0080e27800e04930418982270e01328e,0xc2601b0180c37829800c43180070e39df8,0xbc0080e27800614930418982370e01328c,0xbc0000e27808e14930450982270e01328d,0xbc0180e07800e30930450982251e01168d,0xbc0180e07800e30930450982251a213685,0xb80180e07800e309304509a2251e013685,0xbc00821c6600aa0f0118e1006310a69b81,0xb80180e07800e309304509a2370c2132c4,0xb80180e07800e309304509a0370a213684,0xb80180e07800e309304509a2361e0132c4,0xb80180e07800e309304509a0351e013684,0xac0180e07800e30934450982251e013685,0xac0180e07800e30934450982271e213285,0xa80180e07800e309344509a2261e0132c4,0xbc0180e07800e30928450983063e0032c6,0xb40180e07800e30928458983063e0032c6,0xb40180e07800e30928458983162e00b286,0xb80480e07800e0c90c4588e2868a801ee0,0xb801821c6600aa0f011861206300c71741,0xb801821c6600aa0f011861206300c69b41,0xb801821c6600aa0f011861206300c69781,0x90e0c00e38c126046c4d88ee3e008c5020,0x9700c098059920c23e478e0b3738003300,0x9700c098059920c23e478e0b3f0001b300,0x94c0c218119980c83f07a6100c0679b300,0xac0480e07800e0c91c45896286cc800fc0,0x9700c098059920c13e478e0b3738003300,0xcf006019818020c300599e08fcc001b300,0xf0c7e00607833c33c6018033336183300],
[0x9438c180113909c31e63e00d8b801001f8,0xbc0080e07800628930428982370e01b28c,0xbc0080e0780060c930428982370e01b28c,0x9e18c30000f807c61cc38ce6760c0c6000,0xbc02838261800f4cc106600c10c7950085,0xb80180e078006289304609a2370c2132c4,0xb80480e0780042c90c4189e2c70d800fc0,0xb80180e078006289304609a2361e0132c4,0xb40180e07800628930468982361e0132c4,0xb00c838061808cccc105e18c0036958206,0xb009838061808d8cc107612c0062b70601,0xb821838060c0878c6103642c0062bc1809,0xb8308380606083cc3101e60c0032760f00,0xb803838061808f0cc106606c00c4b500cc,0x8330b8001863cc03c066106c083001b31e,0xb803838061808f0cc106606c00c2b5048c,0x83c0b8000782e04c301e056302218580c6,0x83c1b8000783f00c301e056302218500c6,0x8381b8000783f00c301e056302218580c6,0x8314b800183bc6036061948c0a00120cf8,0xbc00808c78006a0944540e00e458c41789,0x8330b80018628cc3c06611ec083001b300,0x8306b8001e028340d87815230290c70241,0xbc00808678204b0990540e00b438e40fc0,0x860ca0e030198f263301b014030e060cde,0x8d80a0606262dc0e0c01c060c0c981bfc0,0xbc00808e78004b09c0540e80f438e40ec0,0xbc00808e78004b0990540e00b438e40fc0,0xb801808c78006a09c0540e20e458c41b89,0xb801808c78006a09c0540e20d468a41b81,0xb801808c78006a09c0540e20d458c41b81,0x807cac0002798f26c027b07430c9800cc0,0xb401808c78006a09c0548e00e458c41b41,0x84f0a60021e0fc230e1e6000f0f1860cc0,0x81f0ac0009e17c230c9e01f0f001860cc0,0xb401808c78006a09c0548e00d458c41b81,0x81f0ac0009e17c270c1e01f0f001860cc0,0xb0608700630307284cc0700601c26e4c1e,0xb00c88e1841ac01c02580187cb09818cde,0xb0288700618301e81ca0680280f8f41fc0,0x8e01a01c1e03c1b0c06011030290c69b41,0x8e01a01c1e03c1b0c06011030290a71b41,0x8e01a01c1e03c1b0c46011030290c69b81,0x820fb8001e03c0c0cc32150302c0e58300,0xa3033060de0133003e060663c3c6798000,0x8a30a38060617c08cc81c070c001e7b300,0xa221883180323012861c600c6a631881a9,0xbc00809c78004a49c0580e00d469a01b41,0xa2218831860201909a1c600c6a531881a9,0xa221883186020190961c600c6a631881a9,0xa2248831860200d09e1c600c3a329a00f8,0xbc0080f07800498918428cc3151f0001a9,0xa03c8e01860200d0ce1801853a3396001e,0xbc00809e7800e309a0540e003438601fc0,0xb0508418670340ee000e438606c261cc1e,0xb81080d8780048c90c418e62c4cd80031e,0xe0301086281c23140f06161b04c878331e,0xb80880e07800e189184309c1168a201789,0x120f141f099a8330c0e0780300c679b300,0xb80380e07800e309304609630518603684,0xb80380e07800e309304609611708603684,0xb80280e27800e24930460963062e003286,0xb80380e07800e30930460961162a203684,0xb40280e27800e24930458983062e003286],
[0xb40280e27800a24930458983063e003286,0xb40380e07800e30930458981143e003684,0xb80880e27800a149144309c3069d001b81,0xa80380e07800e309344609a2270c2132c4,0xa80380e07800e309344609a2270a213684,0xb80880e27800e149184309a2870d001b81,0xb40880e07800e189184708a2870a241789,0xb40880e07800e189184708a2851e041789,0xb80c80e07800e0c90c4189e14689801ec0,0xb40880e07800e189184708a2868a201789,0xb00c80e07800e0c90c438961468d021ec0,0x10c7078f07c0c1cce1fc7f000000001df8,0xb80c80e07800e0c90c4189e2854d001ec0,0xe0c01218306408d4321198123c0469c31e,0xe0301218306420d43241861833081e0cde,0xe0c01260318402d4c20598107c0163ade0,0xb02480b07800e0c90c538c63478b0200f8,0xa40c80e07800e0c91c458862864c840fc0,0xb40880e27800a149144708c2869e001b81,0xa40c80e07800e0c91c458862854a841ec0,0xe060123034c421d462438c107e00039df8,0xa40c80e07800e0c91c45886286cc800fc0,0x740391981182332b0201c610cc36180cde,0x458390d9108103c87ec1c20606cb81cc00,0x7103847846008f02f099966c3cc018001e,0x4383907922002cd2ce41e003c70806001e,0x4607f0c00cc181de03c003018070effc00,0x4307d8308700c1cc61b05c000803039df8,0x7160841e448083c270b61d8e083001c0c0,0x40c796612040c1dc1e07980c0886141fc0,0x423391992800b0db0e818610cc0618331e,0x423391992800b0d70f01861000c618331e,0x4c83c660826210fc00180e08343980331e,0x40ccc660e00023cc30599e083c0001b300,0x4c07e58009c30624615064007c00f381f8,0x4133c398e0008cc4f161b870c00618001e,0x4cc0e41809831c24c10621983407818cde,0xe0302e00461d3020cf80018c3c3618331e,0x5033cd8008660c1430e1867330079e001e,0x50c3c61821863010c381818f0f01860cde,0x5603c360026780053039b617003860331e,0x5603c0784a07100630198787c33e60001e,0x5618c0c648270107800d8c6471b2ec5020,0x5603c19848074000f061999cc306180cde,0x50c3c61860070000f1819e0f0f01860cde,0x41c3ca1841863004f2819e1f0001860cde,0x48c3a6312102c0d28e1c600c4a031c10e6,0xb0098700630305a85804f0060151caba01,0x44c38e18418330f0f180000f0f01860cde,0x48cca661201ac3123e19e00c083619b300,0x48cca660201bc3033c19980c3c36183300,0x483385182202d0d2ce4660030b0818331e,0x48d0a6192102c0d28e16600d0a019640de,0x48d0a6192102c0d28e16600d0b019600de,0x63c02e06407d00e333800600c0c679b300,0x44c0ae61001ac3033e19818c3c36183300,0x3318e60061c109f08183980c0a00f381f8,0x67803c3040fe06061c3000e0778f039c00,0x30f0c4600e6140cc33981980300061b31e,0x30f0e060266180e43301a610cc0061b31e,0x3780e30033c007e1800f80e0778f039c00,0x26c3c206a60203283e60261300c1863fc0,0xa4308380906202f044e04198330185b684,0xa4308380906202f08ce041941301a532c4],
[0xa4c0820691428c330085c5104c06940ee6,0xa4c0820c91420c73008745105c06341b89,0x920cc102491158158706904e08c2054345,0x9206c1104b015815a307102e1852034389,0x9203c11043215815a305908e487201c2e0,0x9260c10448c14614533010498e00a594e4,0x9260c10448494614533010498e0084d873,0x9260c10440c94614533010499e108c5833,0x920cc104490954148706105900ac06f0c4,0x9260c10240d1451463301058442304d863,0x9260c102485145146330105862130cd0a3,0x9260c102485145146730905866030c50a3,0x9260c102485145142b30103842130cd0a5,0x9206c1024941541543031119805c075849,0x9260c10448c145146330105844132554a5,0x9260c10448c145146330105840332dd424,0x9260c10448c145146330007840332dd424,0x920cc1044b0154154306105910ac02f08d,0x920cc1044b0154154306103910ac02f08d,0x920cc1044b0154114b06103900ac02f04d,0x9260c10448c145142730105852230d5065,0x9260c10448c145146b31103840130cd425,0x9260c10448c1415427109058460305d0e4,0x920dc1044b0954114b06103900ac067045,0x920cc1044b0114514706105900bc066486,0x920cc1044b0144544704905900cc05f086,0x920cc1024b0154154306105910ac02f08d,0x920bc1084b41541543019119004c01ce26,0x9260c10240e1429417301218250182f08d,0x920cc1024a81489187061219005c05708d,0x9260c10440e1431433301218211125e486,0x9260c10240e1429417309218250186708d,0x9260c10440e143102f3012182511266486,0x9260c11040b141943b3412381500c2da09,0x9260c10440c9431433301218211125f086,0x920cc1044a81581583060239003c25708e,0x920cc1044a8148558306121900ac01f0ce,0x9203c1104a81491493019219408c03ce38,0x9203c1104a81491493039219008c03cf18,0x9260c10440c943102f3012182511267086,0x9206c11042895815830312190098235631,0x9260c10240e1431417301218250185548d,0x9206c1124a81581487031219008c02da71,0x9221c10440e1431433301218250125f0c6,0x920cc0064a8158148706121910ac42f08c,0x9061c10440c942542b3012183501867086,0x9205c1104a81485583031219006c04da71,0x9221c10440c9425433301218250185f086,0x9205c1104a81485583031219008c02da71,0x920cc1044a8158148b060239001c25708e,0x9061c10440a9415433301218350185708c,0x9260c108484946142730109856024c5871,0x920cc1044a8150540e06921910cc057484,0x9260c10848c1461463300078403325d4a4,0x9260c10848c1425427301058422305d0e6,0x9209c1044a8148548b06121900cc05f0c6,0x9260c10848494614273000d852234d5061,0x9260c10848494254633000d852234d5061,0x9260c10848c146146330007840336dd822,0x9260c1084849461463300078422345d066,0x9260c10848c14454632080d840226d5c28,0x9260c1084849461463300078402345d862,0x9260c10848494614273000d850234d5861,0x9260c10248c14614273000d8402345d862],
[0x9241c10848c14454633000d840226d5c28,0x9031c180486942953238103c1301813285,0x8b03c0608667000cc07801ecccc061bfc0,0x4f00e00e0603f03f000380e383871c1df8,0x9260c108488942942a31109866022c54a9,0x9260c108484942942a311038660304d0e2,0x8b03c800866603dc0260060cccc061bfc0,0x4338860e0600fe0fe1e3f8e00000001df8,0x206743c130380601fc3fbf1f8070e00000,0x9260c10a48c142942f311098560304d0e4,0x260c4399c60000d83e86181c0036183fc0,0x9260c10448c1451463301050b80c2c50e6,0x9203c1104b01581543019115884261ed26,0x9206c11049095815430311158802c2f849,0x9203c1104b01581543099112884265ce26,0x9260c10448c145146b231031881c0cd823,0x9260c10448c145146b231030980c0c5863,0x9260c1024851071433281050590c06684d,0x9260c1044861071433281030a91c06f485,0x9260c1044861071417281050a90c02f04d,0x9262c10248d1451463221051881c0cd425,0x9403c2405600b60b620dd41041b071d026,0x9268c1024871059417281110690c02da09,0x9268c1024871059417281110590c035a09,0x9260c1044861065433281050b90c267086,0x9260c1044861065432289050b90c066486,0x9260c1044861065432289050b90c267086,0x941cc2405680b0ca8e07d41000f19640c0,0x9260c1044861065427281050b90c267086,0x920cc1024a81489587029215080185708d,0x920cc1204a195815c30e10743801863cc0,0x9260c1044829071433281050a90c02f04d,0x9260c10248a1069467209091882c0d5425,0x9260c1044829071433281030a90c02f08d,0x9260c10448a1461447209090a80c0c54ad,0x9260c1044829071417281050a90c2670cc,0x940cc2205500b0cb0e07d41100f1964f00,0x9260c10448a1461067209090a81c0554a5,0x9260c1044849065433281050b90c267086,0x9260c10448a1461067109090a81c0cd0a5,0x9260c1044829461463301090380c2550ec,0x9203c1104a815814a3019211884065cd26,0x9260c1064861071437289050a90c067484,0x9260c1064861071427289050a90c066486,0x9260c1064861071417289050a90c06548c,0x9203c0184a815815130192154880e1de18,0x9260c00648a14614633010b0b80c4c50e4,0x9061c1044861065433281050b90c267086,0x9221c1044860075433281070a91c06f084,0x9205c1104a815815830312150880a2da71,0x9221c1044869071433281030a90c06f085,0x9260c00648a1461467109090a80c4cd0a6,0x920cc1044a8118558b051215081186704d,0x9061c1044869075433281050b90c267084,0x9221c10448a1065463301090a81c05d0a6,0x240f2546561ab0303090541100f19643c0,0x9205c11042891855830312150890c35a31,0x920cc1044a8958158b0512351801866486,0x94b0c280546083c83e19c1940338783300,0x9260c00c48c14614633000d81063cf5409,0x9203c1204b01581583019215884161ed26,0x920cc1064a8158158b0512351801866486,0x9218c00c4e017017030c043a10631899a9,0x920cc1064a8158140f051211180186f484],
[0x920cc0064a8158150f0592150801a67484,0x92c0c01849814c14c360015230c79500ce,0x9214c0064e017117030a007a00331c1cf8,0x9205c0604a097017030305188300a71b89,0x9205c06046097017030305188310c71b89,0x9205c1044a8118558b051215081186708d,0x9205c1044a8118558b05121508118670cc,0x92c0c01849810c508f41819300d7958084,0x9218c180483141541b0c18141a031345a9,0x920cc1204b0158108f02921508318570cc,0x920cc1204b0158148b05121508118570ce,0x920cc1224b0158108f029215083185708c,0x9206c18049814454a30298148801d81789,0x9260c10848c1461463301091582c2d502d,0x9260c10848c1461463301090582c2d506d,0x9260c10848c1461427301090582c2d5065,0x920cc1224b0158148f051211180185f086,0x9260c10848c1445463301091582c2d502d,0x9260c10848c1445463209091482c0d542d,0x9260c10848494614633010b0582c0d5065,0x920cc1204b0158110e0592151821a67484,0x920cc1204b0150518a0592151821866486,0x9260c10848c1065463209091481c0554a5,0x920cc1204b0150510f0512151821a67484,0x9218c00a4e017016830880da00631c15a9,0x920cc1204b0048d583051231180185f086,0x9260c10a48c1461467209091482c0554a5,0x920cc1204a0958110f0512151821a67484,0x920cc1224b0158110e0592151821867484,0x9241c10848c1445463111091482c0d542d,0x9241c10848c94614631110b1482c0d5425,0x9260c10848c144506b301091582c2d502d,0x9260c10848c146506a309091582c2d5025,0x9260c108488946106b301091582c2d502d,0x9260c10a48c146106b209091482c0d542d,0x9260c10a48c146106a309091582c0d502d,0x9241c10848c946106b3010b1482c0d5425,0x92c0c018498108d4c341019300d7b58084,0x9244c00641a10b14c344007300f6f58200,0x9260c10848c146104e119091582c2d502c,0x9250c0064861271433480070c93c07fc00,0x9260c10a48c1069467209091482c0d5425,0x9430c0805c00e0ce0e19e800c30e06331e,0x9260c10848c104d463211091483c0cd832,0x9230c1024851431433181854281606b685,0x9260c10848c104d463019091483c0d542c,0x9203c18049414c14a301981488417a0ee6,0x9260c10848c104d462119091582c2d502c,0x9260c10848c104d067211091483c0cd832,0x9260c10848c104d467219091482c0c5c30,0x9260c10840c90694631110b1483c0dd424,0x9260c10840c904d463211091483c0cd832,0x9241c10848c946506b111091482c0d5425,0x9203c18049414514a3019814c801f81ec0,0x9260c10a48c1049427211091482c0c5871,0x9261c10848c104d463019091482c2d5828,0x9261c10848c90494632110b1482c0c5831,0x9230c18248514314361898541806063285,0x9203c18041614c14a30198948841780ec6,0x9206c18041494c14a30318348811d81b41,0x95c0c01859808cc8ce61c600c0379e001e,0x9540c01853808cc8cec1c600c3cf81801e,0x9221c10848c106906b3010b1483c0dd024,0x9206c18249414c14a70298148801d81b81],
[0x9206c18249414c14a70298148801d81b41,0x9260c10840d146106b301091483c05d066,0x9206c18249414c10a70298148811d81b81,0x9201c1044b0158158b05121508118670ce,0x9260c10a40d146106f309091483c0d5024,0x922cc180491940d50f260610390598031e,0x9244c120483902d44f281090388c05de20,0x9270c1064a61431633580870c038003fc0,0x9250c04648e14314b3500270c033f7c000,0x9270c1064861531633600070c03601bfc0,0x9260c1224071419457281110688c06da01,0x9241c120407141945b281030688c075609,0x92b0c0064861331433580070c430783fc0,0x9244c120405901d44f2a111038cc05de00,0x9264c120007901d44f2a111038cc05ce00,0x92c4c01641a10d14a34400730076758220,0x92a0c00648610f1433500070c333ff8000,0xc8132218a60603c8825061813231f7c300,0x98600c31330606041c43a0e87e03039df8,0xc4c04070503c81f3001c20fc0380e39df8,0x98600c3103c780041c43a0e87e03039df8,0x878000f13300663860f000e07070e39df8,0x9e0003c1cc0198005c0782e0f171ebbe00,0xc8300780a0663c0c0a81582300d18536c4,0xc8300780a066304c0a81582300d18536c4,0xc8c40630a01ef000d201e30072437c0c20,0xc8300780a02e3c0c0a81d80310c181b28c,0xc8c1060ca186f000361841c31296d70201,0xc8130618a50603cc429041823c01f7c300,0xc80c0466aa060f080f20067803cf81801e,0xc9300586a0663c040e0658730c01863fc0,0xc89806c0a0361e0a06036c01898c0315a9,0xc89806c0a0361e0a0602ec01898c0315a9,0x8e38038ff0387e07e0e0381c0000001df8,0xc4303181101c7010c081c07c030186331e,0x66089c20821a0ce4a02234160139681226,0xc4184303c020980667c00c2192288550a5,0xc430420dc040b004db0338130082b70609,0xc4184305c02098464fc00c61a6088c502c,0x88c38861186230c0fe18618333379e0000,0xc4034219c100a4103f8616023331ff8000,0xc4034219c100b4007f8616023331f78000,0xc40c40e1c200e040f7182824c2af810085,0xc4134219c100b0103f8614013231f7c300,0x880fe0802c1a0f38c0a00984f3cf800cc0,0xc4034099c200c4103f162a0432cbf04c00,0xc40340b9c200c8103f0e2c0430fde040c0,0xc4034099c200e4007f162a0432c9f04c00,0xc4034099c280e0103f1628053309f00f00,0xc4304099c200c0c0bf06286703cde000c0,0xc04530311c0606091a90c8c385ee201809,0xc0163303124e60085a3041b806090b3a41,0xc40340d9c200c4103f162a0432cbe04c00,0xc4134099c200e0103f1628053309f00f00,0xc41340d9c200e0103f16280530f9e04f00,0xc86041398419c021b1481c66cdc00040de,0xc0344097c200e010cd05a987433d600206,0xc41340d9c200e0103f1628053309e00f00,0xc40300f9c2004c103f0e2c0630fde000c0,0x80f0f800186033023d98466c083001b300,0xb10398601663302b008641903306180cde,0x9301c08844892c12d382084a872844062d,0x9301c08845890c92d382082a872844022d,0x9304c08444892d12cb83082a8708040633],
[0x9302c08844890c92d382082a870844062d,0x9302c08845912c12d38208429718240233,0x8c1ce300131b04e80c304c1106cb80401e,0xc41c40c7c400c4117231d006cec260401e,0x9302c08244b12612678088ca4588106823,0x9308c0a0445920d24f88090a4438124e26,0x9304c08445812d124b82012a9708048a65,0x9301c08444890d12a384084b274884062d,0x9302c08845912c12a30088cac718240313,0x9302c08245912512a38408485708041665,0x9302c08245910d12a3840849174884062d,0xc5844407118612160dc1c50403091a0ee6,0x9301c08845810c50b384084a2748a4028d,0x9302c08841192c10a784088a4708640354,0x9302c08845192c00b784086b0748840254,0x9304c08445812d12ab82082b07182402ad,0x9304c08445a12c12a38408893708048e16,0x9304c08245810d12a78408492618840a65,0x9304c08445212c12a38408893708048f16,0x9308c0a0447109525b880908666c00e049,0x880f88e1801ae01532384064c33e603300,0x88638e01028203d07f880c00f8ca667000,0x880f8e21801a1b1173880066ce03e1cc00,0x880f8e81801a1310f3800063cb09f80cc0,0x9201c08c45812a12cb81088ac718240313,0x9620c180496043c13f21a208cc02780f00,0x9640c1064b804f02f3462603383806001e,0xc80c2703900a62918a28f001c60a06708d,0xc8032711904260d1822c7081360a01ed26,0xc980246190125c1132054618005980968d,0x889824c1940a1e041a036c01898c0315a9,0x889824c194221e040e01ec01898c0190e6,0x880d2701904a619182287001628a275601,0x888c24e196020f040e21e600ccc6000cde,0xc80d27059080629182315020c61a067045,0xc860270990227810620e700601826e4c1e,0xc850201f841a171c438001e6ce0381cc00,0xc8602701902270504e0960862182cc5438,0xc988240f908260d182324078864a01e1f8,0xc860270190327810620370060110cc45a9,0xc80c2407908260d1823040f8864a81e0d8,0xc8112701920266101a307003805c0315a9,0xc80c27018092631182285021c23245f046,0x881c2701928263100e307002c13c01cc1e,0x38c0c2a0e06080c04d907401c033964c1e,0xc9802439908263118228c158162a06548d,0xc9802439908a631182284158062a02f08d,0xc9802439908a631182284158062a02d48d,0xcb002871a102c6031051e06c4a031c10e6,0xc9012439908263018a284178062a266486,0xc980242d908a0391a22840b8068b035409,0x5019c980091286b30890e08a11829c9025,0x88432459930203d24218418133fc6e0000,0x5740d0e00461a0e0ce460603cbc801801e,0x84f016061e1ecc130e606000c0c1863fc0,0x9e0000f8c1e18cc60ca1b194c30e00001e,0x8c3007060b9ee001cc27c1e700c9803300,0x5230c98008628c33008641901c0631328d,0x5230c98008628c33008641b02c16113685,0x5218c8c008328631808340d8160ccc45a9,0x5230c98008628873008641902c0611b2c6,0x5230c980085a8c73048361046306d40222,0x81f03018c6660cd802801e1f003061b31e,0x93c01818786330f00c18060333379e001e],
[0x813c3180c781b318328606130c00618cde,0x813c49811782033330984610cc00618cde,0x5230c980086a8c73048641902c06113285,0x5230c980086a8473048641902c06113685,0x8d300586079eb004cc07c1f30c01863300,0x52d0c838081aa8303089c47002c1f7c000,0x520cc8600a1a9331c081c078030e60331e,0x5203c8180a8284f070b04c1800cb81cc1e,0x5206c98009428172209846108c00a71789,0x524cc8e00c1aa332c0a1c070030800331e,0x52d0c838091aa830b089c07000c1f7c000,0x1833c0782a18e0d531c64604030e00001e,0x660cc1e0081e0017008786733001e7b300,0x18cc43e0287883d4cd19d810000061b300,0x183340f82a18e0d531c64604030e00001e,0x9cc43e0287883d4cd19d810000061b300,0x660cf0600a1870183266060f03c0600cde,0x1e30f18009e04cc43081b99c300618001e,0x1670c0783a1970043ce60188c300600cc0,0x13838718231898d1b1367001060a0040de,0x170c8e60027923c1ce5988083438003300,0x9cc85e0287883d4cd19d810000061b300,0x8187e0106c0314299001c0f8860a01cf18,0x81e0e020631303283088502520b344f046,0x8138e0806c0109a81818c316005cc881a9,0x8270e100780113203c380660fcc661b300,0x812ce0806c010ce80c1e4196013c6e001e,0x801fe200609b18294046519038c267fc00,0x8138e0806c0909a8181c4316006ccc05a9,0x81c2e0086301068864c1f02461828cdc20,0x80a3e20066010528e003c47c02329c10f8,0x81c8e02063010368188c70058052c2f841,0x81cce020630102e81c8c7085803261fc00,0x3f61874618c32c321801e333379e0000,0x60f60674198332332801e1f00f061b300,0x60f22674198732332801e1f000061b300,0xc0f1986451bc328b008060c3b319e0000,0x50f60674998332733001e1f000061b300,0x50f22674198732332801e1f000061b300,0x208f781944601c03c181d863cfc0000cc0,0x9350c04644e13312b3b00268c0f061c000,0x9340c01445811c528b21818b03d1a60084,0xec00039819844c083d07e18c003679b300,0x980cc0023c01449e06898181a60a46f404,0xee0000d80c1c04e7800e3c1500c381cc1e,0xe84001661464230d0d81d8630b0018331e,0x9302c09045112c12a384084947082216ad,0x9302c09045112c12a384084947182212ad,0x9302c09045112c12a384084857080296e4,0x9302c09041912c02a78400685708429264,0x9302c09045110852a384084057082212e4,0x9302c09241912c12a38408695708421624,0xb04287006183032834a0506300b998b284,0xb0588700630300e80c8a510500b2e3ec20,0x9980802d13066011813042d80151caba09,0x98e0820f14c61814610c50f60800039df8,0x9838820f15060617016044f18200f381f8,0x9828808f1c460c1501c041e70078e41fc0,0x8c30a600047f20c1318649883c0601bfc0,0x8c18e040183b01cf01e054018380f381f8,0x8c60e100183b01cc618c50060e03039df8,0x8c30e08004782ccc304789eb3738003300,0xb0708c000a62630e332036003038603fc0,0x7b0cc06c1841c1e02a00184c03860331e],
[0x87c0a018219e30d0c386000333379e001e,0x87c0a018618630d0c186006333379e001e,0x22334879c6004010f09e207cc00679801e,0x26074e31c300201c624c0c0e0870039df8,0x21874371f00010061ca3b7178008001df8,0x40c78671e000c1cc1c7c1f0c0c00001df8,0x107820c6bc0580e0008a0f054638e010f8,0x3f18661e1bc0c33c661983c3c6180000,0x3f219e981f0300c0a1d064c8c6180000,0xc1c0380491873004111426182092b516a5,0xcc02205a950702844068e401dc31964084,0x500fc980498640c3c106279c3001860cc0,0x5215c98249064913010c608a21a31d042d,0x4c18e0c0083107a860334c10678aa00409,0x4c03e0180b0114e88c2e459500fde04000,0x4c03e0180b0114e88c2e459500fbe04000,0xe0841c1082c2587410401c354882417055,0x5182cc04414261381028161493093116e4,0xe0841c20819a42f410301172790c0ba220]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L18 : List (List ℕ) := [
[0x1ff01ff03fe0ff87fc7fcffbffff000000000,0x18c3030c38187e180c30c3181e06c0c0618331e,0xc033c3037801e0000f00f1e07803c3c679801e,0xa460c980201aa30660084930f020c2aa855245,0xa461c9812028a316608821327081160b0060ad,0x10e0701f8638f8e3b8e38e0e0381c0000001df8,0xa063c60c3221c88183018c078a713e03e67000,0xa03cc3c03007c018f000f1986660c0c679801e,0x13d00c03006181818b30b0d1e46600c0618001e,0x19023220c532100f910254306046530f9f07000,0x19023060c528180798829020e087900f9f070c0,0x13e00007c307831981cc60ca1b194c30e00001e,0xa0f6033a4660664b33400785e1000f061b300,0xc1e6066a0cc0cc4662804f07c01e060ac4409,0x90f2133a0660e64332c00787e00f00061b300]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L19 : List (List ℕ) := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_3_0 : List (ℕ × List ℕ × List ℕ) := [
(0xc118700258287041222e08c225f086,[0x1488aa7ba0d,0x169340023a9ac,0x273240f815ac,0x1a6141e959c20],[]),
(0xc1c270024639804122a98e008550ad,[0x1e17206d31407,0x18f094c0190e9,0x2273d406a4c8,0xaa1b1e1490f0,0x1cc385661894f,0x14f081c6188e9,0x1a67a12570482,0x1287b4ce28444],[0x19485b87023c27680a9608ab84055,0x11a93a14f5b8c51400160cf9040d1,0xcc93a04f839806a8ab2052204121,0x198828069205e76b970508ab85091,0xd4d7c0ce3aca442420608ab86045,0x29a273c8829c0b484d060cf907005,0xd8d0a4c039564441ee508ab87081]),
(0xc1187002186870412a0e18d2057085,[0x15a18331c8d,0x1c123d6803465,0x16040864329cd],[]),
(0xc118700a582870412a0e085205708d,[0x165531c480061,0x132ce880dac,0x241a90e60165,0xf408ed224ce,0x802a9ee60869,0x120614c753e04,0x121831a6280ea,0x93c1e6289ac,0x8073d4512468],[0x1c0f5b84668c302a544430d8804a5,0x41860914039563125ee434e880c25,0x1d2f641047142d028c258cd600c85,0x82e83c89581032b0c7534e640ca1,0x14e41990f641c14880b534e883601,0xdae83d0a01c8b494c1130d889601,0x15d06bd6649c4c5008140cd60a601,0x16f1b946088f061528234e64b401]),
(0xc218601834d0bd503a11c231964000,[0x41230cb04065,0xaa41c227c00d,0xcc12c030b890,0x5009d6043145],[]),
(0x821e86850b040d51ba71c201964000,[0xaa41c22681d0,0x49284833bc0e,0x647a4c10144c,0x1e508dc95b044,0x223a00a299c9],[]),
(0xc11a7002582870412a2e18c2057085,[0x227b48e48106,0x2f3b46833809,0x161400836b1c6,0x1eb438c21b480,0x18f09c8331409,0x26ad30428ce,0x1c41a14b0880f,0x8d4082f325cb],[0xd84024d03b5e14156e508c0440a9,0x1dc60bd64535031019049513c40c5,0x3cc820c2a6b8058312b3886004119,0x3d09328256b80b80c876086186111,0x18704304e2902f680ea5a4e507081,0x39201308d83ce11ad4641480c7101]),
(0xc2e06060a3e2f121b07300c8060cc0,[0x881820a28826,0x1400c0ed22c43,0xa65b0ee22403,0xe07b4ce12d2a,0xc5431e91b804,0x83440cc52c02,0x74b4ce0ade2,0x20a2096043461,0x416a92f020f0,0x532d2e19d84,0xe49d866acaf],[0x2de84b201039aa28c8231d0c80195,0x1d051aded8398401941124d044095,0x1d051aded8398411941024d004294,0x2a0d5b1c733d231148102025c8980,0x29e549dc45c0c3135010302008984]),
(0xc218601838e23d283c18c132067000,[0x4182906580e5,0x221ad0c04085,0x2281d6540d46,0x22829803acc5],[]),
(0xc2e0606023f0f121b07b00c8060cc0,[0x1074bc41301a5,0x1ed1254743820,0x41534907a007,0x1ed1254743801,0xc55b0ee22403,0x41441ed1a924,0x417b40a4c0e8,0x83040cc52162,0x1c83256f634e5,0xc502d2e230e3],[0x56668e0503c8249d0c538a9c4095]),
(0x501f96010c300c782193cc31860cc0,[0xa6681243bc68,0x32244c6b9e6,0x417310a22c03,0xe85a8d00b402,0x5340895b5e8,0x413b96a1b104,0x640bdcc2a446,0x837a44c33805,0x220396722903,0xe82adb00a8c2,0xa61b5e944087,0x830244c6bdc6,0xc55b5e482468,0x1ee1a44c32c85,0xa604089435eb,0xa6040693bda8,0x227b1a45386b,0x16e0a9e764102],[0x41ee6b16a49cc520c4102132c3300,0x25cb7a9b0614831040732132ccc00]),
(0xc2e0606023d1f121b07b00c8000cc0,[0x1072002233c65,0x832ad0c040c7,0x83140ea02c28],[]),
(0x8660841fc00130599e08fcc001b300,[0x414388330205,0x9070c0713101,0x22721251b4c4,0x222b5c84c0c0,0x834402262dc7,0x64440070b1c2],[0x256e2b60f510c10218311c6500187,0x38ef82d4d62503114810189509083]),
(0x898611e63c183e86061c0031860cc0,[0x830296133845,0x12c6a206380af,0x10763ccd12401,0x225bd403b1c8,0xa60410d2258a,0x83029c282c26,0x644c16e32805,0xa63a58d1c104],[0x298d49467219e25a2010382180554,0x320f7350938c45228c102d24805c4]),
(0x8730233d78087e0fc0060070ec6000,[0x432040b51cae,0x432b96154080,0x430ac1021cc5,0xe60412d1ad82],[]),
(0xc10c300a1c311840a50f0c51041b89,[0x18e129e958083,0x20f331a9010a7,0x4f00d243b1c8,0xe1a90113564,0x205a14e2b467,0xa0819614a0ed,0xcd0148943e01,0x4c00d243bd4b],[0x4443a0c0824ab68dea638e64482c,0x39e410607198a953168034d744852,0x486381456886b831e9438d884864,0x10ad0a047825e652d801b8d4c4868,0x505011c919c4b83cca6b0df44912]),
(0x8f0000ff86061cc38ce6760c0c6000,[0x85424625002b,0x430b8f0400c9,0x6e088e648208,0x1254104100d4b,0x203088c7201c5],[]),
(0x8998119d3c043f07a01c030061b300,[0x222292e5c060,0x410408e2a926,0x411a92e2c08b,0xa6581a713101,0x53344a64168,0xa60344a62e08,0x837a56770500,0x1202390f13061,0xc5541616b040,0xc55b42a38208],[0x29696350f8040520c47338608460c]),
(0xc070700211b16040a4cc6d841005a9,[0x12868443041ee,0x242b8e8501eb,0x140339844acad,0x9335825406e,0xf41062718e5],[0x39af4c0eb4154c10483018bb85085,0x1c050890a72c8933dac80cd8c6091,0xcc8384b073c4d22d2c500f987081]),
(0x8760207e0f160da1ce00c0c9800cc0,[0x12e120ea5bc20,0xc553c086b127,0xc56350f1a804,0x64040cd59d82,0x223c12e22d43,0x2202d48825c4,0xc53b52f18144,0x414b80b54107],[0x190473da260067594304a91bc0155]),
(0x84d82c1e63118d29c398060a00401e,[0xa63a864101e1,0xee118aa03c2b,0x14f214c76b860,0x222b93052c07,0xe60296223823,0x83681ea49ca8],[]),
(0xc070700a11b1604024cc6d841005a9,[0x10a72da12c004,0x812ac0861dca,0x18d1c0c00a849,0x1640ab4a8e3],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_3_1 : List (ℕ × List ℕ × List ℕ) := [
(0x8598099e3c103d87f803000061b300,[0x831380b53c29,0x830a96e3bc49,0xe80348a625e6,0x6403c4e42967,0x834a84e38028,0x2272d2301490,0x8363d28728eb],[0x320f3b96830c45204095352483301,0x354b730c741483104104bc25cb101]),
(0x8718039e6c103d27e8030038603300,[0x2221d6e54060,0xc55c10c13401,0xeb0c08e28046,0x16a19022781c8],[]),
(0x8598099e3c103d87e0030c0061b300,[0x412256e54060,0x10703ccc22daa,0xc50410c4ada2,0x1c22256154060,0x8e10d604bc2a],[]),
(0xc600e0243000e078146b42b10380e0,[0x222199070c0f,0x4140de68380d,0x10433e0228027,0x22730c32400a,0x1ae5302258c09],[]),
(0x8598299a7c143d07d813000061b300,[0x412392b54060,0x225a4c518204,0xc54b05040167,0x415a5c42a870,0xc92b04b38208,0x1255986181c4c,0x6402962785c8,0x1268140c11d61],[0x39b05a12c79cc520c410289500d0c]),
(0xcc00c08060c780a63c14c10381bcc0,[0x221c1e90208d,0x830ae0d79440,0x20f188e902081],[]),
(0xc600e0143000d048950b20d0858604,[0x20e58c41610a0,0xc1110a873e00,0x622c1c101166,0xcb3b0a303a09,0x43241c161406],[]),
(0xc604e0043000d478154f02c0a6028d,[0x2e5246b0158f,0x20f2980339028],[0x3e016240e3916830d4d288f186111,0x2c67311258082c501ee434b786301]),
(0x52c1906120b209062a1900ac02f04d,[0xab4418f20043,0x811c1ca401ab,0xa0724833a1ac,0x2080de85256d,0xf6092531d0b,0x27339e953580],[]),
(0x52c190c12132110c2878318c0a6c26,[0x2269e004bc8e,0x416ba0548087,0x1c209ca4601a9,0x12209d0f6818e,0x222912e81da8,0x1220b1ae780e8,0x224b1ae794e8,0x2249d0c691ee,0x416912783dc5,0x41235103a4ae,0x2271ca4641a9,0x1ae01ca430549,0x226b9e72b124],[]),
(0x52c1906120b209062a1900bc2670c6,[0x18f119003a561,0xaa2344119e0e,0x20309ca590ec,0x2011a0a7b567,0x405850f53206,0x7331ae1142f,0x9002daa40462,0xb8050f53044,0xa072483621a7,0x86505c7131ab,0xe60b9ec6a44a,0xc1500ee5b1a2,0x64041cd5a8a8,0x74b1ae784c5,0xc009dec6a44e,0xa690e1189d0,0x1c7698a90b00a,0xec798a913801,0x205a98683844,0x1ab829e219824],[0x34030a1892094f838e62acf84024b,0x182f10d6443547481902b913c2621,0x28a7831205bc2d19046720eb02c09,0x104140de073209395aa59895c2c21,0x10416b1c0419e38154b49c6f45061,0x38030a1892094f834e62acf7c8243,0x46428a00639ea6a0e9598964c043,0x464289c7519707b5890212d0c051,0x1d8a214207ad261406d720eacd041]),
(0x52c1906120b209062a1910ac02f08d,[0x5485a3641cf,0xe1614c97b5c0,0x24195686b20e,0x1892bdc709808,0xcc03dc9584e2,0xc5624e00b5ee,0x1c703589514c4],[0x34030a1892094f838e6594f840195,0x340810d8921d4f83825598d1c2911,0x2024281306bdc661d43588bec5111,0x8c1015644b54f740e860cfb4d011]),
(0x52c1906120b20904a23900cc05f086,[0x2c7a40513906,0x16a926209d0,0x77186a4adac,0xb788e642990,0xa04b1a740dcf,0x232c1cd42880,0x23291ae42810,0x8a041cd58462,0x661c4b729e9],[0x3d904352a3840e59066114d242099,0x31f0088ce1910a5b4e9014d782191,0x360f301c2405442b12758cd645111,0x2daa289810112e321e780cd749111,0x392b33d500a0856004369d124d011]),
(0x52519031203221032a19005c275a09,[0x139a0a62daf,0xae0358710523,0x22828a3039ab,0x1212b1a7019cf,0xe6a926190e2,0x1ee61c8628121,0x8042d2c199e2],[0x182783d221b0aa5a00d2391002815,0x240852da11309079ca61b8d542851,0x8c3214f04b1417b560438d543015]),
(0x52c19061207209062a19005c05708d,[0x165820011b1e4,0x2e69c061b145,0x51b5043a60e,0x262568311ee,0x1cd01c8331549,0x41c1ca409ab,0xc03a54e789ac],[0x392b83ca12186011d0c534d880855,0x414c6bc61488a601d64438e7c0895,0x3a0f52da941cc5208600b0d4c5051,0x10e51b40a6082e5bd09818e88d011]),
(0x52c1906120b209060a3900bc066486,[0xa64b9ec680e3,0xa00a1a478e0c,0x81041cd128a8,0x204029021856d,0x1607a0c910d90,0x1ae00ce9214ca,0xc061d62729e9,0xa684c7209d0],[0x3d6e1c0a2098ed02928230d600899,0x41cf30c2b4804c520a7234d642099,0x1c2e0249063da6428451ad1242819,0x31f010cae4008a5b4e9098df42891,0x3a0f52da941cc520c41030d605051,0x3c70439853880121969534d649051,0x406c6bd4749005089c8598df4c051,0x3927504c22b5e41820c42d124d011]),
(0x52c1906120b209060a3900bc267086,[0x450bc9062007,0x29614ce434ef,0x29398ad601cf,0xee3358951401,0x18f3092b3a001,0x293b9ec014cd,0xa609dec6a44e,0x2e01c8d3154c,0xc571c0963da1,0x64041cd59548],[0x242752da21b0b0781062390f42819,0x394b020277a4c523583808d0c2851,0xce02982f741ac4112a588b2c5051,0x88740d6d7a8090b0d0715274c051,0x394b01d267a0a41b582805104d011]),
(0x52519031207221032a19005c075a09,[0xab44181181e2,0x1c03254d208ec,0x1540c71bdab,0xa0724623a1ac,0x4180c0b6a145,0x40191ae4254b,0xc0610ee5a92f,0x1c06a926190e2,0x8062568309ee],[0x2dee6a861488a601207430e4c0895]),
(0xc604e0043000d47915474a90848225,[0x10e7994400445,0x291adee628a0],[]),
(0x5207918023320116289c0300658fc0,[0x6b7900242830,0x8780c0d7a4c8,0x412292d5b860],[]),
(0x19986198c3cfc1806000000061b300,[0x18458c413b408,0xe820c0f6254b,0x26116095a80c],[]),
(0x5243906120b209062a1910ac06f085,[0x30195686bc80,0x16256830dee,0x12c2bdc709808,0xe14b1a6281cf,0x5185c9431a4,0x18603dc9584e2,0x274b1a6289cf],[0x38030a1892094f834e6594f7c0195,0x2dee6a8c4494620c0e8030f240899,0x3c6601d246850e82c455301e82819,0x38e800d892054f834455981c42911,0x24a0090e36a8ce5a1f0608bf05111])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_3_2 : List (ℕ × List ℕ × List ℕ) := [
(0x5243906120b20d062a1910ac06f084,[0x1ec0a0cb28049,0x30220055bc62,0xa63a44c705ed,0x4f62ce00c0c8,0x12c2bdc709808,0xa01b9014b08d,0xa64b9e168187,0xc071c2c5092d],[0x5e63a92860ca4041cb1349540899,0x3e0e29c4c5002d5a48332120c2819,0x116e835e93a903308206149dc2911]),
(0x5243906920b209062a1900ac06f085,[0x6d095444c1c0,0x20120c4852cad,0x1ae1840a29889,0xa172483021ac,0xa369121021d0,0xc061d62729e9,0x32860872c8d,0x6171125021aa,0x1c03254138dac],[0x46428a00639ea6a0e932c9640195,0x2dee6a8c4494620c0e8030f2c0899,0x2ca310580828ce4bd0d390a5c2819,0x12034a0e0799a11396a6146fc2911]),
(0xd8008c8403c9803e4c01c6c9e00cc0,[0x2223e070286b,0x222416d02467],[]),
(0xd8008c4405c98035cc00b27a624220,[0x221ae0d010af,0xa86a46c02970,0x2228c0f69970,0x160691880b922],[]),
(0xd8008c44054980174c21666ac44209,[0x202c1893a9a3,0x10219a34044a,0xe4296c33d24,0x1604b5c42890c,0x620148d7c167,0xef0198a185c2,0x20f3844550066,0xa820e64b824],[0x4189415ee50da701162098ea080a5,0x44f711281a960395ac818ea08151,0xc8f720262a9603a5ac808da08341,0x4181325ee515a702164188da09085]),
(0xd8008c44054980334c20e66ac44209,[0x41814c36bce0,0x1906a4a022828,0x1646812813983,0x161635e540c09,0x816a0704980c,0xc4ad4e23d0d],[0x1c41411cb1a92f835853005c09015,0x358e81cc051469411e20ac6f89111]),
(0x521593112032012820b8150386708d,[0x224b90601d8d,0xed718a054022,0xc0708ea62da9],[0x8c321d0f53580485657411cc3061,0x208b7c1a51b8e93054013125c3121]),
(0xd8088c4404c98035cc00b63ae05220,[0x1632b5e24802c,0x16a625e3438a0,0x655b0090a9af,0xa01a9a97c187,0x221ace0691e5],[0x35eb724a41287061cc10202204c14]),
(0xd8088c4404c98035cc00b27a624220,[0x14b638af40069,0x4158c80799a5,0x69620ad7016a,0xa078c416356a,0x856892009d70,0xcb18041411ee],[0x254d61cc57ac8e1220100c8841c14,0x118b51e0f2b528138c100c8844c14]),
(0xd8008e044188c49ac5106086d70209,[0x20f194860a840,0xc58044303d2a,0xa3484465be00],[]),
(0xd8208c0403898033482160dac44601,[0x18642d4e23d20,0x1ed1948b03041,0xa611d6f03869,0x167798a272460,0x851b5eb0b040,0xeb114cf03869],[]),
(0xd0309c0480d18131c3604638ec5020,[0x832bda27002c,0x802bd0e11981,0x22540ad38c06,0x1cc4956043c64,0x2046a80149848],[]),
(0xd8208c4402c98035c881b63ae05020,[0x163694014bc4c,0x2219db02900f,0x22311eb81407],[]),
(0xd8208c0c030980364c21c2ab81408d,[0x12c0b9a552c08,0xc9385ca82003,0x1cd62c29400a2,0x1004b5506082b,0x140304483b20e,0x1cd42c2911580],[0x44801d266948a70e0f62d25c2151,0x2017a9025b0ce4948369cb782341,0x3e01009ca6b1283148359cb782911]),
(0xd8088b0420c8608dc31038430ddc20,[0x1681b5e260027,0x10e3ad4c33c60,0x16a621c779860,0x81b54714181,0xc359d0c029ae],[0x29e8391ac726022986102c6b04c84]),
(0xd8208c2402c98033cc0172ba644220,[0x83134d05a020,0x60140ad32427,0xb2b5e14904c,0x606a44581d68,0x6241e151c48,0x41018a720df0,0x1a608c8b4a050,0x6f094c75b840,0x160235e24142c,0x41190e65be0d,0x83089107b4cb],[0x2dc93a14c03cc110c902b50f41485,0x186f1214c025613b8902b50f42415,0x3e03619a54854772d020112c02485]),
(0xd8108e0440c8c00bc61030c2f59200,[0x18322d4e69de0,0x1667808e12181,0x87720605b54c,0xab18022725e7,0x60948f4a850,0x14b2386041dec],[]),
(0xd8288c4402c98035cc01b63ae05020,[0x2258c8501daf,0xeb115e303824,0x412b4e05c064,0xab60c0d7892e],[]),
(0xd8288c4402c98035cc01f27a624000,[0xab0b5e023043,0x801890d34161,0xa40ace01a44d,0x1e4189c509d66,0x6b2bc826002e],[]),
(0x5219930124324130215835018570ce,[0x3611654a9ee,0x41499e87400d,0x1c9688640b006,0xcc0a56f10d0e,0x1005c18f388a6,0x224a1a67c1cc,0xe082daa40cc5,0x1206086e0b48f,0x20341223bda8,0x204890f6c186,0x1015a606608ef,0x490b1ae410cf,0x189788640b808,0x4b485e83418e,0xf002da628548,0xe60054d441cb,0x40305c9831a8,0x2043cc25c12c,0x13350274127,0x1819e81256d,0x201260873ccd,0xe2484cd441cc,0x3710ea495ac,0x12c7804123903,0x10b004af34187],[0x30050a84b3106943dcd81d1b401a3,0x382800da27a5863916a2c0f7c01e1,0x38030a187799a91116a2c0f7c05a1,0x21404858e599a720e0f28925c2c41,0x3c24619272810a1ba0d588a005103,0x3a0f52da941ca609062030d505105,0x90183d8e181a7328a45a4f90d003]),
(0x52199301243241300178211185f086,[0x291110f6818e,0x1005a606608ef,0x29110cd601cf,0x201110c695ee,0xe4b58438c46],[0x414b3bcc8035892b88208d1a401a2]),
(0x52199301243045302158211125f086,[0x2032a1477b560,0x33a92e591a5,0x1ec40c492900b,0xc041c4d8392b,0x2490ce605af,0x1cd0254721862,0x15c18f508a6,0xe698823852a,0xa3c1c6585a5,0x1ab3c06553d06,0x232b1407b964],[0x10c1815e04086b4b947634d7805c4,0x392b83ca71a90131040634d7809c4,0x28c1831e3389002356e494d5810d4,0x348083d8e42ce132843494d585184]),
(0xc70083c107e81ecc4c018070e39c00,[0xed3260570088,0xe94354e280c4,0x109691c62a8eb,0xe8324a4501ae,0x12d2a0e60388b,0xcd29d0903890],[0x2e0e6b1ea3148341c4102426c9418])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_3_3 : List (ℕ × List ℕ × List ℕ) := [
(0x5219930124324021a1582511a67484,[0x1ea5940161203,0x2669c0a82dc2,0xd0886e82487,0x203a8ab68e0e,0xc7041cd5a848,0x1a203a07204c9,0x1009deb6a0a2,0x1e502c8380588,0x183011654a9ee,0x1c0535843a466],[0x8c3005476a5e822e0c2b91180259,0xc22799654b40c828883b91181605,0x290b830456a48678c013b91182251,0xc2b215e83a44c540cd038f6c2605,0x41af5316849cc520c41038f6c2641,0x2ca31060049c8d33d4c438f6c8219,0x2d8a220674b601009e62b91189205,0x3d90334603a54112c85438f6c9209]),
(0x521193012432413020d88510a35631,[0xe2518a06a20e,0x20e6a80131c62,0xa080d611314f,0x100a9e568d67,0x20e5340209867],[]),
(0x521193012432413020788540e1de38,[0x221a9e57020d,0x20e6a86238026,0x20c7942258068,0x2250c0e831a5,0xa313d5062c20,0x4128c0c539f0],[]),
(0x5219930124300d3021982511a57484,[0xae20c0169d8a,0x2d50e07700a4,0x457ac8c80028,0x5584ea60e0f,0x1680418f39446,0x1e20320b48504,0xa05a1476360f,0xd3986e82548,0x1c3010ea605a9],[0x182222caa3b1e90406d438e980855,0x414c6bc6148967418a4038e980c51,0x2ca4118234b60743d4c038e988219,0x3c6d64145390c902c22438e98c019]),
(0x5231930120f21130231844330a6c26,[0x413c08d58148,0x22214ea601af,0x22540855bda7,0x2020adaa780e8,0x1209ec52ca7,0x2281de86916a,0x500ada778148,0x41214ea62daf,0x2259dec8110a,0x417b20b2a904,0x413c08d5bd48],[]),
(0x521593012432493021982511a67405,[0x1c5090e060943,0xa00c18f5206b,0x1e56050b1c044,0x12c0835b54f,0x830b9ec6a4aa,0x1195b021d4f,0xa0c1cd3986b,0xaf5b20140c02,0x168100af3c186,0xaf62c6114088,0x1e76156824041,0x830b1ae7a545,0x1602c048519e7,0x1c02254d61862,0x14d03a07184c4,0x262568219ee],[0x4a21910961e0e029e65b49640259,0x5e63a92860e0e590a20349640c51,0x41ee6b16a4a0e629062081330c015]),
(0x501993012432413020788540e1de18,[0x203129e56ac20,0x1907952258028,0x60515c15b047,0x203115aa79c20,0x200514c70a162],[]),
(0x501393012432413020d88510a35631,[0x4b414c07aa0c,0x1401b4b009c4e,0x84bcd062c44,0x1907a0622a40b,0x1602850f51187,0xe02182d5a9c8,0x20e6a92239860,0xb2202c395e6,0x70a88d599c5],[0x406573c87509a05a428618d7080b2,0x1d267a9706b8a820d8208108c81a2,0x1dea498ae64164405a218108c8216,0x41cf195a209c8b03148498d708232,0x406573c800ada713148498d708292,0x41cf195ab500823a428618d7082a2,0x41cf195a209c8b03148498d7c9222,0x406573c800ada713148498d7cc092]),
(0x5431861948348062428a31b31c1026,[0x4173584400a7,0x2232ca480188,0x41619c0220ab,0x4141ccb6b20e,0x22441cd314eb,0x226a085819c7,0x662c227c089,0x2241ccb6920e,0x22434c03960e,0x4142dcd810e6,0x41598e863a04,0x41231ae5a0a6,0x41441cd590e6],[]),
(0x521393012430453020d88500a35a31,[0x4321c95b1a7,0x1603860523d46,0x1a13380938c8a,0x10a3c00568966,0x10059207634cf,0x122dc6628ef],[]),
(0x50a7926120324116247805c870401e,[0x8351ccd281cb,0x22339e96b00a,0x6a23560740e6,0x642a90b3c00e,0x1c20b580524e6],[]),
(0xc0c0700c26300c702289ac208cd822,[0x81615704a040,0x202615611a080,0x2d240c04a905],[]),
(0xc0c0701424b8047022898e008cd833,[0x20c2a40112883,0x2d7912544006,0x1f02140d08d09,0x12b0b00a209d0],[]),
(0x8c0709860304ccc1a798c40e078000,[0xa610dc904024,0xc8491c218030],[]),
(0xc620610423304c461808fc361e0c00,[0x83141e85b420,0x2223e0801c65,0x20f110e803423],[]),
(0xc0c2701426b0107023294e202c5026,[0x1a1510e64bc40,0x1483080d5c087,0x1a4794c848801],[]),
(0x606726624013311e600c33c618001e,[0xa6139ed5a820,0x2272da5430c7,0x10758a0c72401,0x160138c541027,0x4162568680ef],[]),
(0xc302702412b080c10b2385471014a5,[0x1a851d221bc01,0x1ac1860729140,0x42c1ed308ec],[]),
(0xc18670040f3800662663ccc618001e,[0x2233d896b8a0,0x1af284834a0c2,0xad7984118124,0x226240673caa,0xc9135802c02f],[]),
(0xc058720430f8404624683cc408431e,[0x22624e683405,0x41441e53a40d,0x1066bce218024,0x227a5053400d,0x185825600b942,0x41831a749805,0x1808a943d8d,0x120618a153c4e],[0x1c865b1a57a9c940c4104121c0863,0x41ec399cd5a8410212520d1040865,0x1d66515d04b0622040f434b5c0a61]),
(0xc0e0701c23f800582988cb3801b300,[0x1016888328206,0x50221816ac60,0x415a905834cc],[]),
(0x5b80d633427011621f03100704c00,[0x22394837b40c,0x410120e1a5a5],[]),
(0xc1301b05018d823c5021898c0315a9,[0x416212a6806f,0x6c0b5304080f,0x1835083043520,0x41641034a9a0,0x601354c5a20f,0x14c484430220e,0x12a0c1c71980c],[]),
(0xc1301b0500cd823c5081898c0190e6,[0x220308f53509,0x149830e313801,0x225b5307b004,0x160219a22c027,0x1e86b0a013861,0x813d4c6b824,0xa0a50c33850,0xc0a12a6b84f,0x1301296661c01,0x4102d04335e9,0xe40c8561dea],[0x308a589a3494ee441e1018f98028b,0x2d2a609a520d103b9e1018f9802a3,0x348a5c183714e97890101903c0a83,0x412e7896d530e6290610202084503,0x214c7b5c981cc520c4102d17c4903,0x41ee5358418928398a102d0649803])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_3_4 : List (ℕ × List ℕ × List ℕ) := [
(0xc1301b05018d8228d001898c0315a9,[0x16c134c079203,0x221c1ed50169,0x1af40c8202d81,0x10c789c01a88d,0x10b6bc0111464],[]),
(0xc1c0181d060c0e23d0060c406c50f8,[0x1cb1186703c29,0x1af414c41ad80,0x110d2a5ba07,0xd0025a413161,0xc33b9a8081e2],[]),
(0xc50003e500c2f3980984f8f8000cc0,[0xe8190412818e,0x643c04128186,0x833b0a102202,0x414316f23403],[]),
(0xc260360403db007986730c31863300,[0x22829a440067,0x836be0260029,0x22541e43b468,0x8d78c0c14121,0x416be0428066,0x836340f8052b,0x64641ed5852a,0x9050c0c13561,0x2041a9a25802c,0x1a013cc51a424,0x2000a8e822c43],[0x40c95b5c760c4f404052291689013,0x2ce98358673d03104052291689043]),
(0xc110183d090c0fe201630286758300,[0x228258553803,0x418194361005,0x85619c27802d],[]),
(0xc118181d0c0c0fe001e14286759200,[0x413314483805,0x221b1252400e,0x66610a17804d,0x2012984838c9,0x851b041699cf,0xc32b0227920d],[0x10a311dc9331aa83d610211140117,0x29a9614821ba0609c0f5a125c0155,0xdca6c18f1192b3a0810150380817,0x21c48082b535833980f4947d81815,0x1208709ab5058600cef4947d84815,0x39863a1432b4897c1610090c45814]),
(0xc11218350c0417e001c31286d70201,[0xcc28da201201,0xa0834cc5bc47,0x2d798eb200ac,0x2d7948602d87,0x1c5004437b127],[]),
(0xc118138510ccc23e5000ccc6000cde,[0x14b81d26100a1,0x226be0b62408,0x22541074b40c,0x4163e096ac08,0xc0bd494384d],[0x29e94120e5b1a53044700d1ec0455,0x256629dee6414100d02234fb81445,0x158649df05b94340402234fb88451,0x3d0e2b56c21d410412311899c9444,0x148e7b567431504840311899c9450]),
(0x8c070b0603054c71ab8ec80200401e,[0x2041a506600e5,0x209214c70386c,0xc83804122dd0],[]),
(0x8c6108663004f099b99c300618001e,[0x834820733105,0x22781653b8c8,0x1201391028c26,0x22480e83360e,0x107801a11bc44,0x64480e873206],[0x258b6c1c8794ca2040311d1080153,0x418f7354941cc520c4102d244a103]),
(0xb0190819941c4ec80188c60067fc00,[0x22238a90406c,0x490957018144,0x1886bdc438066,0xa90894b18204,0x16a041e7094c2,0xae1a50014081,0x20a02d2131447,0x14b014c7141e1],[]),
(0x89070b0423054c71ab8ec80200401e,[0x125728e28002c,0xa63a422801c3,0x9048c062b4ec],[]),
(0x8a19041c4c013cc78e7b3408003300,[0x10708883801c5,0xe9080a61bc44,0x224408e31c05,0xe01406e32825],[]),
(0x8c51083e2218c298181c0080e79fc0,[0x620b54c80089,0x62091ca6016d,0x430ae09201ca,0x1898342239068,0x411a48073570,0x1896c06240027,0x2220d0c541ab,0x221b88a81969],[]),
(0x8931003c38046c4dac6c78400c5020,[0x41490e672005,0x1c64c0826002a,0x410160e42464,0x5410625b82f,0x224b8f020c05,0x663c101009ac,0x41490e672205],[0x10a73398d83d481ac41025034012b,0x29c9104d0381832156f434b740329,0x445341a87b9690314321d1cc4129,0x41ed52cc54848341c4e0312744161,0x31d06890720d492acc103d08c4168,0x11057a8cd82dc7624231011d04328,0x1d4c291e970e00089666a10088321]),
(0xb309011985190e11b01201871a00f8,[0x677a92858580,0x1ca01c4164104,0x1465c06228024,0x18f1b54501109,0x684818f129a1,0x1c34240d11981],[]),
(0x8867086430c4f01fb98cf036180000,[0x60490a6409c7,0x20788e8311a5,0x22780e8311ab,0x83480a6409d0,0x1072002283c69,0xa6100645a42f,0x4a784a668d67,0x4c784e828dab,0x122204c53bc68,0x8f08ce832445,0xe8800646092d,0xc5700645892a,0x41401ed1ace4,0x12896f234c3,0x3490e830a05,0x20389ed22d03,0x20288835a0cf,0x8349cc1408b0,0x1e00b4cb42847,0x67411e249430,0x22281eb1b4c4,0x60490c5809c8,0x1202391033065,0x20788a639168,0x107100647a42d,0x20208a643c67,0x3090a63a448],[0x29af71d864160458c41025020015c,0x38cc835eb41483128e10252501407,0x390c51de669604584031250204053,0x2caf83127219ae504031210e44150,0x2e0a69d887a4a43040313933c4350,0x2a0b621a7790c92840313933c4950,0x410f7358b314831040a3a5250a00d]),
(0xf8000f8083c70d1e279c0001860cc0,[0x101250719824,0x64541a6080a2,0x228254440067,0xa6801272390a,0x838254133c45],[]),
(0x4c19c180608630a63617001801b2c6,[0x141609cb411a0,0x4e585ac21940,0x22821ac028cf,0x144784601390b,0x226414043da6,0x1685086f0808c,0xd330ee0acb0],[0x394b0b5002246c3bc462c0e8c00ab,0x104c424c76942383d4e5810640a83,0x186a581e8741a429c224b0a78c083]),
(0x4c19c180608630a6361700182132c6,[0xe2080d07a5ab,0x400aa0c5a1af,0x1475b9e400c2d,0x2d130e65ba0a,0x14b089cd78184,0x8b0bdc750c02,0x1475b9e368081],[]),
(0x4c19c180600630a63617003801968c,[0x45604c87020d,0x16853d8218024,0x1c00b46b61d45,0xe12ccd21d8a,0xc1608ae425b0],[]),
(0x4b80f6327243d302c18010061c0c0,[0x64099890204a,0x181588838240f,0x830b14b49440],[]),
(0x4c19c18060c630a63617000801968c,[0xc1608b0425a0,0xa2804c80312d,0x245086f5a500,0x201212f60e0a,0x404a02f22a06,0x1d02b526608e1],[0x358b31c8510c2a825ee4002080a83,0x6c6882b510ae49df04181a04283,0xc0c0ada2510a77b9304181a08883]),
(0x4c19c18040c630a6361700082132c6,[0x10113d804c144,0x470c1604b5e6,0x1e40ad2050ce2,0xd0608a86a401],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_3_5 : List (ℕ × List ℕ × List ℕ) := [
(0x4c19c18040c630a63617000821168c,[0xe20256f30490,0x101780501b12a,0x247ad23500e2,0x400b1ea8216d,0x20135eb81d4c,0x100819e961045],[]),
(0x4c19c180204630a63617001801328d,[0x2060b50c008a7,0x1d0698022a587,0x10e02586208a3,0x1c03a56430865,0x10d0b0d0008aa,0xa2641c6425a0],[]),
(0x4c61c6000158c298183c005185328d,[0x1ee598822812a,0x12a5b9e2290c0,0x20e4258d39040,0x12a13dcb01486,0x270207033585,0x10604833bda8],[0x3a0f3308b51523408276801b821a2,0x41cf1acac50904480273341943182]),
(0x4c07c060140a0e819190c50a07fc00,[0x10b1254f0182e,0x189221ae81860,0x20e2350961860,0x1cf12d0951820,0x10b1254e0182f],[0x39ac5a928399f028c4101132021a0]),
(0x40d93c0400c630c78d85c60a01c0c0,[0x22219280286f,0x414257018144,0x126111401b828,0x64039e7498a8,0x4130d487a404,0x16a4c1c013101],[0x3a0f6350952ce608c4520085402a3]),
(0x40671e0501030e63850332b6141300,[0x6a44169234e0,0x8533dc26802c,0xb78ca281c2d,0x16e3a0a150049],[]),
(0x4c07c30021180e81989608430c50f8,[0x97182221d6d,0xc54ba0d0308b],[0x24ab431ea391c6834610086502528,0x8c560d67239107a5a10285a43128,0x3c705894e3a1862b5210108783160]),
(0x4cc1c018211912b0107038430c50f8,[0x1ee2254b31ca0,0x12a5b9e4394c0,0x1cf5a54601c85,0x6641d4f0ac02,0x100130e36a830,0xc6c04120d05],[0x35f0439243a9662b0231005bc3128]),
(0x418d18c5004a83e004c062531c01a9,[0x242c0065b14d,0x16bcb01ad87,0x60b103839e5,0xcd63cb018022,0xe640d407b822,0x604082f330ee],[]),
(0x4c19c18020d83286067308379f8000,[0xc22860d18184,0x41330806a8b0,0x223160d22183,0xc54ba0d1b004,0xa0098836384d,0xa6134838382c,0x1607a92443867,0x60110a65242f,0xa67258d24003,0x834b9eb2a806,0x647254b2bc06],[0x39ac5a9283be03104052193201483]),
(0x406b1e0d00031a63052362e6140201,[0x85605e670da0,0x1cd0b00921546,0x807218a1c022,0xae00443498ec],[]),
(0x41a718e5000a83e00260323196401e,[0x1cd2b12410061,0xc57310220023,0x645a4ca6ba00,0x645a9a901606],[]),
(0x4c07c06028084e918392cc03f7c000,[0x124138c303425,0x222240673c65,0xce205a902c62,0x83114c974020],[0x3a0f6256511c8650403434fd42151,0x41cf5958911c8650d01034fd42154]),
(0x31e319950fe00278184c30e003300,[0x223b566200a3,0xea5992180045,0xa65020e13581,0x4102c8931d0a,0x1472ac22624d0,0x1388835b525],[0x31614354e4c1e520c473006080543]),
(0x41a718e5000ac3e80460323196001e,[0x834960a71960,0x8a28c065c1c9,0x891a9b02816e,0x835c0aa69920,0x645c0a04994d],[]),
(0xde3c1863e630298d85c60a004000,[0x22214c74b460,0x22220a902c66],[]),
(0x460760c4080f00e2540143807190f8,[0x1c01ac223b125,0x35b4f00bca2,0x120539e808ce2,0xc06b1e122850,0xce028a40b102],[0x116e28e0c3b4cf489000a8a2c2415]),
(0x4c99c38020d832c6061b0438000cde,[0x1c829d236ac86,0x1262a1c468070,0xce29d246006d,0x83324ee42ca0,0xc53b8836240d],[0x399052d0f698e5204031252243500]),
(0x3c630781be1b089bc1500c3804000,[0x412154b3b460,0x22218a70246a],[]),
(0x4c07c0602c088e898591ca01ff8000,[0xae4916268023,0xc928a040806f,0x6403a0d12581,0x410196f19544,0xae1a4226ac87,0x1041c0256992c,0x6448a050980e,0x29115c47b46b,0x221a4c573c8b,0xa148a045986f,0x22195c97ac86],[0x41ee6b16a4a0e628c410113381510,0x41ee6b16a4a0e628c4101133c1550,0x41ee6354b220e530c410253381590,0x414b3a5e67350520c410311d05510,0x2a0b798e973505204031311d09510,0x3566831ea29d0e48c41011338c110,0x3145835eb31d0e20c41025338c150,0x3566831ea29d0e48c4101133cc190,0x1de582546221ab70c410311d0c510,0x3ce551a09221ab704031311d0d110]),
(0x4c19c18020c83e86067308379f8000,[0xc52002274069,0x41180a67b08a,0x837a92b0b802,0x416414833c05,0xa68312d13801,0x5718646892c,0x8831e23a82d,0xd4ba055b0c7,0xa60806462450,0xb7a92343887,0x227aa0823003,0xc5641cd0a402,0x837254b33c05,0x1007aa015b047,0xa64ba0d1b004,0x1a0641c53a4c8,0x2253d881c004,0x834b9eb2a806,0x641014f2ac26,0xc51812e13481,0x22831e82a806,0xc57258d1c004,0x8353dcb0a402,0xb4b9e33a88d,0x231110a32de5,0xa11190c1b604,0x652196e0b522,0x871a54f2856e,0xc88142268d89,0x470aa0c1950f,0x470b1e81c145,0xa01982274089,0xc50819023443,0x16250464415ec,0x642802273cc9,0x1a2604a640e0a,0xa6080648384c,0x643012e0aca2,0xe41b9eb2a541,0xc86144168e0e,0x23209c67b0aa,0xa1119438388c,0x653118272829,0xe41bdc952ca1,0x1a448cc5785cb,0x470c14f28d0c,0xcb49483685d0,0x61209257c0ca,0xa1119e462470,0xa3219e14c04e],[0x41ee6b16a4a0e6290620813340055,0x24cc51cae5c08f40861034b180097,0x31c952e063948f404021b4b18041d,0x39898194b3948103d021b4b181035,0x39ac5a9283be03104052193201483,0x310e59ded5260311481019320148c,0x218e7b5675260520c4101932014b0,0x41ee6b16a4a0e31040621533c2a01,0x25ec6b90a82ce31188101533c2a04,0x3d2c429ae82ce620c4101533c2a10,0x41ee6b16a4a0e3104062153382a41,0x25ec6b90a82ce3118810153382a44,0x3d2c429ae82ce620c410153382a50,0x14884c1eb730e31040d3290e42a81,0x38ab7a190224e1034c31290e42e04,0x15cb641e8224ed304031290e43a10,0x31496c16f720e31040621533cc101,0x39506a50f62ce31188101533cc104,0x29d043da962ce620c4101533cc110,0x31496c16f720e310406215338c141,0x39506a50f62ce311881015338c144,0x29d043da962ce620c41015338c150,0x416e495e4430e31040d3290e4c181,0x21654b98483ce3134c10290e4c504,0x2d056112e83ced30c410290e4d110]),
(0x40671e0503030e61860172b2941200,[0x1e458e0d13001,0x805bd0169850,0x1a3600902ade9],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_3_6 : List (ℕ × List ℕ × List ℕ) := [
(0x44276064080f01e05600c3c079801e,[0x8361606721a0,0xa60818d7904a,0x646b0eb33a05,0x1ae5b00309482,0x836c0a60218b],[]),
(0x404f1c2502030e61860332b6160300,[0x706912a5a180,0x3219026b82c,0x533dc261c2d,0xb3a1e149050,0x67720090ad42],[0x1d098004d730c352c2f214dfc140d,0x2ce9809062bc6e69141030d6c160c]),
(0x4199780408030c2e15853a3210401e,[0xa06a5e359c90,0xe62d0249c2a,0x1454b5c359890,0xc06a9e38208c],[0x220f490c53b56a604601388502055]),
(0x4199780408014c66078c3a3210001e,[0x1d02b02252cc9,0x51b8ca3b089,0x20e62ca911d41,0xc9515b023d83],[]),
(0x41471865040c0f89980c0a0396401e,[0x1c502441228e3,0x16450cb003526,0x55a9a311209],[]),
(0x4199780408014c6607853a3210001e,[0x64428ee6a406,0xc02bd901b444,0x222c1cc32c0f,0xc043d4d0c082,0x64434e0325ea],[]),
(0x366f01863c6c0b83194c00801b300,[0x41635045006b,0x414a1a42b066,0x222a16a4b0c3,0x4a584a66200d,0x1000a4642bc46,0x415a86c321a5,0x1020a58430065,0x107124c51bc24,0x4c684835a00a],[0x3a0d6296943ce3104052192440a83,0x24cb43d4e81da311481030af84a80]),
(0x4ca1c0e060cb82b01190c10201cc1e,[0x189821a218024,0x98208611c61,0x2054312123443,0x12a7a16230027,0x5635411ac44,0xc14254f82ce3,0x84c041331e4,0x646351072405,0x16803cc70a922,0x104a0830b0cf],[0x1c867290c6a5e2284101ac6c441c1,0x3542718e962d0f81403204a188185]),
(0x4d89c0a040ca82e0071182407180f8,[0x1a82b9271ac80,0x832b8063a18d,0x6902ca70a1a2],[]),
(0x4e81c38003de02c1860330c981b300,[0x4142606780ab,0x414a06f2c166,0x415bca81c124,0xc56c1c00a182,0xa64b5023c02e,0x416c0032bc86,0x101348333025],[0x3d4d4c10b730e310405218240c083,0x1ded7194b8312520c41020c84c880]),
(0x58318220a03060319c078f806010e6,[0x223ba0d224c0,0x41341cd024ef,0x4153db059920,0x1604858f1114e],[]),
(0x4d07c198431b02e00613003187b300,[0x222b80862ccd,0x225388c5b408,0x412b10e6a8c3,0xa6735010244c,0x1a2605c5220c3,0x226b1632a886],[0x3d4d4c10b2b983104073102402a03]),
(0x18c780791423800e1186fec2604000,[0x2221dc603065,0x227118669c03],[]),
(0x4199c18140c23ce01e1b30c001b300,[0x412c10963cc0,0x1891197003425,0x837a1470b802,0x418240f2a166],[0x2e0d70ca82304953cc101d08c0817]),
(0x478160c4090364e2542143905008a5,[0x24428ae330e0,0x1c43856553008,0x187710015a8a2,0xe60c1055106f,0x14343c09334e1],[]),
(0x470960a4080365e0542183905208a6,[0x1ee1052722140,0xa40b0ee82c06,0x187090502ac0e],[0x404f70069404e65958a235104204b]),
(0x5860a18c108c1182c14c0886549225,[0xa93296110dc0,0x12558cce3a820,0x2e3296520d20],[]),
(0xe084380a06126341048589483260ad,[0xca70d21441a0,0xe6725ed03041],[]),
(0xe080384206d21f4006047939182d20,[0x228146863c04,0x16c10c9002427,0xc391e169449,0x227b1053c003,0x102a08252c26,0x33ade24a02e,0x41240eb60c05,0x343d6131c4e,0xa3804cc13d48,0x650be086984c,0x20f184c8115cc],[0x2d467404c6bc8519d010250188807,0x41e862c4e6a803098e42a50f88825,0x2c48741ec1814d304e42a50f88905,0x41ee6b16a4a0e6290610093488924]),
(0xe08038120d92c74001871ac8460213,[0x1f03148302181,0x1261160c58407,0xa463e030a0c0,0x412a4d058187],[0x2d487406c6bc82080a63a514c8831]),
(0xe084380a0c12c34301070ac8260b51,[0x22728e902da3,0x205360473069,0x6e23500089ea,0xb50a084946e,0x16d7082a7a467],[0x3dd001964105a562867424e802605]),
(0xe08038320b12cb4108070a88848713,[0x1d05a8a900828,0x1095882e81540,0x415a8b072500,0xa48218033c2b,0x1455ba0800449],[0x11c3624ab7c102518070b50f88511]),
(0xe08438220b12c34108070aa8848783,[0x2b8212553804,0x8b4404608c0a,0x22538886bd60,0x104846a61165,0xa5912113603,0x2005982523103],[0x39eb2a9a6830e8124612012c80449,0x41ee6b16a4a0e6290620813401209,0x41ae7b1682a8e3490c20813404089,0x22055892178c0e535863912c882c0,0x29857b568740e3490460813408809]),
(0xe08838420ad24f4204053a79104300,[0x22814cc43c0b,0x16f289c708c08,0x225911039803,0xe6209a30bc0c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_3_7 : List (ℕ × List ℕ × List ℕ) := [
(0x5183980905130b8105058a431244ad,[],[0xc22730aa83d68335272012c8000f,0x462638ab7c14d4a0c72012c80033,0x41ee6b16a4a0e6290620813440158,0x29e61007072d84424e16950f80159,0x80353cd072d874a08d0950f8015a,0x18a87296c6bce980c811012c80164,0x9e38158e6a42a59c883012c8018c,0x3c432c1814b5c7229683012c801b0,0x3c432c1890b9aa59c883012c8024c,0x9e38158d70527229683012c80270,0x394b3150d61df0490620812c80298,0x358b83dc951d0530c8110134402a4,0x29e61006e83169391016950f802a5,0x80353cce8316821d2d0950f802a6,0x2c26138af831a84a8e32013440415,0x206b1412c798ad51dc12012c80429,0x4c75098f181a47412b4150f80455,0x4c7509837b410491cb4150f80495,0x296c33d2e69ca880c4120134404c1,0x406023dc61310b51c2d4950f804c3,0x2cca389837b930011a14150f804c5,0x2cca3898f1a5c46c0014150f804d1,0x1827129806bc647412b4150f80515,0x41ee520ad4b0e6588640813440542,0x29e682d0270184184e96950f80543,0x80382d2a73d87334880950f8054a,0x1d65641cf6a141490623013480551,0x80182d0a73d84698e91950f80552,0x184f0a9ab61d04726001950f80558,0x40203bdc26a5841ad464150f805c1,0x286622d024b590784ee0150f805c2,0x18271298d00df0491cb4150f80615,0x41ee520a969d82199640813440682,0x29e682d0e13001390696950f80683,0x1d65641cd7a904185223013480685,0x415c10c7b946391a91950f80686,0x435c12c7b94d21cc80950f806a2,0x184f0a9ac5a0e9811c01950f806a4,0x40203bdcd1312b510664150f806c1,0x286622d09131a13c1ee0150f806c2,0x2d4c799272b9a880c412013440701,0xe00791cc4184b51c2d4950f80703,0x196a11d8e48df0011a14150f80705,0x196a11d8973c646c0014150f80711,0x60079dc9609a41ad464150f80741,0xd465910d60930784ee0150f80742,0x60079dcc4b44b510664150f80781,0xd465910c6a4413c1ee0150f80782,0x216d725e6640aa384432013440851,0x2cca1b80778930605a44150f80855,0x2c62339e402910634274950f80859,0x216d725ec31601128e32013440885,0x2cca1b80f3a4416c1844150f80895,0x2c62339e02214d0c1874950f808a5,0x10c35380f3b1a11412b4150f808c5,0x10c3538077b5904844b4150f808d1,0x2a0c434af4acc21b8e40812c80906,0x4020124676bd847194b4150f80951,0x2866135e44ad90438e10150f80958,0x2a0c434a97996e388640812c80a12,0x40201246d3b1e6511cb4150f80a85,0x2866135e92316e3c1010150f80aa4,0x4c71b52f5004b741844150f80c15,0x40cf525a7181847044b4150f80c51,0x40cf525a33b001111cb4150f80c85,0x10c33b52f531cb140014150f80cc1,0x41cf2a5ab3b1041a8c20812c80d20,0x41cf2a5a75a18a310620812c80e08,0x414c6a0ab33d221b8e40812c81046,0x414c6a0a65a5ee388640812c81092,0x2d0d4b9f02998a384432013441111,0x196a70c0249df0605a44150f81115,0xd62719ea41010634274950f81119,0x6004886f61da47194b4150f81151,0xd46689eb61130438e10150f81158,0x2d0d4b9e5830c1128e32013441205,0x196a70c0913ce16c1844150f81215,0xd62719e85008d0c1874950f81225,0x6004886c7b4e6511cb4150f81285,0xd46689ec5a48e3c1010150f812a4,0x18837280c6bce11412b4150f81305,0x18837280d61df04844b4150f81311,0x182768d2013d4b741844150f81415,0x3a0f495ac42ce41a8c20812c81460,0x3a0f495a861d6a310620812c81488,0x1a0f4a9a061c647044b4150f81511,0x1a0f4a9ac00ce1111cb4150f81605,0x188369d2c73d4b140014150f81701,0x2c8f73603430a7509213013481815,0x41ee49c6a6a182291660813441818,0x29e6730f012c01424646950f81819,0x41638eb7c146425a41950f8181c,0x358b49cd053d05704831013441824,0x29e6730e280169185046950f81825,0x8037308a83d68335270950f8182c,0x801730ea83d69699041950f81834,0x436388b7c14d4a0c70950f81838,0x2c226b9e702930618644150f81851,0x28664b0e412da1439f00150f81858,0x2c226b9e03a5461c1844150f81885,0x28664b0e22356e785100150f818a4,0x562735ea49c10618644150f81911,0xd46624eb69041439f00150f81918,0x562735e9500e61c1844150f81a05,0xd46624ed5888e785100150f81a24,0x394b69d26615f0408640812c81c02,0xa0940d6f614ca6b8e40812c82016,0x9c5584cf831a752504181344202a,0x4c85096f181a98388c3950f8206a,0x4c8509637b40e2260c3950f820aa,0x19e952d8d714f04086408134420c2,0x11ee80c023218a584e96950f820c3,0x1c0e819ea1a5825b4880950f820ca,0x1c0e819e35312d209680950f820e2,0x1828129606bc698388c3950f8212a,0x290583dcd4b0e312cc12013442141,0x416853cc27018708c8d4950f82143,0x2cee309e162910034834950f82149,0x320e3acaf6a14322426101348214a,0x41691006a73d84698e14150f82151,0x54d309eb61d104b8830150f82158,0x120c78c404b5cb504e64150f821c1,0x414c5bc466a50138c8e0150f821c2,0x18281296d00dee2260c3950f8222a,0x290583dc969d8b30c412013442281,0x416853cce1300321c2d4950f82283,0x2e090086c7b946391a14150f82285,0x1d6e119e85302d240034950f822a1,0x320e3acad7a90908c8610134822a2,0x54d309ec5a0ee241230150f822a4,0x120c78c49039a13ad464150f822c1,0x414c5bc4d32123204ee0150f822c2,0x3cc95a9853b5d0408640813442302,0x3c8e1c008608ca584e96950f82303,0xee341e9628625b4880950f8230a,0xee341ec48d4d209680950f82322,0x408c1bc4d7012b504e64150f82341,0x2a0c7ac49419a138c8e0150f82342,0x408c1bc4e6a4013ad464150f82381,0x2a0c7ac484b4c3204ee0150f82382,0x29ed82d2e1b02229c883012c8240c,0x29ed82d2370587208a83012c82430,0x102d38d22039907ad464150f824c1,0x406923da23218a584ee0150f824c2,0x416953da270184184e64150f82541,0x54d59d266091078c8e0150f82542,0x416953dae13001390664150f82681,0x54d59d2c32043241ee0150f82682,0x48d19d2e608107ad464150f82701,0xe09791a8608ca584ee0150f82702,0x4c81b48f5004c839693950f8282a,0x19e96950a72cf0610620813442848,0x11ee1217030d8a024e16950f82849,0x1c4c7a60b199c05208d0950f8284a,0x102d139e700d904994b4150f82851,0x40691216433d8a6b8e10150f82858,0x1c4c1b88b7992d522000950f82868,0x102d139e03b0665412b4150f82885,0x19e96950e51d641c18208134428a0,0x11ee12166830693a8016950f828a1,0x1c4c7a6035b8c82014d0950f828a2,0x406912166231ee3a9a10150f828a4,0x1c4c1b88f5a4c8835400950f828a8,0x48e7b6081a92261cab30134828c1,0x100e835ea0a182598e91950f828c2,0x10c8539677b5820a6001950f828c8,0x10c85396f3b1a9808201950f828e0,0x116e135ea48d90018e14150f82941,0x414c324eb6bd01138830150f82948,0x116e135e9530663c0014150f82a81,0x414c324ed5a1ee204430150f82aa0,0x182868c8013d4c839693950f8302a,0x40c72b14b4a1cf690620813443108,0x3c8e40963640ca024e16950f83109,0x8ec4be0672c605208d0950f8310a,0x48d709e361c104994b4150f83111,0xe094096f610ca6b8e10150f83118,0x8ec70c864aded522000950f83128,0x2c8e689e362930018e14150f83141,0x2a0c498ef42da1138830150f83148,0x48d709ec180e65412b4150f83205,0x40c72b1495b9041bda20813443220,0x3c8e4096c19a093a8016950f83221,0x8ec4be0e30d682014d0950f83222,0xe094096c7988e3a9a10150f83224,0x8ec70c8933d68835400950f83228,0x2c8e689ec1a5463c0014150f83281,0x2a0c498e87b56e204430150f832a0,0x102e6be0a4a06261cab3013483301,0x8e6c1e862822598e91950f83302,0x18887296d61de20a6001950f83308,0x18887296c6bce9808201950f83320,0x290549cd06bd8b704432013443801,0x2e09638e078946185a44150f83805,0x41687308a13c03334274950f83809,0x4169730ea13c01698644150f83811,0x54d6208b31c434b9f00150f83818,0x2e08638807894d08cc74950f83821,0x54d62086588ee78d300150f83824,0x320e6a8277ad09298831013483828,0x120c4b8ef00da11194b4150f83841,0x414c6a08b33d23138e10150f83848,0x120c4b8e07b4665044b4150f83881,0x414c6a0865a5ee38c410150f838a0,0x408c724e36bc011194b4150f83901,0x2a0c4348f4acc3138e10150f83908,0x408c724ed181e65044b4150f83a01,0x2a0c434897996e38c410150f83a20,0x38f052d866bca20a504181344404a,0x198a80c0413d016b9693950f8405a,0xd82819e75012d0b9682150f8406a,0x38f052d8d315e94082418134440a2,0x198a80c02221ee585a93950f840a6,0xd82819ea3a40e5b4282150f840aa,0x5c02086b7b5065260c3950f840ca,0x5c02086f5a1a98194c3950f840e2,0x21a55418f4acc770c412012c84121,0x19238280b6bd011388c3950f8414a,0x9af50cc44ad87722000950f84158,0x21a5541897996311dc12012c84209,0x19238280d5a1ee2044c3950f842a2,0x9af50cc92316881dc00950f842a4,0xda40990f5004b741874950f84415,0x19cf229ab00d011260c3950f8444a,0x34a833d2a72ce3232011013444450,0x3d303898b199c4428016950f84451,0x90b23dd030d874814d0950f84452,0xdc43898b79930429a10150f84454,0x90b80d2433d87735400950f84458,0x34a833d2e51d6c80c811013444484,0x3d30389835b8ca011016950f84485,0x90b23dc68306051d2d0950f84486,0xdc43898f5a4ca6c1010150f84494,0x19cf229a05a0698044c3950f844a2,0x90b80d26231ed51dc00950f844a4,0x1da12190f531cb140034950f844c1,0x3dd00ada56292838c4620134844c2,0x29cb2190f3b1a1141230150f844c4,0x29cb219077b590484430150f844d0,0x1aa2418f48dc7309680950f84542,0x19278298b6bd04708201950f84550,0x1aa241897b86259cc80950f84682,0x19278298d5a1e2091c01950f84684,0x30aa725e64416d384831013444814,0x3d301b807588ca605046950f84815,0x110339e45a862635270950f8481c,0x392f6154832e07690221813444828,0xdc07a60b3984c5202d2150f8482a,0x198a1217020dee025a13950f8482c,0x110339eb20d4d489870950f84834,0x198a1216483c696b8013950f84838,0x582835e4501061b9693950f8484a,0x2daa0b8047891060cc74950f84851,0x29cb7b044399a140d300150f84854,0xdc5635618094f498e82013484858,0x5c07a204589a91b1463950f84868,0x2daa0b80f22043341874950f84885,0x29cb7b047234c3485100150f84894,0x582835ea2200e598693950f848a2,0xdc4635100a84979ccb28134848a4,0x5c07a20b2344c524663950f848a8,0x292f41da33148b7083060134448c0,0x11233a0cb831cf128016950f848c1,0x1d06224705b9827814d0950f848c2,0x41cf3a0cb23123129a10150f848c4,0x1d06839e45a5821b5400950f848c8,0x41cf3a0c45a58a68c410150f848d0,0x1d06839eb2312d508600950f848e0,0x39af51cc9205688086c2812c84b00,0xdc47a5a7588ca605100150f84c14,0x29cb3b5247999040c410150f84c50,0x29cb3b52f230c3141010150f84c84,0x41cf225a75a18a304430150f84cc0,0x5aa4b9657c043620c72012c85003,0x5306b9eb3914640d851012c85180,0x5306b9e75a883619051012c85240,0x1306b9e75a822619041950f85814,0x1aa4b9647c062620c70950f85818,0x1aa4b96f20e08309870950f85824,0x19236a08b83d4c138013950f85828,0xda9098ef5004c839682150f8602a,0x52d809eb181065388c3950f8604a,0x52d809e35a00e2194c3950f860a2,0x1da92186f531c0809680950f860c2,0x152d839eb3b10650c811012c86104,0x152d839e75a183219411012c86210,0x52d1a0905880e7b1463950f86828,0x1da953964799821a2000950f86848,0x1da95396f230c8808600950f868a0,0x112d839eb3b106508201950f868c0,0x152d3a0905b983785461012c87400,0x35058298b33d2770c412012c88061,0x3505829865a5e311dc12012c88089,0x1dd05a98f299a20a504181344810a,0x30ca1c00f410416b9693950f8811a,0x3062341e049d4d0b9682150f8812a,0x24c35400f42da11388c3950f8814a,0x344f1a8cb61127722000950f88158,0x1dd05a9857b4c9408241813448222,0x30ca1c0087888e585a93950f88226,0x3062341e9028ee5b4282150f8822a,0x24c3540087b56e2044c3950f882a2,0x344f1a8cc5a48881dc00950f882a4,0x38201106d42de65260c3950f8830a,0x3820110686bd698194c3950f88322,0x34643050013d4b741874950f88415,0x38cf511a342c011260c3950f8850a,0x158a818eb4a1c3235e11013448510,0x25f011d8672c64428016950f88511,0x204b791c3640c74814d0950f88512,0x386411d864adf0429a10150f88514,0x204b1c12f610c7735400950f88518,0x340a8118373d27309680950f88542,0x24c75418f42da4708201950f88550,0x158a818e95b90d78c811013448604,0x25f011d8e30d6a011016950f88605,0x204b791cc19a0051d2d0950f88606,0x386411d8933d6a6c1010150f88614,0x38cf511a8181698044c3950f88622,0x204b1c12c7988d51dc00950f88624,0x340a8118e1a5e259cc80950f88682,0x24c7541887b562091c01950f88684,0x34e13110c73d4b140034950f88701,0x39f0585aa4958838c462013488702,0x394b3110c6bce1141230150f88704,0x394b3110d61df0484430150f88710,0x342a72570115e3620c72012c88803,0x358a1a570391ee0a0c22812c88980,0x358a1a56783c88338222812c88a40,0x158a4b9f05990d384831013449014,0x25f070c0231d6a605046950f89015,0x2010719ea19162635270950f8901c,0x25cf2b14b820c7690221813449028,0x38604be0612cec5202d2150f8902a,0x30ca409637c08e025a13950f8902c,0x2010719e352c8d489870950f89034,0x30ca4096f192096b8013950f89038,0x35cf3a8c15a4888086c2812c890c0,0x30226c1e0411461b9693950f8910a,0x356a70402411f060cc74950f89111,0x394b63c46690e140d300150f89114,0x38656b1625060f498e82013489118,0x382043e02691691b1463950f89128,0x356a7040813c83341874950f89205,0x394b63c4d31c83485100150f89214,0x30226c1e80288e598693950f89222,0x38646b10a1402979ccb2813489224,0x382043e0d12c8c524663950f89228,0x254f3a1a520ccb708306013449300,0x248341ccc72e0f128016950f89301,0x20e64906e641627814d0950f89302,0x3a0f41ccc4ac83129a10150f89304,0x20e6741e9611621b5400950f89308,0x3a0f41cc96116a68c410150f89310,0x20e6741ec4ac8d508600950f89320,0x38644bda231d6a605100150f89414,0x394b69d26611f040c410150f89510,0x394b69d2c33c83141010150f89604,0x3a0f491a861d6a304430150f89700,0x2410735ea09d62619041950f89814,0x340a72570191e2620c70950f89818,0x340a7256383c88309870950f89824,0x24c34348f52e0c138013950f89828,0x3469304e013d4c839682150f8a02a,0x24ad741ec42ce650c811012c8a044,0x24ad741e861d63219411012c8a090,0x242d141e042c665388c3950f8a10a,0x242d141e800d6e2194c3950f8a222,0x34e93106c73d40809680950f8a302,0x24ad41c8e64163785461012c8ac00,0x242d40c820416e7b1463950f8b028,0x34e972966611e21a2000950f8b108,0x34e97296c33c88808600950f8b220,0x248d741ec42ce6508201950f8b300,0x24e66b16a821ee29022181344c018,0x398753cd012c034a02d2150f8c01a,0x31c40086b7c146425a13950f8c01c,0x24e383dcd5310512c81301344c024,0x398753cc28016808d2d2150f8c026,0x39b0591e81958a3a446081348c02a,0x3110309e15a8ee035232150f8c02c,0x39841006a83d69699013950f8c034,0x2190119e752c2d4b8032150f8c038,0x358a8040713d23339682150f8c04a,0x25cb78c44041a1431463950f8c058,0x358a804023a5ee58cc82150f8c0a2,0x25cb78c402360c505063950f8c0a4,0x31aa0c00f49c43339682150f8c10a,0x392b1bc5069001431463950f8c118,0x31aa0c009788ee58cc82150f8c222,0x392b1bc4d8008c505063950f8c224,0x24e6520ad831ee58824181344c402,0x31c45c10078946185a93950f8c406,0x398782d2a13c03334282150f8c40a,0x398482d0a13c01698693950f8c412,0x39a11b1485948f49cc2801348c414,0x398453db012c01424663950f8c418,0x31c75c1207894d08cc82150f8c422,0x398453da280169185063950f8c424,0x25cb2410f00da11194c3950f8c442,0x35048298b33d27708600950f8c450,0x25cb241007b4665044c3950f8c482,0x3504829865a5e219dc00950f8c484,0x392b811036bc011194c3950f8c502,0x21a45418f4acc7708600950f8c510,0x392b8110d181e65044c3950f8c602,0x21a4541897996219dc00950f8c604,0x35043246b83d40709870950f8c814,0x2590135e452c66438013950f8c818,0x2590135ea20d6e019013950f8c824,0x3501324eb83d4c138032150f8c828,0x21a44986f52e00709870950f8d014,0x3130689eb19146438013950f8d018,0x3130689e35a88e019013950f8d024,0x21a1498ef52e0c138032150f8d028,0x34e97296c33ca880c412012c8e001])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g16_3_0 : OK 16 L17.flatten (d16_3_0.map (fun x => x.1) ++ (d16_3_1.map (fun x => x.1) ++ (d16_3_2.map (fun x => x.1) ++ (d16_3_3.map (fun x => x.1) ++ (d16_3_4.map (fun x => x.1) ++ (d16_3_5.map (fun x => x.1) ++ (d16_3_6.map (fun x => x.1) ++ (d16_3_7.map (fun x => x.1))))))))) :=
  ok_append (bat_ok (by decide) d16_3_0 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_3_1 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_3_2 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_3_3 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_3_4 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_3_5 (by decide +kernel))
    (ok_append (bat_ok (by decide) d16_3_6 (by decide +kernel))
    (bat_ok (by decide) d16_3_7 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c16_3 : OK 16 L17.flatten (d16_3_0.map (fun x => x.1) ++ (d16_3_1.map (fun x => x.1) ++ (d16_3_2.map (fun x => x.1) ++ (d16_3_3.map (fun x => x.1) ++ (d16_3_4.map (fun x => x.1) ++ (d16_3_5.map (fun x => x.1) ++ (d16_3_6.map (fun x => x.1) ++ (d16_3_7.map (fun x => x.1))))))))) :=
  g16_3_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1ff03fe0ff87fc7fcffbffff000000000,[0xe60952820043,0x8119526520e2],[0x41cc520c418c1ee6b16a48000001ff]),
(0x407fff0000001fc1fc3f8fe7f7ffe00000,[0xc7215e200c30,0x1ab429cc481f1,0x2278ca6440e4],[]),
(0x9f80c00003f81fc1fc3f8fe7f7ffe00000,[0x87094d180043,0x14c42daf801c9,0x67118b088404],[]),
(0x8f80e00003f81fc1fc3f8fe7f7ffe00000,[0xa720c4104606,0x14c42dcf801a9],[]),
(0xf8000f0003f81fc1fc3f8fe7f7ffe00000,[0xc520c2204227,0x1cd5300f4c168,0x1497200b645ed],[]),
(0xf000007e01fbf03f001f87e3f3f7ff8000,[0xa671041045a3,0x14b831074c5e0,0x66110b17002d,0x14c5be28024f0],[]),
(0xf8000f803e000fc0fc1f87e3f3f7ff8000,[0xa381841045e4,0x1493adcd88188,0x8510cd0885e0],[]),
(0xc70041c040fc07fc007003e1f1f3effc00,[0x646c60203025,0xa31120c8802d,0x1cb4240a330ef,0x14b43c09340ee],[]),
(0x98e04e01f80038007c0f83e1f1f3effc00,[0xa31103183dc0,0x107534cc0412b,0x837944103a11,0x14b6a40e34588],[]),
(0xb0708700638303f03dc07000f0f1e7bfc0,[0x14e424c7780ad,0x620b1e48022b,0x1486a4c7780ae,0x1ae2aa07480c8,0x20c5802331047,0x128539a579cc0],[]),
(0x9e0003c1cc0198007c0f83e1f1f3effc00,[0x65890417c1c0,0x832b9e280620,0xcb628074bda8,0x65111d18002f,0x230115c478023],[]),
(0xfc00003e00f807cf81f07c01f1f3effc00,[0x640b6255804c,0x128828c7045cf,0x83095ac88162,0x127521d0019f1],[]),
(0xc0f07801980003c0cd87e1ef0f01e7b300,[0xcf2c188080e2,0x825047003d31,0xa8619e774160,0x149189a480221,0x10b61ca66bdc0,0x83489b108150,0xe54196c839e0,0x1875a1e6700ad,0xa659c0f74188,0x149209b180061],[]),
(0xe1c0300e303981df03e0070383871c1df8,[0x620a62b38148,0x12b50e08100e1,0xa623e2d8018e,0xe9520628002b,0xa47998d045d0,0x435841143549,0x1ee04185410c9,0x14b1262338028,0x14b4060711123,0x415222348167],[]),
(0xb30080703e0231f3019c00e070771c1df8,[0x62621f180027,0x1ab49a0a281c4,0xc5229ee581a9,0xa65100b6c52e,0x4160d078820f,0x18340a2183ce0],[]),
(0xc3001980c187c00300078600f0f1e7bfc0,[0x64145e16adc0,0x43239a17c600,0x646882b83e20],[]),
(0x3f00e600678003c0cc0781ef0f01e7b300,[0x8f1aa224802d,0xa66220774560,0x16c734c8500e9,0x411912a881f0,0x107619ae80165,0x16c3b80d2a906,0xa63b2307010b,0x12a23d6d13861,0x14f2240d0b862,0x16c6ba08514e9,0x16c2a00e3b4d0],[]),
(0x8f0021e1199b33003c19866cccc061b300,[0xe87b2246806b,0x12a71a0268025,0x1e41a20c88167,0x1c20aa26800a9,0xc5509ae04521,0x10f61c646c560,0x1e72216c03471,0x16f230e883460,0xa6705a989d42],[]),
(0x9e00430e33381e019c33b319860c0001f8,[0x4309dcb88146,0x1097b6257008c,0x62599c13c540,0x1c3089285822a,0x1ac7a60570088,0x1e54918d8c100],[]),
(0xb0308106186023c3305f9f8b3f00018000,[0x47411e6880a3,0x440a13128066,0x4133c886c4a0,0x8331c28044b0,0x16903550131c1,0xe2320837c4a0,0x862a20710061],[]),
(0x87c0106699e5cc230f80018030379e001e,[0xa66916a88123,0xe81396f0402c,0x1aa49a0458065,0x4143d8e5c4e0,0x1a62152a02c71,0xef7202282d80,0x10f139670402c,0x149334035c085],[]),
(0xbe00030e33381e019c33b319860c0001f8,[0x620ae27700ca,0x128795cd88184,0x620b8eb40149,0x1e56912884580,0x1ed4b0850410e,0x18d2a60f03888,0x4188de83b926],[]),
(0x9f004187998303030c19866cccc618331e,[0x1c6289aa08131,0x8f1a20c38171,0x2274546380a8,0x645b107681f0,0x1078bdc220023,0x835bdb038188,0x18b1bdb03a488,0xca2a422681d0,0x41339f149caa,0x1464ba0d080a2,0xc5709aa88121,0x10f21c116086b,0xc54ba0d08d42,0x414b8c53c548,0xce514226c520],[]),
(0xe0c00a60700243f7001801f0f001e7bfc0,[0x8288c296bd80,0x43790304b1a0,0x640b1b048051,0x12a419805c4e5,0x831352183e20],[]),
(0xe600200e443a462600302f1e0073039df8,[0x23049507200cc,0x4362e210350a,0xa7798890460d,0x1cc5a14100c50],[]),
(0xe600200e413a1620e0c03b138074f381f8,[0x626194b8b820,0x62728cb0302d,0x6b0b9865004d,0x211215073012c,0x1a61ba200a44b,0x22a680223b068,0x8544229798e0,0x2112a58639008],[]),
(0xe0c02260318203d03e981810fc01e7bfc0,[0x648082f5a580,0x830be2960050,0x836422102c4f,0x831317178030,0x830c12b7804c,0x533a2b4254d,0x4408d698022f],[]),
(0x92c0c20241710d90db6021130062b70609,[0x8b10d1089940,0x186890a304049,0x1e74850e2a9a0,0x46810a304588,0x1cd3a928011e1,0x16c194c20c220,0x2853da75a5c0,0x1cd4a027029e4,0x12a71c88081af,0x43642262ac80,0x622c6060116c,0x8b14223400ca],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0x9206c20245413c12a303203c0300a71b89,[0xe58ad860410f,0xa7831686c4c0,0x1066460702ca4,0x6e7a922011a1,0x6e4882f029a4,0xa9645a143dc7,0xa4321508816c,0x18f48511714ed,0x1f002da51a8e2,0x1ec0a4b1700ed,0x8582d88544c2],[]),
(0x9203c20845413c12a301a09c0300e59ee0,[0x21142d84380c5,0x22d1b1e7024ae,0x417a54e69060,0x8532d880422a,0x12a105e3035c4,0xe58ad88040cf,0x8f70a200ad2a,0x415346e025f0,0x874316604609],[]),
(0x92c0c20441e10f10f360203300c3b50485,[0x477b56870149,0x868ad83040a2,0x1611955001c91,0x12a6a02e03ce2,0x227362c5112f,0x64804c50458a,0x12d7b801130e8,0x4773d484adb1,0x83346050056c],[]),
(0x92c0c21041b10d90576021130062b70609,[0x628b165240c0,0x10d3a92e011f0,0xc12c60302d89,0x10d490ef029c6,0x23058ca2030c1,0x12a3b9ed01101,0x1cf42927205a0,0x23012d85184ca,0x2261148c5a460,0x18b1882534604],[]),
(0x9218c240422931931b0c243c00623061a9,[0x111118ec0246f,0x1e75922802445,0x67642280ac40,0x2f718aa881a9,0x1cd7a54530480,0x483c22323160,0x29638e03162d,0xc403dcd42542,0xe812d9122470,0x23040cec58440],[]),
(0x9203c24042a136115301a41c0180f01cf8,[0x1045c607030af,0x832c22753160,0x1033b1654c600,0x149139ed01823,0x18f4362623920,0x417a92e00dab,0xea80c8513161,0x898a1c63b5ec,0x16c214f000d11,0x22d33d844810e],[]),
(0x92c0c24040a90790576024118063d36009,[0x448ad850406f,0x44642256ac60,0x1c87a546005a7,0x10e698e9005ea,0x18b1c60509040,0x187026056848e,0x2111146c58480],[]),
(0x93c0900f21c4f0201e1c78038380e39df8,[0x620c54f5818e,0xc522d0d8820e,0x6c0892a701f1,0xd0214e8701ab,0x18313dd150029,0xd0235cb400a7,0x14f4b1a8180e1,0x1e96284340027,0xa62422b381cd,0x10d81ca44bcca,0x12a63c4143467,0x18278d218b940,0xc5835cb38088],[]),
(0xb070801e7c03e03e00380e00f0f1e7bfc0,[0x64145cf5802c,0x8208d6c7022d,0x130428c7600ab,0x12a820c7580ac,0xe62c1ee501a8,0x1cd13cc519c24,0x1485a60561cd1,0x171131281a824,0x43205917216f],[]),
(0x1f808c0fcc0186001c038c06078f039df8,[0x430a5eb70148,0x18d838a7480c8,0xf0336256008e,0xa461d6033db0,0x620adc97810a,0xf06180e2c5a4,0xe62c5900388f],[]),
(0x92c0c20441290f109760205300c79500cc,[0x85831660446d,0x855c6060306f,0x1af49c48029c5,0xea0c1c85b403,0x248b16604062,0xa160d2031e30,0x1c86a927105e0],[]),
(0x9211c240463131531b08a41c00631061a9,[0xe61a19102441,0x4140e0b028e6,0xe26422802c64,0x12a6bdc508086,0x86745af1012c,0x18b1422820067],[]),
(0x8c83a0e060670c020d80480b3f0181b31e,[0x1ae891e748143,0x4141a0c78165,0x4142de6600b0,0x6469d310394c,0x127891ea181ae,0xc579c488b00d,0x8a1c60e68127,0xc8131e501c2b],[]),
(0xb80384e18061500e02c64600333e01b31e,[0xe8491eb50223,0x64520f102d2e,0x18209a0d781c5,0x22639e6800ad,0x1e62b22a100e1,0xc50b9ec0284d,0x834ac0783628,0xc563cea14401,0x16a4c4883806f],[]),
(0xb9808439801914098229c198063a66701e,[0xc5889ea080eb,0x222ad51018ed,0x10c4920e781a3,0x837310953da0,0x1af424830158b,0x16a889e7300a1,0x12860e0d7adc4,0x18448c0f6a90e,0x16e834c240029],[]),
(0x98834861c18020c93380098b3f0181b31e,[0x1a241a0c58025,0x1cf2452a3ac60,0x14479d2303a30,0x225b5064b0a0,0xa642d8d03822,0x14489d2f0406e,0x48604a602db0,0x1a64316503822,0x1a20b166800a8,0x1271c60f70144],[]),
(0xa03c9380819d80e7001e1f9f00c061801e,[0xc571128800e3,0x83719e8280f0,0x415a92c8022d,0x22b1292c6bc20,0xe83386403ca9,0x10e21c0f2b066,0xae218e882460,0xe8219ee02465,0x862b9b038068,0x416c22b28146,0x1914bc4b42807,0x4d0c22a30165,0x64339b0380a8,0xa6239b040467],[]),
(0xa60c90e08c6460e1c3063074330e060cde,[0x14e59a0478065,0xc572c6478147,0x224c60d60107,0xec8bd2228026,0xa673c8a3816c,0x2041b5cb48148,0x14b716033348f,0x510b1a83812f,0xa67ba2c580ea,0x1662a8ef201c3,0xc55ba2f230ea,0xce52d8f21ca3,0x16e50de681ca4,0xaf718275458b,0x10d8254410061,0x1cb2a8ef180c4,0x14b1b9b030485],[]),
(0x90f04e011e040c102f981800b0c1662f06,[0x1cf8886b0808c,0x41639f102c87,0x1a62c14800cef,0xeb495c250026,0x224639e102c43,0x10d2aa0648ce0,0x1e41460c58c20,0x20e60022190e8],[]),
(0xa3309806986430f0c066198c3c3618331e,[0x18f589c6080b1,0x16c29949081cf,0x18b0bd26138b1,0x418bda8600eb,0x12a839a430065,0x12a74186200a3,0x12a339b060cab,0x415bdb129d86,0x1a83c60410061,0x16c2bd4e08cc2,0xc55b82f51d89,0xed8a08314001,0x6d8110754409],[]),
(0x9c0c4381c60103088c98461c00c47830de,[0x417a54603a2b,0x22539f1624c0,0x1cf544222a4c0,0xa153dd1824c3,0x835a20d39580,0x835c10d0158f,0x16e3b1214004d,0xac6820472868],[]),
(0xa3309806986033f0cc66198c3c36183300,[0xce2a9ec80169,0x103390228022d,0x2272202203c6d,0x1862ad2a101c1,0x16c33d4e080a2,0xc55396c03d30,0x1c5619497c160,0x8d1c228500e9],[]),
(0x903c4e01138403110f260608343f800cde,[0xa621d2a83860,0x22813dcc5a420,0xc42b4f04806a,0x221139e83ad80,0x12532980235c3],[]),
(0x9c304381c4210c082c85c178430163ade0,[0x827a93183820,0xcd6220338165,0x2227254103c83,0x1ab3147040187,0x224539e00a4e2,0x412460a481ee,0x12a139f121c20],[]),
(0xb98084384c1918d84f083186060a06701e,[0x228192858187,0xa84a9c408062,0x6453d2e8b4a0,0x2020b167400c9,0x6a21509885cf,0x69711ac2810a,0x4159d4530230,0x223ad8628211,0x415c606500e5,0x832bd2e03551,0x8e4354363d20],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_2 : List (ℕ × List ℕ × List ℕ) := [
(0xa4c0800e91828c330003a61c0076141e38,[0x411adcf01d0a,0x12a6c6042b0c0,0xef4386b00449,0x12a331a504604],[]),
(0xa4c0800e91828c330003a61c0076940e38,[0x2219dcb021e5,0x858b5860412a,0xe473e080312b,0x169231c881de0,0x18e441e9580e4,0x1ee12d0039023],[]),
(0x80f84e01170406121f4c0c007870039df8,[0x437b17183820,0x12851d653008e,0xe62c12d03088,0x18b8b9e148860,0x8542a075b4c0,0x20969de53008c,0x437040c5c228,0xa723510480ca,0xc569c8a02130,0x2288dec5c00e],[]),
(0x99c0c00e31c18e18e31c00e073f7ff8000,[0x620c5af201c5,0x1093c1ed5018b,0x86894435802a,0x1af6384148ce8,0x6270411619ed,0xa4898415406b,0x1ec7346238029,0xc52460b08143,0x43884a4730cf,0x10969c1072d8f],[]),
(0xb8308606478133033e06606cccc0003fc0,[0x1071904158230,0x22418968780e1,0x1862c14d381c8,0x1c9628a6101a1,0xe882d86180a4,0x228bd0450069,0xa66414d401c7,0x12a13d8e03431,0x1c9628cd080a2,0x9138c0b13d01],[]),
(0xf00c0e60461930e0cf80018c3c3618331e,[0x2220ad88300e5,0x1a41c14f401c7,0x1c97a864301a5,0x2243171018f0,0x1662c5ea10121,0x836c14f381c8,0x1ea4b966180ad,0x1a470c10521e9,0x1820c608280e6,0x12a7b9656c4c4,0x12a32dcf8b4a0,0x12a73c8d30065],[]),
(0xf00c0e60461b3020cd8601ec3c36183300,[0x83821c23802d,0x2083918268023,0x12a32dcf8b4a0,0x1c41c14f101a1,0x14f4b966200a3,0x12a73c83301a5,0x221c228730e4,0x646c12e405e7,0x1013888360211],[]),
(0x3f007e01f8003c03c07801e0f0f1e7bfc0,[0xc72a211501e9,0x64089ae8018f,0x1072994b8012f,0x20f34441410a7,0x14b325ac3b8a8,0xa74192a82df1],[]),
(0x9c284381c4410c081c83c0f88300e79fc0,[0x434b9f122820,0x627a93183820,0x1a65a20428187,0x12a8bdc138860,0x1a66149040167,0xe44312e301ab,0x1cf8a92238460,0x1ee1a55109c02,0x8742dc9301ac],[]),
(0x860770c1c039800660cc3319860c039df8,[0x430b60b7014c,0x854bdd181d00,0x4180c885392b,0x1ac52c6238026,0x436040e525ab,0xe6601d1591aa,0x16a60043341a7],[]),
(0x860770c0f039860660cc3018060c039df8,[0x620c1ab40149,0x18b5346230027,0x1ac504e613963,0x4150c906216d,0x12883c6123845,0x430ba096810c,0x436040e525ab,0x615098d83968,0x62584106a54c,0x61709096c00c],[]),
(0x8c38e1806038c1cc1d80600c0c071c1df8,[0x430c22a6012b,0x1883ac436802e,0xa67100f5a5ac,0x6240411628eb,0x1cd62ca640087,0xa68100963d4b],[]),
(0xc30c3860819f030c0061986c3c3618331e,[0x647c18a40127,0x16c48cc52354f,0xa68b5c26002b,0x16c4a9e428066,0x2274608280e6,0x8f48c106214b,0x22d30022620ab,0xc5581b150989,0x1ae8890730025,0x1c20c608300e5,0x8363da052169],[]),
(0xc30c38618183c30c0c61986c0c0618331e,[0x1497c18408062,0x18b4a88f30065,0x1103bdc220023,0xe87c2211b844,0x4e0c608280e6,0x120328225bcac,0x18b50cc52352f,0x1cf1412a38c28,0x1495bcc518584,0xa60add153449],[0x8c1ee0b58b5250731483100004c303]),
(0x81879c00033a19f81cc00f07878f0001f8,[0x620b12b30147,0x624041051d2b,0xe62320128c51,0xa43c60d638c0,0x853b59183cc0,0x168524437802e,0x4148db05990a],[]),
(0x81879c00033a19de1ccc0f07860c0001f8,[0x430ae096010a,0x435040c41d69,0x10973e055808a,0xc76c18220c25,0x85838ed44409,0x168524627002f,0x4148c905190b,0x430b207580ca,0x1095b8625402f,0x1a02c4c77308f],[]),
(0x9700c060461930e0cf80018c3c3618331e,[0x1078316218024,0x1aa23e0902c6e,0x646c1ca40127,0x1aa7a4835c1c0,0x836c1c93b148,0x18b08a08300e5,0x18889c830c002,0x1cf22a2069869,0x1646c1ea40127],[]),
(0xa60c90e1301a6038c006301403ce060cde,[0x107489ec0822d,0x16e540c410061,0x224358901e30,0x1cc3ac222a806,0x2294358201c2f,0x14b8380409862,0x2293b1a20202f,0x16a1820e28486,0x1ac4a0ef10221],[]),
(0x8780c0c0c03c81c781f00ce18070ec61f8,[0x620c547680cc,0xa45c1c96810c,0x1287ac85041ca,0x430a990301a7,0x854ba0b7b100,0x18d2422228c2b,0x436841181d8a,0x855c1e96810c,0x1ca3a12f12cc1],[]),
(0xa3309807078003f0cc66198cfcf0003300,[0xa67418a40127,0x418bd046006b,0x10209c9128066,0x16c2994e08122,0x834345183ce0,0x16c519e02892e,0x644460d080e2,0xe80422d30c8e],[]),
(0xc6601231003a26381c302309887c039df8,[0x2b541833204e,0x4352e01621c0,0xe6839ea0256d,0x624320b02831,0x12f31540230ed,0x61709708a140,0x1630c1887004a,0x1a9395c07c4c4],[]),
(0xe6000330c03e01de03c00f07860c039df8,[0x430c12b6014d,0x8531e2d7018f,0x620ae298010a,0x4148c915b50a,0xc7616008bda4,0x1ac3460120c47,0x2280dac5440b],[]),
(0x730007f0063b0e30e1e078007070001df8,[0x4371e01445a0,0x20208d6c7022d,0x85518e80452f,0xa622a28480ef,0xc54900f3b148],[]),
(0x4b60c03c240ec013820c00c158630f5409,[0xca4316702602,0x1eb490e603945,0x2a4b1676a200,0x65139b10048f,0x16d0262550490,0xf042d8602541,0x221c58073505,0xe642d8a0260e,0x1a220d4f2b011,0xa38b9a20bc80,0x2a81da943d8b],[]),
(0x4878c60c240e0613838000c51e030315a9,[0x12a135c303e24,0x1e87186203147,0x1af490622b140,0xcd23142281f0,0x12a8b9a25bc60,0x10d1c5811400a,0x16c39830220a0,0x1cd48c4a0c5e0,0x1ab026058902a,0xc141e0c5940e,0x1ae4c5e208d4b],[]),
(0xc98024c1203cb8246203dc118073039df8,[0x2305b84328024,0x12f61507200d0,0x8c494c7701f0,0x620ad51801ae,0x18732548281e4,0xa44c0ef7018b,0x620ad008b60e,0x435c601029cd,0xac4bdd038086,0xe67a0ac5012d,0x1e929e0c02086],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_3 : List (ℕ × List ℕ × List ℕ) := [
(0x700ce180019bc03c000781ef0f01e7b300,[0x418448a30125,0xc58c10c10161,0x22b64107514c9,0x18b8c106480aa,0x171330303a8a8,0x22191506812e,0x107299917016d,0x1289ae810d1,0x3111cd53c29,0x62091506812e],[0x8c02f7358b52507314831000098033]),
(0x860f03e0d19c4cd330e6261c000061b300,[0x20458c227814e,0x1072392f5c460,0x4d09a0c48145,0x12a088a6201a3,0x6443dcb4c0e0,0x415308b68205,0x18a0b57030045,0xc51312d0442a],[]),
(0xa4c0801691828c330005a49c00b6122f06,[0x658a92c040cd,0xe1588882b9e0,0x10e23ceb18820,0xa3831aa044c9],[]),
(0xa4c0801a91828c330006a45c00d6313285,[0x16309dee02085,0x455422d024cc,0xe27b98824120,0x1b10a80428866,0x1f0431c258127],[]),
(0xa40c80469602b0303011b810c235f803c0,[0x8110ccb3bdc0,0xa74b1b102910,0x1667b86201025,0xa7535888a600],[]),
(0xa40c80469602a4303011b210c235fe00c0,[0x1e30b8043244b,0x222180b7286f,0xe54254d60211,0x1f019009730ab,0xea8804162da8],[]),
(0xa4c0801691828c330005a61c00b6160f06,[0x1c85bc22180e4,0x22a2340231423,0x10b138077c024,0x12a2c60660da0,0x20f600e81b92b],[]),
(0xa4c0801691828c330005a61840b6160f06,[0x2241c8b729e0,0x1ac342251a920,0x4f205cb89d00,0x20f431c959c60,0x1ac3422a180a9,0x230335890146a,0x22544e023cad],[]),
(0xa460810690c286318041a314483c0c50e6,[0x10612c8a7802e,0x41720cb6a9e0,0x1ac4c60502864,0x18e78cc9040eb,0x12a24225031a6,0x836c609030a8],[]),
(0xa4c0801691828c330005a49c00b6160f06,[0xa34b590028d1,0x4b09c8f2a1c0,0x1cf2216119c40,0xa334229031aa,0xa4504d1101ab,0x772c22815e8],[]),
(0xa460810c90c2863180432234186c0c45a9,[0x211625440b4a0,0xc812c6e501e4,0x2285340320445,0x169641e6038e4,0x221ba2d7a507,0xc149e2f70d90,0x4332dcf020ea,0x6f588083c5c6,0x1cc31c1078569],[]),
(0xa40c8106930298303041bc18c13207cf00,[0x1e1708832810b,0x2113b58548146,0x835b841821e0,0xa86c5c203c27,0x230331a751520,0x208499c43806d],[]),
(0xa4608106906283314041a195083c0670de,[0x18d5422332480,0x20f394ce4816c,0x417a0cb8a9c0,0x230190a95018d,0x1ab129c604028,0x1f03b1c62ad20,0x1061394d7802b],[]),
(0x9260c00a48c12494633000a98e00acd831,[0x1aa78cce10027,0x16c44222024a4,0x229615c410023,0x1483c1eb68046,0x22c1a40e11025,0x1af51c26181c2,0x12c2c40413823],[]),
(0xa4038130930291300c4c28903980eddc20,[0x1f00892c5806e,0xa6411aa5822e,0x104894ca02daf,0x12b8398133c40,0x16e780222c088,0x12a61c038b606,0x411be092b980],[]),
(0x9260c00a48c12494633000a98c20acd831,[0x297106c31620,0x4652da7821e0,0xc243570028ef,0x22c28c8113920,0xc3504ed481ee,0x16c2c22848044,0x1ea31c2d00dcb],[]),
(0x9206c08249412c14c303090a8868231789,[0x1f042da32a840,0xf14b8a123d80,0x14f7044302da7,0x1096422622ca0,0x1c82362013d83,0x8a73520140e3,0x10a13e0b69460,0x43441eb2280d],[]),
(0x9203c08849412c14c303890a8838819ee0,[0x7052da228029,0x1e3508ee581a1,0x2113250b600a4,0x12c390a60422e,0x1f01214b69420,0x1ab1291078023,0x1672c543481e6,0x1e919d655022e],[]),
(0x9230c0844861231433180848cb0838168d,[0x1282316304222,0x14833e0502da2,0xee4845103d8a,0x1f02b56a404c0,0x1ec1362e004e8,0x4071ccf629b1],[]),
(0xa4c08016918285330005a29c00b2941ee0,[0x4f38568191c0,0xc35460c6a4a0,0x10e590ef30440,0xc32a93103590,0x2f71c8240d60,0x662b58a4c600,0x418a9e06ac64],[]),
(0x9230c0844861231433180848591858168d,[0x16c442230a480,0xe6129ee481a4,0x1874c40e18444,0x20f2ada8504c0,0x16c2422800469,0x18f73621120e6,0x1a972980340e2,0x148341ed200ab,0x2115902303109],[]),
(0x9260c00a48512614633000c8ae00ac54a9,[0x1e7684ca1adc0,0x2234b8a113d80,0x1510bd2b700a3,0xea6982f02dd0,0xed7986e40940,0x16c4c6040a0a0,0x16c2a51008091,0x1c54841153d83,0x1c3130ed88409],[]),
(0x9230c08448612314331808489a1850b2c6,[0x25321cf581b0,0x14e388ad499e0,0x16d441e60a8a0,0x278b1e2435c4,0x1281c22403165,0x1091c2242818b,0x18f745a102047,0x1cf6a822280c7,0x2114100c1a42b,0x14e3944f019a9],[]),
(0x9230c0844861231433180828c91858168d,[0x14e69cc20a5e0,0x2293886402d8e,0x10982d8334480,0x2301b16402121,0x12f53962044c7,0xee6882f0454c,0x211190284818b,0x1f0321450056d,0x18b1ee1b4e8],[]),
(0x9260c00648c1261463300068ce00664d1e,[0xe9515c28002b,0x10a82da62bce0,0x22d73d830a002,0x65231708a120,0xe333568041ee,0x1ed3b90650c01,0xa382d8404509],[]),
(0x9260c00a48512614673080c8ae00ac50a1,[0x20f3a90b694c0,0xae4c54303c2c,0xef539661802d,0x2015a889380a6,0x1096422512c80,0x1e76986a405c0,0x663a84e0a5af,0x2302212c588a0,0xc372847781a1],[]),
(0x9260c00c48c12614633000a89e00c4d871,[0x1e9745420ac60,0x147688cf02dc3,0x2112a5040056c,0x1476984f82dc0,0x1b10bd83009c8,0x1e511e2b1a00a,0x2b011e849a30],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_4 : List (ℕ × List ℕ × List ℕ) := [
(0x9230c08448612314171808485b0858b28d,[0x16d8290523cc0,0x811c22c4810b,0x14c3b5240404e,0xe28b8897a980,0x20f315616810a,0x230610284ac62,0x241a51060171,0x10e0bd8033625,0x1c4489870362a],[]),
(0x9260c00c48c12614633000c91e00c554a9,[0x16d3be0850026,0x1cf69c4a180c1,0x10a341e702da4,0x1ec745a112060,0xec68403815c8,0x2302902802d89],[]),
(0xa40c8106928294303041aa10c83387fc00,[0xa66a9308b0e0,0x18e2256f01870,0x22a6a0a230027,0x1cf12c0819824,0x4123ca07446b,0x640aca07404f,0x1493c60c680a6,0xc5625471b630,0x1ca4356614001,0x1493c22d300ac],[]),
(0x9260c00648c12514633000694e006c5c38,[0x413b86d031ea,0x22d131e30202e,0x1288906c5c0a0,0x16c2c22940c80,0x2112ad8849060,0x14839810591af,0x1514b96013c81],[]),
(0x9260c00648c12514633000694c406c5c38,[0x1e76a86270026,0x22d131e30202e,0x18b446041a4a0,0x413b86f045aa,0x16c2c22848c80,0x22a4b9600bc82,0x16c2c60809069,0x21122d8548d00],[]),
(0x9260c00c48c12614633000a91e00c554a9,[0x4163a236bd20,0x14f71c4602da3,0x18b2250514220,0x1870b4b070103,0x10a8180b3bc8d,0x18b24608100a9,0x18f1c5a1021c2,0x252dcf244c9,0x2302902c4012b],[]),
(0x9260c00c48c12614633000a99c10c554a1,[0x22d731e102062,0x29615c380224,0x1f0435670a8c0,0x14e1186f01da9,0x854422c5a420,0x1cb79a223a40a,0x109290108998b,0x1ab5180f3a050],[]),
(0x9260c00c48c12614473000c9ae20ac5429,[0x1ec745a20a060,0x1e768943401c6,0x16d341e722900,0x1ae18947619e0,0x411c4ef601c5,0x18b2460500509,0x20f52da70a0c0,0x2d38e007b14e,0x16d39808511f0],[]),
(0x9260c00c48c12614273000c9ae20a4d061,[0x1ec745a20a060,0x1c51b0ed88049,0x14f3986e585a0,0x16d3c1e602145,0x254c6041816c,0xef6894e40066,0x1cf3342a38c02],[]),
(0x9260c00c48c12614672080c9ae20ac5421,[0x1c8788cd030f1,0x1f03ada602901,0x66735e70284c,0x16c4422532480,0x1c71a84f019a1,0x1cb7aa213a406,0xa44c22b0202c,0x16c22131300b0,0x1ec6b9021c4c0],[]),
(0x9260c00c48c12454633000c9ae208c5429,[0x20f3ada851820,0x16d3c1e102146,0x22c110602a5c8,0xef6894e30068,0x16d3be0130148,0x1cd10cc7029ec],[]),
(0x9260c00c48c12614473000c91e00c554a9,[0x1ee19c4a099a0,0x230221250058b,0xe482daa400c5,0x816250502e11,0x6e608316bd20,0x8142d858a600,0x18b490258a202,0x22a025e220dcb],[]),
(0xa4c0801690a285330005a29c00b6141ee0,[0x4141c8b03dc3,0x668a92c6c0a0,0x1cc4c1e732d00,0xc36a9308b0a4,0x1eb4380439841,0x20f431c9018eb,0x41721a078c87],[]),
(0xccc0007e01f8f1cf1d83e0e383871c0000,[0xc52458e081a2,0x1074a84378030,0x620c50a20126,0x1cb6b0c578090,0x62884a449cca,0xc56901158dcc,0xa6591cd0c582,0x1e6291cd0b162,0x85898436802e],[]),
(0x5230c98040328c330084261c0062b516a9,[0x20b1454320580,0x1ac5144608203,0x12a33e0d00485,0x22f4256e00487,0x1f06a92121406,0x10e590ef8a402,0x12a69490080cf,0x1705082324580,0x10e890e95bc02,0x17161c480b803],[]),
(0x5230c98040328c330084261c0052b516a9,[0x1f171c880ad20,0x20f6982520149,0x22a1416320580,0x1450b5900186f,0x18e58d0238221,0x149219b00144f],[]),
(0x5230c98040328c33008426141062b516a9,[0x20b1c54209180,0x2083118204549,0x4f521a4038cb,0x283ad2f601d1,0x20a688a323006,0x283c5ee0256c,0x20f6a546090a0,0x1841220a580d1,0x14921a0d4144f,0x22d041c249061],[]),
(0x5230c98040328c330084a61c0062b516a1,[0x1ab0a9c32080f,0x1f141c8e00569,0x4799c86892a,0x150688a323006,0x1711b9820a007,0x16bc6a4acae,0x8743a295840f],[0x8c1ee6b16a4a0e62906208000c4609,0x4187183dcd62cea2892400400d8109]),
(0x5230c980401a8c330086261c0032f41e18,[0x151141630102c,0xed1b8a24802f,0x223b06b02a25,0x22f590e3425c0,0x877206b045e9,0x20f234ca19409],[]),
(0x5230c980401a8c330082261c0032f41e38,[0x413b06b02a25,0x20b6454120c40,0x4a186055b1a0,0xa4341ed62540,0xe442d2e645e0,0x1f02a54d01066],[]),
(0x5230c980401a8c330086261c0030f41f18,[0x20e1b62220029,0xab3b1e00a902,0x20a0b58519802,0x169720643be20,0x1f0690a9180ca,0x22a12e0019181],[]),
(0x5260cb00401a9836000a0f198608e01cf8,[0x109245ee02cac,0x1ac3a88610201,0x2248d9174160,0x20f39543201a6,0x2253070044eb],[]),
(0x5260cb00401a983600080d98c60a604f1e,[0x1311398b2a020,0x20f398aa181a4,0x1092399102c6f,0x8381a2c6a007,0x142395816ae00],[]),
(0x8c60870080f76009800ac30061e2af5409,[0x1cd2883088064,0x10c519e902ce4,0x1095b0e6029ed,0x818b9a50406a,0xc13be0053969,0xa36c6020b880,0x8b6081068cc8,0x1e942d4700586,0x20a0398629c81,0x1207858b534f1,0xcd5b07041049],[]),
(0x5230c980401a8c330086261c0030e61f18,[0x20b145430102c,0x1ca1b56f08082,0x22d1c1c908082,0x20a688c51b001,0x22f42d2400dc7,0xe47a56e3450d,0x1ab50de413801],[]),
(0x5260cb00401a983600080d98c308680f1e,[0x226c1c554407,0x64725af89c08,0x130644e220023,0x1aa2c1e609c02,0x1c87a4ab24403],[]),
(0x5264cb0840c2983600018d78b60a0040e6,[0x8f3046d138e8,0x1a8799c119040,0x12e7a00b14461,0x48858811930,0xe67b40a0c062,0x9113a0049428],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_5 : List (ℕ × List ℕ × List ℕ) := [
(0x5260cb0040c2983600018978b24a0260e6,[0x1e4489c103507,0x22411ee8b520,0xe3698b07b140,0x209244ec100a1,0x695b9910150f,0x1c643c030b562,0x224bc8e3b500,0x1a704022290ca],[]),
(0x5260cb0040c2993610018978b60a0060e6,[0x41411ee8b520,0x1e4138ed48028,0xa68286c02ced,0x143398ac7ae00,0x1315950c71060,0x22f42401589c3,0x1911950901170,0x4d3840433a0f],[]),
(0x5260cb0040329876040c0f198608c019a9,[0xed241e6128a0,0x1634882c02a2e,0x20c3844334540,0x22b4b1c240061,0x1f0698a70048a,0xc76be0550480,0x2035082c044ed],[]),
(0x5264cb0840c2983600018978b60a0060e6,[0xcd3be021802a,0x1e40892e68107,0x1c67a1a258023,0x1ec30c0852567,0x18d814ca00ce4,0xa88b1c958c80,0x4808ad8b8e1,0xa84b1cb20071,0x222410069a27],[]),
(0x5460d300101918e60d367181060a00431e,[0x68511c933e20,0x412c1313a80b,0x836bd46720e0,0x2013886a2c4cb,0xa63ac227820d,0x1288a9812004e],[]),
(0xa460870080f2057181c0430061e2af5409,[0x1ac1c221100a4,0x106539e922ce0,0x1c8598ef12920,0x1014bdb13814b,0xc13be0c50169,0x65835840c440,0x1c13a6005356f,0x82835850446e,0x65646020b480],[]),
(0x5430d18010194ce70d1e599000c618001e,[0x224c4d03a80c,0x2078a92119444,0x8e40c0f8b4ea,0x12c389e08ad01,0x2060940a58c49],[]),
(0x5230c980401a8c33008626144030f41f18,[0x4158d91040ee,0x1034c5ee02ce4,0x1492b50f810c0,0x415b071540e0,0x221c4eb831c0,0x853292d441e0,0x3704911416d],[]),
(0x5530d38010190ce30d1e599000c618001e,[0x1078a9822242e,0x1c879c0c24523,0xa612d504b420,0x15021a202846d,0xcd2140f52c70],[]),
(0x5460d300101918ce0d367181060a00431e,[0x11051a2408062,0x1494448e10061,0xe68296218024,0x1311314803825,0x1054b0227022f,0x1c92200f8b06a,0xe61c1ed52c81],[]),
(0x5230c98040528c730482265c208616030d,[0x1f0514660a5a0,0x1f14256170ce0,0x675be210250e,0x22f42d2101c6e,0xd0689442b009,0x1c13be2800d2b,0x111709644b007],[0x8c1ee6b16a4a0e6290620800118105]),
(0x5530d38010190ccb0d1e599000c618001e,[0x1483c48e08062,0xcb2a6027802d,0x1c819c0f52491,0x41526053acc8,0xe81315103829,0xa68296220403,0x6453a003b628],[]),
(0x5230c98040328c320484261c0052d49a71,[0x411ae0c74540,0xf01162c68069,0x1697204778224,0x880be2e02566,0x12a6948603e02,0x6b131d1504e0,0x225c54c2406e,0x1b172462240e0,0x1518044322d80],[]),
(0x5230c980401a8d331084261c0032740e1e,[0x1f1590e80246e,0x205531a230023,0xa46be0600d49,0x1678b1c218028,0x149310af80da0,0x85341e96346a,0x856c1e600d49,0x1f142d2400dc7,0x1502b1a218026,0x8773e2858d20],[]),
(0x5230c98040328c730484261c0062d41a29,[0xe472d28145e0,0x856c1e612920,0x20b8882c22860,0xf00c4ac00869,0x1832883004547,0x207a0a65b127,0x858340a4bc46],[]),
(0x5230c980401a89331084261c0032740f1e,[0x1c3890e903d0b,0x1cc11e2b2a020,0x856a54603e0e,0x20f329242b460,0x17062a2309002,0x149341e403465,0x875b8717a500,0x6e4a1e78ac04,0x1cc3aca288028],[]),
(0x5230c980403288730484261c0052d41a71,[0x6b8882c728e0,0xf0644a202461,0x149698452020f,0x6c58451040ea,0x856be0672540,0x18e11d712a060,0x12b745e438102,0x1670a0710398f,0x1515844c04064,0x12313a05381b1,0x8742d31789c1],[]),
(0x5660d700009918e60c363181c60a00401e,[0xe65aa027802d,0x1885240e145e1,0x162384053320a,0x1a7218b002c6f,0x648ba0543409,0xa621617184f],[]),
(0x5430d60002192cee0c1e6183040998001e,[0x494055130185,0x107608310414b,0x2002b42b19cc4,0x838ba00534e9],[]),
(0x5630d70002190ce60c1e3184c30818001e,[0xa65aa027802d,0x415c1872c406,0xcd2be045806a,0x10d3114f838a3,0x100625cf89142,0x1a83114f1b8a0],[]),
(0x5430d18018018ceb0c9e3980c03618001e,[0x22a409200c0ec,0xcd241e502c69,0x417ad0c32805,0x4c429e102cf1,0x20129e829d86],[]),
(0x8d80840682a700ce002a4c01878a819cf8,[0x1e31262a5b820,0x86835c7044ac,0x494296160de0,0x2253d2c8ad00,0x2112986e200ed,0xa76c224038c3,0x16a4244180dec,0x1cc43e04500c9,0x1cd2c603200e6],[]),
(0x2998ac304c3d81c7833030180000039df8,[0xa73396f40089,0x1c7498a403d10,0x1aa02c2224465,0xa44b8e603d0c,0x1098018130c47,0x16a79226284ed],[]),
(0x52608b0240329876040c0f198608c019a9,[0x6b4882c02a2e,0x812a0e6881e9,0x1cc1456982060,0x1f033485038ea,0x16c8844342920,0x209888a4601c3,0x12b0a0717b980,0x207508c069183,0x22f2a50e02c81],[]),
(0xc4c0360101e6c01300198783c3c679801e,[0x1cd2c48608062,0x14f4ada24002c,0x12b7a90708182,0x418b56a2bd26,0xa6139b180c20,0x4d0c5ea28126,0x1ae2c4411a4c4,0x2112b822200c3,0x16a4bd0708182,0x642b9a680227,0x14f5a50708182],[]),
(0xc13070030461809a3226260704ce01168d,[0x131621ae1002a,0x1ed6182501d22,0x1035103183960,0x1272bdcd004d0,0xe81add180024,0x1272b606081ee,0x2301ac04508e8,0xa121f062571,0x1ee6182511da9],[]),
(0xc444330100dce0118103c06181b2eddc20,[0x642c1a27002b,0x1cd2899118081,0xc33c12f0296e,0x230208c00a9c5,0x1097a9866c4e0,0x171230c872405,0x1a6445e903144,0xa27040323611,0x1ab6012f20d05],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_6 : List (ℕ × List ℕ × List ℕ) := [
(0xb180900783010608622a7000778a819cf8,[0x10348a0e781a1,0x416a06903dcc,0x20c429a9201c6,0xa78ad441c0c0,0x858a9677c0c0,0x16a3922503cd0,0x2268d0903dcb,0x1ee4894c08103,0x49635e100d0e,0x6848a0d081cf],[]),
(0xb18090318301019806333301e668ac4409,[0x2046a062480ce,0xa4635e80092e,0x143584c70460f,0x1cf430a950480,0x21119ccb0a840,0x6b14607784c0,0xd011d001a9ab],[]),
(0x5230c980404a8cb3088226184096160713,[0x161410ec72a20,0x12a2be063b440,0x2285846e60087,0x150331a410405,0x22f40ce9589c0,0x11172c071b024,0x12b3a22e78c22],[]),
(0x5230c980404a0cb3088226186096160713,[0x1483b98179160,0x2285b1c101c82,0x22871c8103169,0x161231c801e2a,0x20f3344350125,0x12b43e27189c0,0x248b1cb02910,0x20f314690344a,0x1cc41c817aa2b,0xe3889cb4bd00],[]),
(0x5230c980404a0cb3088226186096360313,[0x141610b05b4c0,0x169438433be20,0x206694814b140,0x12b40cee13e20,0x1691b84801e2f,0x1412b1a601207,0x2a690a673200],[]),
(0x5230c980404a8cb3088226184096360313,[0xe45850e5022c,0xd0531a110085,0xe62a92f60041,0x1f03344502543,0x1694384f00cf1,0x22f3ad2010dc8,0x15162e0438022],[]),
(0xc4603301108e6011810c430061e2af5409,[0x14328490881cd,0x284b14d3822b,0x14b39830401c9,0x16f6180714128,0x10f3244c3b560,0x628008e5c4af,0x1cd244a350440,0x21170d41200a2],[]),
(0xc4033301122660100d304881878a819cf8,[0xc33a8ad8022e,0x6429d8d8022e,0x1cf5c086100a1,0x16d7a0a44b0c0,0xaa1b9a781a20,0x663a8b1035d0,0x684a98268031,0x1cf82ca4100c1,0x1e3600226c125,0x1f16912c28106],[]),
(0xc4c03601019ec01300198663c3c79e001e,[0x2274226380a8,0x228b5c6480aa,0x1074a98b101e1,0x2113384119ca4,0xa61460e69020,0x1cd2c4221a4c4,0x2302b883100c1,0x1c0140e82ac26,0x149621a0589e7,0xd12b5c220023,0x7820415a9cf],[]),
(0xc40c30611a060c1131c0700033c9980cde,[0x20c5bce218024,0x4a4b9b180107,0x1c94422251c20,0x1ec02ca608c82,0x1c989d0254020,0xc5791a01a98b],[]),
(0xb0608407e00046026131d8918e006c50e6,[0x223296d381cf,0x12828c8f8022c,0x41799243ac0a,0xac4c6041a160,0x6642a0e7b407,0x41339e75814d,0x12c5c22500c8d,0x2201a2f5a88e],[]),
(0xb0608431e0004182153c5c106c130315a9,[0x1050bdca898e0,0x85535e6724e0,0x204334493ac0e,0x263a0aa839e0,0x2301ad0110189,0x1eb4c40518482,0xc5690ea4bdc0,0x1805c2237052d],[]),
(0x5460d300003919e61d307000728a0441f8,[0x14b214cd01e0f,0x22f52485031c8,0x18a445ee09489,0x16a698af010f0,0x18a745e4020a9,0x436216149811,0xc56c1e43ad40,0x14b69c90018af,0x2219e205a606,0xa88a48a63dc1],[]),
(0xb0608419e00040c241365c110e0181c0de,[0x16f4c4a408062,0xd153d0220023,0x146239e76a060,0xa24c60c7a160,0x230608a00a169,0x18982c41045a5,0x1ee21c053206a],[]),
(0xb0608431e0004182153c58306e030315a9,[0x128884430418f,0x853296d381cf,0x126688a403d70,0x26720aa83ce0,0x12c5c22368440,0xc42a96e381af,0xcd72d44808a0],[]),
(0xc444330100de41118101836781b2e19c20,[0x8a139b102030,0xa41460e69820,0xc361deb2c120,0x1034adaa381ec,0x18e3116889c05,0xaa104038c1ae,0xaa1041088dcd,0x1e93a06b02986,0x228954068dc4],[]),
(0xb0608431e00041821528dc106e030315a9,[0xc13a0aa03dd0,0x23058d820a120,0x10553dc789820,0x204689cc01969,0x48958b7b92a],[]),
(0xb0608431e00040c21d2a5c103c43019cf8,[0x2306082b00d28,0x16f8a46228024,0x185225cd8acc0,0xc33a0aa839e0,0x2046996c3a5c0,0xa81bdca898e0,0x5510cd8a5cf],[]),
(0xb00384c1e00046025023d071483c0c50f8,[0x10710d4f0442e,0x1f040c8512401,0x16a6b0e6245c0,0x1252460b00d8f,0x1686422500c8e,0x1ee088ea400c3],[]),
(0xb0608407e00046025023dc114e006c50f8,[0x16f8a42220065,0x6c5c2250212e,0x1a83414c3b880,0x22653d8808082,0x2302156940d8f,0x6a789070b811,0x20a6350e01cc4,0x20a3388c3ada8],[]),
(0xb00c8407e00054038107d39608c067f0c0,[0x128346070158f,0x144135e30142e,0x1c9599b010181,0x1ed1112051423,0x1c5221b053060,0x2113a5053018b,0xd14ade23802c,0x4172960245a3],[]),
(0xb0608431e0004142193c58306e030315a9,[0x128188308818f,0xa6710ea03dab,0x242a931681e7,0x1681422370186,0x1616240d19611,0x2651c086c1e5,0x8629d6d501cf,0x2e3b5102b00a,0x14f29e2122006,0x228a5030418f],[]),
(0xb00384c1e0004502613190f1483c0c50f8,[0xe2535e170cc0,0x64446050258f,0x1eb8a546290e0,0x1c3135100b007,0xca3896e781a1,0xd06b92b11001,0x413bdca020c3,0x805c5ca2a0cc],[]),
(0xc4283181103c7010c087c0f88300e79fc0,[0x628b5c149140,0x627422122540,0x438a921041ae,0x436a54124220,0x4188d09711aa,0x418b5c339149,0x2270d8a83624,0x1072ae203258f,0x10f399a02918b,0x2288cae6c149],[]),
(0xc00730c1340618121f800306787c0c61f8,[0x163089d038106,0x433b161020cf,0x1092ba0a8ac80,0x85539b140130,0x1ca2a51182c80,0x433040b638ef,0x1f16a584014c7,0x14e2a13102c90],[]),
(0xb060843063034162190c13086f802315a9,[0x1e76948e0a140,0x1506adc6080e9,0x16c8044904467,0x414c6030316f,0x1c4321a503ce2,0xa4519ee3a1a0,0x1eb484436822a,0xef715aa00488,0x10d2b8e67c080,0xa453cee021b1],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_7 : List (ℕ × List ℕ × List ℕ) := [
(0xc01c3301101e44103101c266063a66701e,[0x1b0114c703c2a,0x16a2392884460,0x16d33e2c02507,0xa8624836a9e0,0x1cf5c10438066,0x1ab331113a40f,0x1907806432ca7],[]),
(0xc01c3301111e60093211c398023269f01e,[0x1ca1422601c25,0x460b9ab8022a,0x12c23c053b468,0xc20c60a581cd,0x22339b18016a,0x41718aa8820b,0xe01bdd04ac88,0x8f48c0544187],[]),
(0xb0608430630341a2150c50306e030315a9,[0x411a12f60230,0x856a967780ce,0x204699223816e,0x6c4c2220a160,0xee32a0820405,0x1a5710e602d4f,0xef7150168144,0x1eb145a919480,0x23060c024ad01,0xc171c102b10a],[]),
(0xb0c08460660343203d184070cc31863fc0,[0x2020b1c8200e3,0x1a62a968780ee,0xcd2a1ee3814b,0xea720a6101a1,0x2116116910061,0x831460c7ac20,0x2260c1183c87,0x10d71cc582d40,0xad719077ad40],[]),
(0xbc008430630059870483303e0180cc45a9,[0x204699cc02162,0xc13a0690460c,0x221a54f80227,0x1ec715aa40081,0x1038a4013c1e6,0xc219dab88209,0x4331dab8aa09,0x1ea2362228c0e],[]),
(0xbc00840663005507808c309c4033019cf8,[0x1ec7082d40d40,0xae22a0b799a0,0x41531ed58dc0,0xa81c60779920,0x1273422500c88,0xa93907133c10],[]),
(0xc0383301103e48096203c7180074f381f8,[0x625422e02c26,0x628ad41041cd,0x14b7422138860,0x1892bc063b488,0x166680237c049,0xc7615e454120,0x190518e413ca1,0x8f49cc55c188,0x2258d2d71a30,0x14b7460300827,0xa461ccf4412a],[]),
(0xbc0081307800d188942304a98314dc01a9,[0xc71844f8022a,0x88634ae4bd60,0xea4c2230044b,0x242990f03a2c,0x1ec43885099a0,0x16d225cc14100,0x493a9ab89203,0x10d2152b79d8e,0xc70a9e380a20],[]),
(0xbc0081307800d188942284c98314dc01a9,[0xe61845078151,0x1046952b7018f,0x18d225cb14100,0x2d72de801cb0,0x242ba26581e8,0x23038c4a01921,0x22198ea0422f,0xec6ac4942a0e],[]),
(0xbc0081067800d608d02a070832769180f8,[0x6429cd08814f,0x22431ee599a0,0x1c20bd6d30103,0x1b143d24080e2,0xcd638800be02,0xe688c850414f,0x6c3395012c01,0x1876ac8972910,0x1453c22419920,0x4143d6e88da0,0x4824ca6c587,0x1106a5cc22c07],[]),
(0xd01847014031183181c040c18668ac45a9,[0x1a8239e9128a0,0x8f42da534120,0x1623310081227,0x20a00de7684c2,0x23038d6110186,0x413b14303a30,0x713b1420b8c0,0x16d23dc980505],[]),
(0xd0184701403118318180c0c18668ac45a9,[0x21119d8602c41,0x1e52356980500,0x812a60b681ee,0xce1315102064,0x1cf49541401a4,0x221aa008b4ee,0x1cf434a90048a],[]),
(0xbc00813078005148982304a91384dc01a9,[0xcd731e580480,0x1616a4ac80107,0xe61882f8022a,0x21150d2730440,0xe91422358540,0x8543d8e899a0,0x2301882753d26,0x22d43d21200e5,0x1aa5c08e48187,0x14f145c618087],[]),
(0xd00c458148010c34c1604070c03679b31e,[0xcc2c60908162,0xe8239ed4a860,0x834356f740e0,0xa61460c52c20,0x10722dc97c460],[]),
(0xd00344194281603441064c0130f3e7fc00,[0x162095e48006c,0x22239656b060,0x12c3c2282acc0,0x1283422c02cef,0x187346090150e,0x16e214228b060,0x837894d5b801,0x1ec82cc810121,0x2114a0ab30187,0x100498ea8362f],[]),
(0xd00c458148190c3401604070c30679b31e,[0x510b146480ae,0x6442daf4c0e0,0x23033022024ab,0x1a053dc8310e5,0x1d06004123523],[]),
(0xd01847014031182982c043006668ac45a9,[0x468ad8704068,0x466422302ce4,0x2301b161100e6,0xa9239ed0050a,0x1254354e78480,0x207b4f028d69,0x16c88ce114006],[]),
(0xd18040e1426180f80cd8361700c981b31e,[0xc54b44f3810e,0x227c0c95010b,0x1841c60a3816e,0xa64a041701ed,0x14b1422c78c20,0x16c2460a38460,0x1064bdcd100a1,0x12809a0f2b44e,0x1027a55030025,0x8361e008b56e,0x78b8832b586,0x14b6460410061,0x12f309a8040a1],[]),
(0xd0c040594119c43c4066046ccac07800de,[0x12a2c22c0056f,0x10419cab681ee,0x22c1192a0142e,0x6443dc7581a5,0x1041bdcd280eb,0x1914a9c159845,0x416460970146,0x151624c22802b,0xe6734640bd02,0x4c0a9c680229,0x209531eb080a2,0x10f22da704065],[]),
(0xb0c0921817814cd8c31819903c0061b31e,[0x162099f180125,0x1ac19107481cf,0x1c41a1ed50187,0x8373148680ef,0x4b0a606880af,0x2290ad8f30c45,0x161888a60412f,0x4132e2903cb0,0x10e21c0a6c06c],[]),
(0x8f80800e8f01e1f860038c060183039df8,[0x430a5eb4014d,0x207331a928104,0x14b641e548088,0x434840d5c50a,0xa43b81183ccc,0x1281a9a10404b,0x1c72c22663480,0x14942c628002c,0x1090ada36004a],[]),
(0x87c090068783f01c301e00630301860cde,[0x149621e23802b,0xc582da8200e3,0x8b1c1ea28126,0xe8629a258029,0x1070b20912d4d,0x4163db14b80a,0xa6811a01c5cb,0x1493856c13d00,0x224b00f3c548],[]),
(0x4b06c1e0a045c0201a6006051a80a71789,[0x1e4129cc00cc8,0x1ae344a720500,0x283956d7022f,0x6c13e090054e,0x1248284302d8d,0x2629d8f681d1,0x704ad8a01041,0x4d5113032d88,0x14e1310678083,0x1ae444e5204c0,0x1c963c0119ca2,0x12480daa1016c],[]),
(0x4b03c1b0a105c0001e62030d4a4071e0f8,[0x150331626a420,0x413316a0260e,0x1ed22507500ac,0x20b1192a03423,0xa7445e3201cd,0x142624c102e0f,0xe82140e88ded,0x105245e768dc0,0x126609b00ac0a,0x1cd410c03b225,0x20a124cc5b420],[]),
(0x4bc0c078a015c023021801a3c2a1a584c4,[0x1ee31c83030a8,0x1ae8982228083,0xed4ac6551810,0x1c97b0a708103,0x1225400d60568,0x430b9a461a20,0xa73206f025cb,0x64345ee004ad,0x49828014358b,0x28530027ba09],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_8 : List (ℕ × List ℕ × List ℕ) := [
(0x4bc0c078a015c023021801a3c0b1b504c4,[0x12e38d0f01985,0x62204d1635c0,0x478202c0394b,0x832c5ee004cd,0xc1239a278223,0x1484b170788e0,0x1504ad88688e0,0xc1245ee68062,0x1213820a7b583,0x1cd244a608062],[]),
(0x4bc0c078a015c023021801a0d2a78584c4,[0x1c919c2c2a1e0,0x43204d1635c0,0x453454b701a4,0xed524c580d60,0x26239a278223,0xcc7b940208e3,0x276206e801e9,0x49440015358b,0x91339a3104a0,0x1ae24465080c2],[]),
(0x4b0cc186a105c000720998093b019e0c1e,[0x150331640246d,0x143224d00316f,0x22894e85bdc0,0x836192a02e0e,0x1ed3a5026002a,0x4809cae681f1,0x18b511a918206,0x480c5ee680a7,0x901a8a64816c],[]),
(0x4bc0c01ea105c02342060061c301f1b0c0,[0xe64155072d80,0x417a40a23583,0x18b5410731520,0x8301c4f5a5c5,0x412392f03071],[]),
(0x4bc0c03ca105c023060c00c15253d36009,[0xae23e2300447,0x18b81cc150109,0x10a4b170798e0,0x221b8067b225,0x65245ee68440,0x1493c08b63408,0x16223411498aa,0xc9540405b588,0x2941c0b7960c,0x2201988d72c41,0x242b9607c4e3,0xe27a5c4600aa],[]),
(0x4b18c18ca10dc0206203180c5a131c19a9,[0x18b3160a0a480,0x2268ce85ba20,0x150224cb634a0,0x103708277b620,0xe80b9b160860,0x20522d8648540,0xaa4b17079880,0x1ae8a06730820,0x1268288502d8d,0x67445e2681c1,0x411b5c74a22b,0x126811ab60145,0x418b5c8598e3],[]),
(0x4b0cc186a185c020320998093b019e0c1e,[0x412b5c859e20,0x643317072540,0x228135c501827,0x8a1a4d002d8f,0x901ad8928146,0x28139b1794e0,0x20a2192b63460,0x41445ee680e5,0x12622a0b0346c,0x111139a501827,0x474040f6a5d1],[]),
(0x4bc0c036a105c0031203830173437c0c20,[0x1c208c853c5e0,0x1af490225140c,0xc95317023500,0x1c51c5e231020,0x2288c8e03cab,0x16c4c10a698e0,0x83138b179820,0x1c979c8160048,0x10038d8e599f0],[]),
(0x4bc0c078a015c00306188183523795008c,[0x1a18ac65100d0,0x1ae190d1008ac,0x1c30be26390a0,0x16c4aa08688e0,0x20a42d89034e2,0x81718a3045e2,0xac78d49734e4,0x1225351003164,0x12e79c8560068],[]),
(0x4bc0c036a104c123020c00e1b232f3e020,[0x6e104062b22f,0x1cd88964300a1,0x646944103e29,0x18d1992a08202,0x12e3bd64020ac,0x18b3a1500192e,0x12e41c0b6148f],[]),
(0x4bc0c078a01dc02302180183c0f7878cc0,[0x228b5c458070,0x10a4b170004ef,0x8e1c5e6100a1,0x20a4ad88688e0,0x22822205396c,0x83745e6100a1,0x418b50b22a03,0x226c54b20203,0x201322480dca],[]),
(0x4bc0c03ca10dc023020c00c1e252b36009,[0x101618ea72e00,0xc50b5c300a2b,0xa8225cf008eb,0x184788e8025c3,0x16c54109300e1,0x1a75a42a20205,0x1ae28e2209880,0x18443c0238d2e,0xc16c0605b22a],[]),
(0x4bc0c03ca10dc023020c00c15263d2e009,[0x22198b1035cc,0x14e3890c219e0,0xa60b5d158860,0xe42bd691280e,0x8c789271814e,0x12658550431a0,0xa410cef8a5cd,0xed52c4481409,0x4e20cef8b0a0],[]),
(0x4bc0c03ca10dc023020c00c15262b36009,[0x22198b1035cc,0x16c3c14801921,0x1a85a80648a04,0x1454900d3896f,0x12a3c08b0350c],[]),
(0x4bc0c03ca10dc023020c00c15253d36009,[0xc5684515b860,0x8c13d4971c03,0x22198b1635c0,0x1c93bc854080c,0x18b41cc150209,0xaa2240713d6d,0x1622340a89925,0xae1902079e22,0x47225cf530a0],[]),
(0x4bc0c078a01dc02302180183c2b79580c6,[0x228b5c4800cb,0x1620c0d1501a8,0x18b4282248207,0x14c441e9080e2,0x2282a2d4196c,0xce245e508062,0x1620b50a88206,0x18b8290913ce1,0xc41b9b1004af,0x225c0d1539a8,0x226c55023166,0x16c5212710201,0x20a4ad88008ed,0x41441c05458b],[]),
(0x4bc0c036a125c02302038301b342fc0c20,[0x411b9a501227,0x22235d100ca9,0x695b4e28002a,0x225239a100c46,0x4688c85035cb,0x1ae28c8200626,0xe47b9224002c,0x1484b170798e0,0x642b5d100446,0x126440805b58a,0xb11b9a201026],[]),
(0x49e0c03cb00d6021820c00d98060af5409,[0x10e798a43804c,0x13042d87004cd,0x22539a361620,0x14588443035cb,0x1e6430824b807,0x12243da560086,0x18b340e950500,0x1cd1c4051102a,0x10a340403b58b],[]),
(0x4bc0c078a01dc02302180180f0f79e0cc0,[0x10c3c1ea10121,0x8e88c060bca2,0x228b5c48006b,0x647458230025,0x170100e86a831,0x41732233c088,0x107641c24802a,0x31688645b810,0x12a5940643da7,0x1c27846444587],[]),
(0x4b0cc126a105c0007209980c3b019e0c1e,[0xcf2158e52060,0x4179ca84c5c0,0x1ae3c58009902,0xc9511ab60203,0x1e66394339488,0x1c82c5e101c46,0xc9828646b160,0x834a80b7960c,0xcf730a402868,0xc7b94341887],[]),
(0x49b0c01eb2056020c2260078c03801bfc0,[0x1cd888e450061,0xa63a9300316e,0x41235d142860,0x222390f03071],[]),
(0x4bc0c036a125c0230203830173437c0c20,[0x411b9b1010a7,0x41235c500e29,0xc28b5c4580a3,0x10a3b1700192f,0x1504ad88698e0,0xc7441c05b06a,0x12e79c8160048,0x2256906233820,0x1233ac0283428],[]),
(0x4bc0c078a01dc0230218018192a7858486,[0x141821a260169,0x126395435b5e0,0xec4a06f83940,0x224339a510460,0x2329120731b1,0x1261a8a76ade0,0xc91954722ded,0x45204cd72e20,0xea4a06f59990,0x47520c063970,0x1e3719872a804],[]),
(0x4bc0c078a01dc0230218018152a2b5048c,[0x62239b1004cc,0xa28982b201ae,0x1013b17070920,0x1228282d4016c,0xed4ac658040a,0x10d52c82800c9,0x877b0a3401ca,0x16c8282941da2,0xcc23c4a70103,0x18b3c14808920],[]),
(0x4b03c1a8a105c0001e62030d8a4071e0f8,[0x1501316903426,0x226193002d4e,0x12303d6228547,0x14b1193003423,0xa723e2e00d09,0xcf70d8202828,0x16c819220282d,0x14148a0b6180f,0x10788c8e03cab,0x1cd890c03b105,0x41519301818b,0x1e0730e40a4a2],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_9 : List (ℕ × List ℕ × List ℕ) := [
(0x4bc0c03c210dc023060c00c15263d36009,[0x827b5c3044aa,0xe90ad902a900,0x2f6392701503,0x1415c0e903106,0xa38b9a40bc40,0x16c3a15071921,0x1ca601e731102,0x16c441490b4e6,0xc51c40d72c41,0x2084a82b018ec],[]),
(0x4b60c03c840dc021820c10c158630f5409,[0x1ca308ec221e0,0x12854187004cd,0x18b3a4ca03e01,0x22439a30162c,0x242c52b181ae,0x1ed2916912803,0x411a0b1601ae,0x1e83304070d47,0x221c58e2810d],[]),
(0x4bc0c078801dc023021801a3c0b3b50484,[0xe67950b1812e,0x224184ce688a0,0x10a4b170008ef,0x224704c3134a0,0xa36983103889,0x12e78d0c280e6,0x1504ad88008ed,0xa3704d103487,0x478202c0394b,0x62ac8d78a29],[]),
(0x486cc6060485182073801066ce0181c0de,[0xc58110c180eb,0x1098a8412b5c0,0x12c7b86409402,0xf02b16441860,0x22f4b5c25a820],[]),
(0x4863c630042518201f8013047e006c50f8,[0x20710ccc0202b,0x1287448a1b4a0,0x6661c3002c48,0x1c6031440a1e2,0xa4545e9435c0],[]),
(0x498cc0a6b005600072098c18360a06701e,[0xad12cf102829,0x4133e2e414e0,0x18b2412853460,0xee33e2261420,0x12e2bc640b002,0x1a08acd00a142,0x227139a62a820],[]),
(0x4bc0c078801dc023021801a1d2a3b50484,[0x62204d1639a0,0x2f29c83031c9,0x4589824035cb,0x10a7ad8704126,0x18b41c504814f,0x833158e885ed,0x16c42927041e2,0x16c3a82f40930,0xa589e8830cd],[]),
(0x4bc0c078801dc023021801a1d0b7950484,[0x65704d103487,0x1ed32483580aa,0x1483ad9078920,0xc16c464038a2,0x47441c15b00a,0x12252d8868206,0x1e1730a311c88,0x2247182503462,0xe97b1681c140,0x10c81c414b80a,0x1504244b3b40c],[]),
(0x4bc0c02ea105c00312038301b3437c0c20,[0x4170c85045e7,0x1646c52230030,0x1233adea08102,0x1c5790620442c,0x16c4412a034e6,0xed0260a0b162,0x1830394f29d06],[]),
(0x4bc0c06c004dc023061801c152e6d70601,[0x1414412703164,0xa41c4c2039a1,0x1283b16f08150,0xaa7b4eb30122,0x8f030c240dca,0x22f2b5c358046,0x10953167805e0],[]),
(0x4bc0c052a015c02302180183c2b79580c6,[0x25345ee5808d,0x20112a2d4016c,0x232198f881cd,0xa289a0b701a4,0xac19c8e801e9,0x1a68916118045,0xad1c53032c04,0x14861c504ac0f,0x20f3a58a28103,0x1e32b92733004,0x1e20b94833004,0x16c8280838449,0xd12b5c40046b],[]),
(0x4b44c036a104c123020c00e1b232f1e020,[0x6e130af01c26,0xa4139b17ac20,0x12a80d0c03ced,0x16f391482812e,0x1cd24422018ab,0x12e3a0a483d6c,0x68831673392a,0xa822de98a8ee,0x1cd20571118a0],[]),
(0x4b10c01ea104c42302060260f233f9b000,[0x64139b17ac20,0xc7441d16016a,0xc4135d102c25,0x1483b17079920,0x1504ad88018ed,0x64689250bc11,0x19133a0811c01],[]),
(0x4b0cc0c6a405c420327000663e0266431e,[0xc511e2d7ac20,0x13052d842806d,0x8a1c1ec58128,0x14982d832bc8d,0x16d8a0b03a806,0x470c5ee680c5,0x41898a773da0,0x835a8c083d09,0x1a7898a25bc28,0x1492317079460,0xf1685062b962,0xa0785493b582],[]),
(0x4bc0c062a015c00306188183c2a795008e,[0x1303b16a1b500,0x181520ef03922,0x1e7485882b940,0x6224590701a6,0xa2898016adc4,0x20a4ad88008ed,0xc41b9b1788a0,0xa23440d0916e,0x45345ee6902b,0x3610ef815cd],[]),
(0x4bc0c06aa015c00306188183c23795008c,[0x1c323e26604a0,0x1213bd6a28103,0x18b8244a03507,0x2262848e58860,0x18b4412a134e0,0x1813b948189e0,0xd12b5c40886b,0xc51902e045ed],[]),
(0x4b0cc0c6a485c420327000663e0066431e,[0x1b1414c700570,0x1441a50b7820c,0xe20c5ee680c5,0xc76c5e25b828,0x8a1c1ec58128,0x223b5e08a4c5,0xe68b5c24002b,0x10b82a2d19ca4,0x16d44550300a7,0x1492317079460,0x20a2250b0146c],[]),
(0x43c1807aa015c06302188183c2a7950085,[0x6b2b4e930031,0x1e32382501ccc,0xe14bd6818145,0x612bda4480c7,0x2083b16a0092e,0xd12b5c458860,0x1504ad88008ed,0x18b440024c547,0x1cd344021c085,0x838958e33c0d],[]),
(0x43c18072a015c06302188183c2a7950086,[0xec4c1e81b940,0x1693860a03505,0x2c43c4049147,0x453442b701a4,0x628b9a4600d0,0x12e1be0c220e5,0x232bda4380c9,0xec43e0900d4e,0x305a44d38148,0x16a40609134e0],[]),
(0x49e0c8269044e0211209f006013389f01e,[0x1ae12cb101026,0x222b9ab79a20,0x450ad4d7022f,0x12c19d507a080,0xc33be0c5812e,0x418b5cb518a0,0x64641c0544e9,0x1a35103182ca9,0xb10ad4410dae,0x130228ec6a060],[]),
(0x4b40c01ea405d020c2460060f8c8783fc0,[0x2241b5c258028,0x1e209dc460069,0x20b32a284b4a0,0xa6441c05b22a,0x22691278bc03,0xa6629c04a1f0,0xa68250a03d6c,0x115a083339a5],[]),
(0x49e0c838901ce021820e700601c26e4c1e,[0x1cd2ac2218224,0x2220960a701ab,0x12c81d4230028,0x164194cf681d1,0x1aa896011a444,0x83695005bd51,0x1a20c53058145,0x832c5ee5016d,0x22522d4d70860,0x1303b1a132848,0x127641e608102,0x416a96580229,0xf718643a16c],[]),
(0x48f0ca18901cb020c28658030f0061b31e,[0x1862c1c240027,0x12b239b10086f,0x1b11296901030,0xa6641e8100e1,0x834ad4d79e2e,0x14b4b44120223,0x1862c1e8080e2,0x225c12d32a25],[]),
(0x49e0c82c104ce021860b700600530b6071,[0x16a1c5a509040,0xa27b5c34c560,0x2f31c6b601c8,0x2943207510c0,0x104824275018d,0x1658b9a323c40,0x14b2c4032044d,0x625b9a5345e0],[]),
(0x49e0c8289044e0218209f006013389f01e,[0x226c50a58205,0x4b094cf681d1,0x1712b9a408062,0x1cb894c223c23,0x415c4c06c1c5,0x4d0c51058145,0x12c3a060329f0,0x18b73c8309ca6,0x14b6c4a310081,0x41594ce681f1],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_10 : List (ℕ × List ℕ × List ℕ) := [
(0x487cc28694048c213281ce00c3ce60001e,[0x22329e76a4a0,0x184199cf280f0,0xcf3948308182,0x8c19e06780ae,0x12b139b17a020,0x2251e292b806,0x18430c103a0af,0x418a40b53dcd],[]),
(0x498cc8869104e02032387001c43e060cde,[0x1e6290ee18169,0x22d3ad4228026,0x83795097400b,0xeb8b9a513cc1,0x16e3c5e230025,0x223ad4d7a22e,0x470ad4d7022f,0x832a5cf33170,0x891c1ec30105,0xcd895403a60b,0x1713b9a130045,0xcf2156e49c60,0x167139b10182f,0xd00262d19544],[]),
(0x4983c8b09104e0200e127000714c03e0f8,[0x167239b1798a0,0x183121cf81420,0xcc480223ba0a,0x67594d1781ae,0x1661b9b109c02,0x107224ac03d4d,0xa65c40d72867,0xae23e2b00cec,0x1713b9a500c86,0x2272ad4d71880],[]),
(0x1798903f330466019ff000e07070ec6000,[0x4188cc7781cc,0x1a94160b2014f,0x430b0ee78224,0x1095b4f028144,0x6c088a4701f1,0x4364481719e0],[]),
(0x49e0c82c9044e021060b61060051cb3641,[0x622b9b179160,0x1ae144cb200a3,0x1af2ad28180c2,0x14d890a202470,0x263be0c7010b,0x2558d008a9ee,0x71510a2039a1,0x8568a234b940,0x29641e750104,0x1af2890658123],[]),
(0x49b0c898901ce020c221f00304c878331e,[0x2289e0a701ab,0x167239b178860,0x224c0ed2c546,0x226c52a58207,0x1262c1e810181,0x225b9b1340e5,0x415c0f1329a5,0xee5c5e410061,0x1cd3c56408062,0x500a62d28146,0x12896e844c9],[]),
(0x4983c8b09124e0200e127000314c03e0f8,[0xc589c6a581ae,0x863b5cb50229,0xa471c0c8a9eb,0xc43c52a581ae,0xc588ced72d40,0x1ac5120938105,0x123340416a00a,0x16c7b887100a1,0x16c7b885100e1,0xcc480223ba0a],[]),
(0x4983c8b01124e0208e0a7000314c03e0f8,[0x1e61392c59c20,0x1a52297100ce8,0x1068094c08123,0x14b3c4ad00c86,0x1a522d5178ce0,0xc86055070d22,0x1064895000d81,0xc8141891a820,0x22522d4d00cee],[]),
(0x133c911f2384c3220e386188343e060cc0,[0x6463c2250109,0xc56c08958147,0x12a2358f30065,0x2220a0eb601cf,0xaa6986480127,0x2220b9ec58107,0xcd2a970480e4,0x14d1a4e5240cf,0xa65406d02d27,0x10260464881ee,0x834bcaa605a8,0x20629d2a581ae,0x22e581023b030],[]),
(0x17e0930f30c478201f0c00e071830ffc00,[0x620b0ae4022f,0x22208c85781cc,0xe83256a781ac,0x2230b9ec28044,0xe65b52883d40,0x430b0b1481cf,0x4360509881ee,0x4364501011ee,0x1e9431a719801,0x16a33410414e9],[]),
(0x9078130ebf03f8201c0c03e1f183039c00,[0x430c4ae401e9,0xc74ad4d0410c,0x61788a4881cc,0x16a424e68b1a0,0xed3412b28144,0xc75341041569,0x1475b58981900,0x4f08dc560091],[]),
(0x87c0007ef1c78e071ce380e073871c0000,[0x10f3a46270030,0xa62456d18181,0x2288cc57008f,0x86615aa88161,0x4171e23411e9,0x43704ef22131],[0x8c1ee6b0415a928398a41800156007]),
(0x80f8860fe00031c31d9c670c0c00001df8,[0x22208d4f6012b,0xa6241e8680ee,0x43431e1044eb,0xc52412e401a7],[]),
(0x5103c1e070074008c007867c00c1e7b300,[0x8313a0a0442f,0x2233d4e00ca9,0xc5621513b809,0x41241ed52460,0x22f700a821cc3,0x1ea13a040c466,0x12e3b1e6404ad,0x64141ca6c420],[]),
(0x50c3c6186107080c306181ec3a319643c0,[0x4809cd0781ae,0x1441a4cc7022f,0x4f0b9a8180e4,0x1c41be2908142,0x151231c931460,0xed441e258025,0x1b03a18b098a2,0x22c524c42806b,0x1914aa0b218a3,0x1496440523963,0x1a8141e731420,0xc988d6e63d44,0x12a239910146f],[]),
(0x500fc6606407200cc0078660f83999b300,[0x1e41b9a248027,0x22a3250c02cae,0xc55250c7022f,0x22a331c941ca0,0x646c1e258027,0xa673e290b142,0x229531c6380ab,0x8373e013b449,0x83135cf01c30,0x8d1c1e258027,0x643b5cf58530,0xce2be2908142,0x6403e0d704e9],[0x8c1ee6b16a4a0e3118a10100186344]),
(0x503cc780401e00cf02181983c3c679801e,[0x1493c5ee62d01,0x1cc3a22a18124,0x225c5b0530a9,0xa623e0d72c60,0xad8196218024,0x12a445ee62ce0,0x2066944120163,0x1514b16240027,0x8373e053b4c8,0xe873e2a18124,0xa6235cf82c60,0x20d099802904b],[]),
(0xc106700330402c1aa23820a46708c41b89,[0x21132d4438105,0x434bdcd01d90,0x1ee1346c00527,0x22f284083b0cd,0x6c4b482781c1,0x855a0e68860a,0xc02c22b790e8],[]),
(0x500fc6c06487200540078c61f831867000,[0x41234b00206f,0x18a321316ace0,0x22a3250c72ce0,0x41215ee01c70,0x1227b88331407],[]),
(0x50ccc660601f00ccc066078cc8f6198000,[0x202684836010b,0xc55244c7022f,0x2262b1c908142,0x8d1a00713e01,0x1511196c2a420,0x10d21c307ac60,0x22a3242c72ca0,0x20d0a18b18044],[]),
(0x50f0c618601f00cc3078078f0a318780c0,[0x1818888358150,0x4162c8a68230,0x64724c5501f1,0x22c12c8a02430,0xcf2b9a8200e3,0x64544414818e,0x1241a8af881cc,0x4b0c1514018d,0x10d341e5080e2,0x18a8892458061,0x22a231c908062,0x1c41be2928146,0x2282cc8881ac,0xc543e0d180ee],[]),
(0x50f0c60c604f024c187806c71a80a70201,[0x68309ee228a0,0xc9195ee01c41,0x898a82b10183,0x1b03a026590a0,0x1013c1a6010ab,0x123128af601d1,0x1511248c72c60,0xcd3a030010af,0x1ee32062028a7,0x191524830044b,0x1cf1212031d45,0xc57b9a710503],[]),
(0x50f0c6066067030c0c78066b4ac0678200,[0x22724c5881ea,0x418a86470189,0x8519910081a2,0x1b01acc861c80,0x10d31c7002caf,0x1a64148378607,0x4a0a48c7022f,0x414c4a060dca,0x490a8af881cc,0x415388079a29,0x1b030ce822cac,0x20d1a18b30085],[]),
(0x503cc780601f00cf001e1983c0f6180cc0,[0x2262d0a8022d,0x107524517018f,0x646c1e6100a1,0x18a121713a420,0x22c12cea02430,0x647b9a6400a7,0x1077b9891c544,0x8d1c1e6100a1,0x1078b1c908142,0x83835c60bca2,0x22c12a0b38028,0xe808a2c20143],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_11 : List (ℕ × List ℕ × List ℕ) := [
(0x50f0c6086047020c0c78066f0a80659306,[0x414a8af601d1,0x43545ee2012c,0x22c1112a00c30,0x2273e2933145,0x1f0314ed10101,0x228a8ae63d24,0x20f299a8110e1,0x1e62b9a708102,0x1e72b9a848cc0,0x1316280313961],[]),
(0x500fc1e068078004c00786733c01e7b300,[0xce2be28100e1,0x901b5225002b,0x4123d2e0146d,0x83125b072c20,0xa6025110b982,0x107645aa30165,0x22490ce1bc10,0xc573d2240027,0x2283b1c6580aa,0xe8531e0899ab,0x8d80c225bc0a],[]),
(0x560cc1e0481e00c4c3061e130c01860cde,[0xce2be28200e3,0x14d5c1e410061,0x1288b1c6080a2,0x4c884103b528,0x12a5c1c410061,0x8373d26580aa,0x1cd7a88340167,0xc44422340e5,0x834ba0b32805],[]),
(0x5063c6186487240c303181e5393c067000,[0x2269d053020f,0x838a8ac4810e,0x416c1e6400e5,0x8373e2a0b122,0x838a8a84858e,0x1441a50c7022f,0x223b5c6281f0,0x41398b07a1ae,0x22c4116a1a405,0x1a7118b07ac20,0x6473e2a12121,0x1512250c72c60],[0x8c1ee6b16a4a0c520c4101c018009f]),
(0x5246c930490e485261236429846c2c19a9,[0x13161601400c4,0x1a7541e208066,0x2242b1cb48106,0x6a3b5cf08050,0x147835c233c61,0x2242a0c97018b,0x4e7ad4740064,0x2013362c3812a,0x1cb788a41c507,0x4f72d4743464,0x1cb43e2518082,0x20d0a989180c7,0xc9645b022825,0x16873e251b082,0x4f1b9aa580e8,0x16823991100af,0x1aa8044733c69,0x2016986760149,0x1042c5eb601c9,0xea1b5cf08050,0x1ee10c8b01d0a],[]),
(0x5078cf00403e01de003c0f07867ce001f8,[0x430c17168186,0x620b0ed5020b,0x4180c8d61cd1,0x12e43e2b28144,0x430c5b05198b,0x1a681c2223c65,0x4180ce6881ac,0x15162c224b868,0xaf239a7400c9,0x221c14c3b626,0x1830c5a25020b,0x70089a7600d1],[]),
(0x518ccc60421e10d8c0c63194c30e000cde,[0x1a84c1e408062,0x22a5b1c6100a1,0x22b328ec008ae,0x413b12d8820b,0xe86a46413a01,0x891b5c8801e7,0x228362c4ace8,0x413c1714818d,0x2074b62123043,0x2020b62c480e8,0x834bce0415ae,0x834b5cf39510,0x1c67956a1c404],[]),
(0x518ccc6042061018c0c63194c30e018cde,[0x1e8139a951020,0x22c5a8e6100a1,0x1a9241e838860,0x644b5cf81507,0xc55c5ee60d47,0x10768c297ba04,0x1cc5444130165,0x1f06a40122043],[]),
(0x51e0cc18409e04d830f03c1500c381cc1e,[0x1458ac8c10061,0x20209509881ac,0x4c0c5b0580aa,0x8e1be2b30147,0x83728e6581f1,0x222b12d8820b,0x1cf5110659c03,0x416150d8a60b,0x645399178166,0x1a9820a238026,0x222c17168189,0x6452ccf881cc,0x41831002a9b1,0x8a1b9913016f,0xa20c16c68229],[]),
(0x503ccd80481e40db001e0790c30679801e,[0x22b4292c704e0,0x1a62c1e410061,0x1895c5a244027,0xc56c1e30b882,0x13162e0238028,0x647b9a6380a8,0x1075c5ee60d49,0x500b62c30125,0x1c83be2b20143,0x2020b62930185,0x22501912c166,0x1898ae0240027],[]),
(0xc106700313010603e33010c98f802315a9,[0x14f4b60258061,0x1cf60da900828,0xc78a1650408e,0x14f48d61101b0,0x16e5452d30027,0x8582167044cf,0x1cf1882c425b0,0x1ee10c0c68509,0x1ee6250368041,0x14c0b5e98886e,0x2113954b41804],[]),
(0xc1607021106100c23f061c0838f207cf00,[0x2111894440161,0x1ae2b149898e0,0x127798ac839a0,0x1f11316543420,0x1ae3a98534520,0x1ea3b60902cc5],[]),
(0x5043c6606407300cc0078660fc31863300,[0xa611dcf42820,0x1e20b9a430065,0xa6721e289c2a,0xa6531d138128,0x412bd07734c3,0xa6525117818e,0x227b9a434065,0xf1430c55a550,0xa6545ee4052c,0x83701e24b431],[]),
(0x503cc780601f00cf001e6600c0c679801e,[0x14e4be28280e6,0xcd2c1e408062,0x1077b98a1c524,0xc57b9a44c06a,0x1498b1c8080e2,0x228362c32565,0x1e41b9a6380a8,0x500b62c28166,0x506858b2c406,0x12a28022744cf,0x12a6450713801],[0x8c1ee6b16941cc520c4102801c0333]),
(0xc4c0700908188c08ac99a67c0086958226,[0x891040e84506,0x1677a06c039b0,0xca110b08bc20,0xa64c60102843,0x1cf6348b38103,0x222c60a010c9,0xc20a930880a4,0x223460a28089,0x2113292520820],[]),
(0xc40340e14c0403300d187004c33e01b31e,[0xea335d17a4a0,0x83642295b500,0x1288b1a40406e,0x4151a0f2ac0e,0xa67ad4103847,0x891c60d3810c],[]),
(0xc04370411c01030273c00262c13c0e4c1e,[0x20e120ea2a420,0x1a51314e0442f,0x1b051c0b13d21,0x189899cd21c03,0x835c2280152f,0x107828090b962,0x65b4913b12f],[]),
(0xc04370411c01061663c0046384447c10e6,[0x12f240c22802b,0x2c13dcd21cc0,0x1ac339e101c51,0x2304a16550c80,0x1ea81c0313561,0x20e51d2240023,0xab2422800d2f,0x33b96a6c50c,0x1cf61cc21802d],[]),
(0xc103710113010611533030098540e19cf8,[0x14f0897068069,0x18d4bdc240024,0x13171988011aa,0xab2422778cc0,0x1ee4b02240da0,0x1cb50cd1100e1,0x186411c9881a5,0x1ea0c1a958043],[]),
(0xc04670411c01061247c004c38454dc05a9,[0x298a8a874160,0x4379ccc839a0,0x1cf3b1a209860,0x1c44c446431a0,0x1652422878520,0x1cf10cec005a6,0x12c311c2281b1,0x14f3c1a20806b,0x51735093114c],[]),
(0xc05870411c0100c21fc0068275471180f8,[0x6b121f089c20,0xac218ee78da0,0x8d718e503d89,0x123120d183820,0x8d3bdcc018ab,0x20d22ca703d49,0x185718ed1bc80,0x20c1bca711001,0x12c3448d101c1],[]),
(0xc04670411c01045663c004c38464b881a9,[0x1f1604856acc0,0x6d60826701e7,0x4c718e303da4,0x12b446050048a,0x14f3c1a358440,0x1a313147301cf,0x4c79ccd03864],[]),
(0xc10371011301071173303008c5c261cc1e,[0xab83d4218024,0x64894c70416c,0x167218b182860,0x20c7952220023,0x14f141a958405,0x18a70a20495a1,0xc589c6b5408e,0xc43dc9189a4,0x1ae5262612001],[]),
(0xc04370411c01071273c00862c13c0e4c1e,[0x2115914518109,0x832c60862560,0x12f300643c16d,0x20c794e220023,0x18a68a20395c1,0x10b4c22351480,0x1ae3b12614401,0x211424ab5106e,0x4169c0f7418a],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_12 : List (ℕ × List ℕ × List ℕ) := [
(0xc04670411c09060647c008a3846c0c19a9,[0x20d13d4758064,0x10b24229028a2,0x14c6b86700451,0x1d050d2138102,0x225219090056c,0x20c780e328444,0x2b4955030111,0x242a58640230,0x2115a14920405,0x16c7900d34445],[]),
(0xc106710313010611e33030098510c315a9,[0x12168d0f7018a,0x2273216570480,0x14f10c0b4860d,0x18913dcd22060,0x1f10a1656900c,0xf132d0550480,0x1cf4b58340440,0x1a3139ec50520,0x22f6048502d0d],[]),
(0xc04370411c010516638204638434fa00f8,[0x1ea11c7002c2d,0x832acd18012f,0x1282460b728a0,0x413bdcc819a0,0x1c35353109802,0x2114954340164,0x1ee3088c09c0d,0x2114954b40064,0x1692c60802883,0x1444a00e81e2b],[]),
(0xc11441c1401d802450702f1c4033019cf8,[0x14b835827c420,0x223721823ac20,0x20e60c89100a1,0x18d5460122c40,0x1ee49503300e4,0x4b0a911601b0,0xe933dc540c80,0x1101802b7b449,0x883980d73e29],[]),
(0xd0304e01260203330198018cc8b611b2c6,[0x1cf53422280c9,0x2306206710081,0x228ac8c5010e,0x16d7192510141,0x1e6534050c122,0x22538116a166,0x1ee329a9080a2],[]),
(0xd0304e01260203310598018458a631328d,[0x1c92a82b6c4c0,0x1013b1cb18230,0x62231b08a1e0,0x1cf4994d008a1,0xb13a5cb1a820,0x1ab7280249905,0x6261010435f1,0x881c22c688e0],[]),
(0xd0304e01260203320511018cc8b611b2c6,[0x49539ed880cb,0x16e144ca02428,0x1e71b1b0490a0,0xe1431cb20230,0x2d1188f7020a,0x1ab718e9100aa,0x1841c228004ef,0x2254ac6c700ea,0xca2b9ed58920,0x1cf3342228149,0x41501cb7a226,0x203390ad43c0c],[]),
(0xd0304e01260201710598018cc8a631328d,[0xaf4b42604143,0x1692b82a3c4c0,0x2111b104088e0,0x16a33829044a2,0xaf305a980d40,0x62231b003d11,0x476117183900,0x1e65342514120,0x1633850c28229],[]),
(0xc1147101101918011f01b08e06330c50f8,[0x22f6b16641c80,0x1ea825651b480,0x23032c41228e0,0x223138e853020,0xc341c0f14181,0x18a6b92500c91,0x1a32b9e90218a],[]),
(0xc143710111810301f318380cc3c0600cde,[0x6432cf08bca0,0x417b4ec5b920,0x1c9134ec0202a,0x4909dac039f0,0x1cf61da90a043,0xef624830c102],[]),
(0xd01848c1380200fc006210e54e03019cf8,[0x6c125f001431,0x1a733dc540c80,0x126231cb044aa,0x12810d5183820,0x1ac83c8511801,0xc3439ed014f1,0x10c500308bc46,0xc371c0d43cb1],[]),
(0xd0304e01260201b2051401cc68d6149b41,[0x411b0887c600,0xef694624b200,0x18e59c2828229,0x87121a01ba11,0xca734244bc05,0x1840c2230090f,0x1c952da589cc0,0x1692b9873440a,0x8953620789c6,0x1ac2bcf050c49,0x18440c0183e22],[]),
(0xd06048073802053810419306387c0c50f8,[0x1066bdc280024,0x10c1c22579140,0x1e9331b039480,0x8a4c60572180,0x6e12d1102827,0x1f140c850b002,0x1092a9a08ba04],[]),
(0xd00348c138020538107013063c406c50f8,[0x2279d836ac06,0x832a18a0460f,0x226a4ee82cc0,0x18850c8503e30],[]),
(0xd00348193802143440461c01f8c267fc00,[0x222ae0918184,0x456040f59209,0x51595c44806c,0x41238ab6a460,0xe66422a0212f,0xae22c4102471,0x23051d89414c0],[]),
(0xd0064e01260204722183060f0a80a71789,[0x1cf6894301126,0x1ab7254338440,0x230330e500504,0x1245a8628bdc0,0x2268d4902df0,0x21162027300a4,0x1436bdc209120,0x14372da920440,0x262b1af38211,0x6221f061451,0x6441c22b48c],[]),
(0xd01848c1380a01bc006090c78e030315a9,[0xc9231cb144a0,0x228212a0446d,0x263b8112ad0d,0x16e0a4e58900a,0x886bdc6100f0,0x1815241059471,0x2671d512ad0d,0x863940f5b1ae,0x1098844a74060,0x411a9a88ba09,0x21b10f51a11],[]),
(0xd0304e0126020172051401cc68e6149b81,[0x623c2280118d,0xa64b42f0414e,0x1023c60371180,0x1c952da501cd1,0x23060c0839022,0xa433dcd80141,0x2111b08800827],[]),
(0xd0304e0126020172051401cc68e6149b41,[0x2281183045e8,0x1e72b1a200e09,0x2d7912a180d0,0xe4121b070071,0x1cc5c4a740920,0x1256a8ee7ac06,0x8c804430450f,0x18e3ac4848225,0x1262a80b685cf,0x1cc3c4a910168],[]),
(0xd0304e0126020172051401cc68d6149b81,[0x1e7131b049460,0x411919003d11,0x853342f02a0e,0x21162062090e0,0xe410dd168110,0x1462bdcd01121,0x18e5a50728a20,0x18d83ce512403,0x2301882460107],[]),
(0xd0304e01260a01b3011481cc68d6141b41,[0x41190e86c220,0x25718e05416d,0x2254ac4c700ea,0x4140dc43b630,0x2e8ac8a41807,0xaf4b58254006,0x871a1a18ba02,0x2092bcec68046,0x14e3356520121,0xe4404438820e,0x3121a460611],[]),
(0xd0304e01260a01b3010481cc68d6141781,[0x456260f3b4c0,0x874044374220,0x18410ccf88208,0x22190e86c220,0xca4b9ed010ab,0x22559d41601c9,0x211120e300584,0x265148d041cb,0x6811c9160410,0x22810e36c500],[]),
(0xd0600839380204fc00461065c9cc01cc1e,[0x2051358f41c20,0x1cf69206400e3,0x642a0ed039f1,0xc579c8362da0,0x2111250a63820,0x2114a8220218e,0x1cc4a8f0580d1],[]),
(0xd0304e01260201720d98018cc8a611b28c,[0xe24116e8022c,0x1ee53440290c9,0x20928ccf3b420,0xa95342f70cc0,0x62810280458f,0x43621f001031,0x1302bced30061],[]),
(0xd0304e01260201720d98018cc83611b28c,[0xef1c125601a4,0x1c952da501cd1,0x811422800d8f,0x271a0a062e11,0x21123103004e2,0x130694873386f,0x4532a01581ee,0x1648a12e100ec,0x1255356e19ccf,0x1227288033e2b],[]),
(0xd00c08e1380210f500581067cb09800cde,[0x1cf69a0428068,0x226460a3a120,0x9159dc6480ac,0x416422a0212f,0x2304a8410218e,0x1c732c648a4a0,0xe2160d5a066],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_13 : List (ℕ × List ℕ × List ℕ) := [
(0xd0304e09260200f30114016c38b0861fc0,[0xa73212b831c0,0x8c1040f88e08,0x1cc5c4a702503,0x14e3356920ca0,0x1e76412509802,0xc37280d5bc89,0x2255a50c700ea,0x1cc5c4a71a12a],[]),
(0xd00c48e13a0200fc00781063cb01860cde,[0xa672d11180e4,0x10951e0270031,0xa62356e79c60,0x1420c60c38128,0xce2ada438071,0x418a50a640e0,0xa66b9e438068,0x12a89d825802e,0x1c62b628200e3],[]),
(0xd0304e09260200f30106016c38b0941fc0,[0x14d4bdc6190a0,0x8c121f089820,0x1282b1cb3c4c0,0x10389c827002b,0x1cf3354900ca4,0x1ac7c125080c2,0x1c95162b31c0d],[]),
(0xd0300e03260203720998018cc8a431b2c4,[0x1ed3142900d50,0x14972da6884a0,0xe2446047018b,0x62610108bd01,0xca784a912da0,0xad4bdc604143,0x47646085b880,0x1c329c084c60d,0x1ee519a514120,0x62230087c221],[]),
(0xd01c48c1380200fc00681265ce0181cc1e,[0x83798a7039ac,0x83714c74bda0,0x1e9830a408062,0x1a7798a303888,0x1a72b9e401868,0xa369030725e7,0xc95b9838808a],[]),
(0xd30048612062303131981060fc0181bfc0,[0x222460c72060,0x2111308341c20,0x1ea3212d040a7,0xca2b56e4012f],[]),
(0xd0300e09260201f30114016c38b2941ee0,[0x14d4bdc6190a0,0xec1207182c20,0x22c38d024802b,0xca4b9ed590a0,0x7013cec0142d,0x1c34a8f168165,0x1e71b5850c122,0x1cf6aa06190a9,0xcd2b9ea01130,0x21109c804384c],[]),
(0xd04348612062a0323019e0043b3818331e,[0x4d0bdc6800a7,0x648a50c74140,0x8c1c22a3a120,0x1841c22838149],[]),
(0xd0c0480d38020a382063060458e2341789,[0xad3a5f071820,0x2050bd2d618e0,0x683880b691cf,0x10f134863c003,0xab4b99138141,0x10138e0f581ae,0xd0531042bc09,0x221b9ed580f1],[]),
(0x904c48613a0200fc00581063cb09980cde,[0x833356e79ca0,0x12c3c1641006a,0x8e1ada6480a7,0x4a8052c444e0,0x1498b1cb09c02,0x2300b10f4804a,0xf14a8415818e,0x1641b98730125],[]),
(0xd30048c12062243241b00060f83187f0c0,[0x911b1c22802b,0x10953d67014d0,0x2301308341420,0x1d01b4090a882,0xa63adea8a500,0x41245ae1980c,0xcd03dca124e1],[]),
(0xd0c0480d380202782463060c68d6141781,[0x45718ed03d31,0x870bd6800870,0x4838c0b691cf,0xab4a8e0885cc,0x2305182448185,0x1c21ada702511,0xc74944d03dd0,0x411ade788104,0x893014c8ae02],[]),
(0xd0c04819380208f80c66060cc8f611b3c0,[0x881bd623802d,0x6443dcd100e1,0x2115182228189,0x14c1460659420,0x1041adae080e2,0x1861422a7a420,0x41629f05a0d1,0x41641607a146,0x228b08333d6a,0xa9519c08362c,0x830a22b7b84d],[]),
(0xd0c04807380203383061860c30f2941ec0,[0xa460ccf8820a,0x871206f0402b,0x1454c60c70cc0,0x1e98150d01ccc,0x1eb190e162040,0x417222b3900d,0x1d03250d29c0a,0xed701012bc49,0x1e98150d300ec,0xa4c6067118b,0x111e2b68dcf],[]),
(0xd0c0480d380202702463060c58e6141781,[0x1513398912ca0,0xb04b5863bd40,0x1eb2044361d00,0x507b4863a808,0xf15b82919402,0x1ee69cc0188a8,0x16d709201a8e8,0x2303248c28540],[]),
(0xd0c04807380203303061860478b2941ec0,[0x103110ef0402b,0xcd2c1ca7a120,0x12853a0d01ccb,0x1312b1ca02cc3,0x8d43d4610201,0xe66950f4820e,0xd0531a543d24,0x411ade722011],[]),
(0xc0314e0126020173051401cc68e6141b89,[0x1e5485a60414c,0x165485c660147,0xb14b9876816a,0x10364222090e0,0x14e33569044a4,0x221580e850d89,0x1255998173cea,0x18e89d4941562,0x18e3c4a913568,0x18e59c0828a29],[]),
(0xd0604c072c0205341031831e0030ec50f8,[0x16d70906080ea,0x1c3144eb52420,0x87341c80352f,0x413adae1a8c0,0x1894460558c80,0x1ee33441028e4,0x4150dcb01e2f,0x2b7092750cd1,0x1496440b23865],[]),
(0xd0c0480f38020a382003860c30f6960ec0,[0x1eb110e81b020,0x16d7092708103,0x1862c22a79120,0x1c45895140061,0x1cf3b42228d00,0x1cc4acaa40227,0x2243dcd20ce0,0x89530108a0cb],[]),
(0xd30040e1206220f030381864fc31803fc0,[0xf0089af20103,0x2306096440061,0xc541d4d8b9e0,0xca2b569401cf,0x1315b98430065,0x1ac83c224a00a,0x640c60c3ac40,0xa65250f581ae],[]),
(0xd00349193802143440460c01f8c267fc00,[0xa20bd6460070,0x22238ab6a460,0xae22c4102471,0xec3422979540,0x1cc4822a09962,0x1c558a2448061,0xe6531004be30],[]),
(0xd00c4ce12c0200f5001e0078c30e060cde,[0x1ab71146180a8,0x1913896952001,0x1cf29864501a7,0xa62356e7a860,0x1871293102c2f,0x1a9441c410061,0xe32c643a4b1,0x1eb301471b0a4],[]),
(0xd1804461206210f10118407800f8663fc0,[0x211130643ac20,0xc55b8f14a808,0x22d7286428826,0x20a08883381af],[]),
(0xd00c44612c0210f501184064c3cf800cde,[0x16d1ba002a086,0x41820ec6c520,0x1877c0011a444,0x18181d091c44f,0x418a0ec0412a],[]),
(0xc0434c61206250313019b004f33e603300,[0x413ae0430065,0xa612dae3a820,0x41334ef740a0,0x189220f003c71,0x8312e070302e,0x417148b69c66,0x1892011182867,0x2269a0f71c05,0x128801836c48f],[]),
(0xa4c0820651828c330c8442903c4614121e,[0x2259d2e601e8,0x171099e90104c,0x1ee1212b39020,0x665358580224,0x1f020d6e69d00,0x4172c077b109,0x22e7a464101a1],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_14 : List (ℕ × List ℕ × List ℕ) := [
(0xa4c0820651828c330c8646103c0294121e,[0x16f1212e01027,0xa43460d00d49,0xc7620aa08202,0x666a931200b0,0x8758d10029cf,0x415bc093c5c8,0x224c560331e5],[]),
(0xa4c0820c51828c331884c2306c02341631,[0x6f11d2e00568,0x6613131580a8,0x87441ee0056a,0x1cf5a4e320440,0x411a4ee281f1,0x21153586080a4,0x856a92180226,0xce0104b6a510],[]),
(0xd00c0781218240f401604060c30679b31e,[0x16f19128800ec,0xa6145aa0382c,0x12e3a16450071,0x1cf434043c06a],[]),
(0xd30048e1226220f131981064f839803fc0,[0x412460c3a060,0x8c18971080f0,0xca2a50f701ab,0xca2b56e78128,0x6461e028802b,0x22642244006f,0xc54a8eb681cf,0xa64b9ed3814b,0x833b1cb10221,0x18438c018c04b],[]),
(0xa430838050628333c081407c0310a1b28c,[0x1653b9860410f,0x1072ac0c710cf,0xa2339414020f,0x816c22a03062,0x1674258478c0e,0xa45b2033a808,0xe243c8970226],[]),
(0xd01c49c1380200fc00680265ce0181cc1e,[0x883b56e280cf,0x12f830a408062,0x1af2c10220023,0x6433dcd014ec,0x642b9e7499a0,0x16e31d4818224,0x12672c038b08a,0x88398ad03dcb],[]),
(0xa4038218560294303c905410c13271b300,[0x412398b7c060,0x20f315c16ac40,0x8312c0c71c2f,0xa85358730230,0x6472c224b1e0,0x2116a8083b0c5,0xef0456928c8d],[]),
(0xa4038230560291306c9044918072f1e020,[0xa223d8100d6e,0x415b1e500c90,0x1f0709a658c01,0xc76c60a4a060,0x412b1cb04083,0x8b2b1270a002,0x1035422d618e0,0x1006c12e3acca],[]),
(0xd3404861206220f031a01060f839983fc0,[0x4181d0d181e4,0x20209d846806f,0x41230f08bc60,0x1462b56e78128,0xa65250f701ab,0x643c16013121,0x33916e14530,0xaa3250d5c1ee,0x1ed4a830320e5,0x14d7a4072ba06,0xa653569401cf],[]),
(0xa430838050628333c081c07c0300a5168c,[0xef4152e30560,0x1617152780de0,0x1e9145c101da8,0x16271928811e0,0x626c60120149,0xab3b1c61c100,0x2112284d60403,0x497b500091d1],[]),
(0x904c49613a0200fc00580063cb09980cde,[0x1ab71106380a3,0x1893c1640806a,0x833356e79ca0,0x8b1b989300e5,0x415422c3bd20,0x415460c43d20,0x227524417018b],[]),
(0xd3100919201a38300d860c063e0266431e,[0x16d510ae40123,0x8a1a50f581ae,0x413c2202b8cc,0x1701152e0282c,0x1a41a8c8481ee,0x2272e058b120,0xc581c417818d,0x645250f719ab,0x836a12a32de0],[]),
(0xd00c4c613c0210f501180064c3cf800cde,[0x83334ef040ae,0x22820ec0452d,0xc521dcb7c460,0x1091315102c30,0x1c62ada450071],[]),
(0xd00c4d81318240f401600070c30679b31e,[0x891bd68600f0,0xc5145aa63820,0x460940d8c14c,0x6442de9030ee,0x2262a9827002b],[]),
(0x9403c0305300f80f82c18f01b182819026,[0x22441eb33520,0x2243e0b23520,0x663b13028151,0x832b1ee381b1,0x1f04ac4103503,0x2305186c400e9,0x850b4c07b04e,0x685240b8be07],[]),
(0x9460c00c5088e60e62f003c66060ac4409,[0xc83be0911160,0x1014a8eb88205,0x8732062815e9,0x812b12a04223,0x854460a13120,0xed1b8cf0ac40,0xeb4c1e603501],[]),
(0x410facc144001b223081a388fe0201c0c0,[0x1ac8acae30147,0x1ac3c4053394b,0x8b4180163c47,0x105640e48806e],[]),
(0x48cca6612010f0233198078050a231048d,[0x811b0af700f0,0x12e884c558da0,0xa83112f01c6a,0x1013b12f58070,0x8b608e802a0e,0xc77a0a402869,0x1a5345e90054e,0x14149571781a7,0xe67a86428109,0x26494038b9ed],[]),
(0x48cca6612010f023319807a0d0b6318084,[0x1cf08da5600c4,0x62240ce60028,0xa23054d2022e,0x83830a143dc7,0x642bdc13b0c0,0x262b9e48886d,0x190708645a020,0x438102e41980,0xa2899c1011aa,0x1c1208a6645b0,0x453348e50031,0x64704ec2be06,0x1492b4e08ade6,0x1c1888a6011b0,0x1c0805622362c],[]),
(0x481ea7812100c620795018c052623c0409,[0x18a2244f59ca0,0x6c13e0538480,0xcf4286269480,0x10b8992a011ae,0x6b815cc30024,0x12e3b5808ac28,0x1674c5805382d,0x6a120a403cc7],[]),
(0x48cca6612010f002351887a0c0b6118084,[0x6a2a42f020c7,0x12478cec30105,0xa20b951234c0,0x1a85b14713d20,0x12d2a80732df1,0x8978da541ccc,0x125698ef88d40,0x14e8b426008ab],[]),
(0x9130c0065860b30b327821e33c0061b300,[0x23051168180ec,0xad499c283c20,0x2273d25019b1,0x22626247006d,0x1ae28966081e9],[]),
(0x28c328663999cc2f001e1980c0c618001e,[0x1620998a2812d,0x12a088e828186,0x4c4054902cee,0x1103b08f481ca,0x10c49c227b950,0x107041e453869,0xe8039e314081],[]),
(0x4836a7812040c180d5449e230290c70201,[0x2c2980e19e0f,0x1a54b107039e2,0x14e890e8585a0,0x1454bc0338448,0x1ee2a1870b4c0,0x18412cd00386d,0x10a6c5e720520],[]),
(0x4b18a0cd24001e0a607360c41e002005a9,[0x1c6121b152c60,0x169604857020d,0x1e821d4628c40,0x1ee48d81101aa,0x12b641ae28024,0x1a8344435b8e0,0x147310622a1e0,0x1a811dd122c66,0xa250c8f41d26,0x14d1bdc913006],[]),
(0x9130c0064860730b327821f3300061b300,[0x1311904138188,0x2083a566180a4,0x223392d030af,0x211428835b0e0,0x1a5119ee4ac20,0x83429308b0e0],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_15 : List (ℕ × List ℕ × List ℕ) := [
(0x48cca6612018f02331980780c0b2310486,[0x515b94d01830,0xc1688ae51220,0x10549ccf19140,0x476050b22a00,0x1b10b94229960,0x105798e920d40,0xe242c8c0060a,0x1c86086401a0b,0xee804640158b,0xa64b460539f1,0xe62bc834a00a,0xee0820c28d64],[]),
(0x5330d980007ccc330019866c3c31863300,[0x1cc5c5e8200e3,0x1a62c1ea10121,0x22745a344087,0x838ba026002b,0x83836224802a,0x2201b98b0a082,0x2002352a11861,0xc56c1e909d42,0xe8745eb11581,0x1f1138e823023,0x16e030e81c5e4,0x1aa024c51c1e4,0x1070396c0c5e2,0xad019490c1e2],[0x839af8948102d4732503130005800f]),
(0x4836a7812048c1a095441e030290c70241,[0x1ca690f158500,0x1851192f81c60,0x12d3a8af00911,0x1660b090009c3,0x2d8b9443ad00,0x896a80240d71,0xe543dc66b009,0x18d480a75b9e2,0x165609c01b609],[]),
(0x48c6a63121000782991c780052623c0409,[0x2a4b40e7c4e5,0xec0bdc91a1a0,0x14b219b1038a2,0x10f11c8a62403,0x6e6400b39828,0x1678300e13423,0x185784406ac69,0x10d4a98723dc0,0xa82286678049],[]),
(0x4836a7812048c180d5449e030290c70201,[0x1812b8703acc0,0x14e890e80342b,0x1a57b10703922,0x85304434020e,0xe4705b102906,0x491bd6a63405,0x1851192f01c70],[]),
(0x48cca6612018f0233198078050a231048c,[0x1ca888a6591a0,0x6b6050772600,0x12430d4829de0,0xa87a86601127,0xe25b14881001,0x456b94609220,0x62740c40a00c,0x12e884c558da0,0x1226acc08a141,0x6a7a0a702486],[]),
(0x4b06a1b12108c608985c18cc0a101081a9,[0x1ca0b0c358a00,0x12879c8d100a3,0x6b830c1029c9,0x1e219d4901188,0x1c58b4c102167,0x81299b10216a,0x6b8052a71586,0xea13c091948c,0x29629ab81403,0x1c102c708998d],[]),
(0x4b0ca1e12018cc083c59998c083001b300,[0xc512d1153420,0xea7a46428186,0x4e0c10458071,0xeb680a66452e,0x641395043020,0x1645418013921,0x12e6006459e0d,0xc82c5ed080e2],[]),
(0x518ccc6042185311c3c00184c30e000cde,[0xea5c52228026,0x10a1356903c2e,0x16c89dc228026,0x128834040bc62,0x227356a0250c,0x14e5c5e6100a1,0x414adaa03907,0x12c834e218024,0x14b714417a626,0x2a589e98b50e],[]),
(0x48c6a63121080782991c780052623c0009,[0x1013b87049980,0x14b219b1038a2,0x1c56855159920,0x12243d4461407,0x411acec30205,0x242c4664816d,0x10d4a987239e0,0x10b309d01b004],[]),
(0x4e0ca36102198c1130b83014003860331e,[0xed899c228029,0xc512daa03c27,0x22741ac8a807,0x16853c6428186,0xec7400222c23],[]),
(0x4027a7812040c0e0cd461e0302c0678300,[0x1eb1246a63420,0x6412cd053820,0xc97942240187,0x1ee31c6863405,0x16583220125c1,0xcb2404173060],[]),
(0x4035a7812040c1a0d9449e230290c70201,[0x6563e0648440,0x28339e7234a0,0xe86a42f01551,0x2953ce8015a3,0x8c82cc370051,0xa6641e30044e,0x31710e8829a0,0x1e44a8c34044d],[]),
(0x4a83a1792200cc2c0c1e11e4c8c8180cc0,[0x1ee409a40806c,0x1287a84128186,0x41628e978208,0x1a41c506380ae,0x4c0a50f38150,0xee88064589b0,0x1a41c5e5700c7,0x1cf120640342c],[]),
(0x4bd0803f2100c70ac0179a603231960000,[0xcf291021802a,0x64119b102c25,0x830b4d17ac40,0x41315c821c03,0x1265006442cb0],[]),
(0x4d0ca3e10019b038307806130031860cde,[0x1a6426257b8e0,0x16a641e408062,0x14e8322218024,0x2252e28600f0,0x1c88b4a612401,0x1495bc6439588,0xe88b5422ac26,0x837260c2ac06,0x1495bc8343007],[]),
(0xc0030781e000330331986600c0c6180cde,[0x102385ea6012b,0x1c20b58b50209,0xa0345ca1a5a4,0x4b0b1d0401a7,0x150700a613da1],[]),
(0x4053a639210007c28d1e78003233960000,[0x8512de333420,0x1a9510ef180b1,0x18041c22741e9,0x1a6544a402c6e,0x411940f31c8b],[]),
(0x80f0980290673000c506215c031185328d,[0x2301a544689c0,0x2f298e873160,0x10b61de1698a0,0x1cd508708a480,0xc35141009dcb,0xe24b208799a0,0xeb6040540de6],[]),
(0x80f0980290673000c506215c0311a53285,[0x2301292470da0,0x18b7850501cd1,0xe243209781a6,0xa70ad8f020c3,0x6222931839a0,0x100798e564162],[]),
(0x80c39808918700c3111425103c46141ee0,[0x1ae22551814c0,0x18b088e36bd00,0x10f38c4b70580,0x1cb3a9e32c500,0x1cd51811824a4],[]),
(0x80f0980290673000c505219c031185328d,[0x435422d0248e,0xa161d0b03cc3,0x1e832d8501c22,0x10361d2d0c005,0x1ea0add128806],[]),
(0x80f0980290673000c505219c0311a53285,[0x628292d74480,0x1872850602de3,0x16e33d41144a0,0x1ed4b0513ac08,0x436c22a4b880,0x16f60106388a1,0xa74320078ccb],[]),
(0x13335986781ccc330018060c0c0186331e,[0x2a489a6600ab,0x18b74448200e3,0x12a6c046200a3,0x225b10e500e9,0xa65341013d21,0x1076381113d61,0x35118b6c530],[0x8386f8948102d473250d6080040f03]),
(0x80c39808914730001d18251c0076141ee0,[0xa4539b1024d0,0x414316723c60,0x6f59d812a040,0x856a5468ba00,0x600adca6144f],[]),
(0x80c39808914730001d18251c0076940ee0,[0x12a74226234a0,0x2b10d0c53ce0,0x20c41c89081a2,0x16963da789500,0x1ae3422a200a9,0x10079c414c16c,0x1cd3148a48230],[]),
(0x488da6432010f02331980780c0a61180c4,[0xc72a483881ea,0x12f5142600da7,0x4589a0e6900a,0x1c7800835b0b1,0x1225350b30411,0x1c8640240086b,0x1ee011a6184ac],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_16 : List (ℕ × List ℕ × List ℕ) := [
(0x4889a6432010f02331980780c0a61180c6,[0xc728d49045e4,0x16f484e86b140,0x3112ccd72540,0xee1c01162ca4,0xc0239e50b462,0x8b621c204027,0x8b6402e40047,0x929db17ad43],[]),
(0x4885a6432010f02331980780c0a61180cc,[0xe142583501eb,0x622390c30600,0x1496c5e559cc0,0x8b8322e38048,0x1243be2541803,0x166134018a5ca,0xe242c9054580,0x1660892a6c50e,0x2232912081cce],[]),
(0x488da4632010f023319807a0c0b6118084,[0x12419cc5801e8,0x1c86086458600,0x450b946045a4,0x6f41c2401589,0x1496c5e559cc0,0x432390c34020,0x12e880c558db0,0x6a2a42f3a0d1,0x1434950f004e6,0x2003ac6c8b909],[]),
(0x80c39810918730002d18249c00b6160f06,[0x12a2b9a680e20,0x2222d0f01d8a,0x1ec0a0075a444,0x1241bcce4022c,0xa36c60a4b8c0,0xe062d2d11501],[]),
(0x800f9900930703020d302a10c83a07cf00,[0xc54c22e6a8e0,0x417a18302c8e,0x1ae3a931800a6,0x835b048685e0,0x1cd34229014ea,0x1ae825462c4e0],[]),
(0x8078990090371802610320b4198c0315a9,[0x20b328e51008d,0x125784c774180,0x18f5a0e588480,0x2114b5c302822,0x1cd1c22950820,0xaf5b00830487,0xc85944a7900c,0x2114b5c202861],[]),
(0x8063990090c700c3810a22903e00ec50f8,[0x1ae510708a4a0,0xe913e030382c,0xe65bd4863801,0x149835c3044a4,0x1ed60a2908c0b,0x14f3b9681c4c0,0x20b30022234ea],[]),
(0x5a30898d0846019300e061045302341789,[0x2a695307b80c,0x1cc3416550404,0x18813c8a580c3,0x6e8a561400e4,0x1693a031181c2,0x10d1286978086],[]),
(0x80c69810918730003908a23c00e6141789,[0x2c43da91c4e0,0x22232dc463d40,0x1ae0a931018b0,0x10238d8b011f0,0x266a54503a11,0x4180dc043d47],[]),
(0x5a30898d0846019300a0e1045306341b89,[0x2a2b5d0024cf,0x10219d8b881e9,0x1a6641e520540,0x6e4a03122ce0,0x2271ad2803841,0x10189c0b4bdc3,0x1c24454458127,0x1013ad2e1822f,0x10d128640258f,0xf2adac38cc1,0xc5541ed70580],[]),
(0x5a308987084600d310e2610c3306140ee6,[0x480c5eb200e9,0x10989c8270023,0x145341ed1818e,0x2065148c701a3,0x1ee1ad46400a7,0x1693c46e08102,0x83724ca40211,0x1ee1950750166,0x12b3c44170103,0x20a3148d72583,0xa663e0a00dab,0x150690a603989,0x41425e0234f1],[]),
(0x83c098028167c00304160342a1c54e404d,[0x230708662b480,0x16a4b1e169d00,0x1cd3422219480,0x10179d8b0292e,0x16c7854901d11,0xe50204e641ea],[]),
(0x83c098028167c00304150382c1a54e404d,[0xe958588329e0,0x1ea430e12a560,0xc5135d180c80,0xa620c50039b1,0xc5239b180860,0x16a7b040434e9],[]),
(0x83c098028167c00304150382d1a54e4045,[0x1280b0ef1a960,0x16e79e2241801,0x6234224695c0,0x1f03a04e51409,0x1ed5b05151409,0x10d5320058ca9,0xa3ae097b50c,0x1cd20870894c0],[]),
(0x8063990890c718020d0c2316083c0c50e6,[0x1cb429e310221,0x1ec42c0289823,0x1447220228031,0x1cd2906950230,0x12a29071701b0,0x1cd8940a24069,0x12a2b5d181060,0xc049c90785ac],[]),
(0x5a30898d084601930280c5106c02341789,[0x146610b0039a8,0x12a839a1200a6,0xe343e2b0044c,0xc31350c4bc80,0x167445e30044e,0x1a77b02510143,0x1278ac0e19422,0x4a621a63bc80,0x1cd82925004c4],[]),
(0x5ac0883d090606101a8094138062bf0409,[0x8e1197142460,0x8c2bcc20206d,0x411ac0e7aa25,0x1ae82541300e8,0x1cd8254702026,0x4d620a4019ea,0x1ab784803a4aa],[]),
(0x5a0c89e108163010c280c19c0300a5168d,[0x14460870339a0,0x6861c8d2a5e0,0x1491b9a408a00,0x2046886a03989,0x147615a3305e0,0xa959dc100e28,0xab345e70050e],[]),
(0x5a0688f10c061802628090de01802315a9,[0x12432171138e0,0x1cd504505a460,0xca611af2ac40,0xc13ac0d2bd31,0x242ac0e3c54f,0xeb345e500489,0x242ac0a3b9f1,0x101038f119530,0x124899c040967],[]),
(0x8047990090a718020d0c2296083c0c50f8,[0x4179d0c00d66,0x647292503608,0x12a2b5c41c600,0x1ed8a56661c80,0x2c389eb1a0c0,0x19031c0248c2d,0x1ea5a01113881,0x1ae2292580e20,0x12a235c530e30],[]),
(0x5a0c89e1001e3010c281403c031185328e,[0xaf3316750d00,0x12c68d07201f0,0x1a6405ec128e0,0x434b9a45aa00,0x262c54e40807,0xea615a3301e1,0x10379c892b56c],[]),
(0x5a0c89e1001e3010c28140bc0310a5328c,[0x2f19d4c018ad,0x20a6848303982,0xe44258d00deb,0x1c8588a648224,0x66285ec028ee,0xe2445a03052b,0x1cd208700052a,0xea615a303c26],[]),
(0x83c098028157c00304160342c1c58d404d,[0x10c524ef00562,0x16f3858a1a120,0x62898a4041cd,0x622422d018ae,0x622b9b121810],[]),
(0x83c098028157c00304160342d1c58d4045,[0x12b09d0c029e6,0xa9432020354f,0xc5135c480e20,0xa77a06e5400c,0x1cd2907181802,0x16563db140c0a],[]),
(0x74309780007a30e03e18618333379e0000,[0x20419a2270025,0xc582c826802e,0x10c3c5ea08122,0x22644a43c068,0xc510d7003824,0xc5741eb205a3,0x412419128066,0xc52400e0b462,0xc50c00b23443,0x1c68140d1bd64,0xf51dcd62d28],[]),
(0x5a0c89e1001e3000c68140bc031185328c,[0x18968d07801e4,0x1e13158750d00,0x1ae2255058860,0x22642c25038e2,0x1cd2416950043,0xea615a3301e1,0x12a235d00086f,0xc3285ec71d40],[]),
(0x83c098108137c003201302c2e154aac209,[0x1eb230e902911,0xe95216c811e0,0x2302b9a311820,0x2111b5c2014c1,0x1063a5c20408b,0xab63da144540],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_17 : List (ℕ × List ℕ × List ℕ) := [
(0x5a0c8a61001e3014c281c18c3c01863fc0,[0x2020b628200e3,0x83139b002829,0x1285c5e6080a2,0xe88ae022b426,0x6453520809ec,0x10e8ae0230025,0xc543e2b024ec,0x10134833b028,0x20468c0a0b982,0x113ac412a506],[]),
(0x5a0c8b81001e7010c201c19c3301863fc0,[0x1220b628200e3,0x836a54f08182,0x831412d73020,0x12811c0b6be21,0x9068c0a13981,0x1ac7806a4c088,0x41445a04c0eb],[]),
(0x4683b261024780020c23a287043a801e38,[0x1e44b50602d8a,0xe98b9a4280c3,0x1e461949021ab,0x662a4f17b9a0,0x103129c07a601,0x225c1ea38d00,0xe9714860b623,0xe98b9a6810a3,0xe9714911b4c0,0x169621aa311e0,0x1896980f220b1],[]),
(0x468cb2610217800214262607145c40328d,[0x1cc8a425020c2,0x1a66145179d20,0x1ae388b1224c0,0x8142dd079c60,0x1e26354b49006,0x1070b96329200,0x1e8030614acaa,0x223c56073206,0x10d7a8ac2012b],[]),
(0x4a0989e108163010c681419c031185b286,[0x453390b50620,0x1e561c2802cc3,0x1cd20c5004549,0xc8584e5131e0,0xc5784e802d8a,0x10e5993108045,0x10f61c2502ccd,0xc53ad88005f1,0xa642d8f38031,0x1ec321402b427],[]),
(0x5a09894308163010c281419c030185b2c6,[0xea615a303e06,0x18d23e0309d40,0x10e5c42230125,0xa93c4705b808,0x2012098a701a9,0xc95a1c238620,0xc95c42e38048,0xee895233020b,0x12589dd04006b,0x6d241ec49d40,0x143610a0839ed],[]),
(0x5a09896308163010c281419c031185b286,[0x1a662141009e7,0x61790aa0398d,0x453390b0062a,0xaf3b16618500,0x10e5992208225,0x1ae2292308202,0xa23062b521cc,0x1ec51c266a0a3,0x18f68c2a01487],[]),
(0x520d89c308163010c281c19c03018532c4,[0x1a560d07501f0,0x18e82a2521803,0x126588e870031,0xc743e250818b,0x12f09c8d4006b],[]),
(0x520989c308163010c281c19c03018532c6,[0xe2424cb0442d,0xc57b16754500,0x12a239a218600,0x1c88992b00445,0xad60d07501f0,0x12a139b000c81,0x1512c0c070983,0x1ae5087022401],[]),
(0x520d898308163010c281c19c03018536c4,[0xa68b16783d00,0xe85be250b0c0,0x302254e0086d,0x302292d00c4e,0x201135c400d2a,0x14c03e0d28c86],[]),
(0x520d894308163010c281c19c030185b2c4,[0xa7645e802cd0,0x1065be27030a1,0x30239a900c4a,0x304b5c312880,0xad7b00754103,0x1c85992188045,0x2203144e3c168],[]),
(0x520d892308163010c281c19c030185b684,[0x662a8ec741e0,0x683b4af00589,0x1c81442b01526,0xe87b1666c4a0,0x149239a310201,0x62839aa48491,0xec2a06f8b406,0x10e588a60c409],[]),
(0x500d89c308163010c281c19c13018532c4,[0x221424c203967,0xa663e2752d00,0x1e909c83401ab,0x1497087003491,0x12a839a428871,0x712c0e07258a,0xc95862871c40,0xc5645e702d0a,0x1cd2402350122],[]),
(0x500d89a308163010c281c19c1301853684,[0xa23390b0062a,0x1072ad8678221,0x18179c83281a8,0x1ae488700a880,0xa6645e852ce0,0x126888e88016e,0x12a240021c5ae,0x1033858f495ab,0x1cd8086950480],[]),
(0x4605b261024780021822a607046d201a71,[0xcd4949179d80,0x16a13e0360500,0x1ae89d26204a0,0x43440ae59c0a,0x221adc77820a,0xc9690b10b980,0x18e8a44831404,0xea5c1a110083,0x1f1614cd10128],[]),
(0x4686b261024f800218232606846e001671,[0x1cd21d3131420,0x8a0b20868169,0x12661491039af,0x1078396110c80,0x1ae89d24004c5,0x1ac49945201f1,0x1cb38c9002022,0x858980d4b0ee],[]),
(0x468cb261021f80023026244704cc4026c6,[0xe81b97028480,0x16450c3079d00,0x12c6c54228026,0x458b5c7600c9,0x1457b06868169,0x1c7140c008e24,0x12b7a1ac504a4],[]),
(0x4485b2610247800218232606945e001a71,[0x18252568881e5,0x1ac799490c4a0,0x2296948653980,0x1278984e200ad,0x6b141e838540,0xa87a46263940,0xec6996128091,0x1cb4402411c03,0x1467b0455c52d,0xa4898093b98d],[]),
(0x4485b261024780021822a606946e001a71,[0x12b621af00544,0x1b16148601d2a,0x1cd31d31090a0,0x221a0f002dcf,0xe88396300824,0x16813e0360540,0xe80b97020866,0x12c69945881e4,0x163141e838540,0xe98980e204ad,0x10d03c8162d2a,0x221310074c1ae],[]),
(0x4686b2610247800214272507145d001b89,[0x1070b97028860,0x1696350f008aa,0x1ae390b1124c0,0x292b1d1780c8,0x1a12b0f1780cb,0x4850d205b9f0,0x1a87b04a28169,0xe88396101462,0x2d330e57ae20,0x16e820e111403],[]),
(0x4487a249024780020c23a606c43e000f18,[0x705a0e203824,0x12b7b50c01143,0xee2c0d111001,0x1b16148601d2a,0xe9335c524403],[]),
(0x468cb261001f80021426244704ce01968c,[0x4f4a8cd01188,0x10a584900086c,0x1a6645e511d20,0x22961446039a1,0x16453e0301d0d,0x1ca8222222423,0x815406813960,0x1ae89807490a2,0x1cb1c0a041c24,0x14e4086448201,0xa64c5ed71d80,0xad330e07ae29,0x24820e352dc2,0x10a590300086f],[]),
(0x468cb260001f80423026244704ca212686,[0x1a8628c9589e0,0xc16c52238185,0x164541e309d00,0x454982d70191,0xa833c034adcc],[]),
(0x468cb260001f804230262447045e01168c,[0x815406b11d00,0xa2644c90b9a0,0x16963c0869145,0x811c10a00967,0x1e158da7400aa,0x10758c107b824],[]),
(0x420db261021780023026a46704cc6032c4,[0x1071b9702c480,0x1896c5e5120c0,0x12d7994160805,0x1a5345ec02d27,0x10d5954f62471,0xaa7ad2c03503,0x1011a9c07a604,0x1ae11d2601621,0x10d62d2503e2a,0x313b9a5124d0,0x4f5058d01924,0x12b61548881ed,0x12b2b1af8a808,0x1611a8e07b604],[]),
(0x4686b261024f800218272507046d001741,[0x8531d31135c0,0xaa7a1ac12d20,0x1cb120f028460,0x705844a01107,0x1ca2044302209,0x1e0430454996a],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_18 : List (ℕ × List ℕ × List ℕ) := [
(0x4686b261024f80021826a507046d001781,[0x1cd3949132420,0x1478116113460,0xaa7a1ab00589,0x1a8628ab485e0,0x704082b71d40,0xe9335d1004a4,0x1278948d704c0,0x14562d28685e0],[]),
(0x4d30e58000784cc0fd6199e3ccc6180000,[0x2241a2023802e,0x83088c588207,0x4181126880a3,0x2289e0351488,0x1071c40e13481,0xe8144640382a,0xb01188303029,0xb7b14d33925,0xe80c40a23443,0x1c83c5ed20143,0xd7298f42567],[]),
(0x9f004078e78430c0300781ef0f01860cc0,[0x1ea492021802e,0x10d3c0cc08162,0xe86c0cc08162,0x1490bdb01ac44,0xc55a1c06c587,0x10733620588ac,0x16c034a651d09,0x1075b41028986,0x16c6812a33a05],[]),
(0x46839069024780021c25a507447d000ee0,[0xe81396301430,0x1eb40d4260025,0x1232990f70191,0x127335d1040a4,0x10d4a8af82d80,0x1cb19d012c040,0x1ae89d2601490],[]),
(0x4233d98088644c080d19a67c0001e7b300,[0x4a0c1e6180a4,0x16c439b178ce0,0x648ae00729ac,0xe862d2d7162f,0x911b20d7012b,0x838b5cb48190],[]),
(0x4687a249024780020c27a507043d000fc0,[0x145621af82d20,0x8589d26035d0,0x1cd324e520223,0x1e41a8cd10121,0x16e11d1009403,0x54b1d1440cf],[]),
(0x4607a269024780020c27a507043d800ec0,[0x8b128e303430,0x1a86154f8ad20,0xaa7a56d40d80,0x1e71acc5101a1,0x4174064428e0,0x1ae8a4e600ca4,0x127335c51c404],[]),
(0x4607a249024780020c27a507043d800fc0,[0x702082752dc0,0xaa621af82560,0xe9339a42c460,0x1e41a8c90b402,0x16e388b01a001,0x1697a8a868183,0x12b53c0d61468],[]),
(0x860c3007c06180c540702a0e08c067f0c0,[0x2d5898a00c86,0x8a60d6d28820,0xc582507045cf,0xa63a12f0460e,0x1ee894c704109],[]),
(0x46879049024780021c25a507047d000fc0,[0x14b4098f80061,0x1cd2c0d1010e9,0x1071397001423,0x1cd39a0502624,0x858a4ee040cd,0x104129c00a470,0x1a87a5656400a],[]),
(0x5603c198480780070019879300c679801e,[0xc5135cf81020,0xc513a097c420,0x64445ee018ec,0xc5744491c004,0xc56888f0b810,0x1a9095703304f],[]),
(0x4433919918003c0fc318380030c061b31e,[0x12b80946700a1,0x6443151038ef,0x415c1e6700ad,0x14c44483038e9,0x64445ec534e0,0xa612d307a820,0x107231510246f,0x1ae600640ae22,0x1488c573e0c,0x18a244e86a46e],[]),
(0x74609318109a60ce0f083186060a06701e,[0xcb3c1ee081a2,0x18a4a02220223,0x1241c5ec2810a,0x222a8eb88209,0x223c1805c4c5,0x18a8a08310121,0x510a6054014c,0x4182e2a300a7,0xeb698b0009cf],[]),
(0x8660300dc3018184604c22291e00cc45a9,[0x4c1a96649da0,0xcb3b46c40940,0x1287c221238a0,0x128095d179010],[]),
(0x5660c318408704063031b071360a06701e,[0x881b9917812a,0x227b9a7400c9,0x41398b0781ae,0x644b1c802a25,0x1c823e2950460,0x698902e63d05,0x834292f02dcc],[]),
(0x8330980482670c0c08460988545e01168d,[0x16c2bd49008c1,0x12a119ec01564,0x24439a381e20,0x241c60e69d00,0xcc2a9eb38920,0x8f12628501c6],[]),
(0x40cc92e1001f80033007ae0730f6603300,[0x1c209e0430065,0xed299ec08122,0x1cd144c582420,0x1641c1ea08102,0x1cb8090408071,0xc53b9890c402,0x18d4c5ea32c05],[]),
(0x831898408237060c804308a8645a3061a9,[0x12f5188b72180,0x1ae3c2220a060,0x16f6188902151,0x1a922e022810c,0x2111b5c209d00,0x1aa2b201580e4],[]),
(0x464cb0e1001f90023007a60334fe603300,[0x8b19e027802a,0xc569d2f08182,0x2262b5c24802c,0x6482dc250028,0x18d324ef8a8a0,0x64140eb72820,0x14b220ef83060,0xc56c5ec08122,0xe07b48b60946],[]),
(0x83189840822f060c804308c8645a3061a9,[0x14d3848582d80,0x1e95188b0218e,0x230135c700468,0x1eb618898a140,0x14c7ace548486,0x20f224482b80a,0x12f62c04320aa],[]),
(0x8303984082a700cc804a0b094588701cf8,[0x1671306d54420,0x1887ac914b4c0,0x1cd29d1101070,0x1f04a90e11001,0x648b5c5040e8,0x1a912e000a06c,0xef531c40c402,0xe82160d88c0e],[]),
(0x83189840822f044c804308c8645b1061a9,[0x1e67262852c40,0x243a9a582d80,0x1a68a18b18022,0x2306a0e303822,0xeb604858a9a0,0x1f07254441402,0x2064382012869],[]),
(0x83189840822f044c804308c8546b1061a9,[0xe9541850048e,0x18b798a988540,0x23069d030b840,0x10a3244e041eb,0x1ae14223020e4,0x1a95848544180,0x1076c2232b841],[]),
(0x8cc0e04060c085447902a0dc0213dc1809,[0xa45460332440,0x16861ccd005d0,0x828a543740a0,0x4150c0f81e25,0x2111948202921,0x18142d30314ed,0x1c16a22f580c7,0x851255161870,0x1c52322958046],[]),
(0x8cc0e00461808944f102a19c00379500cc,[0x1642b14600a0e,0xa150d7001cd1,0x648a546040af,0x1a8588ee0bd80,0x10b61c4d805c0,0xc4494101a991,0x1c62b2240092b,0x1c8635205bce2],[]),
(0x8c03e04060c09507612238103240f00cf8,[0xae232285a4c0,0x12644584015cf,0xa75422802483,0x1eb68dc250406,0x1044c225628e0,0x21141caa48c80,0xee4bc8808222],[]),
(0x1e38cf8001f80fc71ce380e073871c0000,[0xa6240436002d,0x16f72928680ec,0x10971c1150deb,0xe80c54e13d23,0x1aa5b005710cf,0x2293a0627802e,0x2338a2928104],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_19 : List (ℕ × List ℕ × List ℕ) := [
(0x8c30e0047800e30930460981170c40968d,[0x12658a0a69180,0x23048c8a01d01,0x1f028cc741001,0x1a713d86895c0,0x226b92b78191,0xa90ac686020d,0x5062807590c9,0x16f6b90530022],[]),
(0x8c30e0047800e30930460981162e00968d,[0x16c6b921300a2,0xcc588ae51da0,0x1212c1ab02183,0x1ea2086830227,0x1ec71447680c1,0x226b90f5822c,0x20d0ad8511928,0x12b0b1106a805],[]),
(0x8c30e0047800e30930428983070c40968d,[0x1480c22359120,0x22b0b54970900,0x1865944e81da0,0x1432460838520,0xed71a2f60045,0x12a5c04c41001,0x244460a19d2f,0xa90c1ab43003,0x1ec71da6010a2],[]),
(0x8c30e0047800e30930428983062e00968d,[0x1aa4ae2860820,0x148804895c460,0xa84840d83d63,0x1432422838520,0x1a773d8689440,0x1111a5e00b48a,0xce2b4ef6080b,0x1c6131e76940b],[]),
(0x8c30e0047800e309304608a2270a21168d,[0x12a4422358480,0xe9504830460c,0x20f38cc40a005,0x262b1ed381d0,0x1eb334882804e,0x14d024ac88568,0x8189d2a0406f,0x18533a076840b,0x9891a252d03],[]),
(0x8c30e0047800e309304608a2251e01168d,[0x1484c2230048b,0x1672995071180,0x1070c60a0106f,0x1a4425e259a20,0xc12b1ee801a7,0x16930a046200d,0x2b2820a6a18e,0x1845995071d22],[]),
(0x8c06e0107800ec0984580e006458a41a71,[0xab441a250d20,0x12f434d111480,0x411ba0b78187,0xd1510a803d21,0x223ba0302d8f,0x1a17106c78171,0xed1b8af64440,0x23051427480c8,0xa131c0f80e2a],[]),
(0x8c30e0107800e189144308a3070c241a71,[0x1275044364220,0x20d5952860046,0x82445697b540,0x20f28cc740402,0x1aa424041322b,0x1a171011625e6,0x1424422359d20,0x5619ae3bd70,0xb113c074386d,0x401a0f12bd50],[]),
(0x8c30e0047800e30930428982251e01168d,[0x1484c22358480,0xe81902f8022a,0x1c66144d03d67,0x1cd594460bd80,0x12f411a219a20,0x1648310930940,0x1884ac8a1400d,0x10600a096916f,0x1434422409d25],[]),
(0x8c30e0107800e189144308a3061e041a71,[0x10c4920a0056d,0x624c22a01d05,0xe85044383e20,0x828b5487ad20,0x1c66148d3bd60,0xe40b9407c586,0x411a0ea7c220,0x145824e26006b],[]),
(0x8c30e0047800e309304508a3051e01168d,[0x12852e2203490,0xe8884830414f,0x16940a0469940,0x8c4c00619d6a,0x262ba077818d,0x1a7704cc780b1,0x1072460378542],[]),
(0x8c30e0047800e309304508a1170e01168d,[0x10952e2203490,0x1ec09da5199c0,0x102245690354f,0x1673308a2c00e,0x1616b1092c00e,0x2629dae601f0,0x21150d0960487,0xe889023141ea,0x2304a82021d03],[]),
(0x8c30e0047800e309304509a1170a213685,[0x1271854c20211,0x1011a5f103490,0x22613d4069d0e,0x18f29dae19820,0x111488646bd40,0xcd72de22a00c,0x1484c04b19804,0xed0bd85899c0,0xed73d8508cd1,0xc33c1e0520ac,0x1265a18a1020d,0x1ec2b861300ed],[]),
(0x8c30e0047800e30924450983061c2132c6,[0x22848c446bd40,0x16f308ad0a1c0,0xeb604a6541c0,0x613a9f160090,0x20d2a4cb18188,0xa13ba0c02ccf,0x23050c24400e9,0x1a1709868816f,0x10c4c1a550163],[]),
(0x8c30e0107800e189144288c3061e041a71,[0x167641c6504a0,0x1a773d85888c0,0x20d2ac4902186,0x1484c60300444,0x2305082740069,0x1071a9f100830,0x1714100d53921,0x1c6634e523c0b,0x107146030054f],[]),
(0x8c03e01078006509c04a0e007438641e38,[0x171435441b920,0x1c579e2612801,0xcb531090120e,0x6c8092b0b407,0x2114154601d23,0x22b4b5441b900],[]),
(0x8c30e0047800e301344609a2370c2132c4,[0x14f8a0e369480,0xe90c22362880,0x10120c4f80229,0x1434422401d25,0x10c5b60a124a0,0x1ec71807104ad,0x1a170811625e6,0x20d5952a30d0c,0x1885b60510149],[]),
(0x8c30e01078006149184288c3170e049a31,[0x886c5690282f,0x1aa4ae240390c,0x21150d0938440,0x1666148d005d0,0x1c6634e523c0b,0x21140d4201d21,0x12e629a404562],[]),
(0x8c30e0047800a149304608a2271e01328d,[0x1444422359d20,0xe88848a0406f,0x18f33825680e2,0xb05056c39803,0x1a4725f15a040,0x10e891a252de9,0x1a4445697b942,0xb03a8cc02c23,0xa66b82061deb],[]),
(0x8c30e0047808e30930450983070c2130ce,[0x1884ac700154d,0x1676195070025,0xe950c2c20211,0x1014a9b18004b,0x834460a79d20,0x47044ce23c2a,0x4503d6d238c8,0x1867142b3c1a0,0xed338017c585,0x3220ef4c4b0],[]),
(0x8c30e0107808e189144308c3070c241a71,[0x1490920b02191,0x253c1c61ad80,0xa45b4ce03d88,0xe91a8b00b051,0x1cc5980509da4,0x1a77162f60806,0x624422a29d20,0xe7b4e68b0a4,0x1a16100974566],[]),
(0x8c30e0107808e189144308c3070a241631,[0x1a6590ae43d80,0x6a4c60201d01,0xc163a07200ab,0xc96a18b04082,0xc162ce523a0a,0x4b820a653409,0x1672b050728c1,0x1a72b840645e6],[]),
(0x8c30e0047800a14930428982271e01328d,[0x12f8a1c21b480,0x8a4c22301d0c,0x813c6037a140,0x1812acf069940,0x18f33807110ad,0x1071848a7c220,0x1e9891a2181c8,0xeb61950704a0],[]),
(0x8c30e0047800614930428982370e01b28c,[0x1016a5f100c4b,0x1645310970a00,0x14f88dc741404,0x8140c4f80229,0xcd5944e03d81,0x24425f180860,0x2c5b605480c2,0x1c16bd6601451,0x1ec33807110ad],[]),
(0x8c038218960703040d183810f302760f00,[0x835b022025ed,0x1e14898302c8e,0x1ae2c60702146,0x1ae428f089406,0x1e162d2201483,0x20f008c50adcc,0xc74460a715a0],[]),
(0x8c06e0127800ec09c0488e006458c41631,[0x8d8a1c102de9,0x1a773d8288061,0x1072a9f1004d0,0xed70e21101ec,0x4a824e659580,0x4a824e659588,0x102480c56be0b,0x4a830a6480eb,0x1885920a0192d,0x85520e14be26],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_20 : List (ℕ × List ℕ × List ℕ) := [
(0x8c30e0127800e189184308a1170e041631,[0x14d22e283012c,0x26731e7200ad,0x1e98a1a110083,0x16a4c08c41802,0x1418a4e043064,0x434460a79d20,0x16733050028ae,0xe818831501f0],[]),
(0x8c30e0187800e0c90c4188e1470a841e18,[0x688bd2268024,0x1885920a480cd,0xc373d87680a4,0x1275098088e01,0x1ae310ac78d60,0x107508c08be01,0x1ec734e321406,0x1aa224cb88188,0xae334e060deb,0x414c60a19d00],[]),
(0x8c30e0127800e189184288c3051e041631,[0x1a6610ae03d69,0x221bd5101d05,0xa45b9a603d81,0x1271422360146,0x4b824ac400ca,0x1434460201d21,0xc17148d3816f,0xce6148d03d67],[]),
(0x8c30e0047808e30924460982270c2132c6,[0xa952c680360c,0x284917088142,0x1071a9f180085,0xe20b89163c06,0x455b5c603d88,0x2561d70028ce,0x1244460a00462,0x10750c058be04,0x1275422360081,0xeb8142653983,0x531daf60dd0],[]),
(0x8c05e0107800ec0984580e006458c41a71,[0x1ea3442438105,0x20d5a46241580,0x1678044c53860,0x12f2b4c801222,0x221ba0c79d60,0xe954225008cc,0x29540883996c,0x4160c0773e0b,0xd1514883bd20],[]),
(0x8c21e0047800e30924450983061e0132c6,[0x109508710348b,0x163831092b540,0x107229f180061,0x1e98b48828860,0xa1619c783c0b,0x1271a8ac20211,0xa131d6c7ba00,0x500ac8a02506],[]),
(0x8431e0047800e30924458983071e013286,[0xe850c248be00,0x2025852831140,0x22b135490310e,0x1638310903545,0xed2bd8e044c3,0x1ea2442238103,0x624c5046bd4c,0x12a2460303102,0x21151183480e8],[]),
(0x8434e010780061c90c438863470e060e18,[0x1f010ce541820,0x1aa2456972180,0x10c4a9a402e30,0x853386f581ac,0xce6148d03d67,0x18f734e5880c4,0x1835b605200c9,0x414a0a38be0a,0x1a67148b00d8f],[]),
(0x8c31e0107800a149144308c3071e041a31,[0x20f28443320e0,0x14f8a0e320440,0x18b710a6005a9,0x12f8b4622010e,0x295408b03103,0x1c1331e7580a4,0x20e6152030967,0xa47198b785a0,0x12f8a1cd18880,0x1e9121d1011a3],[]),
(0x8c31e0047800624930450983170e01b286,[0x14d4ae220390c,0x1eb105c6415a0,0x10448c5183d40,0x18f29867081cd,0x20e61d66500a3,0x834460a79d20,0x1888242b53403,0x14f891c740062,0x12f44422191a0],[]),
(0x83c0b800017bc30c301186023305fe00c0,[0x211308a470061,0x641416932820,0x22922c0c13c61,0x20d7002229cc8,0x1e8531672b520,0x222422603869],[]),
(0x79800fef3019e007c0f80e0767ce00000,[0x4309627780c4,0x12852d8d28204,0x16d6293038106,0xa431c625802a,0xe6290410286b,0x1306200e5bdaa,0x432840f33887,0x12a42dac28204,0x18d540e04c568,0x185510e648568],[]),
(0x80f08e00c064f010c398180050a0a5168d,[0x14f4a166388a0,0x230639a120062,0x1c8808a663c04,0x686c1272140c,0x1ae6460310480,0x2257ac0e48c2a,0x12579d6130c08],[]),
(0x8f00a06006630f3030419808fcc6018cc0,[0x41242285b860,0xc57b58a89d20,0xe9500a6831ae,0x2302202203867,0xcb2b12a181e4,0x230220021b827,0x1b0700223a12a],[]),
(0x8330b8000663c30c304198083c0601bfc0,[0x22242284b860,0x2112202203867,0x838898b42401,0x230411c218027,0x20f480a613941],[]),
(0x902cc0064c81a41642160072c0358fcc00,[0x12a89cab64100,0x1ec1362a71c20,0x640bca06ac4e,0x18b4422702545,0x1ae180cf11c81,0xa75c2290310a,0x830b4a07404f,0x1cb325e0244e3,0x12d341c0230e3],[]),
(0x8c30a380107b33303101a07c030061bfc0,[0x891c588080e2,0x648a54238028,0x1e83b566480b1,0x1076192f5b405,0x1491448371c2d,0x4a0c6047006d,0x149889cd20023,0x1603315040ca7,0x1e8331a75a4a0],[]),
(0x80f08e00c064f010c3111820c0b18526c6,[0x130195ac020e6,0x26788e874140,0x12151e2d7b008,0x1cd0c22410d80,0x14f4ad06008b1,0x2116b04403823,0x12651d6500de8,0x1cd8046c244e2],[]),
(0x801b8e00c604c0d0638c04e44242f1e020,[0xc513e0353820,0x1e72b92b1c480,0xa821d498016e,0x2303206e69d80,0x1ed128664c420,0x68639a730230,0x1ca5bd0021a25],[]),
(0x80f08e00c04cf010c3111820c0b18532c6,[0x1e62a16a00927,0x1820b5c444600,0x209395ac30068,0x1ea4ad06008b1,0xcf2ad0a70920,0x20a419a238025,0x23635c404227],[]),
(0x83188806c604c0d0e20de08c0a037a0c26,[0xea4b48260030,0xaf22d2270026,0x2257ac66081c2,0xc980c8a63ca0,0x211639a730103,0x1881c60e69cc0,0xa72002272570,0x222a56401dea,0xef209c04c561],[]),
(0x83038830c604c6108e0de08c0a0291e026,[0x412296f018a9,0x22321eb811c0,0x417ad253008e,0x686460e01ccd,0x2291b5e561007,0x20f1192a00c2e],[]),
(0x83188806c604c0d0e20de08c0a029c0c26,[0x8f1296549820,0xe68a06c041cb,0x412a56051de4,0x20f30c8a724a0,0x413a120591b1,0x70c52d58c48,0x68730103b4d1,0x8f59406129c1,0x1f050c85038c9],[]),
(0xb3008058381a30f08d861a0d0a019640de,[0x2301310759420,0x224460c02ce6,0x8e1b56a78125,0x64725ed580aa,0x18811cd183c20,0x22c118e803c2b,0x1cd215490406f,0x413c22c02d09,0xa68bd644386c,0x1878a005141e1,0xe02a130789ac,0x2303b0022ad01],[]),
(0xb130858021e203f8307820703c01e78cc0,[0x64646025802a,0xa673548800e9,0x901a566100a1,0x830b0b08ad22,0x6432d30530a0,0xc53adae54103,0x1238102230185,0x1073380d53cab,0x1822262103c70],[]),
(0x83188806862481d0e20be00c0a437c0c20,[0x222296548de0,0xb15bc6270026,0x16c718f12010f,0x1ca2c1e433120,0x411c4ab3bc0d,0x23061cc868dc0,0x2289de01a56d,0x183434d03a811],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_21 : List (ℕ × List ℕ × List ℕ) := [
(0x83c08806816441d30247e0034286160ec0,[0x412450b03c6d,0x480ad27181e4,0x1a82286102450,0x12a389800b5e8,0x11122c4173c60,0x1c93c1ea2a180,0x2277ad85101c1],[]),
(0x80c68e00814cc15303c081c30286149b81,[0x1c38218723c40,0x1e7489681b940,0x124504438a1a0,0x20f3b86202185,0x224112a83460,0x1e74ac4803945,0x211610a6705a0,0xa0744ef5a586,0x10d1912a00830],[]),
(0x83038838c60487108e07e00c0b01f1b0c0,[0x14b788a408066,0x8b1bcf1100a1,0x1e2225610386a,0xe64460e58185,0xec6a1302b811,0x14e8192203c2c,0xf12b56360088,0x16a204af11860],[]),
(0xb00c81e03860b03d005e10630b00018cde,[0x8359e0a30125,0x1683994428071,0x8b48c0e3960a,0xc829da478071,0x16831c83028b1],[]),
(0x83c0883081348e13025c60005260b305a9,[0xe9741ec02828,0xa47a968018e9,0xae0ad2f020f1,0x14e8218703d22,0x1890c1e76a9c0,0x90521a2480c7,0x16c0b80338a2f,0x10d5120648045,0x16a2144678107],[]),
(0xb00c81e03860b0dd007e10630b00000cde,[0x83321676a8a0,0x2243ad06480aa,0x16448c0e39a0a,0x414b0f183d40],[]),
(0xb05081183b00a0fc00761260c8c001cf1e,[0xe62356e44060,0xb16082a7a120,0x211530cb08122,0x1303b94b030c5,0x22644aa0212f,0x169329d08b0e0,0x10e21ded31403,0x2a2892c04608,0x2255040c13d28],[]),
(0xb01481c038c0a0fc007c10e44e00019cf8,[0x12d80c85081c2,0x4c484111bd50,0x1891422a02c23,0xa43356e440e0,0x10e6986f280e4,0x2115308b10121,0xed321c578c80,0x22e580c763c89,0xed3390500c8f,0x11890f645a9],[]),
(0xc04333003c61531832260607030e000cde,[0x415392c03510,0x1881354e04429,0x1816b9222a90f,0x2093ac221a804,0x18e6be25080c2,0x1b07b8e228026,0x12b5206410221,0xec6bd2230025,0xea5a60220023],[]),
(0x82d08818811c8b1342566000333071831e,[0xce12e0502031,0x151235e903066,0x16a410a7181e6,0x20f624aa020ee,0x1883a9c92c1e0,0x12b791c718111,0x1ca2c1e762501],[]),
(0xb01890421e03c028846314a062631c01a9,[0x1614c4ac3bd40,0x4982d07045a4,0x22e198e80044f,0xc95048588188,0xc7445c30082a,0x16e6c1e401447,0x1e81ba2668440],[]),
(0x90430f00f01d10c630a60184c30e003fc0,[0x18a5b50228026,0x107489e458061,0x2221d0982c60,0x83424110bdc2,0x1895204188d6e,0x6411d0983c20,0x16e8a8cc480a8],[]),
(0x801ec0426600f18a9982c4c183823c0009,[0x18f219ae044a2,0x283c46a0192b,0x2256858e0196f,0x1624408c49407,0x411a8af49807,0x812bd6e301a3,0x12653d0018a21],[]),
(0xbc0080701e0030c28d8c468032729a00f8,[0xe64458250024,0x1f062c6d101c1,0x1e61c5c509002,0x2044b5077014b,0x14b49dcd04088,0x83329e58b5c0,0x903a58b439aa,0x1ea30c857362c,0x14b6c0893a1c0],[]),
(0xe0c030063061431b328600703c06183fc0,[0x4809d8f181c4,0x1c97b606080a2,0xe41a16a10201,0x12c8b44133c05,0x1495c60430065,0x414c5ed1b004,0x1d16354609402,0x1cf6350130045],[]),
(0xb0608b00036203f070f04066c0f381c0c0,[0x222422c02866,0x211608a450061,0x510b10f18144,0x20b291c761803,0x12873566500ef,0x1f0500222b58e,0x1054ba2f02967,0x16a7c5c9620a1],[]),
(0xb30088301e0029b3011c04c052623c05a9,[0x1277416c52020,0x21140d8700446,0x812bd2e03571,0x1ea21446701ab,0x1e972da50102c,0xe4401698b942,0x20f68dc113006],[]),
(0x830c89c0809cb810322e6001383381cc1e,[0xac139b08a420,0xcf3ad4440071,0x1ab8a0a238026,0xee215eb4c460,0x1ed430e60262a,0xac835c204429,0x837ad27714c0,0x16c8a1c278026],[]),
(0xbc0080461e203502e183c4e183807180f8,[0x123545a240027,0x6e1292d34020,0x12a1362371c20,0xc95091170061,0xc7445851808a,0xee5c1a92280c,0x1a88258b180ea,0x6e534c248030,0x1c78348c4816a],[]),
(0xf80000e60c605318c23801e4f33e603300,[0x4131dcf034b1,0x4129dcf1b4d1,0x22c181280a882,0xee13ca66ac20,0x22e3016a120a1,0x8311d8d8a420,0x1cc03d1013541,0x22d38c090a082,0x8828895c58e],[]),
(0xb18088600a6203f130d84078c03801bfc0,[0x2306114238023,0xc55bd288b5c0,0x20b21d0963860,0x20f1290d0382c,0x641422c01c28],[]),
(0xc0f01e6079bc0fc0c781e0cccc0003300,[0xe829a2e081a2,0xb1312a24023,0xc53a1d1081a2,0x64080e86384b,0x1a83b8d1200a3,0x1601b0417a890,0x10531dae08e22,0x10d71cc518624,0x20309493b0a8,0xe01a0226988e,0x2241c832ad86],[0x88c473148b5250d63dc104000800cf]),
(0xb030898009e203f430784073c031e78cc0,[0x2306092450061,0x1c83b566780aa,0x12b41a20710e5,0x170499842806e,0xe873566500af,0x10e3b526500af,0x64646024802b,0x22831aa1bc04,0x22c100647ac2a,0x640c22c2a446,0x2250191691f0,0x41041ea1b1a4],[]),
(0xb0c08e0006c00fb0615084c1e350d28009,[0x20b2a1870b880,0x10221cd0034a9,0x20f1b5800b846,0x1215bd0e03551,0x62819846c4a0,0x162644e4024af,0x2770110515ab,0x10c59c0e24125],[]),
(0x824c8960c01cac11321e60003c31980cde,[0x16a79106180a7,0x12b799c488065,0x10e11e2b63c20,0x1e432563538a0,0x418a1cb61c0d,0x14919a002b48f,0x22a4198d2a40f,0x1278394403c6c,0xa62256f0446a],[]),
(0xb0118e0006c029b3011c04cc6a501081a9,[0x295bcae63540,0x10364222098e0,0x20f1b58033841,0x1b1309447a403,0xcc1a1f180041],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_22 : List (ℕ × List ℕ × List ℕ) := [
(0xe60000e68c661318c0c1b074330e00331e,[0xc57b98a08162,0xe20c5e6480ad,0x644422d0312a,0x12d220f180460,0x648a58d440e0,0xcf5940e60947,0x223c5e6480ad,0x643b12d5c220,0x16c53c8329e06,0xa613e270302e],[]),
(0xe6000398819e4c1b000781f0c03679b300,[0xe8225cf02c71,0x10f3a5c45806c,0x4d0c606180a4,0x1077b98a20163,0xa61422d53020,0xe85bc0e61149,0xd02a9a25802c,0xa68356c0a402,0x3890223b9a8,0xe84be245806c,0x220134642a426],[]),
(0xe600003e8f06441830318c6530f3e67000,[0x1e41b8a25002b,0x64115cf02c31,0x1cc5a883801e8,0xed3460810121,0x1093422d030ea,0x412c5e468067,0x18b53d2019604,0x14b73d1023003,0x1a7898a240029,0x223c5c0690c5,0x6523e216344b,0x6413e2573020,0xe66a04083a29,0x18e53d1018164,0x76984143a30],[]),
(0xbc0080781e0030c2cc8e458132319e001e,[0x1ea219ae03071,0x171114e87a420,0x145224d172060,0x16a3b1300390d,0xac589cf41801,0x126545c401468,0x16a8258d038e8,0x22e315430248f],[]),
(0xf8000d8009e04cdc328186033c079e001e,[0xe87b54c101c1,0x2062a5a220023,0x10712daf8b820,0x644c606500ab,0x1e871c0b6854c,0x1268142224403,0x64502297196c,0x4188125440c7],[]),
(0xbc0080781e0014c28c8e4581323396001e,[0x1ea219ae03071,0x171115070242f,0x10d49dcb53200,0x166789cc0a005,0xee82d4c03509,0xe6889480b005,0xcd7918e1a805],[]),
(0xe0c00e18219e0c1f020780033331e7b300,[0x12a43d6e010ec,0x413357100cb0,0xe85398f5c120,0x83145cb0242d,0x6453a2b78920,0x22590d173403,0x12a72de81b0e4,0xc58304d44407],[]),
(0xe0300398281f8007c087999cc00061bfc0,[0x41225b172c60,0xe833d2e610a0,0x833ba2178928,0xe8225ee01471,0x6443a29784e0,0xc54398f040e9,0x4d8856a24003,0x226c60a20163,0x14b8304d34405,0x64720497c407,0x1e6614103b948,0xa663d28838ea],[]),
(0xe60000e68a661318c0c1b074330e00331e,[0x1b121d090086c,0x834c60d3b100,0x3111d0d28d26,0x836c60862927,0x834422d53120,0x1074c422215a3,0x4189d09339a5,0xc57b98a08162,0x2289d09301a5,0x22d4258409c62,0x418a4c5438ed,0x1a9220f180460,0x22280f1734cf,0x20708c54c5e8],[]),
(0xb1809c020cc01560e0230bc7846c201809,[0x1e95b82a03586,0x4321d108b4a0,0x66395e120230,0x882c18913803,0x1e9728cc68560,0x1e18ac6a63406,0x81298674822c,0xae220c904182,0x14b6a5e173008],[]),
(0xb0308380618381a41460303f0080c49a71,[0x4b1955003587,0x16f8a8e223460,0x14c1c22b01041,0xec2ad2234460,0x274bcce88103,0x221a92f64410,0x1c83352723ca0,0xa43359072968,0x4531b089961],[]),
(0x98c0cc0009e04cdc328186033c079e001e,[0x10f3b5627002c,0xd02a58410061,0x2112984120123,0x10f71c0d5098b,0x2241a5cb30145,0x1912014e33c65,0xe813e0d5b020,0xe81356f03830,0xc58a44124003,0x10d79c0c141c1,0x1ca7ad8788d00],[]),
(0xb04c8260606380e40c582813c809980cde,[0x1a9711e6180a7,0x418b10a4c160,0x1f03a9cd12001,0x41429708b00f,0x2251e2f8240c],[]),
(0xb00382386019a42540462190f80c07fc00,[0x10e692021802f,0x83134a803c2e,0x227518ac0256f,0xf1614ca4bd60,0x18f498a702a2e],[]),
(0xb030838061a380ec1060310a8030658ee6,[0x16a6422218025,0xc53b46e0410b,0x144131f182420,0x8743cce8a5a0,0xa35a8cc3a600,0x10e3352723ca0,0x12d3b906010af,0x2301316a20c20,0x1871a56a28226,0x14d580222be07],[]),
(0x9e00c0600e6070c730e1a793300618001e,[0x2220a5e6380a8,0x824c608300e5,0xce2b2246806f,0x220324221a0a4,0x644c5863b8a8,0x2083a56220023,0xae618837c40d,0x23042441214e3,0x228a5e6400a7],[0x8c1ee6b16a49cc520c4102002160c0]),
(0xb03083806183832c0840b04a10d185b2c4,[0x2c5c22400866,0x14120c4f8022b,0x1eb1c5a13808a,0x18f544023a483,0x4d70600790c8,0x1eb88ce023541],[]),
(0x798ccc000f807d9e33c00e0767ce00000,[0x4309e0530091,0xa3adee224c5,0x5108d8d38206,0xc7214625802a,0x4130dd12b0e4,0x620c1ac28224,0x23308a4640f1,0x2288d90391a6],[]),
(0xb03083806183832c0c60306f00c181968c,[0x2450c508818f,0x12f145c801c2a,0x454982e0410c,0x851b58b01a07,0x2076986b70085,0x1ec5049100869,0x2076986b010ae,0x2214bd8a40c40,0x66594903b1a0,0x1e53810e1852d,0xa27260143006,0x477a48041a2e],[]),
(0xb03083806183832c0c60206f00c0a5168c,[0x245087078191,0xcd42dc5240e0,0xee2a5a80bcc0,0x16160c1181d45,0x10e325a703ca2,0x1432460c78560,0x8c5c22a30860,0x1a53adc61c100,0x628902a041ec,0x2224a90f61001],[]),
(0xbc008380606087043d18207c0301f1b0c0,[0x641322901c30,0x1f0329c22802d,0x838a8e512c01,0xc743d6d895c0,0xeb601a8215c3,0x22541e61b804,0x1ec025a811dc1],[]),
(0x8f80c030433c01e7800c0ce671f3ec6000,[0x430c607280cd,0x14b73d8928104,0xcc81c4340029,0x16f539a548088,0x61889a538086,0x1d0430e65852a,0x1cb53d8920105,0x223089a538086],[]),
(0x89c0c018099c80e4c107a1fc000679b300,[0x64439af4c4e0,0x1420c5a430065,0x223422a4b4a0,0x1076be0b1b004,0x21150966080ad,0x836bc4a38228],[]),
(0x1e18033f00f9e0061cc38ce6760c0c6000,[0x620b92588087,0x432a5c144480,0x222a1c34c48a,0x5108cc7481c8,0x620b8e620225,0x4120d8e498a8,0x20063ce65c5aa,0xc7839ed88181],[]),
(0x81f0780186608cccc107e18c003061b300,[0x50504c5181e4,0x1093c1c428066,0x1e62892a58201,0x412460a03c6d,0x169430c573ce0,0xa64a1ec82c07,0xa6432095bce0],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_23 : List (ℕ × List ℕ × List ℕ) := [
(0xb03083806181036c0860b04e10d18532c4,[0x2e699e8808e0,0x2302302b50062,0x14120c4f58230,0x14c2c12e1880b,0xa16ad07800c3,0x22d09c8b4006f,0x18f545c920043,0x2c22c4081a23,0x1eb08c043a9b1,0x1d14bd8238148,0x22d0bd6341c80,0x1a72986b4040e],[]),
(0xbc00838061808a84f106213c00278584c6,[0x223325443bca0,0xca1c224588a0,0x27425ae8818f,0x2302182218145,0x1f00a9c020da2,0x18f404ee13520,0x12b638d040ca7,0x1c65b065824e0],[]),
(0xb0308380618b832c0c60304f00c025328e,[0x1872ad21044c3,0x4b628d020031,0x10e325a703ca2,0x432290f60230,0xf05b4251b8c0,0xe24a026881cf,0x662ad0d600f0,0xe803cae8a5a3,0x18a5c22408860],[]),
(0xb00382386019342c40462188fe0007fc00,[0x41221cd2c060,0x83138a903c2d,0x18f545c02a4c7,0xca61dc08be0b],[]),
(0xb0308380618b806c0c60304f00c185328e,[0x1620c22c01146,0xec2ad211c4c0,0x1c8325a713ca0,0x4742411305ee,0x1cb68cc501e04,0x209608a653820,0x2253846b4b008,0x2112316a00462,0x1c72b5281bcc0],[]),
(0xbc00820e6600a907510c2310320071e0f8,[0x22c1a4c240027,0x1eb134660282e,0x226346673d60,0xa83c60418149,0x12a89065020ef],[]),
(0xb801838061808a84f10621b810279580c4,[0xa11c12673080,0x161609cd02206,0x712a9243bcc0,0x1c26a20c7ac20,0xcf20c5148141,0xe68940b1b149,0x2773d881b520,0x1834b8c12c007],[]),
(0xbc0082c06060a3043d482276080067cf00,[0x222422a61460,0xaf145c951c20,0x83145890980a,0x648090a0c40c,0x832e246a867,0x1ca800255bc4d,0x1ec4b8070b4c2],[]),
(0xb01882c064c3a02e003028854030e19cf8,[0x163131b001431,0x885a8ac32600,0xae2352780cc0,0x663ba2f2812d,0xc33a5ae895e8,0x143131f182420,0x6e7b52709402,0x1a929cce03c83,0x41041ee58daa],[]),
(0xb804838060c086c46d11a0f44202f1e020,[0xaf1446901c2a,0x642a6023802c,0x23022822018ab,0xee431e968c0b,0x143809a62bc01,0x8f8a54238028,0xc773d68045a3,0xf0031cd2ac64],[]),
(0xb8108380606083c43d11a2750203f1f000,[0x64144a901c2a,0x641422a2ac20,0x211510c258023,0x1272b1ee1a004,0x16f3362801d4e,0x225440f1a4c4,0x12b3b22470c08,0x2075b00e215a3,0x2111a8410188b],[]),
(0xb06082186703a02e000e2185c13261cc1e,[0x1ae2be0220023,0x21112d8a2a020,0x832bcee8a5a0,0x1c7218ad4c060,0x415460b79580,0x2020adcd600aa,0xe41b909280cd,0x2264256c20143,0x2264256a18184],[]),
(0xac04838060c086c45d11a0744202f1e020,[0x7113ca901c26,0x6a3097079401,0xf062c03238ad,0x459d4d64505,0xf05b00e23465],[]),
(0xa8108380606083c47d11a27d0201f1f000,[0x831162981c20,0x1253b1ee20103,0x641460a4ac20,0x1272a0837458f,0x16561e0470068,0x16f434068a9c7],[]),
(0xe0701c188c1e6018c021b07430c9803fc0,[0x226c60818124,0x1cc5a864301e5,0x1641be2c3814e,0xc57ae0e600ea,0xc57ae07625ca,0x4d4841181107,0x1a24840788e08],[]),
(0xb01c82c06463a02e00302c05c13261cc1e,[0x450c1ee581ac,0x20b231a540460,0x646c0e65a1c5,0x87198ad401c9,0x643b90668125,0x1620c22a68185,0xee218ad03c69,0x226c1e02a9cb,0x832c0ee625ab,0x8568c103b16e,0x20b1b1a550888],[]),
(0xb01c82c06463a02e00302a05c03261cc1e,[0x1cd2c1e218024,0x64494ce634e0,0x1658358410061,0x643352e014eb,0xa3710303b1a9,0x18e2c12408062,0x1c7494c47b460,0x169321511b004,0xcc581111a544],[]),
(0xb014838061c380ec8060288d8030f01cf8,[0x18a1422b19820,0x8829cc96c5c0,0x21162c4a20026,0x1a9715e3400e4,0xe8225ae8bca0,0x2237892a0b007,0xf068c85081c2,0x1c74352578c80,0xa43410e5b40c,0x4a604111bd70,0x4150d707b580],[]),
(0xb01c8380616380ec80602a05c032704c1e,[0x642a5a7621c0,0x8343527595c0,0x1c42b52782060,0x208599a353880,0x1c74a0a30348f,0x130618a453860,0x18d2c0411ac04,0x1883257118144,0x1056b8677a480,0x62260c4286e],[]),
(0xe0700718e01c80c531c676040038603fc0,[0x16260411391b0,0xa643da04c14e,0x128229cf89860,0xc57a607501c8,0x64545e910101,0x1ca7a06430125,0x1ac8002234565,0x1ee31d0980ca0],[]),
(0x8f006067f800330330619863c3c618001e,[0xa68bdc218024,0x1c62b6226002b,0x225798411b9a4,0x1ae314416262b,0xb1118ef68c2e,0x1509ae3c528,0x223440f720ad,0x149101ae43027,0x16c281ae228c3],[0x8c1cd62d452250730c4103c0054033]),
(0x84707007f0001c0630a63074330e00331e,[0x10e8a58220023,0x418a1ac795c9,0x1e84c60408062,0xa611d8d7ac20,0x834c2283a9e0,0x14263511281c6,0x83729285c220,0x644c608729e0,0x22e4258123443],[]),
(0xf810041e2f01e0118f01818600f2664300,[0x14e789a408065,0x41544ab19c04,0x64119ee8b020,0x6453d0d13001,0xe309840bc67,0x14e13c0523423,0x20128eb244af],[]),
(0xbc00838061808f0cc006e04c10d7950485,[0x23234ab79e00,0x2c3adcd2c100,0x1ec488e8535c0,0x61215ab89e00,0x453280c22611,0x1a83b80c0896f,0x18172c10395a8,0xd7082f8110c,0x163215a131e00],[]),
(0xbc00838061808d8cc103612c0064b48271,[0xc32c22a0044b,0x18f690ee0a500,0x18f4a02e03487,0x209610a672801,0x14314606784a0,0x20f684432280e,0x695440f31c25],[]),
(0xbc0083806180074cc106604c10d7950485,[0x16c385cd04105,0x8382d46080ad,0x18f43522381c1,0x61234ab79e00,0x1462c60448860,0x1a582c2301c8c,0x2e6a20b3818f,0x230310a300542,0x28bcca4b888],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_24 : List (ℕ × List ℕ × List ℕ) := [
(0xf840071821998c103f0630043338783300,[0x871b9624802f,0xef7260d20183,0x644ba2078907,0x1620c606180a4,0x8371d0f10121,0x50604a672c07,0xe87b9ac20123,0x110aca622843,0x1ee4258d19c04,0x2259cd023003],[]),
(0x84707006f1806c0630a63074300800331e,[0x10728a090bcc0,0x412b50c3c4c0,0x41321ac4c4a0],[]),
(0x841c7006f0601b0780a80c6530f3e04000,[0x222b5ee24403,0x831158d3ac20,0x41230ad33860,0x225138ef0242d,0xa619c2283c89,0x1455806473609],[]),
(0xbc00838261800f4cc106604c10c7950085,[0x18f425a2381c1,0x1441c606788a0,0x1462c60448860,0xad58d8780024,0x162634d04100e,0x10e6b1e23a40b],[]),
(0xf80401c638c126046c4d88ee3e008c5020,[0x228a12538086,0x223986e881e8,0x1e371e0d08182,0x6e640ef505a9,0x460a1cf200f1,0x2231c917810e,0x18e6bd5038066,0x22890e64bd05,0xa44c60b08142,0x1cf68cc780980,0x22445e7280c4,0x48098a43822f,0x12a042247156c],[]),
(0xbc01838061808d8cc103610c0064b48271,[0xd02ad430044c,0x12d731e720101,0x20312d46684a0,0xcf5442918082,0x1e588928180ea,0x1cd0916c7a200,0x1e5389311a900,0xc31297088405],[]),
(0xb404838061808cccc103e10c0076760318,[0x20110ca66ad40,0xe443d916812e,0x412ad5038cc0,0x8b8306e321a0,0x221a970794c0,0x1ec710e84c5a0],[]),
(0xbc01838061808f0cc106604c00c2b5048d,[0x1a558d8101e04,0x1ec725a8088e0,0x4b6220d011c6,0x124899e82804a,0x20f0354370482,0xb032d430048c,0x4743d8e8b520,0x692a8e133c11,0x12d73d8238101,0x1ae5850763c10,0xc41c22a588a0],[]),
(0xbc01838061888d8cc103610c0066b48231,[0x4180cc56ad40,0xa43260102991,0x6c2ac30034c7,0x12d710e8031e1,0xb032d430804c,0x1a9731e720101,0x20312d45684c0,0x1300b146700a4,0x1232a8e00be26,0x662c22a0804b],[]),
(0xb401838061808f0cc106e04c00d7950485,[0x61234ab79e00,0x205598240286c,0x1ec488e873620,0x1e51a8e08a424,0x1ec408ee8a5a0,0x211518022b083,0x648040a5bcad,0x1c83b52c0880b,0x1eb09c83701a8,0x43201516bcd0],[]),
(0xbc0482066600bc0f011861003300660f1e,[0x1063c22a590a0,0x1a9731e218024,0x6d711700198f,0x1103ad4660ca0,0xd02ad4800ced,0x1e88a80930c85,0xef8952250406],[]),
(0xbc0080e07800614930460943162e00b28d,[0x16980da10150a,0x1ab0a4cc400b0,0x1e98a0a123460,0x1ea11d1100c8e,0x1c13358b040af,0x695854804605,0x45718076c58f,0x23ba2463d46],[]),
(0xbc0080e07800614930460943170c40b28d,[0x2094054b6b060,0x14f21d0370222,0xa231dae8bd80,0x2112246800542,0x1250ae286806c,0x1706b10972820,0x1c12b56c7c0c0,0x4b639303b546],[]),
(0xe81001d8381920c47c478b8ece0201cc00,[0x838a12230027,0x414957020143,0xef239062b460,0x14912cb08b020,0x64398ae881e8,0x881c5e6100e1,0x881c5e7100c1,0x49504058920b,0x643ba207a4c5,0x8341c413162f,0x833a0a0889e6,0x418a40b24143],[]),
(0xbc0080e07808c24930460943062c6032c6,[0x23524f158090,0x13042c8a0046d,0x162640cd505c0,0x1071c5cf200aa,0x12e596036010d,0xa233d8e89da0,0x1a7608a60bdc0,0x7145812194f,0x2056b92b40d80,0x14d0c12b02182],[]),
(0xbc0180e07800e3093046094304386036c4,[0x10c5a4cd500b0,0x12182c836014d,0xed73d86008a1,0x1ea1c42740880,0x26731e259da0,0x12f445a5180c4,0x66894087ad27,0x1ea2442718048,0x16d325cc040a8],[]),
(0xbc0080e27800e14930460943062e00328d,[0xa81a5e15b620,0x62229f1020f0,0x18f334e2081c5,0xc56382d3bd60,0x4579dae8b006,0x18d0392b140a6],[]),
(0xac0180e07808e30934460943062c6032c4,[0x12a5850361200,0x1a3425f1580b0,0xf00a9c220183,0x12a4116388600,0x1a182c4c019c9,0x4533d8e8b4e0,0xf0088647014c,0x14448c0189e08],[]),
(0xb40180e07800e30930468943051c403685,[0x6a424308ac80,0x1441c22908900,0x18f3144e8b4e0,0x1ac71a022a40b,0x61410af81c0a,0x1105852a69060,0x622460a78127,0xe81c42a2808f,0x8a820491c401],[]),
(0xb40180e07800e30930468943170c40b285,[0x128805436ac80,0x18f39446035d1,0x68205507ad20,0x2095a8230110c,0x18f708a63c5a0,0x18f314476c5c0,0x10b80da151520,0x209029ac22c48],[]),
(0xb40180e07800e30930468943162e00b285,[0x16d2b02e4c0c0,0x103091707a920,0x18f708a63c5a0,0x13052c830050c,0x1ec31dae01451,0x230428021b089,0x2c6b93028166,0x4573d86045a7],[]),
(0xac0180e07800e30934460943051c403685,[0x22119d0f510a0,0x1104ac8a68460,0x1a17160b0218f,0xf00a9cc20803,0x1a73144e031f1,0x20a2242802c62,0x1071c4242bd49,0x4533a2d381ec],[]),
(0xbc0080e07800e189184289c2851d001789,[0x10c4a9ab11600,0x18f33844680e5,0x5178cc4424e0,0x2c7160b029a7,0x16d2b90164006,0xe914584500c3,0x206634445812e,0xe9145861948a,0x604c22820542,0xd06b10970964],[]),
(0xbc0080b07800e18918430ca2158c2061a9,[0x1a70b1e5011c6,0x494422359940,0x1ea21d1100ca2,0x1ec2b4ee09880,0xe823d5100ca2,0x2096354b32001,0x21118829500c8,0x812bd8e8b4e8],[]),
(0xbc008380606083cc7111e60c0031f830c0,[0x230508a430061,0x41829a623c03,0x1302806473146,0x4121d5103c6b,0x64128f182420],[]),
(0xbc008380606083cc7111e60c003391b0c0,[0x222422a0186b,0x1e48a8e9080a2,0x20f3002273545,0x1e8880c13b449,0xc77a0a96c5c1,0x77a5a82b1d1],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_25 : List (ℕ × List ℕ × List ℕ) := [
(0xbc0080e07800624930460942370c40b2c6,[0x2d4ac4c01a08,0x12e8306a1016d,0x1300b10b129a0,0x10e1960b7b540,0x4531dae8bd80,0x1e98a0411b480,0x1095c0030914d,0x1ea394910206e],[]),
(0xbc0080e27800e149184309c2870d001b89,[0x1ea8a0e510023,0x1a73148c081cf,0x1255218b8b420,0x1ec334e5005c4,0x1e7345c028881,0x714882a21d00,0x14d624ab82020,0xce6948f61c0b,0xc56382d3bd60],[]),
(0xbc00838061800accc106604810c79580c6,[0xad58d8e21e00,0x6951cd1780ae,0x4b0b090434c0,0x12d43d8e080e2,0x2227854441809,0x1d13bcaa40d20,0x6c5c0ee015a6,0x230310a310141],[]),
(0xbc0080e07808e30914450983062e20328d,[0x16c2b42e4c0c0,0x18150d6901607,0x2112292310500,0xa233d6d381d1,0x1271c58550024,0x43220ef50230,0x1aa82c8260109,0x211429231048b,0x4533a2f680eb,0x1225116803611],[]),
(0xbc00838060e083cc7111e40c0031f830c0,[0x230510c228023,0x41829a623c03,0x4121d515bc60,0x1302806473146],[]),
(0xbc0080e27800e14930450983062e00328d,[0x18f29da6005c3,0x43229f181d00,0x1054840d8bd63,0xaa624e15c460,0xed7b826130a0,0x122442245814d],[]),
(0xbc0080867820ec0950540e00b438e41ee0,[0x1cc10dab04027,0x1ae1118b7c020,0x12854226010ab,0x22c19d2510141,0x2272de4601a3,0x1845b4700b922,0x2304a88618105,0x1062c60979140,0x2095156c40066,0x130530c01b4ab,0x2304a06530144,0x2084996d50085],[]),
(0xbc0080b07800e189145088c3851b1019a9,[0x2091218a6ac60,0x121428cb18211,0x2d72de6820a0,0xa623d6e005b1,0x1c522de6605a0,0x221a0ef8022a,0x6a1460800527,0x1884896d1c08a,0x4b6a510228cc,0x2046b0cb03922,0x16e2998d04081,0x4b4b10a2020d],[]),
(0xb40480e07800e0c90c438962854d001ee0,[0x7111d0f51420,0x1a773d86190a0,0x10c4a9ab01611,0x88125e00b630,0x144124f103030,0x2051b54b73100,0x1ec310ae8b4e0,0x71408af09c0a,0x18d72c902a406,0x104489a00be11,0x1aa440ab0b069],[]),
(0xb40180e07800e30930468942370c40b2c4,[0x12f406240086d,0x10c4a9ab89600,0x1627302d024d0,0x685a83001125,0x1ec11da6895c0,0x257b46872c06,0x694422458141,0x68205507ad20,0x2114a84019188],[]),
(0xbc0480e07800e0c90c418960c689801fc0,[0xe88a9e230025,0x1ae1916c79a00,0x16c825cd51460,0x18f21dae014c3,0x1aa4a18581960,0x124800226c46c,0xc92a18b8a9a0,0x53354b7a18e],[]),
(0xb40480e07800e0c90c438962c68d020fc0,[0x8813e0303431,0x13040d426802b,0x85731e63c5a0,0x12a4456513001,0x1f0191026802e,0x1ec710a66c4e0,0x2304898009148,0x1ec390a673620,0x60821cd13d69],[]),
(0xb40480e07800e0c90c438962c6cd000fc0,[0x10413e0303431,0x6c7116d39a00,0xe813d5119420,0xa43b1e68b5c0,0x1884ae2a800ad,0xb05b10973540,0x209429ab13001,0xce234ef61460,0x1f020c0d0a1c2,0x1e7190a60c5c2,0x1a733d85181c4],[]),
(0xa40480e07800e0c91c438962868d001fc0,[0x10248e2103d50,0x1a7710af644c0,0x1ea11d1101423,0x18f31487045cd,0x14411e008b061,0x1f020da00a1c2,0x858b1e7038cd],[]),
(0xb80180e07800e309304509a1162e003685,[0x10a4c60458860,0x12f4062369480,0x18271a0b029a7,0x10778c510a880,0x22c028a930d67,0x1a77182c100af,0x2b6b1102812e,0x1a773d85104c0,0x1ea890c718048,0x4533a27581ed,0xb0625cb181a1],[]),
(0xb801808c7800ec09c0540e20e458c41b89,[0x16d1308e4c060,0x16f69062445c0,0x18f09da3009c5,0x18852430034ab,0x1621918d8a5c0,0xc50a0ef54410,0x1492c22862cc0,0x21152126010ab,0x6272ce02458d],[]),
(0xbc0081a0606007cc3111e40d0131f1f000,[0x2055898468061,0x412422a59860,0x22b2140712061,0x22d794c238408,0x230510c218029,0x1e68a90913801,0x20762d246806e,0xd5c10e11981,0x64888e50ac0a,0xe2284647c56d],[]),
(0xbc0080e07800e30924458982263e0032c6,[0xa233d6d881c7,0x61229f181d00,0x22111d04329e0,0x1ea38c2402225,0x1a773d8510cc0,0x2d72de2820c0,0x1635310903605,0x1420917088107,0x68225e053630,0x14d4c0ac4006b],[]),
(0xbc0080e07800e30924458982261e0132c6,[0x43425f18008d,0x23229f101d10,0x142805245c500,0x2d1391078166,0x1ea89d0428c20,0x1634c0ac501a8,0x2056354900d6e,0x2f145c641c04,0x6b4c0ac439aa,0x2114242450043,0x62225e883620,0x1a17080f820cb],[]),
(0xbc0080e07800614930418982370e01b28c,[0x69542280048c,0x1826b93001166,0x430c60979100,0x1eb6990270025,0x10c825435808d,0x1502310972c60,0xcd2ade17080c,0x81888683412f,0x1913808332545],[]),
(0xbc0080e07808e30924450982270c2132c6,[0x163435502b120,0x61524f160090,0x182705ab824c0,0x1424a0318008b,0x1aa8310b19520,0x1a17098b02606,0x1041c6090094f,0x4c5c0ce481a1,0x2501d6e8998a,0x235118988207,0x1015260b88984,0x894422a10460,0x2d5c0ce4804c],[]),
(0xbc0080e07808c14930450982270e21328d,[0x1aa0ad302a180,0x209629ab02023,0x2302246a10500,0x6b629302a020,0x12e8098b201a8,0x1c16160b329a7,0x2114254358482,0x14d60d702a121,0x1432460938500,0xc56b82c79d60],[]),
(0xbc0180e07800e30930450980343e0036c4,[0x182584ce01db0,0x16c325cd540a0,0x16f688a6081c8,0x432062f400f0,0x6b4b11000545,0x12788cc503144,0x49401ab89a04,0x1f00a1c2181a4],[]),
(0xb80180e07800e309304509a0362e0036c4,[0x1eb688a6445c0,0x12a1c22802c8c,0x14f88cc7400a4,0x2b8340e43049,0xed7182f60045,0x22c5140b1a4c7,0x20f0a1cd20043,0xa273d663c5a0,0x167300aa1458e,0x2112212a12c60,0x3123d2810067],[]),
(0xb06087006303072870c0700601c26e4c1e,[0x911a96c400af,0x648950f5814c,0x18f8a841200a3,0x224b62072de7,0x2241950a581ec,0xf00adcd1180c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_26 : List (ℕ × List ℕ × List ℕ) := [
(0xbc0080e27800e04930418982270e01328e,[0x1696c0280284c,0x1041c6090094f,0x4a4a00182e24,0x1ec71da6180a4,0x83524e084588,0x1c133d62281a7,0xa9029ab18591,0x14f3c4032a081],[]),
(0xc2601b0180c37829800c43180070e39df8,[0x430b9ea68211,0x10931d6f20185,0x1517002223065,0x430c60d581cc,0x16c43e2130c49,0x620b5918016e,0x1ec32d4240c27,0x20c7a84330027],[]),
(0xbc0080e27800614930418982370e01328c,[0x10c825436808b,0x1826b93031160,0x248bd2838c40,0x20a2310902c6e,0x1eb685c6408a0,0x181281ab1a4c7,0x1c13144d3bd60,0x1241c22860940],[]),
(0xbc0000e27808e14930450982270e01328d,[0x6b5310928600,0x1e9408646c600,0x1ea190a740230,0x305256c43403,0x1e033a27110ad,0x22c09d2a28066,0x884c22303d42,0x10c0a9ab1c0a9,0x1ec281cd3c0c3,0x22c0a8c5480e3,0x14f1c60828087],[]),
(0xbc0180e07800e30930450982251e01168d,[0x6b5311002425,0xd0125cd03164,0x1616c0ac429c0,0x14f19d0408225,0x26695cc79d60,0x1c56182d3bd60,0x1215c0aa40d8d,0x1e9411a219811,0x188524305b460,0xae684cc01d6f],[]),
(0xbc0180e07800e30930450982251a213685,[0x1ab49a020390c,0x1ae584c503d90,0x1218308a6806b,0x881c60978940,0x6b635492a201,0x18f2b8673002d,0x109228401ae30,0x4d41a0b7b920,0x143046082a487],[]),
(0xb80180e07800e309304509a2251e013685,[0x12562c6a3440d,0x1eb688a6045c8,0x640a0ef8440a,0x211491621810a,0x18f09dae018a3,0x16d825cc11808,0x1ea190a788028,0x1b112de649408,0x10448c408be0a],[]),
(0xbc00821c6600aa0f0118e1006310a69b81,[0x1c60957079da0,0x10132970880a4,0x1c41bd890804d,0x8509a2a6a1e0,0x624bd8e8b404,0x1674404c2b806,0x10f8a84930085,0xce2aded80827,0xce0957079daa,0x914bd0a11803],[]),
(0xb80180e07800e309304509a2370c2132c4,[0x12542c6a6b220,0x891c22800941,0x2579dae030c3,0x2b68986481d0,0x10a1c6092ac80,0x16f308ad021d1,0xa1331e700dcd,0x1282460a02c62,0xa26bd66045c8,0xf09c461c5c4,0x1ae11a0b7b001,0x6051d2460625],[]),
(0xb80180e07800e309304509a0370a213684,[0x1b142de649440,0x2a1b09028127,0x1ea89d0430065,0x26734e513d80,0xa662cea6c40e,0x12f2202013471,0x109542240086b,0x1e03c42430865,0x891c22808940],[]),
(0xb80180e07800e309304509a2361e0132c4,[0x1eb688a6445c0,0x18f384a6035c3,0x1825c0ce005a9,0x22c5140b19927,0x22123c0239903,0xb062c6a6812e,0x6b4a9b08b105,0x2114916250103,0x62220110a5f0],[]),
(0xb80180e07800e309304509a0351e013684,[0x1285460458860,0x4c8392d01961,0x31790a740062,0xc562cea6c40e,0x1616b91060045,0x1ec09da5199c0,0x16d125c683008,0x2112250a12c60],[]),
(0xac0180e07800e30934450982251e013685,[0x6b5311028520,0x1041c22900941,0x1ea3c423220a0,0x1ab140ce43009,0x12f8886468106,0x6b829ac41521,0x10c829ab19521,0x221190af400ea,0x10c82c6a68520,0x12f8a0c01b444,0x1ec29da6081c3],[]),
(0xac0180e07800e30934450982271e213285,[0x18532ce16a9c0,0x211411a250123,0x2c72ce5828c0,0x2213bd4430065,0x143224e083228,0x22129c6a3118f,0xa63bd8e03431,0x18b285ae540c0,0x6b628100a125,0x1091422468c0b],[]),
(0xa80180e07800e309344509a2261e0132c4,[0x1211c0880094c,0x4c82c2e4980d,0x1ec3142700dcd,0x43410018c1e9,0x455b62073d26,0x121828481808c],[]),
(0xbc0180e07800e30928450983063e0032c6,[0x1634b55002185,0x4c5840a31e0e,0x18f3942e034c3,0x2950d7043584,0x62220ef8022a,0x16f699012880e,0x1441c60800927],[]),
(0xb40180e07800e30928458983063e0032c6,[0xed73d8500cc1,0xe8129e488c20,0x1100ac8a6a440,0x1041c60a0092f,0x2114a9040086c,0x1eb33441021c5,0x18f398650362e,0x1815b94069e06,0x4d5840833e0e,0x1ea2087108107],[]),
(0xb40180e07800e30928458983162e00b286,[0x614b48803e05,0x1a272de1020d0,0x2114a9040086c,0x18f31da588dc0,0xad3058b025cf,0x62229e780228,0x2302286903102,0x4533a2f080eb,0x49411708a820],[]),
(0xb80480e07800e0c90c4588e2868a801ee0,[0x14f1446701428,0x16f2362671500,0x415422819120,0x2304096a08124,0x22311d2a0142f,0x1c56986f59c0c,0x16d71a0462005,0x22220f1029f0,0x1aa624cb1a0b0],[]),
(0xb801821c6600aa0f011861206300c71741,[0xa68ad4704102,0x221bd89011cd,0xe8829650c4c0,0x221a5af011cc,0xed838c50816c,0x31490e878143,0x224b8837b580,0xa7042285a8ce,0xc582d486c4e0],[]),
(0xb801821c6600aa0f011861206300c69b41,[0x16f69462045c6,0x16961c62445c0,0x126521e138091,0xe55c608128c0,0x4173d83011a9,0x18581dae00968],[]),
(0xb801821c6600aa0f011861206300c69781,[0x10e3b0b048560,0x8533d0a0062d,0xc98a84f38088,0xc75c608028a2,0x1616b0b0021c3,0x10f8a805204c9,0x1ec0b52370880,0x87424d160940,0xc582d470450d],[]),
(0x90e0c00e38c126046c4d88ee3e008c5020,[0x1238b8a25002c,0xcf3b9026002d,0x4f09e23401c6,0x12a8b08b74003,0x221b8a93922f,0x417b8b13a466,0x228a5ee29864,0x22970d6a11581,0x18e6bd4334407,0x1c379e226a42c,0x855a50088a0a,0x1ac3ba007a8c3,0xef1186e43020],[]),
(0x9700c098059920c23e478e0b3738003300,[0x1020c606180a4,0x837b96a38131,0x1ee21d2a03471,0x8f1b96938151,0x41320f1810a0,0xef72a246006d,0x837a620521cb,0x1497ad801c1a4],[]),
(0x9700c098059920c23e478e0b3f0001b300,[0x480c56428066,0x2244606200a3,0x1ea239693b460,0x834bc415456e,0x1cf21d2a8b460,0x647b96938551,0x6b490417a00a,0x95c1ea131a1,0x224120b8a403,0x14e3bc036248d],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_27 : List (ℕ × List ℕ × List ℕ) := [
(0x94c0c218119980c83f07a6100c0679b300,[0x10f3b9646806c,0x4a0c606200a3,0x648a5427002f,0x8373d474ad11,0xc92c5ae08182,0x22d325cc0bca2,0x10722dcf53460,0x835a9e714501],[]),
(0xac0480e07800e0c91c45896286cc800fc0,[0x14f11d1101423,0xa46c5cf41cc0,0x2111248853420,0x4120e27829e0,0x1a371a0b78184,0x1a733d85201d1,0x2055b109729a0,0x1e623a2d19407,0x857b4e603a28],[]),
(0x9700c098059920c13e478e0b3738003300,[0x1020c56428066,0x14e7a4e46806c,0x833c54f0a5c2,0x1070c4c51b844,0x1ee21d2a8b060,0xa689d027002c,0x647a620521cb,0xe81446433c25,0x41220f159460,0xc5600f1809cd,0x647b96988147],[]),
(0xcf006019818020c300599e08fcc001b300,[0x1a0088644ae26,0x20d2854902cc2,0x1af22c021a42c],[0x8c10f7358b52427314831000201503]),
(0xf0c7e00607833c33c6018033336183300,[0x2284488280e6,0x8838c504802a,0x20288468290e6,0x83105075a60c,0x1a07b8c54b22a,0x16c100a623823,0x1a06392a2bd66,0x500c488300e5,0xe440c4152e09,0x1cd580a654589,0x3511076092b,0x107200504c46a,0xe81401123c23,0xc50b6115bc4c],[0x8c1a943dc102d47314831300080c0f,0x5aa010250520c4c8bdc733401c0c17]),
(0x9438c180113909c31e63e00d8b801001f8,[0x620c568500e9,0xa45be0d3b008,0x430c22a3012b,0x430a4ca38211,0x1283c5637082f,0x8532d8d03e08,0x2219ccb49111,0x12889c627802e,0x2248db039951,0x2348a2752010,0x1cc0362923d45],[]),
(0xbc0080e07800628930428982370e01b28c,[0x10c12570029a4,0x1245422860860,0x16f0b5c5100c8,0x4e69a0c0816f,0x12f8a0021b481,0x1ab1303003926],[]),
(0xbc0080e0780060c930428982370e01b28c,[0x16d8058201928,0x2091310b229a0,0x1b1088a6401e9,0x853a9e303a2c,0x22e3bd4301486,0x12e829ab18184,0x8188c487c120,0x53398b3a9af],[]),
(0x9e18c30000f807c61cc38ce6760c0c6000,[0x430962920110,0x164515b040189,0x16a636057808e,0x854056a14123,0xa4424435002b,0x855312868570,0x624041129d24,0xa4424715082b],[]),
(0xbc02838261800f4cc106600c10c7950085,[0x12d73d8710500,0x10c59c4e025a1,0x1e588d2750024,0x10e608ed4bd60,0x871840b795b1],[]),
(0xb80180e078006289304609a2370c2132c4,[0x1241c22808940,0x12b12190029b1,0x1ac1057033920,0x1481c60902c85,0xa171867681ec,0x4a4ac918010c,0x2096b10b02841,0x4e6b1e68002b,0x101811a21bd2a],[]),
(0xb80480e0780042c90c4189e2c70d800fc0,[0x1c41b1e6834e0,0x2301254802c24,0x1aa4392b2b200,0x223208c7481e1,0xed33d8e00ca4,0x413c464525e0,0xed33d8e89464,0x127209908a861,0x1c41b4ef600d0,0x12e6c1681a80c,0x14d440ab0b1c9,0x1a7331ee00ca4,0x18882c0d5152e],[]),
(0xb80180e078006289304609a2361e0132c4,[0x12b121908a9a0,0x12e5160c1b560,0x1c269a0c0816f,0xa179da61b1c0,0x4a4c22802c8c,0x12b6b1102a840,0x8008c487c607,0x22c2812b38946],[]),
(0xb40180e07800628930468982361e0132c4,[0x12b6b11002845,0x17012189029a1,0xa17186f680eb,0x1c26859078166,0x205525cb03583,0x18f29811708ed,0x221790c019c48,0x14d825cb41583],[]),
(0xb00c838061808cccc105e18c0036958206,[0x415c2256a8c0,0x12d7a06e030e4,0x855412608062,0x418a965040cf,0xc58a9614c040,0x1a97206f610e0],[]),
(0xb009838061808d8cc107612c0062b70601,[0x1a682c820206c,0xa43287000449,0x62546057acc0,0x20f20dc1101aa,0x18f425ae884e0,0xc55c60362840,0xa41a80682441,0x1c76b1e14240b,0xc1541202b083,0xc28ad43040a8],[]),
(0xb821838060c0878c6103642c0062bc1809,[0x4382d456c480,0xe6731ed48500,0x858296234460,0x435c6053a880,0xc76850c025cf,0xe66b90f0a40c,0x812a98604123,0x5120d0b51c05],[]),
(0xb8308380606083cc3101e60c0032760f00,[0x415c2246a860,0x64546024ac20,0x1a92bd87321c0,0x12d720af61cc0,0x2076aca17004c,0x76bd68145c5],[]),
(0xb803838061808f0cc106606c00c4b500cc,[0xc55c2230288c,0x1ec125ae41c20,0xe488d0b7b4a0,0x1ec7050d488e0,0x1f06886472801,0x1ec3a5a1889c8,0x68890eb034af,0x18f0a5a23a1c0,0xe243d8e885a9],[]),
(0x8330b8001863cc03c066106c083001b31e,[0x227b1cd28226,0xa61418a02428,0x1a722dd14bc60,0x1703a4c51a804,0x41341e8538a0,0x227a1b1281c6],[]),
(0xb803838061808f0cc106606c00c2b5048c,[0x835c2256a8c0,0x1053458959c04,0x12d708ec0050f,0x209604c572802,0x1e51c42752404,0x287b527031c2,0x18f3a5a1409d1,0x18f7352202027,0x9130d0053d65,0xcd811825a003,0x1ec725a202027,0x477850d4b1ca,0xe27050d4818f],[]),
(0x83c0b8000782e04c301e056302218580c6,[0x8e1c606788a0,0xcb69e2e40ca0,0x10f0a9ac4ac40,0x1040c0064944a,0x1275a8a34400c,0x2e119ed20230,0x2e208a67b611,0x6d715f138166],[]),
(0x83c1b8000783f00c301e056302218500c6,[0xaa48d0704164,0x683c16931540,0x1e62442e1b440,0x2015208239809,0x683954932e00],[]),
(0x8381b8000783f00c301e056302218580c6,[0xef5b06968151,0x20d321c238025,0xcf711a200623,0x683954934160,0x2211348e03ccc,0x20f0a9c448c40,0xe14012a3320d,0x1e762c1148daa,0xe41c226508a9,0x4e099ed24410],[]),
(0x8314b800183bc6036061948c0a00120cf8,[0x224c1a33b940,0x41536035b920,0xc743e0570091,0x20d50c4103926,0x2241c708a5c0,0xb17900c39968],[]),
(0xbc00808c78006a0944540e00e458c41789,[0x1aa825cc40166,0x20a0acac025c8,0x48225e65b620,0x277146f6440a,0x1b123d261a040,0x2026a5cc20166,0x22e3bd41100a3,0x12f2181169448,0x19072caa6a420],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_28 : List (ℕ × List ℕ × List ℕ) := [
(0x8330b80018628cc3c06611ec083001b300,[0xca614415c009,0x643c228009c9,0x20021d494146e],[]),
(0x8306b8001e028340d87815230290c70241,[0x1315b4a7621c0,0x1a6405d123ce0,0x170288e91a9c0,0x230321c5080e4,0xca8044338088,0x20d41c8a4802e,0xad72d070262f,0x1c541930888e0],[]),
(0xbc00808678204b0990540e00b438e40fc0,[0x68811465c520,0x1c98156a6a180,0x65524f1600d0,0x6e62ce28002a,0x1882b54902e0e,0x6d5918248030,0xca2c60938d00,0xc954608190a0,0x1264460a00ca4],[]),
(0x860ca0e030198f263301b014030e060cde,[0x1e62b1b1200e3,0x1841be0930105,0xc57b1a71ae24,0x6463e082a926,0x1c20c6083812d,0x64620c5829e9,0x1287460160c4f,0x229720e26002f,0x78b4c50ade2,0x6463e0830125,0x1004c0830a982,0x1d13bc41621a9],[]),
(0x8d80a0606262dc0e0c01c060c0c981bfc0,[0x12c329683c0a0,0x189320ea040ab,0x2287a9c230025,0x17169dc428066,0xc53a9698a180,0x12c42d4581cc0,0x647456d09c02,0x18559d091a8cd,0x1454982f64507,0x14b61d0928206,0x16a3b1261a0b0],[]),
(0xbc00808e78004b09c0540e80f438e40ec0,[0x6e131e769420,0x22f19c8230025,0x1846ac6280029,0x1885b930015aa,0x12f410a668e20,0x6e3b1e203425,0x854a07183cc0],[]),
(0xbc00808e78004b0990540e00b438e40fc0,[0x1c46ade280028,0x12654608010a3,0x14d8392802cac,0x6d1118b7a420,0x1062c6090114f,0x12e82cac501a8,0x171191490a002,0x18f388a01b5c1],[]),
(0xb801808c78006a09c0540e20e458c41b89,[0xab525cc88208,0x2b7355002183,0x2571e0a0198f,0x1093460a02ca4,0xaa419c149e11,0x12f8a04433405,0x12e8300b289aa,0x292a19003546],[]),
(0xb801808c78006a09c0540e20d468a41b81,[0x28810a66bd20,0x2a2c0ec481c6,0x12854606010ab,0x221bd8e21da0,0x1ea29d11008ce,0x12f419b028491,0x18f70ca1680e2,0x223d638b9a8,0x1616b09070123],[]),
(0xb801808c78006a09c0540e20d458c41b81,[0x10954606590a0,0x1412c0ee40186,0x221bd8e234e0,0x165525cc40211,0x2303254822ca0,0x20f4040d2b886,0x1444acc814220,0x1ec09dae28860],[]),
(0x807cac0002798f26c027b07430c9800cc0,[0xe41c166100a1,0x223c1a470069,0x1883254f844a0,0xa65a8e46006f,0x6481d450acc2,0xca2ad0f18184,0x1074c04130dc5,0x1462ad0c201e3,0x3011d09215c3,0x4169e20225c3,0x2204394f13581],[]),
(0xb401808c78006a09c0548e00e458c41b41,[0x12f410b1688c0,0x11058524019aa,0x221b88d02de7,0x230524c8010ac,0x22e3946f5004c,0x1c80c1e0515ab,0x2c701ab3c06a,0x8a4197002431],[]),
(0x84f0a60021e0fc230e1e6000f0f1860cc0,[0x1641c1a6700a1,0xe882d8228026,0x22746046006f,0x227317079c71,0x2b80883381c8,0xe882d8132445,0x830b8ab8b602,0x22431707b8e0,0xe88244c2bc26,0xc55c1a440067,0x12a4018f344e5],[0x5be0a8b5c10148941cc313001c84c3]),
(0x81f0ac0009e17c230c9e01f0f001860cc0,[0x22441ec4b8e0,0xa64c1a438068,0x10b3a926780ac,0x22821cc4bc07,0xe85a9257c0cc,0xe82ae013312a,0xe84c165130c1,0x4e0c6047806c,0x2206b96f1b144,0x4163811391f0,0x224c1e81b0e4],[]),
(0xb401808c78006a09c0548e00d458c41b81,[0x886853079960,0x2114a18a200a6,0x1655400e48588,0x1c95304b83405,0x2273d63391a0,0x12f8a0442b406,0x85320014c1f1,0x14d4c04c43960],[]),
(0x81f0ac0009e17c270c1e01f0f001860cc0,[0x4c441e14b8e0,0x4163d28880ee,0xe863e025802a,0x411b9308b08f,0x1070b0a97ae02,0x221c22e4b087,0x416422e48de7,0x1201c0c50a082,0x22239308b060,0x10981c2c32c45,0xe852c2c2a5e6,0x1877a1c15404b,0xe832e09530a0,0x1883be025802a],[]),
(0xb0608700630307284cc0700601c26e4c1e,[0x822b1ea58230,0x22614eb8820a,0x838950a581ec,0x1841ad51800a6,0x222c60b7818a,0x1851c60b2082a,0x22515c08c1ec,0x1420c5c9281ec,0x832ade08362c,0x1c03a50d13cc1,0x18b1c22530880,0x170218ac69c60],[]),
(0xb00c88e1841ac01c02580187cb09818cde,[0xc7239e56ac60,0x1420c60c4012b,0x4a0a50b60230,0xa63bda458071,0x833bdc6480ac,0x225a12a74220,0x1cc6c0e410061,0x16c4c54278027,0x1ae291003c0c3,0x13152d8179c40],[]),
(0xb0288700618301e81ca0680280f8f41fc0,[0x625922103d90,0x4353d8101227,0x710a96c3804f,0x107715ea0452d,0xa46a206031cb,0x1e551d0e8b409],[]),
(0x8e01a01c1e03c1b0c06011030290c69b41,[0x1ea2044c6ac60,0x12f10cab68191,0xaa49d8b44040,0x10f3442e2b480,0x8950d0d1440c,0x8b7844302986,0x1712067b10d,0x6704b02310f],[]),
(0x8e01a01c1e03c1b0c06011030290a71b41,[0x8533d11609c0,0x14f2044302d8d,0xa132dc76020f,0xe4434ce50620,0x16829c4932810,0x12f10cac8816d,0xcd2442e41de0],[]),
(0x8e01a01c1e03c1b0c46011030290c69b81,[0x2663e0503964,0xc929d8b40211,0x27440a602dca,0x14f1916c68820,0xc571c308ad00,0xaa5a4303a180,0x1ea20c0262da1,0x878a04d3280e],[]),
(0x820fb8001e03c0c0cc32150302c0e58300,[0x14f191626b020,0x6881c8e034ca,0x1e962c4568411,0x8894c7641c9],[]),
(0xa3033060de0133003e060663c3c6798000,[0x4179a042806e,0x10b3c1aa18124,0xa678a2470061,0x10752d8d84520,0x223386f040ac,0x10702d8a225b1,0x4f30dc1040a4,0xc22bd8e18024],[]),
(0x8a30a38060617c08cc81c070c001e7b300,[0xca2bd88100e1,0xc54254f588e0,0x83741ac12c01,0x41711f182403],[]),
(0xa221883180323012861c600c6a631881a9,[0x2271b1686bc40,0x1071317103c70,0x1cf0992a590a0,0x2d5399028d20,0x22712d8823c60,0x6f42d8708226,0xec6c22302049,0x1454902f6980e,0x17030c0241dc1],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_29 : List (ℕ × List ℕ × List ℕ) := [
(0xbc00809c78004a49c0580e00d469a01b41,[0xe47844303226,0x18d0ac1023923,0x14d5a18e4c040,0x1a71bd8470820,0x127300812b22a,0x16d60d211008e,0x8e60c4d03d67],[]),
(0xa2218831860201909a1c600c6a531881a9,[0xcc8044353d00,0x1d169ca402d28,0xe612e0823860,0x1ed4958a20411,0x1e81ad9130041,0x187142284b460,0x24714cb6bc0a,0x1e812d8320626,0x18b10c0f38628],[]),
(0xa221883186020190961c600c6a631881a9,[0x22e69ca442d20,0xcc8044303d0a,0xe612e0823860,0x1e81ad9108046,0x8c6a45153ce0,0x812a96f480ce,0x222431636bce0,0x812b9e602969],[]),
(0xa2248831860200d09e1c600c3a329a00f8,[0x170118e803823,0x16c088f11810f,0xd15bd0228024,0x1cc6c00938d48,0x906b808518e9,0x832bdc64ad40,0x1093b4118308e,0x1f060c414980a,0x1cf5106502cc9],[]),
(0xbc0080f07800498918428cc3151f0001a9,[0x22638c82025e1,0x18f21dae300a2,0x1aa5a5cc41200,0xc878da012431,0x12e5a9ac01208,0x1e53848673620,0x1884a9ab13890],[]),
(0xa03c8e01860200d0ce1801853a3396001e,[0x145339e45a460,0xe61150b03830,0x224317103cf0,0x1491b5ec2440e],[]),
(0xbc00809e7800e309a0540e003438601fc0,[0x1711910908142,0x167130830282e,0xed7b86103045,0x1e7208c01ba21,0x1884b54b2c060,0x1a458c080bd22,0x10c4b550180ab,0x1464149181d20],[]),
(0xb0508418670340ee000e438606c261cc1e,[0x1c41b506780e5,0x6471ded300a8,0x1891460b0202a,0x21162c4140126,0x1c7235062c060,0x414c4af6354b,0x224b1f18014b,0x12c12d5182020,0x8343a2a3bc06,0x1311296c7a020,0x490c4af5814c,0xb17a84120123,0x1220b0a08c14b],[]),
(0xb81080d8780048c90c418e62c4cd80031e,[0x18f238cd01467,0x1480a41182c45,0x12f119058b420,0x12e82ca8629a0,0x14d5a1900152e,0xce21daf61403,0x10c8354e4aca0,0x1271194503031],[]),
(0xe0301086281c23140f06161b04c878331e,[0x1443b5637c220,0x22e588274b140,0x190419e54b9a0,0x838b56a440e0,0xc57c188725a0,0x22e3ad811a44a,0xa67b208025ae,0x8a19e0f581b1,0x2071bd605388d],[]),
(0xb80880e07800e189184309c1168a201789,[0x2111a5480ac40,0x1ae604c583d60,0x1885a9a649010,0x66129e44a0f1,0x1612a5cc8c1a0],[]),
(0x120f141f099a8330c0e0780300c679b300,[0x225b1c6180a4,0x1a41a90f100e1,0x4c0ad4430065,0x6d51107101e1,0x209745a8300e5,0x836a9623b028,0xa68ad2e60a00,0xce2a57008222,0x1074b63053dc0,0x64131aa03c2b],[]),
(0xb80380e07800e309304609630518603684,[0x1095c22a0106d,0xf00a9cc20043,0x668a0ef480ab,0x18d339225c005,0x143246083ad20,0xa27b4e1331c0,0x14f20c41880e8,0xc38952b78107,0x143242280ad20],[]),
(0xb80380e07800e309304609611708603684,[0x14d4b10b11a00,0xc38a0ef500ab,0x12882c836c540,0x4561dae33c20,0x698116804541,0x12a82c880446c,0x1ec684c229dc0,0x1681a4a053630,0x1ec138e169406],[]),
(0xb80280e27800e24930460963062e003286,[0x1a773d85104c0,0x22a40c2459d20,0x18f2b82d388c0,0x45331e76b820,0x1238ac8a04105,0x494402a0308d,0x8a48c3181d00,0x10450c408be09],[]),
(0xb80380e07800e30930460961162a203684,[0x2054856c1b9a0,0xed1182e015ec,0x10a2422312d20,0x695c60801145,0xc17144f600ed,0x14d42c4683009,0x1885a9b030920,0xa27182c780ed,0xe824440519e3],[]),
(0xb40280e27800e24930458983062e003286,[0xe823d4118a20,0x6b825cc4140a,0x18f298677022d,0x5109d0a78086,0x1eb688a6005c8,0xe8229e104443,0x1c5618676bc0b],[]),
(0xb40280e27800a24930458983063e003286,[0x1c1788ad02cc7,0x10c4a9ab88203,0x22e60cc703ca9,0x122821cd50164,0x1271b08a70225,0xa23382d3ade0,0x1444444149c03,0x14e640e04886b,0x41a0ef50a30],[]),
(0xb40380e07800e30930458981143e003684,[0x2a8086459d00,0x1eb688ae01828,0x1278b08330145,0x1ea89d0430860,0x16d8392c11401,0xa2784ce02da7,0xcc2ae297280d,0x1aa4c0cb40980,0x1634c0a04058a,0x182339405c0ed],[]),
(0xb80880e27800a149144309c3069d001b81,[0x1ea18824400f1,0x169640ad521c0,0x8573d86684e0,0x1eb299117002d,0xeb6194174405,0x14f1882741220,0x1912ace14a8c0,0x1ec310a7005cd,0x1656b10070526],[]),
(0xa80380e07800e309344609a2270c2132c4,[0x2026a5cc40560,0x1ec33801688e5,0x130505040086c,0x1a65944e03d91,0x1ea19d0520221,0x1616094970206,0x101192090094f,0x20b6b10972840,0x1eb2b40870a26,0x1258a9ab1b100,0x4e69a0c0056f],[]),
(0xa80380e07800e309344609a2270a213684,[0x12b6a19002851,0x3119d2478145,0x1301310b0a9a0,0x4d71a0b7a180,0x1ec71827100ad,0x1ab71a0202185,0x1ea19d0428221,0x12a1c22802c81,0x1ab13109814ce],[]),
(0xb80880e27800e149184309a2870d001b81,[0x1514882359d00,0x857b82d030c7,0x1646b93000986,0x1ea8a0e300445,0x491c22a22d00,0xe888ca078542],[]),
(0xb40880e07800e189184708a2870a241789,[0x168489a451a00,0x18f704c56c4e0,0x48191497ae00,0x1416460938c05,0x1ec2982e8b4e0,0x2065918e101a8,0x20950d6209100,0x2084ac6a2004d],[]),
(0xb40880e07800e189184708a2851e041789,[0x169409a451a00,0x221a0ef50230,0xd05a5cc101a4,0x18f284c76c5c0,0x18f398250362e,0x12822c626aa00,0x18882420545ab,0x71520e113c09],[]),
(0xb80c80e07800e0c90c4189e14689801ec0,[0x143111303b020,0xc94154b6b220,0x1078bd4230025,0x851bd8e698e0,0x2095218b0b402,0x209429ab13001,0x1a770cc403d85,0x1ec710a769860,0xb05a5cd40d80],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_30 : List (ℕ × List ℕ × List ℕ) := [
(0xb40880e07800e189184708a2868a201789,[0x20562c2d025ca,0x18f2982e89da0,0x221a9e748230,0x4850d7089009,0x1ec704c56c4e0,0x1021c48f4980a,0x141624f180ca0,0x2065918e401a2,0x2056856c029c9],[]),
(0xb00c80e07800e0c90c438961468d021ec0,[0x1091287002c31,0x1ab1c0a90310e,0x8573d86034e3,0x6a1410922c20,0x1e91a0050c5a2,0xa663a276bc0b,0x2243a9e23040c,0x230524415810c,0xc3116d3c1ca],[]),
(0x10c7078f07c0c1cce1fc7f000000001df8,[0xa623948880f0,0x62425a153ce0,0x6d0898b381e8,0xa64901144147,0xe80a9a348044,0x6d089ec40167],[]),
(0xb80c80e07800e0c90c4189e2854d001ec0,[0x144140e303029,0x1a7310ac78dc0,0x14d5a19028d20,0x18f710a301da6,0x20f191026802e,0x415247089100,0x10c5a9b000d25,0xa4734e3031e6],[]),
(0xe0c01218306408d4321198123c0469c31e,[0x20912de503826,0x18b2292e89460,0x1a913e2503026,0x14f44185039a7,0x1d12254b0146c,0x21112da00a8c5,0x1ea021ac71cb0],[]),
(0xe0301218306420d43241861833081e0cde,[0x16c729233c480,0x1f13a5a162040,0x20f4344129c06,0x12a245cc59c60,0x1d12316919c0a],[]),
(0xe0c01260318402d4c20598107c0163ade0,[0x1a9145e303024,0x1ea3c188035c4,0x16c33a2a180a9,0x230590620342a,0x2248c8b7c220,0x14f3b5c880184],[]),
(0xb02480b07800e0c90c538c63478b0200f8,[0x203424c25802d,0x1c42b4e6581ec,0x16f6950074464,0xd179d0220025,0x2114a18b10141,0x211429ab13121,0x1cd28d8b3400f,0x2114a8226010b,0x414a01183d43,0x48484111bd50,0xae7b4e41b0c0],[]),
(0xa40c80e07800e0c91c458862864c840fc0,[0x14f11d1119420,0x1e94448268025,0x14d62e2582120,0x6d7118b79a00,0x1884960b03551,0x225247041011,0x2055b109029ae,0x1ec71da51c4c0],[]),
(0xb40880e27800a149144708c2869e001b81,[0x167605c6510a0,0xac8a8c14ace0,0xa47b82602ced,0x2279d1122860,0x1ae62c1031125,0x89834685804e,0xed3388f60805],[]),
(0xa40c80e07800e0c91c458862854a841ec0,[0x681115002c2f,0x224425e268026,0x1aa5b1092c600,0x184740cb025a3,0x1091289002c31,0x18f2ba2d380c3,0xc2a9cb3c071],[]),
(0xe060123034c421d462438c107e00039df8,[0x436c22102d0f,0x1cc21d2033caa,0x16d1a0110a850,0xaa3b90462cc0,0xaa710e60218b,0x430c5e04352b,0x221ade08c128,0x18a21a203b4ae],[]),
(0xa40c80e07800e0c91c45886286cc800fc0,[0x14f11d1119420,0x2055b54973100,0x18f31db1180ae,0x10c5a9a584520,0x10713d5121420,0xeb1994c71404,0x1a372de4800cc,0x2056ad287280c,0x10c5b54934605],[]),
(0x740391981182332b0201c610cc36180cde,[0x10f3ad8410061,0x644b626780ab,0x838b1674bd06,0x1620be0e401a7,0x126245a50406c,0x834b16f321b1,0x1241b626580af,0x123692055c4cf,0x644316f8a4e0,0x41581d03a9a8,0xf1ad0768889,0x12669410245c3,0x1cd4c1e128966],[0x7b6305b9855250311cc101001c550c]),
(0x458390d9108103c87ec1c20606cb81cc00,[0x16a08a0820123,0x8f1ad87100c1,0x64398b15818f,0x4a0950918204,0x1841c5e6280ea,0x490c1eb50105,0xa41a8ec10221,0x414a96f28d10,0x14b08a09220a3,0xc723e2c5b460,0xaa800228912e,0x1e41ad86100e1,0x22c214c753860,0x833b166881e5],[]),
(0x7103847846008f02f099966c3cc018001e,[0x911a906600ab,0x8332911030af,0x20e11d2d42c20,0x1220be0d281c6,0x417350778209,0x83545e6600ab,0x1a04b94b131f0,0x20e135074b020,0x20d3b80b0a582,0x16861c8370230],[]),
(0x4383907922002cd2ce41e003c70806001e,[0xcb2a22410061,0xa62317101c6f,0x480be0930145,0x18b890e6180ae,0x1881bdc92a886,0x1cd645471c004,0x646452e301a5,0x1062ade310081,0x1e04a1831188a],[]),
(0x4607f0c00cc181de03c003018070effc00,[0x430bcad5818a,0xa48ba096010d,0x620c1eb20145,0xa40b6036004e,0x18d745e721805,0x1ac2144370031,0xc7039ac4c5e8,0x2220dac83caa,0x432041062cad],[]),
(0x4307d8308700c1cc61b05c000803039df8,[0x430c1e968148,0x14c780232a044,0x430b20d7810b,0x430a969401f0,0x22733a0d28104,0x85745ec38166,0x430b12f42d4d,0x411b2085c5af,0x620a9a878209,0x4168dcc43d70,0x430a16c501b0],[]),
(0x7160841e448083c270b61d8e083001c0c0,[0x412215103066,0x1425840f891ac,0x458a9045806c,0x1ab031e272830,0x12e3c1ed02cc5,0x418a80c1b564],[]),
(0x40c796612040c1dc1e07980c0886141fc0,[0x430ade920150,0x430aa0478169,0x620a127201f0,0xc5531717b920,0xa64c5ec5b540,0xcc2c5ea6812e,0x43090f05010b,0xb1331697014d,0x411a48b3c14f,0x221bd6939948,0x22190e85b60a],[]),
(0x423391992800b0db0e818610cc0618331e,[0x4a0bd68280e6,0x83431717b8e0,0x2241ad88700e9,0x838ada9381c8,0xd02a5427002d,0xc57a9a014181,0xa6141e90342a,0x1896b88328226,0x83445ec5b4e0,0xc54c0417280d],[]),
(0x423391992800b0d70f01861000c618331e,[0xe8611317ac03,0xe812dea48c20,0x2251507825e6,0x417a805440c7,0x12f100e82b026],[]),
(0x4c83c660826210fc00180e08343980331e,[0x149745e6200a3,0x480be0b30185,0xc5135e83b820,0x838ba0052da9,0x1676414410061,0xc54352e0c5e2],[]),
(0x40ccc660e00023cc30599e083c0001b300,[0x412250f0146b,0x1e7500a6221c3],[]),
(0x4c07e58009c30624615064007c00f381f8,[0x147445ee201a5,0x1698306220025,0x858a20052cc7,0x430b58f70166,0x620ba09680cf,0x14871cd1015af],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_31 : List (ℕ × List ℕ × List ℕ) := [
(0x4133c398e0008cc4f161b870c00618001e,[0x8e426237b0e0,0xc87a54218024,0x644b8e8645e0,0xe81be204a88e,0x14913ca640c27,0x14278406440a7],[]),
(0x4cc0e41809831c24c10621983407818cde,[0x8351dcf301a5,0x8a19e26680af,0x64344ea4b4a0,0x2242dcd601f0,0x480be0b6818e,0x12d7450218024,0x410256c72211,0x41431ab801e9,0x64329313b8a0],[]),
(0xe0302e00461d3020cf80018c3c3618331e,[0x14f4b9a428066,0xe81460c59020,0x181808ce400a7,0x12a7b9a434465,0xc5705e962d42,0x1a01c5ea22d27,0x20b100a63bc28],[]),
(0x5033cd8008660c1430e1867330079e001e,[0x10f3b9a25802a,0x4d0be06400a7,0xe8139af02829,0x1712292e01c6c,0x83644d05240b,0x83031cb2c546,0x1c83be2b08142],[]),
(0x50c3c61821863010c381818f0f01860cde,[0x1ca4bd6218024,0x1ab08910500e9,0x838b986500a9,0x1a20be08500e9,0x149139af58c20,0x1ae53c4121d23,0x1ea6a46413801,0x911b986480aa,0x83744a64b00a,0x1ab088e850209],[]),
(0x5603c360026780053039b617003860331e,[0x1c62bce248028,0xc571d1110121,0x417b5c6500ab,0xc513cee6a420,0x131220ee0186c,0x83830f15240b,0x1f00b54b2b046,0x644c407641c8,0x4d0be0b28146,0x1098b9832bc86,0x4f0b5c6580aa,0xa6139af02027,0xc522047c46d],[]),
(0x5603c0784a07100630198787c33e60001e,[0x64338f1024af,0x1a20be0a30165,0x2241b98928106,0x416be0b28146,0x6489d0c28126,0x22448c0e3990c,0x41335cf3a8a0],[]),
(0x5618c0c648270107800d8c6471b2ec5020,[0x1cf110e62a020,0x1ee118a43a820,0x1c2098a4381f1,0xcf710e24002a,0x1cf218a151c48,0x4f0b9a530087,0x22718a48b5e7,0x16a6c1e4620a0,0x8f094ce6a84b,0xa46be0a13961,0x1a55906050a0f,0xd13b98908102,0x2273012c08d02,0xad2017010d41,0x10649d4e8bc0c,0xa621ab4be06,0x1804257088d47],[0x7b62a21a0b29dc94302310001862a8]),
(0x5603c19848074000f061999cc306180cde,[0x2241b928300e5,0x4f0b5c8500eb,0x4d584095220f,0x416a55038168,0x225b40f82149,0x64345ee61ca0,0x4d5840f4a150],[]),
(0x50c3c61860070000f1819e0f0f01860cde,[0x83545ee59920,0x41535cf01d2b,0xce794833c408,0x1ae0bd4940c47,0x1497848312dcd,0x16f4a9a220023,0x41435cf028f0,0x64345ee624a0],[]),
(0x41c3ca1841863004f2819e1f0001860cde,[0x1c41a626580af,0x4f0a5a8580ee,0x833452e02cac,0x224352f82ce0,0x4143e0d4a8e0,0x838b986500ab,0x1c32254f30565,0x16a73e230b482,0x16f5088e0a40d,0x835b99179549,0x835b809519f1],[]),
(0x48c3a6312102c0d28e1c600c4a031c10e6,[0x417b08a38128,0x433b1704810f,0x623a12f8018b,0x10209ccb6020f,0x227a50752d84,0x1893bc0d0a862,0x1a91be253a80c,0x8658225129c1,0x1e93b0ad0a862,0x642b56e7c409,0x1cb1c0b141807,0x1a92a8602322f],[]),
(0xb0098700630305a85804f0060151caba01,[0xe16988b70208,0x22a2b1e202468,0x297208a301ed,0x18b1460539860,0x3094907896a,0x4a1bd91224a0,0x16c2c60231c60,0x22a131e502069,0xaa1bd9102041],[]),
(0x44c38e18418330f0f180000f0f01860cde,[0x1103b1a228026,0x4d0be08500e9,0x415bd88480ea,0x149791ae5c403,0x2241b986480aa,0xa61b1d15c080,0x64745ea30125],[]),
(0x48cca661201ac3123e19e00c083619b300,[0x4b8046470111,0x228b946800ab,0x208591c238023,0x8361d49401f0,0xa61440e0b56a,0x1e95348c29c06,0x871b17078109,0xb1718220296d,0x1ec21d4943460,0xd11140a5b42e,0x1041c1e758182],[]),
(0x48cca660201bc3033c19980c3c36183300,[0x643a0417820c,0x883c1ec10061,0x14d3240f5b0b1,0x1662c54d10121,0xcd5140f8b92b],[]),
(0x483385182202d0d2ce4660030b0818331e,[0x41341ec024ab,0x8a4c5e3021a7,0x22628c03a1e9,0x2020b166480a7,0x1503b22d08122,0x1a9228077b223],[]),
(0x48d0a6192102c0d28e16600d0a019640de,[0x4c0be08480ea,0x1a9228af8b060,0xf05a0050b1c2,0x223a12f58190,0x1874be016a045,0x500a2263816c,0x1ed4954460067,0x413c1205c588,0x2080ad8731440,0x8d1a5c0544af],[]),
(0x48d0a6192102c0d28e16600d0b019600de,[0x45441ec300eb,0x170118e801431,0x838b56e4940a,0x2262140819e7,0x415c1e8330f1,0xe20b17078109,0x1c62ac8384408,0x836a8a0899e9,0x413a12f58190,0xf05a0050b1c2],[]),
(0x63c02e06407d00e333800600c0c679b300,[0x166689ea88121,0x462b59150029,0x1cb3a14f20123,0x6c011c70c102,0xe4414f618e4,0x149134a65bc20,0x224956d3454c],[]),
(0x44c0ae61001ac3033e19818c3c36183300,[0x48384835820e,0x20418988880e1,0x1a652e250392f,0xc58b94d12c01],[]),
(0x3318e60061c109f08183980c0a00f381f8,[0x4352de134520,0x434bd610454d,0xac241c758106,0x2258e11480ca,0x105231ae800e6,0x85641c8334eb,0x620aa264816f],[]),
(0x67803c3040fe06061c3000e0778f039c00,[0x4c08cb148088,0x434c18174500,0x16d515e7200cc,0x430b1c928111,0x430b20988105,0xed2996a03c91],[]),
(0x30f0c4600e6140cc33981980300061b31e,[0x1c83a98428066,0xe8811ac4b803,0x107490ca1b810,0xcb13d256a820,0x225b6302b12f],[]),
(0x30f0e060266180e43301a610cc0061b31e,[0x10763a0428066,0xcf2a5a26002e,0x1a62a9c8780e1,0x149784022c226,0x9060c1142d27,0x14b8002243627,0x18480c093ba28,0x1c83b1a6200a3,0x2f508a68a5a0],[]),
(0x3780e30033c007e1800f80e0778f039c00,[0x8584567180c1,0x622040d824b1,0x18b53a07400c9,0x62685e928104,0x1a208de920105,0x14b21da0838a6,0xa48c06230027],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_32 : List (ℕ × List ℕ × List ℕ) := [
(0x26c3c206a60203283e60261300c1863fc0,[0x4152de470067,0x20e3a1a6500ab,0xe80b8095984a,0x4a23d610386c,0xe8725622802d,0x1436104102df0,0x1a5498e88c1c0],[]),
(0xa4308380906202f044e04198330185b684,[0x1a14886444220,0x188788ab01831,0xf07186a015ab,0x10f5a4ae100e1,0xa25b10f01830,0x22e3a54d4006f,0xa972c60784e8,0x18d5422430860,0x1c77992803565,0x1ed49c4071a28],[]),
(0xa4308380906202f08ce041941301a532c4,[0xc95a02f71c40,0x20f331c510161,0x2a6086404606,0x622054c4c600,0x1d14a06d7a8e0,0x1438358474405,0x1c72a1eb6a4c0,0x10e79d455b4c9,0x17178509008ec],[]),
(0xa4c0820691428c330085c5104c06940ee6,[0x417a12e39160,0x1a4125510182e,0x1717a583100a1,0x20f58d0e280ec,0x22245c903daa,0x1ca20a0809c0d,0xc51b5904a811,0x4373da05c527],[]),
(0xa4c0820c91420c73008745105c06341b89,[0x1c31250b681e4,0x1717844360125,0x23032825031a4,0x20f3aca14018e,0x12a690a61022e,0x6a110e8681d1,0x1872c1eb52020,0x1c1594693b5f0,0x12a6c5c233c85,0xcf0ae253b123],[]),
(0x920cc102491158158706904e08c2054345,[0xa18bd2b728e0,0xe4199e102170,0x647b96a68028,0x211614c93ac40,0x211494c703162,0x8e1a14d009e1,0x1462402b02462],[]),
(0x9206c1104b015815a307102e1852034389,[0x7179028599c0,0x110099a360807,0x1ee6a90301045,0xc58242c5c4e0,0x905a46238146,0x1ee2214303451,0x230398ac58029,0x1cb7aa20190a2,0x20f50ca01056d],[]),
(0x9203c11043215815a305908e487201c2e0,[0x22411ae329e0,0x230394cb1812c,0x415348f821c0,0x1ee2214103451,0x211614c74ac60,0xc54c22c50ceb,0x416a14f191c6,0xec1c60532408],[]),
(0x9260c10448c14614533010498e00a594e4,[0x663adcf80145,0x186434a41400e,0x22d131ee40024,0x20f59c2a03466,0x1ee1290669c01,0x22a0bd201896e],[]),
(0x9260c10448494614533010498e0084d873,[0xee1290d019e3,0xf1795c20206b,0x1ae408cf628e0,0x18b4c60500c81,0x1ab341e708144,0x16c81069044a1,0x2273140425b1,0x1cb53c201c4c7,0x14559d2330a0f,0x1a671c207c10a],[]),
(0x9260c10440c94614533010499e108c5833,[0x103138b13818f,0x20f51d2b3006d,0x1ae1214f018ec,0x2114b16520460,0xee1290f199a0,0x1ab31c815020f,0x1ae3a14f08046,0x18b8906504121],[]),
(0x920cc104490954148706105900ac06f0c4,[0x1457b5643c060,0x1b1431e511c0e,0x11c1ca4988b,0x18b4c227080a6,0x191020ce28449],[]),
(0x9260c10240d1451463301058442304d863,[0x1e23b868045aa,0xcf404ed029c9,0x1d0688ca610e0,0x149598b078081,0x832a44c8022b,0x1ec8a0030b52e,0x1226151180064,0x1af41c2e1a8c0,0x16c2a40488603],[]),
(0x9260c102485145146330105862130cd0a3,[0x20e68946610e0,0x1cf0a14d89cc0,0x1f052da700cc5,0xc369c107ac48,0x2304906c59440,0x1a773c4800cca,0x2086880c32467,0x8f0adc688145,0x8f5aa20338a1],[]),
(0x9260c102485145146730905866030c50a3,[0x1c34362c3804f,0xe833c4d08dc0,0xca3adc1011f0,0x2114b16510064,0x881393100586,0xed309e880dc0,0x1e40aa253016e,0x618ad0029d2f,0xe64396f6a822,0x1e20a0e61b5d1,0x642c6090096c],[]),
(0x9260c102485145142b30103842130cd0a5,[0xce504ed221e0,0xce41c2f129a0,0x18b494441c600,0x2304906560162,0x1af0986871c0a,0xe41192b7020a,0x148399ed005c2,0x16c49070880a2,0x2733d0d50dcb,0x1051c5a14b1e0,0x87808ca4b96c,0x1d0119803b48a],[]),
(0x9206c1024941541543031119805c075849,[0x6e6bc8250101,0x1e35044e021ab,0x20e2340612983,0xc8645ae01029,0x23049c853018b,0xad1a2040304f,0xa649c8c5c600,0x20338f153d8d,0x16c890e9340a1,0x661356a70604],[]),
(0x9260c10448c145146330105844132554a5,[0xed7982a041c8,0x835a42503230,0x642c6014b160,0xce1290d01de4,0x169d835160e,0xef684ca1adc8,0x18b8946124009,0x644b171004b0],[]),
(0x9260c10448c145146330105840332dd424,[0x22c111002a5c1,0x2301a42c010ab,0x1ca69822011e7,0x18b28c9100530,0x1e472a2132c40,0x1c26982a011e8,0x642a43003171],[]),
(0x9260c10448c145146330007840332dd424,[0x1b1785021b1c0,0x1c26982a011e8,0x22538a46c40f,0x20848cc70356c,0x832c22c0242b,0x191111000a5c5,0x14e79822391a0,0x1483bccd589c0,0x1a40ba0a61802,0x665a2070352f],[]),
(0x920cc1044b0154154306105910ac02f08d,[0x10f71023115a0,0x20f22da300545,0x18b498b181c20,0x1cd120cc78404,0x18b898a104127,0xc559c2903211],[]),
(0x920cc1044b0154154306103910ac02f08d,[0x2230bd2502d0e,0x10f71023115a0,0x2023988a0356c,0x8168de8015d0,0x230494cc01c2b,0x189884e62c008,0x8b028b078ce2,0x230498a13818b,0x10f69023015c2],[]),
(0x920cc1044b0154114b06103900ac02f04d,[0x1ae0a903011e6,0x6f2214d005c5,0xc53b17100930,0xa63c60903162,0xa65a451030f0,0x1c90b62640183,0xa22dc2399f0,0x60b15071db1],[]),
(0x9260c10448c145142730105852230d5065,[0x22d131e800dc5,0x16879e2332420,0x834942c5c220,0x8d0298570a06,0xcf72142381a1,0xe4805464b960,0x18b1943089120],[]),
(0x9260c10448c145146b31103840130cd425,[0x1683bd221c4c0,0x20f5356700cc1,0x2023254b214e0,0x1ee409a68a8e0,0x12164604400a3,0x1463b962691e0,0x642c2290b160,0x202598aa48087,0x1c37b6213b100],[]),
(0x9260c10448c1415427109058460305d0e4,[0x834c22b604a0,0x1cd79c48030ca,0x1e4505c25c4c0,0x10d79c4e030c3,0xce508ed021e4,0x438a00f63429,0x835a4112b030,0xa651c8b6820e,0x6e6a0ac044ef,0x1a651c4f021d0],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_33 : List (ℕ × List ℕ × List ℕ) := [
(0x920dc1044b0954114b06103900ac067045,[0x1a41ba0a78028,0x16c2a44701a30,0x1066392d10031,0x64828ab6bc01,0x10f712221940d,0x12a3400b08ced,0x20e0a986201a3,0x1c41a14f009a1],[]),
(0x920cc1044b0114514706105900bc066486,[0x1e41290d08dc0,0x1cd40c4f02889,0x2929d0c8022b,0x14930ceb6820e,0x18a118277400d,0x2247a161700a2,0x23029c0c4982b],[]),
(0x920cc1044b0144544704905900cc05f086,[0x1cd1214f00c8c,0x612154b041e8,0x27598a954600,0x16c394c91c220,0x8f4086e0a9a0,0x14c6986703a02,0xa2405897c404],[]),
(0x920cc1024b0154154306105910ac02f08d,[0x1ae78c440a140,0x10f71023115a0,0x16c498a70c220,0x1f0228ab1006d,0x1ae4086f0288c,0x86509676820e,0x1682bd2124460,0x71004a97216f],[]),
(0x920bc1084b41541543019119004c01ce26,[0x226a90e811e0,0x208125a42b020,0x18a334e020e0e,0x1c87b6230b002,0x1498116238026,0x10b2bd2188043,0x69894c74016c],[]),
(0x9260c10240e1429417301218250182f08d,[0x1483b8cf005a5,0x16d3a846241e0,0x414c4cf62160,0x1c90a06c3022f,0x277a90e594c0,0x18f8a0020b52e,0x18b48c5008091,0x18a194040b60e,0xe9118904016f],[]),
(0x920cc1024a81489187061219005c05708d,[0x1c18a0e500d8f,0x1d06954301c8c,0x20f5086432da0,0xaa1ba04081a7,0x16d2086a4be00,0x18b89c460c120,0xcb0082f82a29,0x149808e668164],[]),
(0x9260c10440e1431433301218211125e486,[0xe61a54b03e08,0x2912d847c220,0x612156a60211,0x101736222b1e0,0x20e6a981300a7,0x1d0694c760141,0x628a4082198b,0x18b2242088a03,0x22d13820615e8],[]),
(0x9260c10240e1429417309218250186708d,[0xee7b428014ca,0x2267a5c858022,0x1428356623ce0,0x2302316228123,0xee505a62a1e0,0x417a4e602171,0x211224ac58062,0x111952c0a08e,0x1e671c0a0ada8,0x1403b42f838c5,0x21120c492ac0c,0x22d6010e13ca4],[]),
(0x9260c10440e143102f3012182511266486,[0x1c77a14d014c2,0x1a73290e015f0,0x23060c244aca0,0x1c32a14d61811,0x12e789a8030d1,0x16e3bc0134542,0xe3818ad0214b,0xa91b1a08c104],[]),
(0x9260c11040b141943b3412381500c2da09,[0xe1335c8815e0,0xd17a5c859020,0x1483b9e603485,0xa96460300448,0x90588c748143,0x10e33d813c5a4,0x2045a92338046,0xe1734062c1e8,0xea041cd598a2],[]),
(0x9260c10440c9431433301218211125f086,[0x12112d8434220,0xe1518ae801ab,0x664be0b428e0,0x45645ae00504,0x16550c243c600,0x10a69c0530dcf,0x18b4c60400462],[]),
(0x920cc1044a81581583060239003c25708e,[0x8f4086e029ab,0x1451c1cd38480,0x1b16202e03c45,0x1cb7a14400c51,0xa27308d08111,0x1615184f84407,0x230398a14818b,0x1cb1214f00c91],[]),
(0x920cc1044a8148558306121900ac01f0ce,[0x1d021da553060,0x1e470c4a42da0,0x1ec0c5a203906,0x1ab53e0410061,0x21149c262ad80,0x22a799c009c4b,0x2782d8654520,0x8e6bca850062,0x1ec145ae08106],[]),
(0x9203c1104a81491493019219408c03ce38,[0x22415ee181a9,0x69141050302b,0x1d02b4070a982,0x674c22c098ab,0x4173ca800daa,0x107645ae49480,0x8731f128c8d],[]),
(0x9203c1104a81491493039219008c03cf18,[0x6b141ea01829,0x2f509ae1a00b,0x22414697400d,0xe8639252062d,0x204329875b403,0x16f1aa2610081,0x107639252022d,0x22041cd4a8ab],[]),
(0x9260c10440c943102f3012182511267086,[0x1a13c1c503146,0x2f709478acc0,0x16d53e06024e3,0x1b140dcc480af,0x2302316908065,0x238100b2c54c,0x1f06986952c07,0x16e105e78a8c0],[]),
(0x9206c11042895815830312190098235631,[0x1d0695430082c,0x411a8ad5c1c0,0x10b7a4861c402,0x1b1710ac78500,0x1687986220131,0x20e68d81500a2,0x2622d8754220,0x1e17106a02db1],[]),
(0x9260c10240e1431417301218250185548d,[0x1ae32147115e0,0x18b1c60408920,0x1e73290e585a0,0x12d119844020f,0x1a1715e762900,0x18b48c5008091,0x2112316918805],[]),
(0x9206c1124a81581487031219008c02da71,[0x1cf6a90300444,0x221431e4019c9,0x1e9584438a006,0x1822b52770208,0x1a92c10360047,0x12a82c06104e3,0x8115ee4c5a3],[]),
(0x9221c10440e1431433301218250125f0c6,[0x1e13094e481ab,0xd17a1693804e,0x18668502025d0,0x1c77a14d894c0,0xe17a8cd5c1c0,0x22d7200c788a7,0x60810eb64545,0x1c913d9130101,0x12a5c1e618024],[]),
(0x920cc0064a8158148706121910ac42f08c,[0x1018b92578d80,0x1d0234a80306a,0x6c414097060d,0x837a90d041cb,0x2023a980219ab,0x278b1662a440,0x68215ee005b0,0xef12a262016d],[]),
(0x9061c10440c942542b3012183501867086,[0x10a7b9a7014d1,0x187285c8009b0,0x1f032daa48ce0,0x1c913d9130c08,0x1e57362340147,0xc773448505e0,0x68645ae4bca0,0x67501ae595f0,0x1e0589464b8f1],[]),
(0x9205c1104a81485583031219006c04da71,[0x16e53ce204464,0x1a71c1c553040,0x1ed1a14e01041,0x1072c462481cc,0x22d7200c110af,0x23049d60608c5,0x903040c5b52a,0x220310ec7b92b,0x2082b52018582],[]),
(0x9221c10440c9425433301218250185f086,[0x1cf69c48544c0,0x10e688ef044cc,0x311110c0152b,0x27818ad0214b,0xec714606c228,0x43025d1231eb,0x18b4901088c22,0x18b224011c051,0xa63a90d005d0],[]),
(0x9205c1104a81485583031219008c02da71,[0x2e6906f0214c,0x64785cd5a140,0x22a21deb008ce,0x1a91c1050b040,0x1a270c0a2c1e8,0x124600e60ae28],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_34 : List (ℕ × List ℕ × List ℕ) := [
(0x920cc1044a8158148b060239001c25708e,[0x1cf6a90400861,0x1a91c10503087,0x1c94144c20223,0x4323d2b7010a,0x28731f12804d,0x16d190f04014f,0xe41c0096956a,0x201454671dec],[]),
(0x9061c10440a9415433301218350185708c,[0x1a679c48505c0,0x1e1408e602da9,0x1cb53c9138806,0x14181c0b28ccd,0x1046393103c45,0x1251b0018a204,0x18b1902988a00,0x1048b1e22b923,0x888b1e22b52e],[]),
(0x9260c108484946142730109856024c5871,[0x1ae7a043330e0,0x211610450ad20,0x1310906c59500,0xe5135701814f,0xae1880f62a2d,0x12c0907181500,0x402c2296ad8a],[]),
(0x920cc1044a8150540e06921910cc057484,[0x1486b88f0086c,0x16d1c1ea39880,0x224105c8595e0,0x2c2a62880807,0x18f1190e53620,0x8f1a14e089a0,0x16c3980a48a11],[]),
(0x9260c10848c1461463300078403325d4a4,[0x1ae79c4602903,0x1ee1214d01cd1,0xe233a0d4014f,0x2302144158189,0x1cb79e233010a,0x1a651c4f021d0,0x16c4c604400a3,0x101731f168c40,0x1e63a90e009ab],[]),
(0x9260c10848c1425427301058422305d0e6,[0x1cf6986750102,0x1ec888680b5c0,0xec69503825c0,0x1f03280b104ed,0x1b1731e800865,0x1e570d478ada0,0xcd708ea441e0,0xa18100b64549],[]),
(0x9209c1044a8148548b06121900cc05f0c6,[0x1a27b8280308a,0x22440c4f2adc0,0x232357078148,0x2b1188a041e9,0x20e69543010ec,0x1cb50c4f04487,0xe88b065035c9,0x100608ae49221],[]),
(0x9260c10848494614273000d852234d5061,[0xef6a14602dc3,0x1e67290712da0,0x1ae40ccf008ec,0x18b4910128230,0x2112244558181,0xe87986e005ab,0x47535cf80cc0,0x22d1b8ac78048,0x1e141e23301cb,0x254b17089003],[]),
(0x9260c10848494254633000d852234d5061,[0x1c3131f1020ad,0x6b4c4e82bc20,0xc5509647020f,0x1077986d585c0,0x1ab31c015410f,0xa612a2f82dc4,0x2112142b60122,0xe0699ea42dc1],[]),
(0x9260c10848c146146330007840336dd822,[0x1e67290702da1,0x1a1708ca041ec,0x1f053567100c1,0x1b1731e200c28,0x61145ae2bd80,0x902a92b09802,0x14c0c1cd28044,0x18f745a240460,0x2302b16408122,0x1cb79e233200a,0x4123150734b1,0x20e684e662802],[]),
(0x9260c1084849461463300078422345d066,[0x1cf69c4a400c3,0x2f139a68a140,0x1d00b54601c4c,0x148399ae005eb,0xa6541eb200e2,0x23023169080a2,0xa81a5e760171,0x4a334907002f,0x18b4950320230,0xf11bd2b020ae,0x16d3be0a400c3],[]),
(0x9260c10848c14454632080d840226d5c28,[0x1c1788ed88d40,0xec69868025d0,0x1028b1ee23460,0x263adaa041e9,0xe2685cf80d40,0x16c2250081a25,0x812c2291016a,0x1b11bd8e10101,0x1f05356711820],[]),
(0x9260c1084849461463300078402345d862,[0x10a719e70ada0,0x18f1890e2b620,0xc559c907a540,0x236204e045a9,0x25142240258a,0x149340043942b],[]),
(0x9260c10848494614273000d850234d5861,[0x1cb33c28044ea,0x12e4046c30227,0xc76a90f02dd0,0xa14c60b60083,0x23023169104a0,0x18f1c5ae28102,0x16609c9042920,0x1ec145a3021c5,0xf108d6873d20],[]),
(0x9260c10248c14614273000d8402345d862,[0x48731f10046d,0xa68292b69c80,0xe132dcf40149,0x2114906c008ab,0x22d1890e2bd80,0x16c4910128230,0x1ec1a04e68620,0x1b11b8ac4004f],[]),
(0x9241c10848c14454633000d840226d5c28,[0xcf721478ada0,0x2682da703d49,0x1c1688ef62860,0x18f1890e03621,0x111225cc58c06,0x1f0504c712da0,0x1e942c6038626,0xec1b5214400e,0x10a3b966011ed],[]),
(0x9031c180486942953238103c1301813285,[0x22149d8303888,0xc5685e881dc0,0x16e2bc6034547,0x10a6b84c2c40f,0x20702c2548cc4,0x2112086c5a540],[]),
(0x8b03c0608667000cc07801ecccc061bfc0,[0x2020b08d50069,0x1cb299074822f,0x1495be0c28406,0x20e2002242467,0xc57454f3ac08,0x8d80c080c4ec,0xa032dcf8a928],[]),
(0x4f00e00e0603f03f000380e383871c1df8,[0x430aa28780e9,0x625040f43927,0x43384114b90a,0x1474a19010163],[]),
(0x9260c108488942942a31109866022c54a9,[0x18e2b62352020,0xec68503501d0,0xf178d604044e,0x834c4082bc4c,0x1a12a86e81d80,0xe43095078168,0xef698685080e,0x2112a4040898b,0x2e28d4d01d91],[]),
(0x9260c108484942942a311038660304d0e2,[0x4d41c261c00f,0x1e1338406c50a,0x1824c60140083,0xef3216270c0d,0x187735451c008],[]),
(0x8b03c800866603dc0260060cccc061bfc0,[0x14f4b1c6080a2,0x1078b5c6180a4,0x12a13e0c0142b,0x6d8118240027,0x12a13e0c5942e,0xa08192a3b988],[]),
(0x4338860e0600fe0fe1e3f8e00000001df8,[0x430aa28480ef,0xa624148600eb,0x4150d077c520,0x1494104133ce5],[]),
(0x206743c130380601fc3fbf1f8070e00000,[0x430b8a7580ca,0x12f444e56008d,0xc7220417b8a9,0x61388a4040ce,0x8731509101e3,0x62204103aca6,0x433840e22cc5,0x620c1cb28144],[]),
(0x9260c10a48c142942f311098560304d0e4,[0x4e79a213810a,0x1e76a146009c3,0x146141e723560,0x258b1641812e,0x1030b1ee03629,0xa81b0ed881c9,0xa6541cd5b0e4,0xa6541cd580e4,0x1e641c226ac0e,0x10e005af88ccc,0x895c6050b002],[]),
(0x260c4399c60000d83e86181c0036183fc0,[0x811896a401e7,0x12c6c5c6400a7,0x16f5408230025,0x1ec8c0022a826,0x834b9eb3a808,0x18b541c611401,0x228b1f042807,0x22e634e82a406,0x414006463cf1,0xe87258d1c404,0xa03261173dab],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_35 : List (ℕ × List ℕ × List ℕ) := [
(0x9260c10448c1451463301050b80c2c50e6,[0x8f744c142c40,0xcc091ae80049,0x2114ad8309404,0xe409a0b1012e,0x1af71d0030d42,0x2302316900c25],[]),
(0x9203c1104b01581543019115884261ed26,[0x1ee1114d2a020,0x20f12daa00c25,0x1ae7a88218028,0x16c4c22700ca6,0x1b140c8e33d80,0x1a5709800c08f,0x1642a5e288027,0x22040cc772d8f,0x16d828600bcc2],[]),
(0x9206c11049095815430311158802c2f849,[0x4548ceb23e00,0x8b3bd2500e22,0x18f438f169480,0x411a92b6820e,0x273460943160,0x27331696c608,0x1ae1a88f0a040,0x274980c8a20b,0x1b1438c178184],[]),
(0x9203c1104b01581543099112884265ce26,[0x1e20b96568144,0x41734aa041e4,0x20b2a92218027,0x1cd7a88240023,0x2113ad8648065,0x227b4aa041c4],[]),
(0x9260c10448c145146b231031881c0cd823,[0x16e13c8051a27,0x5158c857a120,0x1f051c2d180cb,0x20e3348c3802a,0x1067348c7802a,0x1c37a0ea8b440,0x1840c6054240e,0x6651c105a5af,0x14f6a0e370801],[]),
(0x9260c10448c145146b231030980c0c5863,[0x2b325e0244f0,0x168115e324540,0x1077b44a03861,0x141335cf820e0,0x2114942458183,0x12a59ca280066,0x2e431ed89804,0x14079ccd1c1cb],[]),
(0x9260c1024851071433281050590c06684d,[0x2301a4a460960,0x20f514cb00ced,0xec725a604022,0x1c543c4a01db1,0x12d330ee00830,0xd10a5eb7006c,0x1288b0040886e],[]),
(0x9260c1044861071433281030a91c06f485,[0x286b8af0454c,0x16d3be0510146,0x4a7b967680c8,0x2111900c5a425,0x1ae3094f620e0,0x208195810348a,0x22c221220b803,0xc76a84f82dc0,0x418b1ee23500,0xea33e0b6940e,0x22a0bc6572d00],[]),
(0x9260c1044861071417281050a90c02f04d,[0x1cf3284d0a0e0,0x1a911d86241c0,0x241c60902d88,0x18b0c22301126,0x107695cf02844,0x16e33d200c4ea,0x12a804e61b960,0x1f03280b69427,0x1854100d8c043],[]),
(0x9262c10248d1451463221051881c0cd425,[0x1a63ba027b140,0x286b86f64540,0x4b82547280c4,0x18b22431300b0,0x438014d4a0e5,0x1e150dc85c5a0,0x202625a621c05,0x414314d241c5,0xa98106b64402],[]),
(0x9403c2405600b60b620dd41041b071d026,[0xa412d5001c2f,0xc34b1ed881c8,0x1075422500c8c,0x10a24607330a0,0xcb7892d201c1,0xb02296238028,0x230395832010a,0x1667b88268029,0x22b1bce54900e,0x417ac0d2c1c4,0x1620be057008d,0x12e1b62c5980f],[]),
(0x9268c1024871059417281110690c02da09,[0xec325a400a0e,0x110234620158a,0x1423948d0220b,0x12860dc110224,0x2d7a0ce2b140,0xec825a4038c2,0xc552da70be00,0x4e030e4425b1],[]),
(0x9268c1024871059417281110590c035a09,[0x12d641c601c82,0x187325a40ba00,0x1aa3bc8e2a0c0,0x4e4122c6a40a,0x2288c0562d09,0xc55be070b540,0x110110aa181ac,0x1a93100c809c7,0x434c22b61404],[]),
(0x9260c1044861065433281050b90c267086,[0xec325a100a0e,0x1c553c683c40d,0x500b0ed200c9,0xa63be0d58540,0x1914886e0a004,0x16d514cf804e0,0x20f3b56550026],[]),
(0x9260c1044861065432289050b90c066486,[0x1a911d86041c1,0xa652da703e03,0x626389132500,0x1412b56743e00,0xa95847180087,0x1ab3c1e608145,0x18f70946401b1],[]),
(0x9260c1044861065432289050b90c267086,[0xec33a0a481a2,0x1ab385462be00,0x18f4094e899a0,0xa95847138090,0xe67b822025aa,0x2020a5a6030e4,0x1f03b5653002a,0x1426990c781c7,0x12f11e200adc6,0x1d0530e61a5a0,0x18733a0d12809],[]),
(0x941cc2405680b0ca8e07d41000f19640c0,[0x641196f53820,0x4123d465c460,0x835c1cd100a1,0x225422720103,0x14b810e218025,0x835bcae101a1,0x41518f120103],[]),
(0x9260c1044861065427281050b90c267086,[0x1e9385c25c4c0,0x12d730e61c040,0x20f394cd0814b,0x2322d8988205,0x1c56bc683c540,0x500b0e623520,0x1f059c0533541,0x6138276a5ec],[]),
(0x920cc1024a81489587029215080185708d,[0xa7705911a500,0x1c27a08d8b140,0x6222daa4c1e0,0x1046b84a601e5,0x12889c4628181,0xc4141ea60169,0x20f5886403546,0x478980c5c109],[]),
(0x920cc1204a195815c30e10743801863cc0,[0x41241cd03069,0x104734aa101e1,0x1911212771820,0x838094d0b809,0xaf701438ac88,0x2114b166080e2,0x22645ae38d09],[]),
(0x9260c1044829071433281050a90c02f04d,[0x187125a6041c4,0x1ae3284f0a0e0,0x20f3a8853016d,0x811c60902d88,0x1c57894d01d11,0x16c0a410890c3,0xe13292b7020d,0x226380d8a0c9,0x1d06980762541],[]),
(0x9260c10248a1069467209091882c0d5425,[0x16e784c702551,0x1d06986762540,0x20f588e623540,0x2c8a1250106e,0x18b2092628211,0x16c20930894cf,0x10613d806b88a,0x1d031d8968c0a,0x2081314d28c04,0xca680ef82dc2],[]),
(0x9260c1044829071433281030a90c02f08d,[0xc76a84f02dd0,0x246460301528,0x2275bd222b880,0x187125a6041c4,0x106734011298f,0x161800a334549,0x18b2240281a23],[]),
(0x9260c10448a1461447209090a80c0c54ad,[0x1ae3094f020ec,0x1f052da6090e0,0x2c195c848230,0x50225a601d8b,0x10b7c54121402,0x6b484f08a805,0x18f691c834440,0x16e3bc020c4ca,0x832b0108b528],[]),
(0x9260c1044829071417281050a90c2670cc,[0x20f3ada501146,0x1c20b0e68b520,0x20e305aa600e9,0x18b48cc120211,0x1c4145af60109,0x16e385e034549,0x1ec138883022d,0x2301a4ab60081,0x18733a016a922,0xec30a016812e],[]),
(0x940cc2205500b0cb0e07d41100f1964f00,[0x20f590e21802d,0x223a1f1500b0,0x228296440067,0x227115487b020,0x23051ccc10101,0x22b2bc4170ce9,0xe58a1e162c49,0x23052041600e6,0x64809ab0bc0a,0x2f12e27224a3,0x2a80988244e3,0xe7b629218a3],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_36 : List (ℕ × List ℕ × List ℕ) := [
(0x9260c10448a1461067209090a81c0554a5,[0x2653e0b710e0,0xa682d893808a,0x6f720ea885a0,0x230290690818b,0xec1a5cd81805,0x1ec70806891a8,0x1f031c8b6840a,0xad80c0c3a12a],[]),
(0x9260c1044849065433281050b90c267086,[0xec685c682440,0x438b88c0250f,0x20f2adaa198e0,0x612422b024ac,0x16d398b078540,0x1ec720cd18051,0x23048c2461560,0xc582da71bc2a],[]),
(0x9260c10448a1461067109090a81c0cd0a5,[0x295c22500c86,0x18140c8574220,0xe66894f4adc0,0x1cf3284d0a0e0,0x4363628381c9,0x910216f2844c,0x627362c52507],[]),
(0x9260c1044829461463301090380c2550ec,[0xc55a93079c80,0x20e68cc70054c,0x2f708e68ada0,0x18b4c60508082,0x1413b570700c3,0x8895c32298f,0x251a41182d87,0x646140882a29],[]),
(0x9203c1104a815814a3019211884065cd26,[0xee68ca854580,0x83799d10310b,0x1e5711a240031,0xa649c8c82220,0x878a50558186,0x16c3460748064,0xaf2382243411,0x16d8286013ce1,0x2095697120d],[]),
(0x9260c1064861071437289050a90c067484,[0xae7aa2868027,0x2270bd22581c5,0x147698b07ac0e,0x1098b022191c0,0x1cd3094f020ec,0x168894610288f,0x22a43c650ac0e,0x6522d0102a30],[]),
(0x9260c1064861071427289050a90c066486,[0x2d51d0e289e0,0x1e9704c78ac40,0xc5535671be00,0x1a9330e2181d0,0x2277840b124ae,0x2322d054aa20,0x15143c6572c01,0x1288886c0808e,0x1a01a9862ba08],[]),
(0x9260c1064861071417289050a90c06548c,[0xee3094f485a0,0x1a13a84e021e5,0xa68356723d40,0x1510bc6b400ae,0x1098b02e18044,0x1251ac0181e24,0x1a1520ef008ae,0x4a6b8a8305e7,0xa95807181027,0x1442820b4186d],[]),
(0x9203c0184a815815130192154880e1de18,[0x1ab53e0220026,0x16e78d4220031,0x1b1731e801885,0x2113a50c594c0,0x1d02b5000a982,0x1ec745a819880,0x18b3987101130],[]),
(0x9260c00648a14614633010b0b80c4c50e4,[0x1028bd8173480,0x1d068cc760148,0x1f0328806a167,0x8362511804a0,0x1cd3a82f1a0c0,0x1b16040813c6e],[]),
(0x9061c1044861065433281050b90c267086,[0xec325a100a0e,0xc53adb00054f,0x1870b52603a02,0x211191454816c,0xc5541eb684e0,0x180488643222e,0xae520ef881a3,0x112216563c62,0x2020a5a6030e4,0x2a394d07ada0,0x18f1362e08106],[]),
(0x9221c1044860075433281070a91c06f084,[0x1c57aa2768168,0xc58356a03ce1,0x1ec720cd88440,0x1c16990f0094c,0x230224ab61c60,0x20f514c70ada0,0x16d51cc02c1cf],[]),
(0x9205c1104a815815830312150880a2da71,[0x18a234c174008,0xce23d910810a,0xc45bcf10a00a,0x22d7200c110af,0x18b4980189207,0x1ab53e0308044],[]),
(0x9221c1044869071433281030a90c06f085,[0x20e684e662540,0x22d120ef615c0,0x16e39a295004f,0xe1541c6025a5,0x4a3bdcd020cb,0x187125a68c1c0,0x830b0a84c410,0xae520ef0c5a0,0x14233dae5a0e0],[]),
(0x9260c00648a1461467109090a80c4cd0a6,[0x30214cb42920,0x8730a090316f,0x1cb784ea100d1,0x818bd2b01848,0x18b2241089ca2,0x124088b133160,0x1d03b46c52006,0xe636283bc62],[]),
(0x920cc1044a8118558b051215081186704d,[0x2932d9088ce0,0x1822a131718e0,0x1683083151de0,0x1036b82a601e5,0x6a690307ac0e,0x627100952caf,0xac038f11a12d,0x20808187694ca,0x6a7b56174004],[]),
(0x9061c1044869075433281050b90c267084,[0xec3352203830,0xc53adb00054f,0x16c4c22308086,0x22d43d82281ca,0x1255862438070,0xec48a0673420,0x6522d1182801,0x1841a51180801,0x1b1438aa601e2,0x16d3a830780c5,0x1a9330e100a0e],[]),
(0x9221c10448a1065463301090a81c05d0a6,[0x1e95c4c203887,0x1d068cc762540,0x10b7862451440,0x18b4944480620,0x18f4080e245a1,0xe1541e6581a5,0x1a51a98080507,0x2e120cd029ec,0x20e3b5201b0ca],[]),
(0x240f2546561ab0303090541100f19643c0,[0x4a0b0c438068,0x41239465b460,0x41518ed20103,0x4c0a96438068,0x831398b34020,0x1ac3a02288145,0xe66a93110101,0x831398b3402a,0x1ac3a8b108102,0xd345cf4152a,0x107ae2523123,0x1c35912f11a01],[]),
(0x9205c11042891855830312150890c35a31,[0x18f438d16a480,0x16c31c090c604,0x3121d0c014cb,0x18141da524006,0x20f50ccb6a402,0x1cb13e201912a,0x2981c6061566,0x22141cc42ad80,0x16d50c80105f0,0x21149c4062ca6],[]),
(0x920cc1044a8958158b0512351801866486,[0x612918d4c1c0,0x1912a1270182e,0x1047344a281e1,0xc13b05182120,0x468ad0f3a809,0xa661c7088128,0x1842c1c3481a1,0x1090c587118a0,0x8658c4f48150,0x2303a4a13118b],[]),
(0x94b0c280546083c83e19c1940338783300,[0x1662c1e268028,0x9119d4260029,0xc55bd0e081a2,0x16d321ee824a0,0x8a80c0c14501,0x2282966200a3,0x831460a3b020,0xc56ac0f809c8,0xe84b16d23803,0xab698ef809c8,0xcb6940f405d0],[]),
(0x9260c00c48c14614633000d81063cf5409,[0x1ec745a340820,0x1d06a146080ec,0x1cd79c4640141,0x1f03ada8504c0,0xcf7290712da0,0x2112b16102124,0x16d8182803cea],[]),
(0x9203c1204b01581583019215884161ed26,[0x1ae7a8a240023,0xab225e238031,0x16d541e219020,0x23032d8701069,0xa38b1ee03507,0x804c0a13b44c],[]),
(0x920cc1064a8158158b0512351801866486,[0x8870542681e5,0x23711857a5a0,0x22c2a12771820,0xa661c7088128,0x517a16609c0e,0xc18898778128,0x22129dc800989,0x6d23a057b00a,0xaf70464881a8,0xce7a0608b142,0xa33e0313568],[]),
(0x9218c00c4e017017030c043a10631899a9,[0x1a579944041c1,0x8d728c5141e0,0x411b9117818d,0x20f2b56a30081,0x211424c13818b,0x1cf684432c546,0x857a8cd041cb,0x1b173d8330824,0x18b41c5148070,0x1446944f82dc0,0x1ae790622b146,0x20e69581200ca],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_37 : List (ℕ × List ℕ × List ℕ) := [
(0x920cc1064a8158140f051211180186f484,[0x22a43ce272cc0,0x1283b051284c0,0x2a7b96340082,0xa16392389008,0x14982cc720803,0xef32a226ad00,0xab480643c031,0x4d5208f381c6],[]),
(0x920cc0064a8158150f0592150801a67484,[0x20122ca951c60,0x2f1396a88c80,0x1f06a80622d03,0x20e2b4081a984,0x2303b169280c8,0x1e470c4a6ac20,0xc5621276c220,0x21149c0c5a0a6,0xd5206e831e6],[]),
(0x92c0c01849814c14c360015230c79500ce,[0x1cd79c8a40061,0x20f4356a100e1,0x6089165728cf,0x4b4841143cd0,0x126642212ac40,0x22d231ee10466,0xe853e0b6840e,0x1af5380440867],[]),
(0x9214c0064e017117030a007a00331c1cf8,[0x1b1731e230024,0x14f6b86220025,0x642a9307816d,0x16c3460901d04,0x2304b16601107,0x1ab2a8c41c1e0,0x18b4c60602087,0x20f5948653523,0x20f52da4198a0,0x126591112b010,0x1aa7b86228024,0x20f2a8cd1808b],[]),
(0x9205c0604a097017030305188300a71b89,[0x1ae305ea60ca0,0x16629de850221,0x1ee1114d89860,0x221a92b6c00e,0x16c3a4b108110,0x2f728032ada6,0x246b0603260e,0x857b9061322d,0x18f345a5201c8,0x1ab1a80179602],[]),
(0x9205c06046097017030305188310c71b89,[0xc12b14e401a7,0x1e12a9ae58cc0,0x1ec245a6015c9,0x8a688cf181d0,0x16c41c1088525,0x312a1c63818b,0x16c3a01088525,0x20f188096ac8a,0x1cd53c25180c2,0x18a304076c0ae],[]),
(0x9205c1044a8118558b051215081186708d,[0x1cb13d2450e20,0x1093b0512b8c0,0x1f05048332da0,0x121640033aca6,0x18a7b4c174103,0x8c2ba0303531,0x2e4358578c0a,0x241b56f2a810,0x1d01b52c500a4],[]),
(0x9205c1044a8118558b05121508118670cc,[0x16e13d2450e20,0x460a16f04547,0x20e19544601a9,0x1215987013007,0x1842ba0303531,0x110600266a8e5,0x2213a16663c40,0x12f8adc430c40,0x182321310b8e0,0x22a7880b410ce],[]),
(0x92c0c01849810c508f41819300d7958084,[0x20e6a548608e0,0x1f04282b68047,0x22d1b8ac7a480,0x43205cf04546,0x23032d89080a2,0x6c290ed8b806,0x16e788e802551,0x14981c486b960,0x164088a67822a,0x1cd79c8303148],[]),
(0x9218c180483141541b0c18141a031345a9,[0x1c13bd88045a5,0x16d814c40bd40,0x1a27180c2410a,0x411c60b60128,0x8d714ca3c1e0,0x151309ee58103],[]),
(0x920cc1204b0158108f02921508318570cc,[0x181408e674220,0x16e7886a00491,0x1f050c4b68480,0x18b4c226008e4,0x1036b8e0784aa,0x886b80c788aa,0x20b3052010cea,0x1ab190e95400f,0xe44c0ac581a3],[]),
(0x920cc1204b0158148b05121508118570ce,[0x4322dcf48150,0x1ae1954f62080,0x14f7048312da8,0x20b1292008c86,0x101538c26c40f],[]),
(0x920cc1224b0158108f029215083185708c,[0x4d5110e831e0,0x1e1745422ad00,0x1032b42f3a9c0,0x2242a2f02dc6,0x16c4c226208e0,0x8748d8d59600,0x10274541619e0,0x4353e0b70081],[]),
(0x9206c18049814454a30298148801d81789,[0x12f21d6300451,0x211594890b0c0,0x8a12dcf80066,0x181014e8845a9,0xea70d0f105a0,0x20f58c0253481],[]),
(0x9260c10848c1461463301091582c2d502d,[0x43620316bcae,0x1ec7362808043,0x188d6971caf,0xcd53a071040f,0x18b2c60120122],[]),
(0x9260c10848c1461463301090582c2d506d,[0x1cd798671002a,0x2304ad84088a0,0x16d33e0a38041,0x22a4080f2adc4,0x18a122057008d,0x1ec1c5ae40820,0x170510e02a4c2,0x2d71d807c066],[]),
(0x9260c10848c1461427301090582c2d5065,[0x16d541e6288e0,0xa14c6041b160,0xd10adcf48804,0x1cd53c0710cc8,0x8d8080c520a6,0x16c246012a402],[]),
(0x920cc1224b0158148f051211180185f086,[0x2e4144f61220,0x1ee408a151220,0x12f5922119440,0x12a82c02190c7,0x18a3806d43a06,0xe16440942ca6,0x1c76bd8554503,0x475980a8a209,0x78298d5a066],[]),
(0x9260c10848c1445463301091582c2d502d,[0x20e3348203147,0x8f1396688148,0x22d1bd88009c1,0x191410602a5c2,0x211494cb60824,0x2302902b1012c,0x408a1647a8ae,0x18b2422548440],[]),
(0x9260c10848c1445463209091482c0d542d,[0x1cb33c8204547,0x18a6990e81040,0x2302ad8402441,0x191410602a5c2,0x2e7a0ed18151,0x1c178d4d01d11,0x8d13a0660148],[]),
(0x9260c10848494614633010b0582c0d5065,[0x1e170cc7881a8,0x18a122056808e,0x1860c1cd20809,0x1512880f23968,0xa16251100c90,0x236392041e2d],[]),
(0x920cc1204b0158110e0592151821a67484,[0x2d191c5801e9,0x1225c227204c0,0x1ec7206d8a8a0,0xaa1b5ee62080,0x1cb1054400df1,0x2113244b004ec,0x1a2029ee31110,0x8c68c0a4c1c5,0x4032d1183cea,0x16e7886402831],[]),
(0x920cc1204b0150518a0592151821866486,[0x1ed2154e0a060,0x62510cb7820e,0x22a419e202dcc,0x263892b44600,0xaa1b5cf62080,0x236a5e402cb0,0x1a2228207a20e,0xa06bd8e44461],[]),
(0x9260c10848c1065463209091481c0554a5,[0x10708d4f2b9a0,0x13032d8439440,0x1a9330ee80c02,0x18f7362810066,0x292ac60844e4],[]),
(0x920cc1204b0150510f0512151821a67484,[0x1842b42374120,0x49584c704224,0xa6445ac3a5c0,0x16c49c7030031,0x1e672a226ad00,0x4323e0b0054e,0x1f0228221816d,0x4d728c07c104],[]),
(0x9218c00a4e017016830880da00631c15a9,[0x14d714440c1e0,0xc15c4af43809,0xe64422c58049,0x30381696950a,0x18f7081169864,0x10c11cd01a411,0x605344e0b1e7],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_38 : List (ℕ × List ℕ × List ℕ) := [
(0x920cc1204b0048d583051231180185f086,[0x6a72da43c1e0,0x2e2bd8823620,0x27618b182500,0x1f02086a0b560,0x10b0454f389c6,0x1ec2b83168103,0xc482c2253d23,0x20f2086b0814d],[]),
(0x9260c10a48c1461467209091482c0554a5,[0x227aa28591c0,0x1ec7362830860,0xe8185ae2a9e0,0x16c2422530122,0xe44c02b328a0,0x10e88c4c7b401,0x14669c4f82dc0,0x22708d69780ae],[]),
(0x920cc1204a0958110f0512151821a67484,[0x1841b42e480b0,0x1cb7886400551,0x16d1c1ea01889,0xc13c22902d82,0x18f6b8c81c405,0x2303ad8911820,0x656b92c78404,0x4d7a804441c6],[]),
(0x920cc1224b0158110e0592151821867484,[0x1ae7a8a303088,0x2d195cf4a080,0x31788a801dcb,0x14980ccd58184,0xa20b8e878224,0x4322dcf00550,0x1ec73628180aa,0x1ec4154e88da0,0xc011d508b168,0x1ab510d07a403],[]),
(0x9241c10848c1445463111091482c0d542d,[0x14d708e6441e0,0x1ab541e6008e1,0x22a7990e0104b,0x2112244b018ac,0x18f1b82d01d11,0x221195e062d09,0x2e69d0c5006f,0x20f52da710026],[]),
(0x9241c10848c94614631110b1482c0d5425,[0x1cd0a0e353d80,0x47799aa5c1c0,0x1a161d0e82860,0x31615c320109,0x15179902011cb,0x164809253440a,0xe26a9e682dc1,0x4753e0b700cd,0x1e6708ea8ada0,0x314308572403],[]),
(0x9260c10848c144506b301091582c2d502d,[0x20f52da7104c0,0x16c4c60508880,0x8f53962044c8,0x492422502d86,0xe14b56603e03,0x228138ac78c80,0x20f3282d580e2,0xa46093042c11,0x12f081a759871,0x495c2240b0a6],[]),
(0x9260c10848c146506a309091582c2d5025,[0x16c80924544a0,0xe14b56603e03,0xca12dcf21c10,0xa90c60403163,0x141341ed200eb,0x4d7280c3410f,0xc14ada723e00,0x2a341e703564,0x18b14224324aa,0x20b218a111d2a],[]),
(0x9260c108488946106b301091582c2d502d,[0x1f0329643804d,0x12e08cc7881ac,0x814c22503166,0x1a2729803410f,0x1116086e2bc04,0x18b824442c4c1,0x14613e0b71c80,0x814ad91300b0,0x22d1b92179988,0x22d60c0e0bd09],[]),
(0x9260c10a48c146106b209091482c0d542d,[0x1ea684c702dc8,0x1222ad8401a11,0x1c87c5a313020,0x1282b02323620,0x18b4c22530880,0x1ea7182712da0,0xc169d4f02dc9,0x128615a320411,0x16c20930014d1],[]),
(0x9260c10a48c146106a309091582c0d502d,[0x1ee3282d120e0,0x1ae1a0ef62820,0x16c24229500a2,0x1ee1a0ed8a820,0x1ab398107a921,0x122214d060171,0x16d31c095060f,0x1ee0b62330107,0x1c87c5a313020],[]),
(0x9241c10848c946106b3010b1482c0d5425,[0x10672a22691e0,0x2112a4440198b,0x31615c348104,0x1225c60533080,0x208604446a8a0,0x12a81c8b680c1,0x15113c8b400ce,0x12e1b62009987,0x1cd185e762808,0x21122d82300a9],[]),
(0x92c0c018498108d4c341019300d7b58084,[0x22d23d8e08062,0x22a791621802e,0x18b2a4263c220,0x836383103cad,0x47441ea4ada0,0x430bcd15008d,0x1f053568008e1],[]),
(0x9244c00641a10b14c344007300f6f58200,[0x412c46671180,0x8e7890d08151,0x20f42daa010e9,0x47734ac78c0a,0x16d810e81bd40,0x184119a304031,0xa41980b0c602,0x18b498f028c11],[]),
(0x9260c10848c146104e119091582c2d502c,[0x4d5190e801e4,0x16e088e68a9e0,0x12a69c8662e00,0x495c224080a6,0x1ab399305100f,0x812a45089960,0x20f51c4b3040d,0x1ec40d4e89da0,0xe48254d5b0c5,0x91b0256c227],[]),
(0x9250c0064861271433480070c93c07fc00,[0x41244a803c6c,0x1050894f201a3,0x21122d8941860,0x18a6ba07100c1,0x1ab51d053020f,0x83416225b030,0x4b416247806a,0x188111a08c023],[]),
(0x9260c10a48c1069467209091482c0d5425,[0x412217153ca0,0x12f71e2132c60,0x14c3348272200,0x1812a5111b880,0x49214d08818b,0x1ee3b4233200a,0x18b214d088049,0x128895c360024,0x18b2422530049,0x10b888247a8a0,0x14612daf21c10],[]),
(0x9430c0805c00e0ce0e19e800c30e06331e,[0x4132d50020af,0x12a146083b020,0x1ae7ace6180a4,0x4151d0928226,0x41599007aa05,0xe7b6243b065],[]),
(0x9260c10848c104d463211091483c0cd832,[0x1c278d4d020f1,0x14c3348172200,0x440955040171,0x2112ad8908082,0x22c2212e08c05,0x46541ed58027,0x16888402229e5,0x20f53567080c2],[]),
(0x9230c1024851431433181854281606b685,[0x2773d882b620,0x1510a1647806e,0x1ae0a0af01d4c,0x1cd5150f01c26,0x1f02986b3814d,0x1c71362803d86,0x32402a61569,0x14f684c542dc3,0x71081845a50f,0x2002254b1186c],[]),
(0x9260c10848c104d463019091483c0d542c,[0x14c6ba06410e0,0x470adaa79a00,0x10b10491780aa,0x2669c4a82de0,0x16c490e688205,0x18f7362338106,0x2112ad8910081,0x1804906e82225,0x8f509c85c406,0x265356f01c50,0x10768d41601ee,0x6a4382d89dec,0x1c27a0ca011b1],[]),
(0x9203c18049414c14a301981488417a0ee6,[0x20f52da228023,0x1c568de864540,0x1ee6a8e218028,0x21132d89190a0,0x14c1b4d0400ae,0x18b4c60500cc4,0x22d438a3031e7,0x1511bcc54016e,0x16c2c22649060,0x1c578da88b140],[]),
(0x9260c10848c104d462119091582c2d502c,[0x87325500316e,0x16d088f0028cf,0x8158931300b0,0x1822220a8b405,0x2c1a5a78c005,0x1ec40d4d89dc0,0x470b56f828c0,0x1ab3283079c40,0x2302a44b0048c,0xa62244b60611,0xcc53a07025a4,0xe25c1ea2b4c1],[]),
(0x9260c10848c104d067211091483c0cd832,[0xc8538247b00d,0x2112ad8400522,0x46541eb004ed,0x4e78d4d89d00,0x14931c8b6820e,0x10960c91038ad,0x18b2a43089880,0x20f388cb0054d,0x202904882a2c],[]),
(0x9260c10848c104d467219091482c0c5c30,[0x873293070560,0x1f0388cd58141,0x1c27b62350107,0x10b88404128af,0x122094f018171,0x8362511704a0,0x1a17880a3c103],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_39 : List (ℕ × List ℕ × List ℕ) := [
(0x9260c10840c90694631110b1483c0dd424,[0x814098554220,0x20f31c4d4814b,0x29615c380224,0x14931c8b7020f,0x71438ac0242f,0x20f32daa488e0,0x1d0680e60a54c,0xa4646090ac08,0x1ec70c078b528,0x8d1410133140],[]),
(0x9260c10840c904d463211091483c0cd832,[0x8d0a98603a08,0x20f3adaa488c0,0x292b16481a20,0x1288b8ac00c8f,0x46541ed580e1,0x1c27a0ea181b1,0x14931c907816e,0x2112852402d82,0x12d300ee60df0,0x1ab541e709840],[]),
(0x9241c10848c946506b111091482c0d5425,[0xc872a22011ed,0x16d398295020f,0x2302244b280cc,0x2c68e09014e8,0x10768d4f081cc,0x312906c5a500,0x22d1b9204198f,0x16c2a60189c80,0x20122d8901caa,0x12a39830011ab],[]),
(0x9203c18049414514a3019814c801f81ec0,[0x12412ce304430,0x227b867011aa,0x1c921ccc08222,0xeb18a2978081,0x416b867511e0],[]),
(0x9260c10a48c1049427211091482c0c5871,[0x1437a0e1101cd,0x16d808ca2bce0,0x14c2190e83420],[]),
(0x9261c10848c104d463019091482c2d5828,[0x46541e122da0,0xe20b56a03e03,0x14939a0b71020,0x83895c910188,0x1700a546290e0,0x4e43c806aa23,0xc371c096858f,0x648a12c038a2,0xe4341cc5012b,0x16d828e623c22,0x16c490e688205],[]),
(0x9261c10848c90494632110b1482c0c5831,[0x1a40b148801c6,0xc371d896802f,0x128895cc00483,0x10964423238a0,0x147698400c1ee],[]),
(0x9230c18248514314361898541806063285,[0x4e61d4d01911,0x1ee29d4d0a0c0,0x109890e208183,0x1cd7a8e6408a0,0x1690060588cc4,0x238812b4148f],[]),
(0x9203c18041614c14a30198948841780ec6,[0xee1c5a823d80,0x1f012daa49420,0x18a1b4c50220e,0x22d72183014ef,0xa43460c00d2b,0xa46422602c69,0x1f01292b69420,0x2303246c2808b,0x41225c75bc10,0x1c543627531e3,0x6c72091018ed,0x1b1431ee280e3],[]),
(0x9206c18041494c14a30318348811d81b41,[0x8f11d690446e,0x20e684430114c,0x1e17206d028f1,0x1ed128ee02065,0x21133169080a4,0x6582daa4bc40,0x144041c33082b,0x22d438a03bd81,0x8f48a203b963,0x149588d0780a3],[]),
(0x95c0c01859808cc8ce61c600c0379e001e,[0x4a0c226380a8,0x1232316d341c5,0x838b1ee2b406,0x10712d507a420,0x646b80f4c56c,0x49540072ad06,0x10b3c1c9081a2,0x1a95ba0723103],[]),
(0x9540c01853808cc8cec1c600c3cf81801e,[0xf161146700a3,0x2115190260025,0x16d73ce440069,0x838b1ee2b406,0x500a96928106,0x228a9e82a406,0x1ae21deb62460,0x414a00f54570,0xc53b02a24603,0x1c468c0f64567,0x18629e2450070],[]),
(0x9221c10848c106906b3010b1483c0dd024,[0x2115a444030a7,0x12860c857022d,0xc80a9ee101a4,0xe1535ee00cd0],[]),
(0x9206c18249414c14a70298148801d81b81,[0x18b4c22611480,0x1ae11d4f62060,0x18a034c51410e,0x2233840f22dc9,0x18f73628114e0],[]),
(0x9206c18249414c14a70298148801d81b41,[0x2c8910e300e9,0x22a0bccb71408,0x18311e047012d,0x1ec41cad8880e,0x14770d01101ed,0x1c921c0208d91],[]),
(0x9260c10840d146106b301091483c05d066,[0x14c1220173480,0x1cb33c413c540,0x1ab81c2603d49,0xa48892b64008,0x1d0334413b140,0x22d1b1e8005c9],[]),
(0x9206c18249414c10a70298148811d81b81,[0x417b96339140,0x6c125c7811a0,0x2d428ee00de5,0x853460958181,0x22a0bccb700a8,0x22d41ca0725ec,0x1818a08e300e5,0x16d129300146f,0x14c034c574102,0x1ec6b8a814547],[]),
(0x9201c1044b0158158b05121508118670ce,[0x14f7344120103,0x1451b5cf82080,0x1ec71428181b1,0x6222dcf4aa20,0x2872980119af],[]),
(0x9260c10a40d146106f309091483c0d5024,[0x1c4120ca8802c,0x14982da703cc4,0x4982d8534480,0x1111302570c80,0x16e33c4104547,0xa46460042d22,0x49290108998b,0x12a39810791ab],[]),
(0x922cc180491940d50f260610390598031e,[0x14d219ee81460,0x2220a12760165,0x1ae53cc428068,0x4c09530400d1,0xe54454f101c1,0x16649e0312881,0x414b0f182006,0xcb8254408062,0x2074ac8312801,0xe4154d619f1],[]),
(0x9244c120483902d44f281090388c05de20,[0x1851250303831,0x891422c59820,0x1c46a0cf0454c,0x1d038ccd03149,0xa48ad0f12801,0x18b8112204426,0x1cb3bd20544a6,0x895c6013304f,0x1ca6bc6831407,0xca3be0b7100d,0x168010a27c42a,0x1e0511c8345ab],[]),
(0x9270c1064a61431633580870c038003fc0,[0x227298d780e8,0x22244ec03868,0x1ca6944f32027,0x1881c4e223829,0x412311103867,0x1ea321ae584a0],[]),
(0x9250c04648e14314b3500270c033f7c000,[0xcc891c218029,0x2273caa301b1,0xb1609240806e,0x223454f181c4,0x14e134cf2a020,0x644818530a0b,0x417298530daf,0x1517b968100c1,0x18a2b441381d0,0x1862444103869,0x105a54721503],[]),
(0x9270c1064861531633600070c03601bfc0,[0x10c891c248023,0x1475be05434c0,0xc58356a03cec,0x187825a6200a3,0x16c4c22428066,0x224454f201c3,0x83444014b04b,0x1028840e229e3,0x9140c090b162],[]),
(0x9260c1224071419457281110688c06da01,[0xac8a12370820,0x22a0a165701e4,0x12a598af004f0,0x109895820806f,0x1510a16520dee,0xc82342e03d8a,0x624c60c59005,0xaf72a213ad00],[]),
(0x9241c120407141945b281030688c075609,[0x814314d1c1c0,0x1e129d0a035c9,0x10b014827c46a,0x18b3422900c44,0x14d784c7041c8,0x1463b5707900e,0x20f398205a5aa],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_40 : List (ℕ × List ℕ × List ℕ) := [
(0x92b0c0064861331433580070c430783fc0,[0x1aa7b906100a1,0x10a32db001caf,0x17042546200a3,0x22c189203b881,0x10a5c1e51b4c7,0x1ab43e0a300e5,0x191091c03a443],[]),
(0x9244c120405901d44f2a111038cc05de00,[0x2231216523c20,0x2301248c59820,0x128895827002f,0xea1adb079805,0x1c3534a7201e8,0x1ee31e295140d,0xc82362e53d80,0x16e79e2951805],[]),
(0x9264c120007901d44f2a111038cc05ce00,[0xac8a5027802e,0xc782daa4bc60,0x1aa190e603a08,0x16e794c78a920,0x8f7314d020d1,0x1a6810ea0386c,0xea1ada62be00,0x8b180223460a],[]),
(0x92c4c01641a10d14a34400730076758220,[0x1c36a98238028,0x1ea7348240027,0xac1b4c280027,0xae600224c5a7,0x10782daa03c69,0x4104465230cf,0x2c288ed33871,0x220131ee2a426],[]),
(0x92a0c00648610f1433500070c333ff8000,[0xcc28a040806d,0x14f6b8c238028,0x41230c58b460,0x2304ad8339480,0xd12896408c0f,0xcc1941013481],[]),
(0xc8132218a60603c8825061813231f7c300,[0x1af6092428061,0x1867920250023,0x209728a77b100,0xe88a56d7140a,0xc582de24002e,0x14d4c58438068,0x1c85c2262a807,0x1c83c22a2992b,0x1b0594223b008,0x1308835b5f0,0x837b0c24802a,0x1268a88343c0e],[0x8c1ee6b16a4a0e628c410100246910,0x5a58733e25821cd50403110024ca40]),
(0x98600c31330606041c43a0e87e03039df8,[0x10910dd178030,0x627c2214b900,0xcd59d8501148,0x855322933c07,0x2110a50f70043,0x1ee1c22200528],[]),
(0xc4c04070503c81f3001c20fc0380e39df8,[0x12a1c60268580,0x85598e8539e0,0x43831aa04429,0xaf390065b50e,0x16831c0e7b0a4],[]),
(0x98600c3103c780041c43a0e87e03039df8,[0x2111b9e202428,0x62725018be00,0x18d398aa01170,0x16d628c479ca0,0x1446ac05344ec],[]),
(0x878000f13300663860f000e07070e39df8,[0x1ac1bdc100a11,0x626c22f0302e,0x16451527620c0,0x417b1b08b864,0x437c60c6b820],[]),
(0x9e0003c1cc0198005c0782e0f171ebbe00,[0x1ee20c2201630,0x6289481741e0,0x14732d0c7a5a0,0x10d6256771940,0x1ee090b118050,0x1cf28e2281020,0x1ee20c5181401],[]),
(0xc8300780a0663c0c0a81582300d18536c4,[0x1aa3c58101068,0xf02b5ec004c3,0x20a091ee1804c,0x10f3b125500c1,0x23022c23039a2,0x438b8245c140,0x477a42804546,0x1af33107804a0],[]),
(0xc8300780a066304c0a81582300d18536c4,[0xc143dac040e2,0x1913b54101068,0x20761423301af,0x432382a8022b,0x1262bd6e38808,0x21122c2d70062,0x1ae58cc520211,0x148385316080f,0x1ae5c22430065,0x474242a03e26,0x1af62205380c1],[]),
(0xc8c40630a01ef000d201e30072437c0c20,[0x2051b98f100c1,0xc9229ec020b1,0x6d3c1624002c,0xe61a18f5aa00,0x1a381c414256c,0x1a5224416022a,0xc9628856c5e8,0x1887c1401b4c7,0x512040d72d25,0x858b94613c01],[]),
(0xc8300780a02e3c0c0a81d80310c181b28c,[0xa63bdac4c100,0xe12b5281c4c0,0x81839a314560,0xa20a60603d68,0x628902b541c0,0xf061483301af,0x22f4a80771102,0x898b8ea5bc62],[]),
(0xc8c1060ca186f000361841c31296d70201,[0x1ec1912a02041,0x2d82d88280e6,0x1241298f8a060,0x1241a82f8a182,0x1303a0ab781ac,0x438b92033ca4,0x41190a6641cf,0x170285a73200e,0x2017a1c062c87,0x1a348a255180c,0x700b98f29006,0x571a0b8b422],[]),
(0xc8130618a50603cc429041823c01f7c300,[0x4123dac04069,0x4d099848006b,0x1a930a240806b,0xc55c12270028,0xa7821ec5a80e,0x189790a21802a,0x1a582d8238028,0x417b00483465,0x16871cd12b410,0x831258f32820,0x12d218418ac60,0x9199510b882],[0x8c1ee6b16a4a0e628c410100280513]),
(0xc80c0466aa060f080f20067803cf81801e,[0xa62354764460,0xca2bce410061,0xa61298f88c20,0x2233e2a638a0,0xa653ce408062,0x1e722a002b866,0xcc2bda410061,0x22c080c54b448,0x64335ec040a7,0x2263d282b806,0xcf2b14218024],[]),
(0xc9300586a0663c040e0658730c01863fc0,[0x18f3a14228026,0x1c41a6228002b,0x1a982d86200a3,0x1a28a90723003,0x224b98f1a804,0x1ed62206500a7,0x22545e8180ee,0x14762022045ed,0x71539a40ac02],[]),
(0xc89806c0a0361e0a06036c01898c0315a9,[0x1095398f18022,0x10d8106260165,0x1af3b0a4040c9,0x242b1707a1a7,0x14d3262238c0c,0xe67b00553489,0x221c50b501c9,0x2234882e6ad40,0x223700495b541],[]),
(0xc89806c0a0361e0a0602ec01898c0315a9,[0x1af61e0530089,0x14e484430222f,0x4f6212a83804,0x14d4c586008e3,0x12872a020b06f,0x1c8804430296f,0x2253a2342d2f,0x2270c1142d2a],[]),
(0x8e38038ff0387e07e0e0381c0000001df8,[0x18e12daa04023,0x6188928680ee,0x18b7060a111a3,0xc5201507b169],[]),
(0xc4303181101c7010c081c07c030186331e,[0x2838a29281a6,0xc51060a3b808,0x4c880e8519ae,0x1808b4643bd48],[]),
(0x66089c20821a0ce4a02234160139681226,[0x22819b1014e4,0x18d12a255a020,0xe51456d30c20,0x1862c5e812401,0x8d11d4b03830,0xcb209ec39401,0x415b1a524540,0x22844866b0e0,0x1074c1c38b406],[]),
(0xc4184303c020980667c00c2192288550a5,[0x887856533920,0xa972c281bc80,0x663b43150190,0x1661410f69140,0x6f395500ac09,0x14e04563425a2,0x837140c4c02b,0x668298d7c4e2,0x2116a982180c7,0x885bdc9104a0,0xc3c0253106d],[]),
(0xc430420dc040b004db0338130082b70609,[0x8f1194b44060,0x4c339044c405,0x1711902e1340a,0x1013b5318018a,0x15955071de3,0x2261248e03068],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_41 : List (ℕ × List ℕ × List ℕ) := [
(0xc4184305c02098464fc00c61a6088c502c,[0x1f1520e648820,0x8372d8d4c005,0x1022902f0192e,0x14c3342700e30,0xc33c6010298d,0x1454856f04103,0x14c6c603304e0],[]),
(0x88c38861186230c0fe18618333379e0000,[0x647460a28126,0x417ad88300e5,0xe8641aa08122,0xe8641e14ac4a,0x41641e8180e4,0x1e20ad88280e6,0xc240414a06a,0x5099eb1c444,0xe8831a90bd42,0x149239908b460,0x12a6c18700d0e,0xe8831cd12541],[0x83e2d5398311cc10148942c01c880f]),
(0xc4034219c100a4103f8616023331ff8000,[0x83138a60442b,0x8b1bdc24802a,0x8313dcb02425,0x20e600226acc7,0x14e0456938c8d,0x14f5a6071a004,0x2304314d300e5],[]),
(0xc4034219c100b4007f8616023331f78000,[0x6412caf0282e,0x6428a260b80f,0x230634a83a8c0,0x2223cc50406b,0x14783dab42405,0x22b525a0238e3,0xcb0ba0023443],[]),
(0xc40c40e1c200e040f7182824c2af810085,[0x642b8275b0c0,0x4942991781b0,0x14883dab08049,0x20242d80511af,0x18538e292002e,0xcc21c4e0c403,0x1667944023943],[]),
(0xc4134219c100b0103f8614013231f7c300,[0x14e224d15b460,0x1cf590a248023,0x1453a170681e9,0x41239eb01466,0x166209400c06e,0x10d831463c405,0x1d0289ac59801,0x2097a8a703568,0xaa83da70a50b,0x1660920f72843,0x1ee5892408065,0x1457c12743560,0x1453bda980d0b],[0x541a9714c489d0f58c410300283510]),
(0x880fe0802c1a0f38c0a00984f3cf800cc0,[0x187190cf080a2,0x12812dae04430,0xcc2c1e45806a,0x2242dae8012c,0x41425907016d,0x414ba0b3b10d,0x418312823563,0x4169d091c1c4,0x12e135683c420],[]),
(0xc4034099c200c4103f162a0432cbf04c00,[0x4122caf74060,0x441840571deb,0x2116a4c860145,0x222bd8918204],[]),
(0xc40340b9c200c8103f0e2c0430fde040c0,[0x64138c75c420,0x642c5ea71807,0x1641bdc250025,0x22d4158e51c09,0x645bdc150045,0x12a435f089805,0x8333e2a11401],[0x5a586445e53b88d80403128025022c]),
(0xc4034099c200e4007f162a0432c9f04c00,[0x41238a70306b,0x832894f0ac07,0x2114a00d51985,0x11053dab280c9],[]),
(0xc4034099c280e0103f1628053309f00f00,[0x8312d2f72820,0x20e014416ad86,0x831256f3a820,0x16478c0613941,0x1c23840522d83,0x1c989c0c205a3,0x8372e20128c1],[]),
(0xc4304099c200c0c0bf06286703cde000c0,[0x8619de270025,0x64144c753820,0x41824cc79c0a,0x8333dc508162,0xd1389c460061,0xca13c6402c30,0x833992173c45,0x2253b80d1a184],[]),
(0xc04530311c0606091a90c8c385ee201809,[0xad33e240b160,0x6a81d020b1c0,0x71120ac7008a,0x1065a491801ae,0x2035082743dc0,0x22148166715aa,0x8533e2d3b160,0x242bd6d380c3,0x667ace123a05],[]),
(0xc0163303124e60085a3041b806090b3a41,[0x4f48d650410c,0xc451c31035d0,0x6b2bdd048048,0x16c4be2d10105,0x2c8a54468c08,0x1e540d6264120,0x227718815b540,0xc96222d7ac25,0x1890b46043c91,0x8651c018362e],[]),
(0xc40340d9c200c4103f162a0432cbe04c00,[0x22238a70306b,0x457840449c70,0x2229e0920183,0xae19c416b091,0x83588ce09c0f,0x2004256f6894c],[]),
(0xc4134099c200e0103f1628053309f00f00,[0x85708cb3bc01,0x6413dcb01829,0xa0831614384d,0xc0545634388d,0x1c93918218031],[]),
(0xc41340d9c200e0103f16280530f9e04f00,[0x4b0bdc428070,0x83139eb39820,0x167708c408065,0x227ace42b870,0x2084954f62c0d,0x6e21d6189446,0x8312cee0182f,0x22d4998753808,0x1ee590a218026,0xeb1388329820,0x22281c779190,0xc04a8f1791a8,0x833016f38951,0x835984e51c2f],[0x5a586445e53b8905040313402424b0,0x2c48f724cb3a190504031340243430]),
(0xc86041398419c021b1481c66cdc00040de,[0x18733a0220023,0xe4198a8601cf,0x416a5c08322a,0x6463dc7594c0,0x416a20071d51,0x4172187880cd,0xcc09d301bc4e,0x64714c78bd00,0x224c22a601a6],[]),
(0xc0344097c200e010cd05a987433d600206,[0x4e09a24280eb,0x8531de270023,0xeb70985880c1,0x8b1040f71951,0x1632b1e870206,0x415b95131005,0x714b48763808,0x18f820c500d69,0x1638140c7b906,0xa4139e688c27,0xc12886e590ef,0x8b1040a345ee],[]),
(0xc41340d9c200e0103f1628053309e00f00,[0x85139eb39820,0x8512cee0182f,0x641256f02827,0xc08a9c36ac88,0x225ba00230a3,0x14e398642ae2d],[]),
(0xc40300f9c2004c103f0e2c0630fde000c0,[0x6413dcb02826,0xe689589201a3,0x6411de60142e,0x1ea2ad281c004],[]),
(0x80f0f800186033023d98466c083001b300,[0x8088a663e03,0x12801c6434165,0x1202a8f0690ce],[]),
(0xb10398601663302b008641903306180cde,[0x414c1ee401a7,0x8a1c608280e6,0x496840b721f0,0x646b8c54a810,0x6482548700ed,0x107825440c462,0x149440221b8e4],[]),
(0x9301c08844892c12d382084a872844062d,[0x413a98d2c1c0,0x838bd0b024ce,0x230310a803162,0x2035a14930025,0x18f110ee845a6,0x8a6be004ac4e,0x18b44226010a1,0x352dcf0c525,0x818258d5b808],[]),
(0x9301c08845890c92d382082a872844022d,[0x183320e1038b1,0xf02882c034ca,0x483422523160,0x16128e08024ca,0x4e79c915300d,0x20e4b5040b00a,0x23032d8502044,0x6c38626020ae,0x16788c45028cf,0x48590a603211,0xc58a04c5c0e3,0x10261a0522c31,0x8a7b5604c04e,0xe86442670ca4,0x8a6a44072e0f,0x1a07a889141c7,0x10733071038a1],[]),
(0x9304c08444892d12cb83082a8708040633,[0x1f01ada901146,0x828bd0b724c0,0x1482c04b02461,0x266460438105,0x1e519d660444a,0x8a481ae5bc30,0x12658c8878202],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_42 : List (ℕ × List ℕ × List ℕ) := [
(0x9302c08844890c92d382082a870844062d,[0x16733ca312a20,0xc12c60838183,0x2f71d2a8b460,0x4882d8601489,0x648a1eb724c0,0x2072882a3340c,0xc14147181d6c,0x12753461101cf,0x1277b46a105c4,0x1078b066700a1,0x16c34228010a2,0xe97b46e10540],[]),
(0x9302c08845912c12d38208429718240233,[0x22233067038a8,0x10132d842c600,0x20350968498a0,0x278b1e0335c5,0x282422b614c0,0x1462896800e07,0x645c520439e6,0x16728c3103cca,0xa43422c0202b,0x22261d0600cae],[]),
(0x8c1ce300131b04e80c304c1106cb80401e,[0xec8154220023,0x18b2c1e410061,0xe65422218024,0x64694c75c00f,0x22430ca5c009,0x86c569709e6,0x64795cd61c0b,0x14d0186e89c88],[]),
(0xc41c40c7c400c4117231d006cec260401e,[0xe41ad0e780c5,0x4159d25701e6,0xaf59e0408062,0x4131db15a9cf,0x1e20ad49380a6,0x2220b4e6481ca,0x41339e78816d,0x414bdb12994b,0x221134ee4b0ca,0x6459a003a1ee,0x2220b4ee500c9,0xc7239eb00468],[]),
(0x9302c08244b12612678088ca4588106823,[0x461b12d041c8,0x458106c01d0a,0x15109d64715e0,0x21143164180a6,0x20e6a583008ca,0x2290980870d6f,0xf013144180ad,0x1072444c08ca0,0x468258d43860],[]),
(0x9308c0a0445920d24f88090a4438124e26,[0x14812c9002425,0x643312d441c0,0x16c4460218026,0x1d06906652580,0xc57c52b72060,0x10a140ab02424,0x16e794c30452a,0xa68adcf0a468],[]),
(0x9304c08445812d124b82012a9708048a65,[0x1862422869420,0x830a4d07b500,0x10c2460601422,0xf0195a05b146,0x1b1604ee33c04,0x435a9007a4a7,0x16d50c07499f0,0x12c20030721a2,0x18b4162231c10,0x1a2701e93a88c,0x838056933d0d],[]),
(0x9301c08444890d12a384084b274884062d,[0x416b8ac4a0e0,0x10332d8500611,0x1ab80d2a2bc20,0x1b13b1ee18045,0xce1440879187,0x18b82065044c1,0x4331d850362f,0x1032c22c080cb,0x16c820650c4c9,0x682b16188206],[]),
(0x9302c08845912c12a30088cac718240313,[0x12153e0b7100d,0xae69c0164542,0x2223b0061a0ae,0x8774401619e3,0xc94406c2004b,0x8532d880c220],[]),
(0x9302c08245912512a38408485708041665,[0xf02b4c203143,0x4b810a602149,0x8532c5002911,0xcd61e02728a0,0x1310bd0b70c80,0x834262103d70,0x1417a4ed581c4],[]),
(0x9302c08245910d12a3840849174884062d,[0xac3983102062,0x16c2a06604601,0x6e3bd81045aa,0x10a124d002c8e,0x16d00d2f80545,0x23032d8522060,0xae60447881a8,0x6e3854f625b1,0x1a6640e2028a3,0x1cb226207850a,0x22d18587038af],[]),
(0xc5844407118612160dc1c50403091a0ee6,[0x16943dc280023,0x414a0eb701ea,0x15030c80425a5,0x16479c498002c,0x16a424ae10061,0x224bdcb38104,0x2032b10b33c0d,0xef811696082d,0x2912d4838dcf,0x222262a7b807,0xcd6149182803,0x224a0ef5116e,0xc06c46a238ac,0xa61b40c4460a,0x530e2d4298e],[]),
(0x9301c08845810c50b384084a2748a4028d,[0xa66442342ce0,0xe478c51519c0,0x1a33a9857002f,0x1624101183cc9,0x1e8726246ac40,0xa432c108a903,0x18a2b46783820,0x15178c0b3948e],[]),
(0x9302c08841192c10a784088a4708640354,[0x65431ed89c06,0x1ab2a90f12410,0x1268050410d60,0x1461020b090a7],[]),
(0x9302c08845192c00b784086b0748840254,[0xeb28daf32811,0x188814266c440,0x1b1015c7431eb,0x151190ee5bc20,0x1840c608180ce],[]),
(0x9304c08445812d12ab82082b07182402ad,[0x502214960166,0xd11316801487,0x1e2539643c520,0x183815a141c06,0x15178827599c4,0x1068ad842c040,0x36c1ea2ad21,0x230314880b160],[]),
(0x9304c08445a12c12a38408893708048e16,[0x2302982859180,0x10d2c0411a580,0x447c52b0202e,0x1c53b62c00443,0x2115982523100,0x223619c0290e8,0x6b8192a40085],[]),
(0x9304c08245810d12a78408492618840a65,[0xa45c228008c9,0x258b16638d00,0x22a23cc171d60,0x189835021b8a0,0x297adc41a140,0x8c40221119d0,0x229121e402dc5,0x1c6884803a90c],[]),
(0x9304c08445212c12a38408893708048f16,[0xa45c6080182f,0x2020a1a54818b,0x440a62e401eb,0x1ec395c20062d,0x2045a4ca08c08,0x1058b16104046,0x828adcf0a408,0x1b1115c70818f],[]),
(0x9308c0a0447109525b880908666c00e049,[0x411c22803166,0x6e11591020e4,0x6e14485020ec,0x18b0991180860,0x91395820206e,0x1c31158489d00,0xa5a4c17b605,0xa491ee69cb0,0x10612d8388605,0x18b1c60830041],[]),
(0x880f88e1801ae01532384064c33e603300,[0x4e09e0428066,0x1a20a9c6600b0,0x644b0e0409f0,0x2271da61a8a4,0xa671da28802b,0x644ae003b90f,0xe5339eb08e22,0x1281be0c0288b,0x1cf3acc520223,0xc50b4ee0444a],[]),
(0x88638e01028203d07f880c00f8ca667000,[0x41215eb82460,0x417912b1940c,0x2020b0a430067,0x15172da82bc09,0xe072606289aa,0xcd71d1053009],[]),
(0x880f8e21801a1b1173880066ce03e1cc00,[0x851a4eb081e2,0x8379d253056c,0x122095aa201c3,0x64641e7100c1,0x22495ae1c144,0x832a4ef0b162,0x4172600511a5,0x832bc415b127,0x1eb2a4e38988a,0x1841c1e6100e1,0x115a8c84b5ee,0xc03b228235f0,0x8361c403160f],[0x5be2d3399021d4940c41014018451c]),
(0x880f8e81801a1310f3800063cb09f80cc0,[0x64640e228026,0x189389e468061,0xc523e0c0206b,0x416a600511c7,0x640b12783c45,0x1841c1e6100a1,0x12a3b5710b9e2,0x1c75357110121,0xcb2bdd118104,0x1515a50e7b407,0xee5244158db1],[]),
(0x9201c08c45812a12cb81088ac718240313,[0x4c3946672220,0x1216a8907ac0e,0x1c62b04708e20,0xa05994141e02,0x16c3149108110,0x2369c80719ec,0x18f73623010e1],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_43 : List (ℕ × List ℕ × List ℕ) := [
(0x9620c180496043c13f21a208cc02780f00,[0x412257002871,0x151114ef4b820,0x22242290146b,0x648a50c11801],[]),
(0x9640c1064b804f02f3462603383806001e,[0xd12a18220023,0xe8081cb32845,0xc92c2243806c,0x83442255a4ca,0x480c56f281c6,0x22331113b8a0,0xa68a12408062,0x1c20ad8d400ef,0x1c20b50f3816c,0x22721af28171],[]),
(0xc80c2703900a62918a28f001c60a06708d,[0x1c7098ab54220,0x8c40c4f6c120,0x2270ad46289c0,0x8963da301502,0x41899285bd47,0xc94083179d4c,0x6223d2c8010b,0x36958474121,0x1e28188c5a007,0xa81a42d7c404,0x1024b22a79804,0x20b2bdc721803],[]),
(0xc8032711904260d1822c7081360a01ed26,[0x1ed1258828c20,0x1a84b0821802a,0xa8224228bda0,0x1aa48c910390c,0x1091308d7a820,0x2246a8ae49c08,0x1af4886808185,0x1ed4242219591,0x6a8b4c0431c9,0x1056a4228bc83,0xc03c1437b1cb,0x15140c8d03926],[]),
(0xc980246190125c1132054618005980968d,[0x104589e971a00,0x189320ef6c0a0,0x21158c4409dc0,0x23058c44080ee,0x16a1b8e408a20,0x1804160f68526],[]),
(0x889824c1940a1e041a036c01898c0315a9,[0x11172d420806d,0x1287414103062,0x1a951dd160026,0x23012d23785c0,0x22c3a5aa784c0,0x1e88106260165,0xac2360838406,0x16a745030082d],[]),
(0x889824c194221e040e01ec01898c0190e6,[0x21112d2e78c20,0xd07912260025,0x22872d4d08062,0x1af3162062ce4,0x229129e671c20,0x1b042d8570083,0x642b17068107,0x22c325aa00cef,0x18d3954332004,0x12d88cc773140],[]),
(0x880d2701904a619182287001628a275601,[0xc174140230eb,0x1ed1a44804585,0x1e41186b60208,0x313b92a2b40b,0x4120c0b6160d,0x1236035158e],[]),
(0x888c24e196020f040e21e600ccc6000cde,[0x415c5077a9c0,0x228389aa581c1,0x83330ed7a0a0,0x1c20aa003a131,0x3231687c1a6,0xa6230ed0286f,0x14b389ae08111],[]),
(0xc80d27059080629182315020c61a067045,[0x1af6212408860,0x18b1c12403cae,0x10b7a4c224403,0x1ee80567600c3,0x8362201681e9,0x1246b0401bca8],[]),
(0xc860270990227810620e700601826e4c1e,[0x417460b500ad,0x416b1c04c147,0x1ed3a4c810181,0x12a8b40813061,0x16e894040c062,0x22524a063e2d,0x14e2c40313481],[]),
(0xc850201f841a171c438001e6ce0381cc00,[0x641458d01829,0x22216290286c,0x64635e6080e2,0x418b548181c4,0x1916910218026,0x64614cf080e2,0x228a50a181c4],[]),
(0xc8602701902270504e0960862182cc5438,[0x16938901345e0,0xe43316f0410d,0x2093b04378026,0x2302ac62005c4,0x48b90d59945,0x82714d08bd60],[]),
(0xc988240f908260d182324078864a01e1f8,[0x1a610e2a43820,0x1af4088c18121,0x16f820e620c09,0x1af4a02258d84,0x1af4246260024,0x12f4317008082,0x22635e850d20,0xd11a967101c1,0x221a90f6b0d1,0x22e1a967014cd,0x1a61a90270031,0x2047ad8939500,0xee598a08aa03,0x8943170695e0],[]),
(0xc860270190327810620370060110cc45a9,[0x18b83c01314e4,0x22e1296069483],[]),
(0xc80c2407908260d1823040f8864a81e0d8,[0x128135ec89020,0x1267a00b0c602,0xcc10d0f54020,0xa05b9243b611,0x1ed4b02220d00],[]),
(0xc8112701920266101a307003805c0315a9,[0x8f341202b04b,0x1e7814c402561,0x221501c742da3,0x16c7a204088a3],[]),
(0xc80c27018092631182285021c23245f046,[0x2a134d1621c0,0x1281bdac02887,0x1301ad84389e5,0x47339708940a,0x21172c22280c7,0x1a74822a2b903,0x1301bcab200ec,0x141899a2031c8,0x1a61062a621c0,0x51ada93c490],[]),
(0x881c2701928263100e307002c13c01cc1e,[0x2305b9e238026,0x83598a70360f,0x1af4246401991,0xa03b6035308e,0xc022d2f84467],[]),
(0x38c0c2a0e06080c04d907401c033964c1e,[0x12b215ae01c71,0x20e230cd5a060,0xa83bd8270029,0x2071216c53420,0x835c1cd89980,0x64714c95c40c,0x22853e0230029,0x1077a9c00b522,0x22c5c0a410061],[]),
(0xc9802439908263118228c158162a06548d,[0x1e83408c5a440,0x8c1b5e850920,0x16d095098806e,0x10f4ad8409870,0x1ec4120618049,0x10c23da914066,0x432322a434cf,0x1448b4c21b005,0x20b784c743809,0x1a61290c71011,0x16d0950374520],[]),
(0xc9802439908a631182284158062a02f08d,[0x694102d0158f,0x14d89023130a0,0x16c4406903c26,0x22c6a90121862,0x4b31d0f8820e,0x1ac4102302922,0x2255386102da7,0x413322a83408],[]),
(0xc9802439908a631182284158062a02d48d,[0x1aa88483030ae,0x16a894c7181c1,0x1aa2848373220,0x10f3408c0244b,0x10c790021b4c9,0xad884830254e,0x6c4102d3292f],[]),
(0xcb002871a102c6031051e06c4a031c10e6,[0x227c08a38128,0x1c78a0030c162,0x1113b80b09862,0x149235e510181,0x1ea2240c0c0a2,0x2093bc0c0a862,0x1852256078daa],[]),
(0xc9012439908263018a284178062a266486,[0xc460868045ea,0x1af425840046b,0x14b714d168ce0,0x4b3c226021cf,0x8d515818a403,0x1623422e400ef,0x16a894c7181cd,0x1ed1a5840050b,0x14b8b86d31407,0x312b88a009a7],[]),
(0xc980242d908a0391a22840b8068b035409,[0x12a68dc1600a2,0x1c4398b182960,0x411b5454ba2c,0x6e695098802a,0x22a2b4e1181c2,0x1851a92d20440,0xe5c227404c9],[]),
(0x5019c980091286b30890e08a11829c9025,[0xcf091c82816d,0x20f50c8d604a0,0x20b2998204481,0xca809a548091,0x111389c96180b,0x22f61d6853803,0x12f7006d3a828,0x2a1b5e581009,0xcc12e0540091],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_44 : List (ℕ × List ℕ × List ℕ) := [
(0x88432459930203d24218418133fc6e0000,[0xcc690e250023,0x22c221aa0246f,0x222219e502c6d,0x64134a664420,0xcf114640442b,0xc8895447006b,0x4163cf01ac04,0xc888d6f224aa,0x1603c0c271429],[]),
(0x5740d0e00461a0e0ce460603cbc801801e,[0x1862be223802e,0xc57b06e144e1,0x1ea4ad823802d,0x417a8c55a189,0x834441240a3,0xe8201ab2a866,0x2252d8f41530,0x14b489b07a001,0xe07b96d61126],[]),
(0x84f016061e1ecc130e606000c0c1863fc0,[0x510b1c44806a,0xe05a0a612a01,0x83645617b84d,0x1c41ae228002f,0x837c56e60a0d,0x120628222a226,0x2e589e43c468,0xc56812a8218f,0xe05a022329d0,0x1c582c83405e7,0x22c180227a88d,0xb3b8d013d01,0x20f580642b5c6,0x418b1c44806a],[]),
(0x9e0000f8c1e18cc60ca1b194c30e00001e,[0x413c566780a9,0x417a54838211,0x1e1125508a167,0xa63b44b22803,0xc50344b61d44,0x647458049907],[]),
(0x8c3007060b9ee001cc27c1e700c9803300,[0x5121d4172460,0x228a9c440069,0x838a8e27802d,0xc5125c742c20,0x2229d09744c3,0xc54ac474382c,0xc53a60b0b002,0x4121d5172460,0x1a25446441c29,0x224247131d45,0x22325c7044a8,0x10c02d4d2a5e6],[]),
(0x5230c98008628c33008641901c0631328d,[0x20f331a1100aa,0x1ab325e1138a0,0xf000d8520551,0xad098700292f],[]),
(0x5230c98008628c33008641b02c16113685,[0x15109188180f0,0xed08de52014e,0x18e43e2712c20,0x6c09e0588148,0x1d06a42414460,0x220711623a123,0x6c504103c4a8,0x22f431c712c20],[]),
(0x5218c8c008328631808340d8160ccc45a9,[0x16d425e1038a4,0x1894417120025,0x20f2b5882002a,0x18f590e642805,0x1b0494440a808,0x12f42da4080ae,0x1f0231a8004aa],[]),
(0x5230c98008628873008641902c0611b2c6,[0x1f0331a22802a,0x1d048c442b620,0x1053bc606394b,0x12c0ae0689440],[]),
(0x5230c980085a8c73048361046306d40222,[0xe48a5881002e,0x646c1c934440,0xe21ad31005c5,0xe44456170989,0x75a0717a5cc,0xc96c0a22046a],[]),
(0x81f03018c6660cd802801e1f003061b31e,[0x1283b5c430065,0x1071a58d218ae,0x20c300223a8a8,0xa66b128100e1,0xc5824413b5e8,0x1072a58d70cd0,0x1800b55131045,0x227acc58b60a,0x647022a3b168,0x103244f42ca7,0x837262043567,0x1e20c22b28146,0xe84b5c430065,0x2253d8081a2b,0x1073258d810a0,0x417c22b28146,0x1896a0e32b886,0x18943464300e5],[]),
(0x93c01818786330f00c18060333379e001e,[0x1e20c226400a7,0x1c41b626500a9,0x8373626500a9,0xc56b82f1c604,0xc57c5a3091c2,0xc583c6e0c5a2,0x1493816c8110d,0xc583c22744ed,0xa66b8837c530,0x417c226400a7,0x16c3812a11101,0x2004344f518e9,0x16c500e820923,0x1cd800a6491ea,0xa68bc8e13401,0x8e00ca64b62a,0x1ae8154930cef,0x1a92b8f0229e3,0x1b07b90732925,0x2203cc53c228],[0x8c1ee6948c5a92838c4101802c9150,0x7ad4d82501045831148733801cb340,0x7c1aa5a5116040311cc523801cd1c0]),
(0x813c3180c781b318328606130c00618cde,[0x14b7c22218024,0x12f82dc220023,0x227adc953611,0x1495c064115e1,0x20f0a54371162,0x12a7ac8311e01,0x225c22f4b940,0x227c22a73169,0xa0498646a20e,0x34116a340e5,0xe8600a6891aa,0x835c1074954f,0x224b96f6c600,0x901a54b281e6,0x415460f63960,0x16e1293088c2f,0x107300646a8ac],[]),
(0x813c49811782033330984610cc00618cde,[0x1cc8ad4240027,0x226460a7b40b,0x227452b53c0d,0x1d06a546080a2,0x12c7ae0218024,0x228358a4c40f,0x41735698bc0a,0x64480a67a20b,0x3610e879970,0x64580e879989,0x83800a67a12c,0xa051907811cd,0xa67292d3c008,0x12a6ba01308a0,0x113d4d6460b,0x18a9e26c18e,0x201262e7b570,0x1897ae0311020,0x12c7c16100864,0xc5381ca1b504,0x834018b33ce5],[0x8c1cd5a92428c4103d883980242505,0x8c169711aa28c4f604083980242511,0x711698c0aa6bd83104083980242541,0x5a5c48960d5040313d883980248a05,0x5a630734855040f60c483980248a11,0x736305a54523d8100c483980248a41]),
(0x5230c980086a8c73048641902c06113285,[0x1053a96c1bc20,0x8c44541140e0,0x6223a0d88128,0x12889162081c3,0x474398f88164,0xe988d60215c1,0x16a3bc2c01905,0x16a63c25018e8],[]),
(0x5230c980086a8473048641902c06113685,[0x18444541140e0,0x6b385d102505,0x4323a0903628,0x1700258229a21,0xa41a930005a7,0x1d04b62310086,0x12a8342430065,0xa8385ec1816a,0x474398f88164,0x16389d20095c8,0x1d10a12458867,0x14b2bc2702186,0x8580e2169d2a],[]),
(0x8d300586079eb004cc07c1f30c01863300,[0x1c41a6228002f,0xc54b98b09e02,0x228a9c440067,0x64545217b84d,0x1c1489e42c466,0xa0398415a50c,0x1662b1c938208,0xa64ac41821cc,0xc55b1c940607,0x220128e81b424,0x647b951489b0,0xe8600a66896a,0x6e4916f14601,0xcb2b1d040127,0x13073ccb23003,0x16c800a67a12d,0xc3ad4d33d05],[0x7aced4c58e80c48214c10280182117,0x7ad4d3c58e8250100c4521801c2133]),
(0x52d0c838081aa8303089c47002c1f7c000,[0x4122a2604065,0x3245ec71962,0x41899301b404,0x838996c0bc02],[]),
(0x520cc8600a1a9331c081c078030e60331e,[0x15139a0260025,0x647a14d5c00c,0x170220ec04469,0x1a74c0830a902,0xa61454773020,0xee1153132c20,0x4134547740a0,0x1894122b19c10,0x1496c04119c04,0x14b7b0a621c03],[0x7c2295914d2b983120e10180290544,0x344af4ae0d5388101d031300258844]),
(0x5203c8180a8284f070b04c1800cb81cc1e,[0x148141ed61820,0x189115100442b,0x16a63ca410061,0x1f12398b32060,0x149834a230027,0x1e9435623002e,0xc589c8382809,0x10a7b58134040,0x170120ac4c420,0x20f1290d0182c],[]),
(0x5206c98009428172209846108c00a71789,[0xe92b8316ac06,0x1853aa217c008,0xcf429c7134a0,0x1891902b14410],[]),
(0x524cc8e00c1aa332c0a1c070030800331e,[0x22321d1524a0,0x162344e8724a0,0xc50aa2803047],[]),
(0x52d0c838091aa830b089c07000c1f7c000,[0x8312a262b020,0x1628912e31403,0x1ca214410346f,0xce244220246b,0xce1446402c29],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_45 : List (ℕ × List ℕ × List ℕ) := [
(0x1833c0782a18e0d531c64604030e00001e,[0x912d4838e01,0xa60348f129cc,0x9148d405bd07,0x832b94f3c4c0],[]),
(0x660cc1e0081e0017008786733001e7b300,[0xc57a1ac74407,0x41225b00446e,0x226c4902a406],[]),
(0x18cc43e0287883d4cd19d810000061b300,[0x16a088c518230,0xe82bd2e530c0,0x161488832c011],[]),
(0x183340f82a18e0d531c64604030e00001e,[0xe84ac9110061,0xcc2b4e27802e,0x1401bcc58b488,0x2241a5cb400ea,0x22534e5430d0],[]),
(0x9cc43e0287883d4cd19d810000061b300,[0xc54394f4c4e0,0x648098b52401,0xe81b52c0388a,0x2258cc582924],[]),
(0x660cf0600a1870183266060f03c0600cde,[0x8f1b906580aa,0xa67b90361c8d,0x8333ce802cae,0x414c570680ec,0x12280411530eb,0x224c1b1500eb,0x22625ca8ac0d],[]),
(0x1e30f18009e04cc43081b99c300618001e,[0x2062a56220023,0xe8638836c40f,0x83625463c0a8,0xca2b2046806b,0xe88a5e218024,0x1a062d0f309ca,0x8302545440c7,0xd5bdcc12141,0xe87b6226002e,0x2283a5e220023,0xa62418a4ac60,0x165698416400a],[]),
(0x1670c0783a1970043ce60188c300600cc0,[0x41244e90406e,0x14d330eb740a0,0x8341a2f3b805,0xcd2a90b700ec,0x1e67140d1a184],[]),
(0x13838718231898d1b1367001060a0040de,[0x851c52f581c7,0x8f1b94828131,0x22e5940c1be04,0x837b94988105,0x1a9431427802e,0x91194c77816e,0x648b8c07a165,0x659c4122a03,0x12c6a0af08dc2,0x22b21dc534060,0x41434c064149,0x226a2004998a,0x838adee320a7],[]),
(0x170c8e60027923c1ce5988083438003300,[0x64141683b420,0x12a73c0662cad,0x1e932dca034a8,0x1071040581a24,0x224148331d71],[]),
(0x9cc85e0287883d4cd19d810000061b300,[0x644352c540e0,0x14b088c518224,0x8548c413a968,0x12080dcc12164],[]),
(0x8187e0106c0314299001c0f8860a01cf18,[0xa84c1a26002b,0x1e91346e29020,0x10a1c1c23002c,0xc53c60c7a960,0x1224040d815c3],[]),
(0x81e0e020631303283088502520b344f046,[0x273090d801cc,0xc34259002d47,0x236110a8be00,0x1aa7852e89900,0x122598a7839a0,0x16e69e2548046,0x435b0b180087,0x1217200a341ed,0x1474a2033300e],[]),
(0x8138e0806c0109a81818c316005cc881a9,[0x2301ad4c02041,0x278b46b7980e,0x1c66bd2708085,0x149241c811580,0x1ec8a8e271060,0x14b6422300448],[]),
(0x8270e100780113203c380660fcc661b300,[0x22231f183860,0x12f709a6880a1,0x20e48946600a1,0x641460c02c2f,0x2306096408069,0x18f889040806e,0x1f0100a621c23,0x226460403c6e,0xc5824ea13401,0xa673d4d11c01,0x211230410246b,0x1e933822044ad],[]),
(0x812ce0806c010ce80c1e4196013c6e001e,[0x20f2a8c408062,0x14d7b8a48a060,0x1b04990359480,0x230130ab0202a,0xd13ade10144d,0x14b6422201428],[]),
(0x801fe200609b18294046519038c267fc00,[0xad089c458069,0x20e19022400aa,0x412b96923583,0xa20c12c20163,0x1aa7a083301d1,0x14989dc0615e6,0x130594c70a982,0x22f3212d53807,0x16c494c714221,0x648150a13801,0x222a4835b5cc,0x647150a0c1e2,0x1208b58b784ce],[]),
(0x8138e0806c0909a8181c4316006ccc05a9,[0x18d8a0ee5a420,0x12a441c4080ac,0x1aa721e508091,0x6b3882c34220,0x1077358102e29,0x23050d0c02c22,0x149441c1030a4],[]),
(0x81c2e0086301068864c1f02461828cdc20,[0x1d04a8e603101,0x12f405a250c0e,0x224514cc0ac0f,0x1ae31e2c48c08,0x4a091302810f,0x1a11b8498a1e0,0x700098b094e9,0x512806f2342b,0xc23a160491b0],[]),
(0x80a3e20066010528e003c47c02329c10f8,[0x20f5186220025,0x6c894eb0412a,0x683b60258029,0x1114b1a722dc0,0x12a8bd84038a3,0x1848150b52406,0x131595a323c0c],[]),
(0x81c8e02063010368188c70058052c2f841,[0x228305ca03d8d,0xc4441a70ad20,0x20e5258811cc0,0x1a27b88901cb1,0x25c0a71a48c],[]),
(0x81cce020630102e81c8c7085803261fc00,[0x1f01914240029,0x18943a03328e0,0x1c428da90a0ef,0xea3313000d0e,0x1c44950303ced,0x1e72346903905,0x63b1ae5c510,0xc5422232c28,0x7818885b52c],[]),
(0x3f61874618c32c321801e333379e0000,[0x18b8a9c8480f0,0x901bd8a30125,0x2273588300e5,0xc568022791cb,0x8383d8a28126,0x1c05b50730a25,0xe86444e4b40a,0x1497c0f11b164,0xc57806458a0d,0x2005bd4929226,0x1c00b4a642c47,0xe86b9310b162,0x12a831671a224,0x18f8c0a650d69,0x1714012a740ed,0x9000d2a33d85,0x101bd2a32c85],[0x8c1ee6b1073148b50c410240315410]),
(0x60f60674198332332801e1f00f061b300,[0x1c5699428b029,0x6a591c17b050,0x2a58a047306d,0x1898a1c6800a7,0x1ac7194288025,0x20743d844a871,0x141588646b00e,0x2077a0644b011,0xe88b1e331205,0x22849ca67b010,0x16a180227b490,0x1cd100a65442b,0x411b16a2b886,0xc53b1310b902,0x131400a67b4f0,0x1cd300228aca9,0x1c6694418b009,0xe8640d122403,0x412b1ae1a8c4,0x830b16a3c048],[0x8c1ee6b16a4a0e6290620800340855,0x8c1ee6b16a49cc520c41020039aa00]),
(0x60f22674198732332801e1f000061b300,[0x8343d904a8e0,0x223392d62ca0,0x6452d8278030,0x1ec2260b1c548],[]),
(0xc0f1986451bc328b008060c3b319e0000,[0x6453d8928170,0x166611021802a,0x83524b0581ec,0x645b0a14984a,0xcf829d1200a3,0x4b0b1a718104],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_46 : List (ℕ × List ℕ × List ℕ) := [
(0x50f60674998332733001e1f000061b300,[0x1093b06430205,0x4173586500ab,0x413380d62ca9,0x6412d8954020],[0x8c1ee6b16a49cc520c41020030090f]),
(0x50f22674198732332801e1f000061b300,[0x149589e40806d,0x4122d8a4b860,0x641292b03c2c,0x6443d90028e9,0xc568a2e4b001,0x644412f02cec,0x16450c0f12601,0x163510227a590],[]),
(0x208f781944601c03c181d863cfc0000cc0,[0x416b9e918144,0x8c1ad06700ad,0x8740cc508182,0x41238e86a860,0x64138e86b020,0x8838c0233825],[]),
(0x9350c04644e13312b3b00268c0f061c000,[0x1e5519a90b8e2,0x6441d90300ab,0xd059c8350109,0xc01448372c2f],[]),
(0x9340c01445811c528b21818b03d1a60084,[0x1f05356718520,0x227588a67a020,0xa68202b644e0,0xcf0887158087,0x642c5af3382c,0x230298080ad83,0x227588a8780c1],[]),
(0xec00039819844c083d07e18c003679b300,[0x412a9701b8d1,0x1c20bd448006b,0x1f1180e80b482,0xc582d426802c,0x8370507545e2,0x2273d438448b,0x20b3018d13ca1,0x1c323d4244027,0x60890e81392a,0xe87b0805a5cd,0x10f01d8b1b9a4,0x41229ee8c060,0x1ae5bd0780d81],[]),
(0x980cc0023c01449e06898181a60a46f404,[0x14440c018392c,0x14f700c71c581,0x1c2780e623621,0x27880a272dea,0x20215cf14469,0x2011a0a902c8a,0x20f290ed1b040,0x9000c454352c],[]),
(0xee0000d80c1c04e7800e3c1500c381cc1e,[0x1e458c0551dae,0x500ad0c2814d,0x20a62d027b42e,0x647acca281cd,0x1cf2196a3b060,0x20815026c52b,0x1809092c58d,0x150601627342f,0x14e79a0c1a164,0x14e5bd0c21a03,0xe0719281c584],[]),
(0xe84001661464230d0d81d8630b0018331e,[0x22c6a16430065,0x4e0bd49280e6,0xcf2b9ac10161,0x128544e410061,0x2274282222403,0xa68a16d0b002,0xcf2b9ab10181,0x643c10c4b40a,0x228a12a29c06,0xa64458d0ac02,0x1e67158b13401],[]),
(0x9302c09045112c12a384084947082216ad,[0x1b160ce573c20,0x1f04ada10146a,0x14c3882d041c6,0x18b28cc808230,0x1b108ce57018f,0x1ca79d2d00824,0x1ab0be0900d45],[]),
(0x9302c09045112c12a384084947182212ad,[0xae645a103ce3,0x1f01b561028a9,0xc35a02503211,0x1a6640e1028a2,0x1ca3b4827a401,0x16c4186500611,0xe30bd857022d,0x1b10bd85180ee,0x2112a02c58cc0],[0x5808f49c4d330238a90574000d2805]),
(0x9302c09045112c12a384084857080296e4,[0x1ab4c1e30142a,0x22a79d652180e,0x430a58e801a8,0x1d0688610312a,0x1310906f42dc0,0x18b4422328026,0x18f036212b867,0x131584037b904,0x1a47282912de7],[]),
(0x9302c09041912c02a78400685708429264,[0x277444c2180f,0x12c0c1c243403,0x16048d4d79608,0x160890a67a8e8],[]),
(0x9302c09045110852a384084057082212e4,[0x12652c4480500,0x10f4906e5440b,0x1399ac8c044,0x22a79487019cb],[]),
(0x9302c09241912c12a38408695708421624,[0xe30b62e601e5,0x1e27282d01d24,0xa81b17089801,0xae69c6c14420,0x127511af005c2,0x18f88cee0b408,0x647a1c15c520],[]),
(0xb04287006183032834a0506300b998b284,[0x51431e131140,0x1511bd8102089,0x662ac2c04229,0x12273547301e8,0x12273cc8501a7,0x2111ac2501984],[]),
(0xb0588700630300e80c8a510500b2e3ec20,[0x16f196224802d,0x14d7206923cc0,0x8b2c0070b1a2,0x1e64ba2a68068,0x8943cee515a0,0x63ad09845ac,0x209718a302da7,0xa23d814444e],[]),
(0x9980802d13066011813042d80151caba09,[0x22545a573c64,0x1ea1c5a408045,0x1516066a1c3,0x71139e550404],[]),
(0x98e0820f14c61814610c50f60800039df8,[0x1498b8622a024,0x620b14d78109,0x430bdd16012d,0x6113d404c5ac],[]),
(0x9838820f15060617016044f18200f381f8,[0x620a98d700d1,0x4309a2a601cd,0x1cf4c4433802b,0x430c5a04a9ee,0x20902ca441d8e,0xab21d8f40130,0x620b5ca780cc,0x4119a2a6a1cc],[]),
(0x9828808f1c460c1501c041e70078e41fc0,[0x620bdd1680ec,0x430b14d78087,0x221b1443b9af,0x620b4ec501e4,0x2245384340029,0xed63c2334445,0x2219d4e7a62c,0x4160d6f244ed,0x4168d046394f,0x4119daf8998e,0x4160e043a9af,0x221c587515ee],[]),
(0x8c30a600047f20c1318649883c0601bfc0,[0x230190483802e,0x128104646c60b,0xa67a969701a7,0xc573e0753009,0x1277289178066,0x1b062d0230405,0x83821c70c402,0xa67816c3c1aa,0x22442245806c],[]),
(0x8c18e040183b01cf01e054018380f381f8,[0x620c1ab4818a,0x430b12b3020d,0x2066002322845,0x430a96988206,0x1e52350e580cc,0x8f2b98603507,0x1e52398d380c8],[]),
(0x8c60e100183b01cc618c50060e03039df8,[0xc77b988281a4,0x430a51158150,0x430b60b88188,0x20d62c223a466,0xef59804638ad],[]),
(0x8c30e08004782ccc304789eb3738003300,[0x480c1a6180a4,0x838a4487400a,0x207080832a846,0x411a0f183485,0xa60b60862c47,0xa68218b0b402,0x2241a2d29c10,0x41320ed844a0,0xd31c41644af],[]),
(0xb0708c000a62630e332036003038603fc0,[0x412416763860,0x27588837400d,0x83130f08a420],[]),
(0x7b0cc06c1841c1e02a00184c03860331e,[0xec09a2d04045,0xc50ad8a02047,0xc50b0ed0404a],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d17_0_47 : List (ℕ × List ℕ × List ℕ) := [
(0x87c0a018219e30d0c386000333379e001e,[0x1820c226400a7,0x6472e26500a9,0x1ea4b5c440067,0x1604c08e41947,0x2243170694e0,0x20d3a0224818a,0x30608a642c07],[]),
(0x87c0a018618630d0c186006333379e001e,[0x2264226400a7,0x8372e26500a9,0x1eb4a9c440067,0x20d3a04c4802a,0x1a77a0224b00a,0x1ea6a46443807,0xb4c08e39948,0x8e1ae26480aa,0x41431ed844e0,0x413b1ed2c510,0x107831400b562,0x1495b90023e03],[]),
(0x22334879c6004010f09e207cc00679801e,[0x835c4cf3a408,0x1c9200a638468,0xc5784831392a,0x1078b4838392c,0x223292f040ae,0xa613dca02c29],[]),
(0x26074e31c300201c624c0c0e0870039df8,[0x620ae0f7010a,0x620a9ac781cb,0x6112da07b90a,0x430a9ae7ad80],[]),
(0x21874371f00010061ca3b7178008001df8,[0x1cf4a04320026,0x2311d4b7ba09,0x85325a07b8e8,0xe84bcc518081,0xc5235f1700ec,0x62484087a9c7],[]),
(0x40c78671e000c1cc1c7c1f0c0c00001df8,[0x430be08480ea,0xa6245ea7012d,0x1cd04505810cc,0x430aa0c4816f,0x4160d2a83c0b,0xc471507681f1],[]),
(0x107820c6bc0580e0008a0f054638e010f8,[0x1ed3986228024,0x6a5c5a280029,0x1e8740c489580,0x1ae29060424e6,0x20d4a0602156a,0x2305a58803943,0x103482116b965,0x1b0481045a8a3,0x1044954d8180e],[]),
(0x3f18661e1bc0c33c661983c3c6180000,[0x1200a9076444b,0x1601312a33425,0x64700e878a06,0x3710a6389e8,0x1209072a866,0x18b6812a78a26,0x6473d0730605,0x78214920a23,0x222484e858d4c,0x5040483514e9,0xe88012a20a2e,0x41480e85914c,0xc57ac83685cc,0x18b695493062f,0x12a8ad0768a0c,0xd63d5134165,0x6471cc5809e8,0xe240cf43467,0xa678d8b709a4,0xa67816c209a3,0x2230064620ab,0x1a05c4cf53989,0x221ad09328e5,0x1070812a24443,0x12a8816c389a8,0x2205418d43d27,0x412a4876206b,0xf3398d244a3,0x65218e27ac2e,0x165330627a42d,0x413954b23123,0x33902271910,0xa01196c23c23,0x7121491c024,0x103c48e53d09,0x98a90758a0c,0xe01a0418288e,0x60110a643827,0x18b680a6509e9,0x1208a98b389a8],[0x43db070c513040b6254521c02c0117,0x6c10f70c4b625513040521c02c0153,0x735f0444c312d810254521c02c0447,0x7220f6ad83144c95040521c02c0453,0x83dc86ad8950403144c521c02c0507]),
(0x3f219e981f0300c0a1d064c8c6180000,[0x830890d280e6,0xec22d0d7c460,0x2410c0d2a0e6,0xa00992e24142,0x1ae121270442a],[]),
(0xc1c0380491873004111426182092b516a5,[0x6d8b14101d65,0x14f08c90381cb,0x1903a42303ca8,0x858982a041ae,0x1ab2450253001,0x1ae54404288c1,0xab09e236818a,0x1af5b08808047,0x20c4bca3004e8,0x2112b82a01066],[]),
(0xcc02205a950702844068e401dc31964084,[0x1cb29c6f80028,0x1666910260023,0x1cd8a06650027,0x1ed590e260023,0xe68a82d0090e,0x1c41c5e9080a6,0x16e2bd0700603,0x4082d477b50c],[]),
(0x500fc980498640c3c106279c3001860cc0,[0x10961cc508222,0x4168d8979e04,0xe812d2c7c420],[]),
(0x5215c98249064913010c608a21a31d042d,[0x417ada0430ae,0x1236060d3a8c8,0x1b030c8562849,0x2066b0821c4a9,0x69634e182906,0x2066362219009,0x696b14131c10,0x1e5239aa1040b,0x10b3b99178801,0x822ae06745af,0xe143d237298b,0x6645b01112b,0xe140dcf4a96c,0x2038d6f4950a,0x18930e2881c0d,0x88ad2770582,0x1b0199454900c,0xa07a844741a1,0x405b8c47c4a8,0xf704853b56a],[]),
(0x4c18e0c0083107a860334c10678aa00409,[0x16a2be0c02081,0x10312e2d80124,0x22f33547005c8,0xeb00de51048d,0x22500d47104d0],[]),
(0x4c03e0180b0114e88c2e459500fde04000,[0xcf509c460061,0xea30a2408070,0x223940383c8b,0x83309ca0bc07,0x200130eb52426,0xea1982204091],[]),
(0x4c03e0180b0114e88c2e459500fbe04000,[0x64114c70442f,0x20f12d4c2a020,0x1472062604062,0x1e72916268023,0x1f1700644154d,0x323c22728ad],[]),
(0xe0841c1082c2587410401c354882417055,[0x1a9818a20c407,0x660bcf062120,0x147890c10218d,0x8928e2c38560,0xaa8888b6b980],[]),
(0x5182cc04414261381028161493093116e4,[0x1ab708e10248f,0x648b0eb02430,0x1f03b46902025,0x1f158dc70142a,0x502358902026,0x4722da14bdc0,0x2290b0f01808b,0x8f3a5cd58820,0x6409d8980171],[0x4848263dcd5aa2581c604180100549]),
(0xe0841c20819a42f410301172790c0ba220,[0x1a91189089c20,0x641320943c20,0xc8116030382d,0xa9130c38ac20,0x18d245010144a,0xc41422d01c29,0x2051190d1b820,0x22619054b471,0x716152159840,0x19010c8803c29,0x1902212100c4f,0x2113352201027,0xc44c60203427,0x12530e215b040,0x1a3440a20182e,0x106196015b44e],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g17_0_0 : OK 17 L18.flatten (d17_0_0.map (fun x => x.1) ++ (d17_0_1.map (fun x => x.1) ++ (d17_0_2.map (fun x => x.1) ++ (d17_0_3.map (fun x => x.1) ++ (d17_0_4.map (fun x => x.1) ++ (d17_0_5.map (fun x => x.1) ++ (d17_0_6.map (fun x => x.1) ++ (d17_0_7.map (fun x => x.1) ++ (d17_0_8.map (fun x => x.1) ++ (d17_0_9.map (fun x => x.1))))))))))) :=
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
private theorem g17_0_1 : OK 17 L18.flatten (d17_0_10.map (fun x => x.1) ++ (d17_0_11.map (fun x => x.1) ++ (d17_0_12.map (fun x => x.1) ++ (d17_0_13.map (fun x => x.1) ++ (d17_0_14.map (fun x => x.1) ++ (d17_0_15.map (fun x => x.1) ++ (d17_0_16.map (fun x => x.1) ++ (d17_0_17.map (fun x => x.1) ++ (d17_0_18.map (fun x => x.1) ++ (d17_0_19.map (fun x => x.1))))))))))) :=
  ok_append (bat_ok (by decide) d17_0_10 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_11 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_12 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_13 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_14 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_15 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_16 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_17 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_18 (by decide +kernel))
    (bat_ok (by decide) d17_0_19 (by decide +kernel))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g17_0_2 : OK 17 L18.flatten (d17_0_20.map (fun x => x.1) ++ (d17_0_21.map (fun x => x.1) ++ (d17_0_22.map (fun x => x.1) ++ (d17_0_23.map (fun x => x.1) ++ (d17_0_24.map (fun x => x.1) ++ (d17_0_25.map (fun x => x.1) ++ (d17_0_26.map (fun x => x.1) ++ (d17_0_27.map (fun x => x.1) ++ (d17_0_28.map (fun x => x.1) ++ (d17_0_29.map (fun x => x.1))))))))))) :=
  ok_append (bat_ok (by decide) d17_0_20 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_21 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_22 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_23 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_24 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_25 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_26 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_27 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_28 (by decide +kernel))
    (bat_ok (by decide) d17_0_29 (by decide +kernel))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g17_0_3 : OK 17 L18.flatten (d17_0_30.map (fun x => x.1) ++ (d17_0_31.map (fun x => x.1) ++ (d17_0_32.map (fun x => x.1) ++ (d17_0_33.map (fun x => x.1) ++ (d17_0_34.map (fun x => x.1) ++ (d17_0_35.map (fun x => x.1) ++ (d17_0_36.map (fun x => x.1) ++ (d17_0_37.map (fun x => x.1) ++ (d17_0_38.map (fun x => x.1) ++ (d17_0_39.map (fun x => x.1))))))))))) :=
  ok_append (bat_ok (by decide) d17_0_30 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_31 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_32 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_33 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_34 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_35 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_36 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_37 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_38 (by decide +kernel))
    (bat_ok (by decide) d17_0_39 (by decide +kernel))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g17_0_4 : OK 17 L18.flatten (d17_0_40.map (fun x => x.1) ++ (d17_0_41.map (fun x => x.1) ++ (d17_0_42.map (fun x => x.1) ++ (d17_0_43.map (fun x => x.1) ++ (d17_0_44.map (fun x => x.1) ++ (d17_0_45.map (fun x => x.1) ++ (d17_0_46.map (fun x => x.1) ++ (d17_0_47.map (fun x => x.1))))))))) :=
  ok_append (bat_ok (by decide) d17_0_40 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_41 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_42 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_43 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_44 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_45 (by decide +kernel))
    (ok_append (bat_ok (by decide) d17_0_46 (by decide +kernel))
    (bat_ok (by decide) d17_0_47 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c17_0 : OK 17 L18.flatten ((d17_0_0.map (fun x => x.1) ++ (d17_0_1.map (fun x => x.1) ++ (d17_0_2.map (fun x => x.1) ++ (d17_0_3.map (fun x => x.1) ++ (d17_0_4.map (fun x => x.1) ++ (d17_0_5.map (fun x => x.1) ++ (d17_0_6.map (fun x => x.1) ++ (d17_0_7.map (fun x => x.1) ++ (d17_0_8.map (fun x => x.1) ++ (d17_0_9.map (fun x => x.1))))))))))) ++ ((d17_0_10.map (fun x => x.1) ++ (d17_0_11.map (fun x => x.1) ++ (d17_0_12.map (fun x => x.1) ++ (d17_0_13.map (fun x => x.1) ++ (d17_0_14.map (fun x => x.1) ++ (d17_0_15.map (fun x => x.1) ++ (d17_0_16.map (fun x => x.1) ++ (d17_0_17.map (fun x => x.1) ++ (d17_0_18.map (fun x => x.1) ++ (d17_0_19.map (fun x => x.1))))))))))) ++ ((d17_0_20.map (fun x => x.1) ++ (d17_0_21.map (fun x => x.1) ++ (d17_0_22.map (fun x => x.1) ++ (d17_0_23.map (fun x => x.1) ++ (d17_0_24.map (fun x => x.1) ++ (d17_0_25.map (fun x => x.1) ++ (d17_0_26.map (fun x => x.1) ++ (d17_0_27.map (fun x => x.1) ++ (d17_0_28.map (fun x => x.1) ++ (d17_0_29.map (fun x => x.1))))))))))) ++ ((d17_0_30.map (fun x => x.1) ++ (d17_0_31.map (fun x => x.1) ++ (d17_0_32.map (fun x => x.1) ++ (d17_0_33.map (fun x => x.1) ++ (d17_0_34.map (fun x => x.1) ++ (d17_0_35.map (fun x => x.1) ++ (d17_0_36.map (fun x => x.1) ++ (d17_0_37.map (fun x => x.1) ++ (d17_0_38.map (fun x => x.1) ++ (d17_0_39.map (fun x => x.1))))))))))) ++ (d17_0_40.map (fun x => x.1) ++ (d17_0_41.map (fun x => x.1) ++ (d17_0_42.map (fun x => x.1) ++ (d17_0_43.map (fun x => x.1) ++ (d17_0_44.map (fun x => x.1) ++ (d17_0_45.map (fun x => x.1) ++ (d17_0_46.map (fun x => x.1) ++ (d17_0_47.map (fun x => x.1))))))))))))) :=
  (ok_append g17_0_0 (ok_append g17_0_1 (ok_append g17_0_2 (ok_append g17_0_3 g17_0_4))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d18_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1ff01ff03fe0ff87fc7fcffbffff000000000,[0xc93946101048,0x1f08b9ab93140],[]),
(0x18c3030c38187e180c30c3181e06c0c0618331e,[0x1a20ba48280e6,0x16c845c6180a4,0xe86c98b10dc1,0x1ea4ca2410061,0x1cd5b206400a7,0x710112a641eb,0x2483bdc218024,0x58192a70a2d,0x75a0647498d,0x12a8464333c85],[]),
(0xc033c3037801e0000f00f1e07803c3c679801e,[0x648c8cc38168,0x1079454e181a4,0x12a41dae78650,0x24d438714acea,0x1ca4b648080e2,0x71910ac41967,0xc55b09110061,0x20f0812a32045,0x226812a641cb,0xf44064518e9,0xb0b0a66c44e,0x1788c553209],[]),
(0xa460c980201aa30660084930f020c2aa855245,[0x24e0be240086a,0x18e2ade219200,0x2c6a0644be40,0x47598b1829c0,0x24b23223015a2,0x16a3460e01447,0x1039248f0058d,0x6a704a77a620],[]),
(0xa461c9812028a316608821327081160b0060ad,[0x2057102b7b0e0,0x629354801931,0x1b058826620e0,0x2a70e067a0e0,0x10482989149e0,0xa668d670ba20,0x1ed6150190d20,0x1e244a0a0112c,0x16a390ce04602,0xa63b5c358622,0x1050b06f5c92d,0x45911ac8ad20,0x1aa345003c862],[]),
(0x10e0701f8638f8e3b8e38e0e0381c0000001df8,[0xc523250581ea,0x4e40da1044e9,0x18b544d0181e1,0x12891cc57008d,0x710898b7014d],[]),
(0xa063c60c3221c88183018c078a713e03e67000,[0x24b2292d7b060,0x1c7118b183020,0x225724e26802c,0x24b235ea4a060,0x22e31d224142c,0x1ea82ce8248c3,0x450a4ee18224,0xf1718a24002c,0x1d161d25309a8,0x834956d0aa42,0x835ca0a481ed,0x14862ce69400d,0x16a24a0f6a060],[]),
(0xa03cc3c03007c018f000f1986660c0c679801e,[0x2041bdc6580a7,0x1524b5e8100e1,0x1c62c60410061,0x12a83da82c8e6,0x647c2265b8a7,0x10f3c24a2012b,0x510ba4d30185,0x835b9f0618f1,0xe87c8834b16a,0x16821c0f64a03,0x2217096c2c9a6],[]),
(0x13d00c03006181818b30b0d1e46600c0618001e,[0xe81422c02c32,0x83325ed52ca0,0x9278d0732805,0x223c60c53900],[]),
(0x19023220c532100f910254306046530f9f07000,[0x224140a76ac20,0xee2c84460069,0x64138e56c820,0xaf4b1683c640,0x1e58ad8704928,0x1a942a2f71960,0x10f325aa62c11,0x1cb9154448068],[]),
(0x19023060c528180798829020e087900f9f070c0,[0x45234ee84460,0x14e3918290023,0xe88958e0492f,0x130798b10350b,0x4e09da48806c,0x1aa810c21802b,0x1513018181c4f,0xa06a08b74a09,0x642ca0b3a80e],[]),
(0x13e00007c307831981cc60ca1b194c30e00001e,[0xe62c96218024,0x837a588901c7,0xea59a0268025,0x2232e47040aa,0x10d7308f50071,0x225496581cc8,0x2304a1617284f,0x8369dcf32405,0x24321d09285e6],[]),
(0xa0f6033a4660664b33400785e1000f061b300,[0x2282360754860,0x838c1a8580ec,0xc57b94290029,0x411a96c2bc8d,0xc54494d03ce9,0x83131aa0442b,0x71391306ad0a,0x226a9633308f,0x24a33507044af],[]),
(0xc1e6066a0cc0cc4662804f07c01e060ac4409,[0x18d58e24780a2,0x1014c8b050227,0x1ae78e4759822,0x20d8a564900a8,0x411b0ef581c5,0x263a86e901e9,0x14d921e6880e9,0x1ae78e47100cb,0x16c8048500e2e,0x851358b44460,0x1aa4c8c78bd00,0x2477982a6a5c0,0x2114a8800b112,0x1b0892482a40b],[]),
(0x90f2133a0660e64332c00787e00f00061b300,[0x1ac591e218031,0x169611c218030,0x1073492a6c0a0,0x107329b24c4a0,0x18d091eb4c443,0x1b04125102ce3,0x1e970946080ac,0x2222d2c6b860,0x14d2a1e0944c7],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem g18_0_0 : OK 18 L19.flatten (d18_0_0.map (fun x => x.1)) :=
  bat_ok (by decide) d18_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c18_0 : OK 18 L19.flatten (d18_0_0.map (fun x => x.1)) :=
  g18_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1.H4 :=
  ⟨c16_3, c17_0, c18_0⟩

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1.H4 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4.leaf
