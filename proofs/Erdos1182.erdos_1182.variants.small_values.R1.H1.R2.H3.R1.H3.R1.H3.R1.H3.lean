import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3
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

private def L16 : List ℕ := [0x881f88023c0bc107de1000f1e7bfc0,0xa219300220e10c181667373980331e,0xa431070141d41f3c10107e03039df8,0xa0e11c0103d03ef8400700f1e7bfc0,0x1fe07f83fc3fc7f9feffff0000000,0x40fffc000001fc3f8fe7f7ffe00000,0x807f8003f03f001f87e3f3f7ff8000,0x8f81c0000fc0fc1f87e3f3f7ff8000,0xf8001e000fc0fc1f87e3f3f7ff8000,0x9f0180001fc1fc3f8fe7f7ffe00000,0xf00001f80fdf03e007e3f3f7ff8000,0xf80000f807cf81f07c01f1f3effc00,0x461f878100203f8001ef0f01e7bfc0,0xa819060240e80c18467c00c679b31e,0x8331300211f860c008e27474fc01f8,0x80f1300241f9800c20e87e03039df8,0x83c1300205fe003002e0f171ebbe00,0xa219300210e20c181667373980331e,0x8331300211fe001c08e27474fc01f8,0x8c31030221f9800c20e87f80039df8,0x8f0100c209f860c008e27474fc01f8,0x80f10c0281e7800c73060070e39df8,0x8331300209f860c008e27474fc01f8,0x878160000ffcc00781e0f0f7ff8000,0x8c31070241f9804c20e87f80039df8,0x8c610e0203fb009801f0c031e7bfc0,0x81e1380203ef02181800f0f1e7bfc0,0x80f11c0301e7810c73060070e39df8,0x8f01c0001fc1fc3f8fe7f7ffe00000,0xf8001e00f000fc1f87e3f3f7ff8000,0xfc0000f807c07cf03c1e01f3effc00,0xcc000f821c39c0c001e0f0f1e7bfc0,0xcc00807a03e1c0c03e1f00f1e7bfc0,0xcc008f0278207f0003e1f1f3effc00,0x1fc07f0307f07c000001f1f3effc00,0x3e00e07cfc0000781e00f0f1e7bfc0,0x7c01c38060003c07be1f00f1e7bfc0,0x7c01cc001c003c07be1f00f1e7bfc0,0x3e01e000fc003c781e00f0f1e7bfc0,0xf8001e00ce0ce06398e070771c1df8,0xc780e0070000fc1f87e3f3f7ff8000,0x1fc070fb87f87c00000001f3effc00,0x3f80c1fe0fc0000007e3f3f7ff8000,0x3fe0ff87fc7fcffbffff000000000,0xa131180211d11e4c60047274fc01f8,0x503f9f0100107ff00001f1f3effc00,0x4fc180fa0027830003e1f1f3effc00,0xa431030241d41f0c0c08798c039df8,0x4fc180fa003c007003e1f1f3effc00,0x4fc180fa003800f003e1f1f3effc00,0x503f9f01003001f003e1f1f3effc00,0xa431030221d41f0c1c087f80039df8,0x4cf1883a2031810c10f07e03039df8,0xa8190e0280e80c98467c00c679b31e,0xa071380201e01e60070c7c771c1df8,0xa071180211d11e1c6008747f001df8,0xa4610e0203d03f183810c031e7bfc0,0xa431070241d41f0c1c107e03039df8,0xa0e11c0203d03e38700700f1e7bfc0,0x43f1a03a8027001c471c0070e39df8,0x607ffe000000001f87e3f3f7ff8000,0x47e18079002e02387000f0f1e7bfc0,0x93c1800107c87d0ffc0001f3effc00,0xc1e0e00403cc0187e1ef0f01e7bfc0,0xc01ee004e001c1f87e00f0f1e7bfc0,0xc1e0e004c0003d87e1ef0f01e7bfc0,0x87c0e007380c000f83e1f1f3effc00,0x43f1a03a802e003c7c018070e39df8,0x87c0e007c003800f83e1f1f3effc00,0xa1c1180107d07ff00001f1f3effc00,0x83c1300207fe003003e1f1f3effc00,0xa1c1180207d07e706001f1f3effc00,0xc380f0040e001c1f87e3f3f7ff8000,0xc1c0780407fc007003e1f1f3effc00,0x90f08c0666098203fc018070e39df8,0xc00e81c6301c021c00e3f3f7ff8000,0x878081c4ce13027c60007070e39df8,0x8f00803d81e6030c0c06078f039df8,0xb18120660c080c81c67c00c679b31e,0xb18120660c080d80466cc0f679b300,0x8f0043859c26030001e0f0f1e7bfc0,0xb061086780020c21a797083e060cde,0x8f80c186cc1302060060f0f1e7bfc0,0x87c0c0c666098203fc018070e39df8,0x3f01c381e0003c0781e0f70e07bfc0,0xc0704e0401f8001c3f1f8070e39df8,0xb06108618c1a0e21a194083e060cde,0xbc0108618c02cc399064373980331e,0xbc0108618c02cc78106c0f0181b31e,0xbc010261e0068c89846134c389f01e,0xc430630441f1810c10e87f80039df8,0xc460660403f301182190c031e7bfc0,0xc430630441f1810c10f07e03039df8,0xc460660403f301182180f331e7b300,0xc430630441f1810c20f0780f039df8,0xc430630441e3810c10e87f80039df8,0xc460660403e701182190c031e7bfc0,0xc430630441e3810c10f07e03039df8,0xc430630441f2010c20e8798c039df8,0xa01e7807c003c0781e00f0f1e7bfc0,0xc4606604433301182190c031e7bfc0,0xa01e7807c003c007866f0f01e7b300,0xc070660441f3009c40f38c00e39df8,0xc0e09c0303f1c1c07000f0f1e7bfc0,0x8f00407b83e7c0000e0700f1e7bfc0,0x9e00803f01c3001c070c7c771c1df8,0x9e00860730001c1c070c7c771c1df8,0x9e00807cf000c0781e00f0f1e7bfc0,0xbc0100381e0780f003e1f1f3e39c00,0x8f00407d83e600380e0700f1e7bfc0,0x9e00063f01cf001c070070771c1df8,0xc700838500203fc00e00f0f1e7bfc0,0xc0e07c0403fe00380e00f0f1e7bfc0,0x63c18f038038000f83e1f1f3effc00,0x906738003c3cc066006cccc061b31e,0x906738003c2ccc6601ecccc061b300,0x84670e060c0b0de07e00c03186331e,0x8f8101c6300ce38007007070e39df8,0xa1c108c780001c43af1e0073039df8,0xc260660403e7011821f0f001e7bfc0,0x79807e00c1cc1c0380e383871c1df8,0x701fc079c01c03801e0f0f01e7bfc0,0x906738040f1c0e66060cccc679801e,0x98e09c07e001c00781e0f0f1e7bfc0,0x98070180c300fca651843836180000,0xc78020390e131f9c000070771c1df8,0x7e01f80003c03c079e0f0f01e7bfc0,0x8c604863a0e4f0202184cc07818cde,0x81e060628cf33080207cc30061b31e,0x9860841f030c0041886b373980331e,0x9860841f030c0041980b3f0181b31e,0x9980901f0c003101a07300c79e0cde,0x9818811fc00300118262f1f5efc000,0x9e00811cc30300661382313469f01e,0x9860841ccc0131864988343f800cde,0x9860841ccc01318649883c07818cde,0x9860821f030c0041886b373980331e,0x9860821fc0003041886b373980331e,0x9860821ccc0031864988343f800cde,0xbc0000f9e60780f000e07070effc00,0x8c6048678004f041a184c43f800cde,0x8c6048678004f041a194083e060cde,0x8f00426660193011846134c389f01e,0x8c6042678004f041a184c43f800cde,0x8cc044c78003e003a3098870039df8,0xb0613000631832263074330e000cde,0xb019300018d80e09bc1500f3e67000,0xb0193000781e02880c65303266701e,0xb019300060c18c298de5f6cb804000,0xf80018180f00f1e07803c3c679801e,0x98601864cc3031804808343f800cde,0x98601864cc30318048083c07818cde,0x98181e04c33301804202313469f01e,0x801f808198078ca9b07130c3867000,0x9e0180000cc3300781ef0f0061b300,0xb0612200631832263074330e000cde,0x807878070c0c30478868343e060cc0,0x98181e07c00330118262f1f469c000,0x98601867030cc0418868343998331e,0xb0192080781e02880c65303266701e,0xb019208060de02880c65360a06701e,0xb061026180c60ca1b61700c980331e,0x986018649c3031804808343f800cde,0xb0190099980780a83191c03261cc1e,0xb019208060c18c298de5f6cb804000,0xbc0100e078018c29b191c03266701e,0x98c014c4b830618050007870039df8,0xc460441b1038c0861064cf0181b31e,0x798817fc003001783e2313469c000,0xcf0b03c7820633030180070e39df8,0x1e60839f030c00418868343980331e,0x33c0c0f9e618030000e07070effc00,0x5199911844133311a21c00c47830de,0xe600078130102fe00600b07163ade0,0xe0181e01c0104f861802313469f01e,0x5247926024148f26121904c471c31e,0xe600066107108f861802313469f01e,0xe600066107108f86180233047830de,0xe60001e11c120f980188343e060cde,0xe600078121102fe00600b07163ade0,0xe600411908d30248018cc9c469f01e,0xe060441920d90380018b3f0181b31e,0xe600411908d24260018cc9c469f01e,0x4b19831a843600064c00363a66701e,0x4b0783c281360001cc01878a819cf8,0x4b61807a90360018418030f8663fc0,0xe0181e0184104f861802313469f01e,0xe600066107104f861802313469f01e,0xe300211888e13111c99804c389f01e,0xe300211888e13111c99804c39830de,0xe300211888e13111c99804ca11c31e,0xe0602418a0e43141e183043998331e,0xe0602418a0e43141e1830c0199b31e,0xe300211888e13111c39804c389f01e,0xe300211888e13109c99804c389f01e,0xe300211888e13109c99804ca11c31e,0xe0602418a0e50141e8030b3806331e,0x4b1983188436010e4c00363a66701e,0x4b0783c081360103cc01878a819cf8,0x4b61807890360138418030f8663fc0,0x48798c1890303138700033ce060cde,0xe300211884e13111c99804c389f01e,0xe300211884e13111c99804ca11c31e,0xe060241890e43141e183043998331e,0xe060241890e43141c983073980331e,0xe060241890e43141e8030b3806331e,0x4c0f0f000619e33c30180070e39df8,0xe300203889e0e103c71805871381f8,0xe300209888e13109c99804c389f01e,0xe0c024c0c6201d4c40e6087c039df8,0xc380c1c181d81f03b81c03871c1df8,0x1f80f804ce03001c07007070e39df8,0x30f1c30066001c038fe7f67ce00000,0x6f0170001c21c0c001e0f0f1e7bfc0,0x4e19851a14380086160636398030de,0x4999911a44270206447c00c47830de,0x49e1905a41270218417c0301662f06,0x4879941a5024c206507300c799801e,0x4bc180f2806e0230430061e2af5409,0x4bc1807a842e0230418030f267cf00,0x49e1807ac02b021841803cc061bfc0,0x4999911a44270206461c00c47830de,0x4b19831a842e02064266063a66701e,0x4b61807a902e0218498030f981bfc0,0x4bc180da812e023040e181b2eddc20,0x48798c1a9028c206487803c9980cde,0x4999911a442472604471cc0469f01e,0x5079941950340160079300c7818cde,0x5199911944344111999c00c47830de,0x5247926124324126247904c47830de,0x51999119443441119991cc0469f01e,0x43e1087a802f021861803001e7bfc0,0x50799e0100f00de00783c3c679801e,0x50c78c61843840c60c60f63a667000,0x501f8d81903900d801e330f8663300,0x50c78c61043040c60c61f63a667000,0x7380f1c181c01c03b81c03871c1df8,0x481f4f04800633062a01303267fc00,0x411f59851000f2261068f4fe000cc0,0x481f4f04840633062a00303267fc00,0x40e75865000cc2381068343980331e,0x5a0d13c42031810c13086f802315a9,0x4999598400cf02666600c0c6180cde,0x48cd4cc4804782333301e060ac4409,0x481f4f0484063207aa063032667000,0x48374f0481060e0da8878182819c20,0x5a0d13c42071810c13086f800315a9,0x48c74c6484003c29a39e0032667000,0x4bc1407c840630a803e63032667000,0x4b074364840630898b86360a00401e,0x5a0711e43030c10611980700660cde,0x5a0713c42131810c13180540619cf8,0x5a31131c21300d301c1846330c50f8,0x48374a2480060e0dbc078182819c20,0x5ac1107c24303101d01508c067fc00,0x5a0711e43030c10650140b01818cde,0x5a31131c21300d305011483c0c50f8,0x5ac1107c04303101d01508c267fc00,0x5ac1107c24303101d00509c067fc00,0x5a0d13c42071810c50306e030315a9,0x5a0711e43030c02650043f01800cde,0x4a2742e4800632c18d86360a00401e,0x5a0712a42031810c50903e03019cf8,0x119e9998f0e3319807e0c0c6180000,0x5a0f12a42031810c50103e03019cf8,0x468d64c4087c002304c98384dc01a9,0x468764c4093c0021846983847c00e6,0x468d64c4007c002304c98384dc05a9,0x468764c4013c0021846983847c10e6,0x468d64c4087c002304c98384d881a9,0x468764c4093c0021846983847a00e6,0x468d64c4087c002304c98314dc01a9,0x5a29131c20318101907846330c50f8,0x468764c4093c0021846983447c00e6,0x52a1107c20303101927900fc07fc00,0x468d64c4007c002304c91384dc05a9,0x468d64c4087c002304c91384d881a9,0x528703e42030c106199c03c0600cde,0x468d64c4087c002304a98314dc01a9,0x528703e42030c106198c3bc0000cde,0x468764c4093c002184e943847a00f8,0x3c61c8618c020c219064373980331e,0x4b0741e0900ec3c00e0030c8060cde,0x481f4f00840e33062a00303267fc00,0x48374f00810e0f01a88181828ddc20,0x48674c60900ec3182800303866331e,0x44a764e4083c00218468c3c476001e,0x44a760e4083c00218468c3c676001e,0x44a744e4083c00218668c3c476001e,0xfc10c3b98219cc000e071830c61f8,0xfc10c3b98079ccc00e070000c61f8,0x7e18661cc1c0e1e1800c0c0618cde,0x4c71ce0001c0fc1fb8fc73871c0000,0x33c10c3c98001d03ccf801830c61f8,0xb00f0e018e18e31c00e073f7ff8000,0x71e1c78e3c1fc3f8fe7070e000000,0x43c1f00006061cc3bf1f8000039df8,0x83f1c00186061cc3bc1e0000039df8,0x3f8198033000e01c07007070e39df8,0x740726604c1332e0407300c6180cde,0x48c74c648411b131f000c63a60431e,0x430fb0c218061ccc3c1e0000039df8,0x518798610c130e1e600f0f01860cde,0x518798610c33001e606f0f01860cde,0x4b0741e49010cda1c98303cf80001e,0x48674664c0130d81e18c030618331e,0x4999598400dc3067866c3c36183300,0x92c184010788550f6c080980cf5409,0x92c184090788790f6c081980cf5409,0x92c1848103c83d07ec0908c067cf00,0x9219848118c98d31e1890e0066431e,0xc130e004118c01a344a98314dc01a9,0xc130e004118c01a304a91384dc01a9,0xc130e004118c05a344c98384d881a9,0xc130e004118c05a344c98384bc01a9,0xd0c08c0500c833062a0130f3e7fc00,0xd0188e0500c8c318381030c679b31e,0xd0188e0500c8c2985810c03679b31e,0xc130e004c00119a344a98314dc01a9,0xc130e004c04119a344a98384dc01a9,0xc106e004c101618a470832371380f8,0xc106e004c10161aa470832369180f8,0xc106e004c10161aa468832371180f8,0xc118e004c4018d91ce08c4cc6030de,0xc106e0044c08303e660434cf800cde,0x8cc1c08183043c47a0683e0207f0c0,0x8cc1c0098604784f20c86e002f5409,0xc046e08470083166780231c47830de,0xc106e2044c08311e660c04c7818cde,0xc4c0e08423040c8791e8fe0207f0c0,0x8cc1c02180c46cc1a31804430ddc20,0xc4068e050c203301b81300c79e0cde,0xc430e00c380418b31cce69802c45a9,0xc418e08438040cb19c6d39c006701e,0x8c31c001e007189288c261863c01a9,0x8c31c00066071892b8b260041c01a9,0x8c31c0006607149338d260041c05a9,0x8c31c0006605149338d260043c01a9,0x8c07c001e005509c0a838034f180f8,0x8c07c02060c7609c329380041380f8,0x8c07c02060c7609c3a9340041180f8,0x8c31c021e0070c91886231871c10e6,0x8c07c021e007609c0b0380347190e6,0x8c31c009e007189308c261871881a9,0x8c29c00066070c91b87230441c10f8,0x8c31c009e007189308c261863c01a9,0x8c29c00066070c91b87230449c00f8,0x8c31c009e007189308c261171c05a9,0x8c31c009e007189308c251871c01a9,0x8c29c00066071c91b87230041c10f8,0x8c31c009e007189308a261871c05a9,0x8c07c021e007609c0a8380747190f8,0x8439c001e0070c918a6231c596401e,0x8c39c001e0034c91886231c596401e,0xd0309c0498101b3033006668ac45a9,0xd0309c0498101b3022206668ac45a9,0xd0309c0498101b20b3006668ac45a9,0xc2c0700407b800b003c91980cf5409,0xc700838103e03fc00e00f0f1e7bfc0,0xd0069064e011438801e600f3e7fc00,0xd0189184e01103a0078033cf818cde,0x9e000787300cc00781e0f0f1e7bfc0,0xe060660380ec0006218f0031e7bfc0,0xf800198023c331c1d800c4c601bfc0,0xb019118063050fc00f84330e000cde,0x9861980023c331c1d800c4c601bfc0,0xb301118063013f062e043038603fc0,0xb301106078014f302381303266701e,0xb0191c001b014f302381363a60401e,0xb0c11c001b007f062a0130f3e1cc00,0xb18138003c00ee180163b271638120,0xb18138003300be0e0462f3c47800c0,0xb019380033024e60046e393008701e,0xd0188e048c100f18381030c679b31e,0xb0891c0018d06f01bc0181b2ec5020,0xb0391c001b118f303181363a60401e,0xd0189384e0100fa0078033ce060cde,0xa331700078019c0f8ce67070ec6000,0xd0181e048c140f801980330679b31e,0xd300938493100f062e0030f9e03fc0,0xd0189e04cc100f18380030c679b31e,0xb0310701861c1ac00c0e0510c315a9,0x8780e063f00c0c1986630301e7b300,0xb0310701861c0ec00c0c4540619cf8,0xb0310701861c1ac0082e0780c315a9,0xb0310701861c1ac08c0e0780c315a9,0xb0c10419981c62c2006836330c50e6,0xb007070180dc62c20c0c46330c50f8,0xb0190701831c0ec80c0d06c061c0de,0xb0310701861c1ac08c0c1780c315a9,0xb0c10039981c524c00683e308c50f8,0xcf00c0c618001c038ce671f3ec6000,0xb0230701861c1ac00c0e0780c315a9,0xb0290701861c0ec00c0c4780619cf8,0xb0290701861c0e418c0c4f80019cf8,0xa0670e030c383061b80f30f1863300,0xa0230701861c1ac08c0e0780c315a9,0xbc01046198054071a06838c20670de,0xbc0107018604544f20c86e002f5409,0xb0390701831c0e418a0e0ec201cc1e,0xa0390701831c0ec80c0d06c061cc1e,0xa0990581831c0ee0060c03c0780cde,0xbc010701860478cc20d81600cf5409,0xbc01070186046ccc207846006dd026,0xbc0104199805e0f0231840330190e6,0xbc0101c1e007189308c251871881a9,0xbc0101c1e007189308c251863c01a9,0xa0390701831c0e498c0d0ec001cc1e,0xbc0101c1e007189308c251863881a9,0xbc0101c1e007189308c251171881a9,0xbc0101c1e0070c91886271469a00f8,0xbc010701860454cc20d81600cf5409,0xbc0101c1e007189308a261863c01a9,0xbc0101c1e007189308a261163c01a9,0xb0610e018c182e85981c0301662f06,0xbc010439980550f023184033019cf8,0xbc01078183013cc608780700603fc0,0xbc0101c1e007189288a261863c01a9,0xbc0101c1e006149308c251871881a9,0xbc030701860478cc20d80600cf5409,0xb0610e018c182e859098430163ade0,0xb821070183043cc62079060067f0c0,0xb0610e018c182e86181c0301662f06,0xb8030701860478cc20d81600cf5409,0xb821070183043c47a0693d0007fc00,0x83077000781e0c0d8f054182819c20,0x8319700060de30360c65060a0040de,0x83c170001e1f80c303c15182231409,0x8319700060d470360c65360a00401e,0x8307700078141c0d8f054182819c20,0x83c170001b1540c181e1f0c381cc00,0x83c1700018d510cc03617030ec5020,0xbc010139e007509c0b0340347180f8,0xbc0101e1e0024c91886331c59e001e,0xbc010139e007509c0a8380347180f8,0xbc0101e1e00740918a0230c59600de,0xbc010139e003509c0a8380747180f8,0xb0c11c0606101903700601e2af5409,0xb0c11c0606101903602601e2af5409,0xb0071c061810610a7000378a819cf8,0xbc010139e007509a0a8380347180f8,0xb0611c0603100d21e80300f8663fc0,0xbc0901c1e0070c91886231869c00f8,0x8f0143806315c3018184c038603fc0,0xbc210161e0070c918862310598031e,0x8a21406060de33300061360a06701e,0x8a094018781e0f0c0c044182819cf8,0xb80901c1e0070c91886271871a00f8,0xb80301c1e007189308c251871881a9,0xb8210161e0070c91886330c598031e,0xb80901c1e0070c91886271869c00f8,0xb80301c1e007189308c251863c01a9,0xb8210161e0070c91886330c616031e,0xb80901c1e0070c91886271869a00f8,0x8239700060de30360c65360a00401e,0x820f7000781e0c0d8f054182819c20,0xb80901c1e0070c91886271471a00f8,0x8289700018df80cc03617030ec5020,0xb40901c1e0070c9188e231869c00f8,0xb40301c1e007189308a261863c01a9,0xb4210161e0070c918a6230c616031e,0xb0391c0618100d01e200c63a66701e,0xb0891c0606100d01e08601b2eddc20,0xa281118603100d21ce1800f9e03fc0,0xb40901c1e0070c9188e231469c00f8,0xb00901c1e0070c9188e271471c00f8,0xa221106618100d09c398063a66701e,0xa0e11c0603100d21e80300f9e03fc0,0xa0391c0618100d09e200c63a66701e,0x786079bf00c3c1f87e30301860000,0xb0490e018c182e85909c030163ade0,0x83e170004f17c0e181f0f001860cc0,0x8919c00198054c71a26838c206701e,0xa601018a30110f81060c00d6263284,0xa603018230530b81060c08c60632c6,0x9301804118014d3170409682a25624,0x930180411849493170408682a2522d,0x930180491809493170409682824626,0x9301804918094911f0408682a2d224,0x930380411809493170409682824626,0x93018049088941307000a492c35621,0x9303804118014d3170409682825624,0x801e858224f80016306633c80e0000,0x9301804918894131702086828250b3,0x920780a1300a816060614d01124e38,0xa4070182131433018e10c707e18000,0x9301805118094110d04084a282da61,0x9305804118094530704086828346a3,0x93058041180949307040868282d06d,0xcc008c0205a054300ec4d769c02601,0xcc008c0205a054300ec4d759c02201,0xcc008c0205a054300ea4e769a02201,0xcc00801a462610302a9e0033019cf8,0xcc00801a1620d0c03a9380347180f8,0xcc0080c211a094c038b261871c01a9,0x930180511809411270409682a2ca25,0x9303808118493131704107098032c6,0x93018081188915317001071980328d,0x9301804909894111f000c682a3c280,0x93038061184941317040d68a805285,0x93038061184945317040c68a80528d,0x516198010290cb81088a9648c48341,0x5161980002d0cb81082a8648c40702,0x516188080292c380086a9648840b44,0x516588190212c3800882d708848354,0xc0303c03087860c008c26464bc01a9,0xc0303c03087860c008c26454dc01a9,0xcc000cc20c7860c008c26464dc01a9,0xc0063c0309380cc00b0345471180f8,0xcc000c1a09f80cc00a8385471180f8,0xf000123051926098a8d98004dc01a9,0xf000123049926098a8d98004dc01a9,0xf000123049526098a8d98004dc01a9,0x187861e3f03f00018063c3c679801e,0x433042f211be00100aa3e464d00409,0x6661f84f000cd87e1e00001e7b300,0x4c30723211a6601030120454dc05a9,0x4c30722a11a6601030120464dc05a9,0x4c30622a11a6601030121464dc01a9,0x4660459a20ec32004e083c0181b31e,0x3861a2008f040d2611883bc8180cde,0x38c1e0009e04190c50306e030315a9,0x86660660c3cc3df87e00000061b300,0x3e0198032601182304a98314dc01a9,0x3e0198032601182304a91384dc01a9,0x3e0198032601182284c98314dc01a9,0x3981842302c8c1182610b84163ade0,0x3e01982320c1602a070832371190f8,0x3e01888323010c298469c2c476401e,0x3e01882320c1602a070872371190f8,0x3807c40098c451301c1846330c50f8,0x3819c40083c54101927900fc07fc00,0x38c1c4209e040d0c13180540619cf8,0x3861898320c831202198340e060cde,0x3b019c0313008c09c20234c389f01e,0x38c1870386041883301e0110cc45a9,0x3861918343010c41c808373980331e,0x3861898210c93106680830cf800cde,0x3861918343030041c8083f0181b31e,0x38c1870386041883303e0180cc45a9,0x38c1870386040c81909e01406c50f8,0x38c1870386041883103e0110cc45a9,0x38c1870386041883303c1180cc45a9,0x38c1870386040c03909e01406c50f8,0x38c1870380c4608a309c4033019cf8,0x3861858290040c81981b040066331e,0x3807841b9104508c301836030ddc20,0x3819846304c540b03019c03c01cc1e,0x3807841a9104508c309836030ddc20,0x3e0191032601182304a91384dc01a9,0x38c1870285041c81b09e01806c50f8,0x3819846204c540b03219c03c01cc1e,0x3e0191022441182304a98384dc01a9,0x3e01910225010c2184e983847a00f8,0x2619b8000be300179982313469c300,0x2619b8000be3000f9982313469c000,0x2781a600c8e03109e180010469f01e,0x38c1828383040c89b01e00c266701e,0x3b01d00047008c264998023269f01e,0x3e01910b2601182304a98384dc01a9,0x3981c80032c8c003a170bc06122de0,0x3819c8000bcb0009a47130c5efc000,0x3981c80021c8c005a170bc06122de0,0x3981c80024c83011a4713c018e701e,0x3e01910b2601182284c98384dc01a9,0x3981c82032c8c005a170bc06122de0,0x3819c8800bcb0011a27230c5efc000,0x3861ca002cc83041a878330806331e,0x27c1930266100f3022807030ec50f8,0x2761918263100f182984303878331e,0x3839c8800bcb0011a47130c5efc000,0x463086c430008c2b976c3a30901020,0x580ce40c3000c180410f0a80c69781,0x580ce20c3000c180410f0a80a71b89,0x5830e60430008d8044047a329c10f8,0x5830e60430008d82440c3a329c10f8,0x433042f411b800c00aa7846c201809,0x25e1918073140e99d810c00061b31e,0x5806e6243100e180440d8b407180f8,0x401e98648c03012e55803332718000,0x401e98640c0300ae55813232718000,0x7f318060dec2b801e4c0c9818000,0x4cc070b405a6003030109161aaba01,0x4cc070b405a6003010308151cb3601,0x4c30723411a6001c30120454dc05a9,0x4cc070ac05a6043030108161cb3601,0x4c30703c10e6101c301204347a00f8,0x5830e02c09830180440c6a631c05a9,0x5830e03c08c30180440c3a329c10f8,0xec0000d860e6000d8f05478a819c20,0xe0c018c30622618350c60e002315a9,0xec00031878260031836171b2ec5020,0xe0c018c30622618350c41e002315a9,0xec0003606326002e0c65363a60401e,0xe0c018c306226182d0c60e002315a9,0xe0c018c305226181d0644e00819cf8,0xe030063301a099e05401e3523c0009,0xe030063301a095e05401e3e23c0009,0xe0301e03c028846314c062531c01a9,0xec000360472600360c65363a60401e,0xe18030604f24c3061e130c00618cde,0xe18030194c24c3018190cc01e7bfc0,0xe0180899e03800c18c65360a06701e,0xe0602a01832133c0006433cf800cde,0xe0301833c028846314cc0a131c01a9,0xe00c1983c0282078150c1890c71781,0xe00c1983c0282478150c0890c71781,0xe00c1983c0282478152c0890c71b41,0xe00c1983c0282478152c0890c69b81,0xe0c018c30622058350c60e030315a9,0xe0c018c30622058350c41e030315a9,0xe00c198340682078150c1880c71b41,0xe0c018c30622058350a60e030315a9,0xe00c1983c0682478150c0880c71b41,0xe00c1983c0682478150c0880c71781,0xe0c018c30462058350c60e030315a9,0xe0c018c305221181d0644e03019cf8,0xf8001830078261b058218980cf5409,0xf800181806c261b0588189406ddc20,0xf8001830078245b05c018980cf5409,0x600e19a3c0282078158c0880678ec0,0xf800181806c251b05c0149806ddc20,0x600e19a3c028207a158c0880658ec0,0xf8001830078245b05c011980cf5409,0xf80019803c02a18341ac0880a71b41,0xf80019803c02a18341ac0890c71781,0xf8001e0031829988c70062623c05a9,0xf8001e0031829888c70052631c05a9,0xe0c0183b00e2118c52860e006c50f8,0xf8001e0030c28c8a470072329c10f8,0xf8001830078245b058218980cf5409,0xf80018c006c21da25c0038330ddc20,0xf8001830078245a0dc018980cf5409,0xf80018c006c21ca25c0078330ddc20,0xf800181806c250a25c0149806ddc20,0xf80019803c02a58341ac0890c71b41,0xf8001830054261b05c018980cf5409,0xf80018c015038181d0644e03019cf8,0xf8001e0014c28c8e4581323396401e,0xf8001b0014c24c8e5181383c06701e,0xf800103806c261b05c0189406ddc20,0xf800183806c251b0588189806ddc20,0xb0190f0180de02880c05003266701e,0xb0190c19981e02880061360a06701e,0xb0070cc1981e028203014608819cf8,0xbc0100d87801e02a30707182819c20,0x780219883c02a18341cc0880c69b81,0xbc010f0007c18c29b191c032667000,0xc0b0b00309260001b06275471180f8,0xc0b0b0020926000190f235471180f8,0xf80001f03182998c462c6a531c0009,0xd0c08c00e008590b7c008151caba09,0x9e01019c333c000781ef0f0061b300,0xf80001f03182998c462c6a53188009,0xbc0100f878018c29b191c032667000,0xf80001f03182958c462c6a631c0009,0xf80001f03182958c462c6a63188009,0xd0c08c00e008590afc008151cb3a09,0xf80001f031829588c70c6a63188009,0xd0c08c00c048590b7c008161aaba01,0xd0c08c00c048590afc008161ab3a01,0xd0c08c00e048550b7c008161cb3601,0xd0c08c00c048550b7c008161ab3a01,0xd0c08408e008590b7c008151cb3a09,0xd0c08c00c248590b7c000161aaba01,0xd0c08c00c248590afc000161ab3a01,0xd0c08c00c248550b7c000161ab3a01,0xf80001f031429988c70c6a631c0409,0xd0c08c20c2084d09fc0041316bae20,0xd30080c08c48992373000464dc01a9,0xd30080c08c48952373000464dc01a9,0xd300801889c8d12c706005471180f8,0x4e18a6660c0c0e61860c0c0618331e,0xf80001f830c2cc8e45893a319e0000,0xd0608e00b0082d05d490030163ade0,0xd0308900e009192373020454dc05a9,0xd0308900e009191373001464dc05a9,0x333130c66018021088c25464dc01a9,0xc39f08063013c1788623536700000,0x3cc1c0c19804184320c8698c0c45a9,0x3cc1c0c19804184320c869882c45a9,0x3cc1c0c19804184320c8691c0c45a9,0x3cc1c0c19804184320c8598c0c45a9,0x30c7cc0018d063023c01b1b2ec5020,0x3319c018631183083066c60a01c0de,0x3cc1c0c19804184320a8698c0c45a9,0x3cc1c0c19804184320a869882c45a9,0x3cc1c0c198041842a0c8691c0c45a9,0x3331c30066101b008f1866082315a9,0x3c73c0018f980c1836171828c5020,0xc1f0c6180e60f063011060a07fc00,0xc790d818326331830140038018cde,0xcc70c1998278301b01041828c50f8,0xcd90c61982783063011003201c0de,0xcf10f018626633030101060a315a9,0xf19301863260f060c05060a01cf1e,0x3307c30060d053020c7986088c50f8,0x3cc1c0c198041842a0a8698c0c45a9,0x3cc1c0c19804144320c8698c0c45a9,0xc1f0c6180e60e0e3011060a07fc00,0xcc70c1998278203b01041828c50f8,0xc1f0c6180e44f063011060a07fc00,0xcc70f0180e41f30301041828c50f8,0x3cc1c0c19804144320c869882c45a9,0x3cc1c0c19804144320a8698c0c45a9,0x3067c0601cd5032001fb00f9e03300,0x301fcc0007d143083066c6cb81cc00,0x3cc1c0199804504c22898838819cf8,0x208fcc0018d063023c01b1b2ec5020,0xc790d811326323830140038600cde,0xc1f0c6104e60e0e3011060a07fc00,0x3cc1c0c19044184320c869882c45a9,0x3cc1c0c19044184320c8691c0c45a9,0x3399c80033100d01c79c0306180cde,0xa39301863260f060c05060a01cc1e,0x28f3c0018f980c1836171828c5020,0xaa10c619821b3c00181c03261cc1e,0xa890c1998218fc0006071828c50f8,0x83f0c6180e60f063011060a07fc00,0x8b90c61982783063011003261cc1e,0x8f90d818325331830140038600cde,0x3c61c2018c040c41a06c3c0606331e,0xe792180c3303198180c0c00618cde,0x98c108348631808310ce69802c45a9,0x98c108348631808290ce69802c45a9,0x98c108348631048310ce69802c45a9,0x98c108348471808310ce69802c45a9,0x980708c491300c8a1309be008ddc20,0x98c1083486318083303e0180cc45a9,0x98c1082c8631808310ce69802c45a9,0x98c1083486310483301e0180cc45a9,0x980708c491300c8c309836030ddc20,0x3ce1c2018c040c41a0683c0606331e,0x9861021c8331c081b01b04c860331e,0x9e010234263c004c07046254dc01a9,0x98c1081c86318081b09631836c5026,0x9e010234263c004c07045264bc01a9,0x9861081c1330c081980734c1e03300,0x9e010234263c004c06246254dc01a9,0x9e010234263c004c06245264dc01a9,0x98c108a480f1108c30178033619c20,0x980708c491300c8a1311b80c0ddc20,0x9e010234262c044c06246264dc01a9,0x98c1082c8631808310d668030c45a9,0x9e010234247c004c07046254dc01a9,0x9e01021c253c004c070432747a00f8,0x9e010234247c004887046264dc05a9,0x8839081c94303089b010f60c667000,0x9e010234263c004c0624661c2c19a9,0x9e010234263c00488704661c0c19a9,0x9e010234261c04488704660c0c19a9,0x9e010234247c004c0704661c0c19a9,0x9e01009c232c40460784360c0e0c1e,0x98c108348623810c13181780c315a9,0x9e0102a420dc10438465860c01e0f8,0x98c108348623810893180780c315a9,0x9c09021c253c004c0704364c0c0cf8,0x98c1081c8523810c13083d40019cf8,0x98190a8480e23109906e08f207fc00,0x98c108348463810c13180780c315a9,0x98c1083426318083303e0180cc45a9,0x980708a498220d221c1806330c50f8,0x98c1083426310483301e0180cc45a9,0x980708c431300c8c1289be000ddc20,0x980708c431300c8a1309be000ddc20,0x9861081ca030c0819817080181b31e,0x98c108a420f1108c301e0033019cf8,0x980708c4a0300c8a1311780c0ddc20,0x98c1081ca0311081907638430c50f8,0x98190b04a02070b01a16c90061cc1e,0x98c1081ca131808190f638430c50f8,0x98190b04243030b01a15c80061cc1e,0x980708c4a1300c8a1311b80c0ddc20,0x98190b04243030a81c15c80061cc1e,0x98c1082ca031808310d668030c45a9,0x98c1083ca0311081907638030c50f8,0x980708a4a0300d305091883c0c50f8,0x98c1009ca03140819076390186701e,0x98c1089ca02140819276380186701e,0x9e0102340e3c004c07046254dc01a9,0x9e0102340e3c004c07046254d881a9,0x9e0102340e3c004c07045264bc01a9,0x9e0102340e3c004c06246264dc01a9,0x9e0102340e3c004c06246264d881a9,0x9e0102340e3c004c06246264bc01a9,0x9e0102340e3c004c06246264b881a9,0x9e0102340e3c004c06246254dc01a9,0x9e0102340e3c004c06245264dc01a9,0x9e0102340e3c004c06245264bc01a9,0x98390b04243030b01c15c80061cc1e,0x9981005c4c3301182610bc01662f06,0x9e0102340e3c004887046254dc01a9,0x9e01021c0e3c004a070432747a00f8,0x9e0102340e38044c07046254dc01a9,0x9e0102340e2c044c06246264dc01a9,0x9819011c70303160321230c47830de,0x9e0102340c7c004c07046254dc01a9,0x9e0102340c7c004c07045264dc01a9,0x9e0102340c7c004c07045264bc01a9,0x9e0102340c7c004c06246264bc01a9,0x9e01022c0e3c004c06246264dc01a9,0x9e0102a408fc004184e583869180f8,0x9e01022c0e3c004c06246264bc01a9,0x33313cc61818030000e07070effc00,0x9e0102a408f81041846583471180f8,0x9e0102a408ec104184e583871180f8,0x9c0302340e3c004c07046254dc01a9,0x9a0302340e3c004c07045264bc01a9,0x83e1206440d3c319a01cc00061b31e,0x83e12064c013c319a00cc03061b31e,0x8f01c00019c61c3c0ce6778f0001f8,0xa18101c7c0001c7c1f0c7c70001df8,0x81e148050327c101b873c001860cde,0x1f8107c7c0031c1c07007070001df8,0x98078181f03c007801833331e7b300,0x83191086180e33c00b80360a01cc1e,0x83071026180e0fc008e186088c50f8,0x801f108660087f06226606cb81cc00,0x9f01003e18181c0c0f07867ce001f8,0x43190c181807b0ae3c75300200401e,0x4319cc001818320e3c15003261cc1e,0x6066619bc03c00601803c3c79e001e,0x43180f199807b0ae3071300200401e,0x73000f6018d8320e3c15003260401e,0x218e87c7c000006398ef8f80001df8,0x218f07c7000c006398ef8f80001df8,0x600f07c3c00f006398e38380001df8,0x606661e3c03c00601803c3c679801e,0x780098180cc031e078030301e7b300,0xa330403e01d9830c30180070effc00,0x5818e064c00300118262f1f5efc000,0x101e58623c2f020006633331e7b300,0x10c6701a633070003c15003266701e,0x50c1700063307001bc15003266701e,0x13064b838331c000307430c9803fc0,0x7e6198f0fc0c661983c3c6180000,0x508743818331c0c0307430c9803fc0,0x281e10f898c941c66200063a667000,0x299806780fc0cde1e063c3c6180000,0x5181980104030d8184a4cb01982b88,0x5181980104530b810484cb01982783,0x518198010043098104c4cb01982149,0x5183980904130b810484cb01982f82,0x518198090403098184c4cb01982712,0x51859811045307808484cb01982715,0x51859811041307808484cb01982b45,0x51859811045307808484cb01982b0d,0x51819801041313820444aa1150b345,0x518198110413138204248b0150ab45,0x51839809041313820444ab0158330d,0x51839809041313820444ab01582706,0x518398010493138204049b01592706,0x518198110413108285251283544925,0x51819811045313820505029354c925,0x51a198810a13038000c68855029b89,0x51a198810913138201668835018de0,0x5183980905130b8105058a431244ad,0x51a198810a13138200668835018ee6,0x51a198810a12078080c68865029b89,0x51a198810a12138200668835039ee0,0x506d96004210db6021130062b70609,0x503d960048507b6024318062b36009,0x5079960040d0f360207300c4b500cc,0x5079960040d0f360207300c3b50484,0x502b96004810576024118063d36009,0x4599a182402830603993003601968c,0x4599a182402830603993003231168c,0x458da18240281860f80090e6141781,0x458da18240681860780280e6049781,0x458da18240681860780090e6141781,0x45e1a02a4028c060551010e0c69b81,0x458da18240681860782280e6141b41,0x4599a18240a83060780300c231168d,0x450ba18240281860780280e6149b41,0x450ba18240281860702280e6149b81,0x448fa1a240280c60780280b6940ee0,0x458fa1a240280c62780280b6140ee0,0x458f21a240281c60780280b6140ee0,0x4599a18240e83060780300c231168c,0x4599a18240e83060780110c6113684,0x4599a18240e83060780110c6112686,0x4599a18240e83060780110c611168c,0x4599a18000683060f80300d6113685,0x448ba0c2602818306c0800630c45a9,0x459ba18240a83060f80300d6113685,0xb37431d06060fc00c01b6088c5026,0x4515a18240283060f80300d6113685,0x446fa6024228c003e0688346f58220,0x8df4c1d18003f06220636cb8040c0,0x4515018a40283460782300c6113285,0x45e1a02a4228c06055101060c69b81,0x4d19898210223300a44704ce01168d,0x4d19898210223300a44704ca212686,0x4d19898210623300244704ce01168d,0x4c2d8b020278204b242e09612aba01,0x491b898a10223300244714ce013285,0x4d19898210780046244514ce012686,0x4d1b898a10223300a44704ce013285,0x4d1b098a10223700244704ce013285,0x4d19898210780046206704ce01168c,0x4d19898210780046206704ca213684,0x4d19898210780046206514ce013684,0x4d19898210780446244704ce01168d,0x4d19898200780446244704ce00b685,0x4d19898210780446244704de013685,0x4d0b898210380446244704ce01328d,0x4c13898210380446244704ce213286,0x4d0b898a10380046244704ce01328d,0x4c1b898a10380046244704ce213285,0x4c13898a10380046244704ce213286,0x4d19898210780846260704ca21168d,0x4d19898210780846260514ce01168d,0x4d19898210f80046260434ce00168c,0x4d19898210f80046222624ce003684,0x4d19898210f80046222624ce002686,0x4d19898210f80046222624ce00168c,0x4d19898210f80046222434ce003684,0x4d19898210780846222704ce01168d,0x4d19898200780446260624ce00b685,0x4d19890a10b80046260624ce00b2c6,0x4d19898210f80046206514ce003684,0x490b898210b80046260434ce00168c,0x4d0b898210b80446260624ce00b28d,0x4d13898a10b80046260624ce00b286,0x4c13898a10b80046260624ce203286,0x4913898a10b80046260634ce003286,0x490b898a10b80046260634ce00328c,0x4d19898210f80446244704ce00168c,0x4d1b098a10b80446260624ce00b285,0x490b88c2183800432405146b0061a9,0x4913898210b80046244514ce002686,0x4d0b898210b80446244704ce00b28d,0x4d1b898210b80446244704ce00b685,0x4c13898210b80446244704ce203286,0x4d13898a10b80046244704ce00b286,0x4c13898a10b80046244704ce203286,0x4913898a10b80046244714ce003286,0x4d1b098a10b80446244704ce00b285,0x4d0d8982127804432507046d001781,0x4d0d8982127804432506846e001781,0x4d0781a212380041a506847e800ee0,0x4d0b8982123804432506846e009b89,0x4a1f930224300c864a08ce0067f0c0,0x4c0f89a212380041a506843e800ee0,0x480f89a212380041a506c43e800ec0,0x440f89a212380041a586843e800ec0,0x4c0b8982123804432507046d201b81,0x4d19898210b80846260704ca20168d,0x4d19898210b80846260514ce00168d,0x4d0d88c2083880432305846a3045a9,0x4d19898210e23300260624ce00168c,0x4d19898000623300a60624ce00b685,0x4d19810a10a23300260634de0032c4,0x4a37930221246201cc098e006dd026,0x491b898a10a23300260634ce003284,0x491b890a10a23300260634ce0032c4,0x1a37131c46300d3018898e006c5026,0x4d19890a10b80846260704ce00b2c6,0x4915898210380446260624ce00b28d,0x4a29930220300c8c4c098e006dd026,0x4915818a10380046260624de203285,0x4907898210380046260434ce00168c,0x4d0d888a083880432305846a3061a9,0x4d0d888a083880432305146b1061a9,0x4c13898a10b80846260704ce203286,0x446da6004268c08760c88304b70241,0x446da6004268c08760c88302b70601,0x446da6004068c08760c88302b70609,0x446da6004268c08760c88304b68241,0x446da6004268c08760c09302b70601,0x446da6004268c08760c09306b68201,0x441fa30064280cc66189003c07cf00,0x4467a6004328c087e060c302f59200,0x4c5188321038205820c46709c09789,0x4c5188321078205820c46709c01789,0x4c51881a0138205820643709620ee6,0x4c5188320078205820c46709c09789,0x4c5188321078205820a46709c01b89,0x4c5188320078205820a46709c09b89,0x446da6004268848760c88306d68241,0x446da6004268448760c88302b70601,0x446da6004260c48760c89306d68201,0x446da6004268c08761c41306b70201,0x4437a300612860c1f066018c0dd026,0x446da6004268c08761c01306b68201,0x441fa30064280cc67185003c07cf00,0x4239a60280240c1645903c05ee40c0,0x409fac028420b021c862c5c5f040c0,0x411fa30284223081e068ce0207f0c0,0x4599a18240670105780300c2313685,0x4599a18240670105780300c221b684,0x458da1824227010378030062341789,0x458da1824227010378011062341789,0x4599a18240670105780110c601b684,0x4599818a40270105782300c611328d,0x45e1a0324067011471006300a71b89,0x45e1a01a4127011471003300858ee6,0x45e1a0324067011471006300a71b41,0x45e1a0324067011471006300a69b81,0x458da1824227010368230062341789,0x45e1a0324067011471005300c69b81,0x459b218a40270505780300c6113285,0x4599a18240a70106780300c231168d,0x4599a18240a70106780110c231168d,0x45a9a03a4027011471003300659ee0,0x4599a18240a70106682300c231168d,0x4599a18240e70106780300c2313684,0x4599a18240e70106780300c231168c,0x4599a18240e70106780300c221b684,0x446da60242241908e0cc0302b40631,0x4599a18200670106780300d6113685,0x4599a18200e70106780300d2313684,0x4599a18200670106780300d2313685,0x4599a18240e70106780110c601b684,0x4599a18240e70106780110c2313684,0x4599a18240670106780110c2313685,0x4599a18200e70106780110d6113684,0x4599a18200670106780110d6113685,0x4599a18240e70106682300c2313684,0x4599a18240670106682300c2313685,0x4437a60249246101e3044032f1e020,0x4599a18000670106f80300d6113685,0x4437a30260240d0a6066018c6c5026,0x44f1a01a6025810a6880318c6010f8,0x441fa30260207101e185013d81cc00,0x446da6024264191860cc0306b48231,0x4437862248240d0a60ec01837c1c20,0x4467a60201240d18606c0346f40238,0x4467a60203240d18606c0346f60218,0x446da6020264191860cc0316b48231,0x442ba60248246103622c0063d36009,0x4467a60201240d18606c4346740238,0x4467a60203240d1860644346f40218,0x446da60042641918e0cc0306b48231,0x446da60042641918e0ac0306d48231,0x4467a60203201d18606c0346f60218,0x4599818a40a70104f82300c6113286,0x4599818a40a70102f82300c611328d,0x44d9a41a442431306188360d81c3c0,0x4467862242240d1260ec0306740318,0x444ba60242241910e0cc0306d48271,0x4593a18a40a70106780300c6113286,0x44cda08a202581036c0188630c45a9,0x4593818a40a70106782300c6113286,0x4593a18a40a70104f80300c6113286,0x459b218a40a70506780300c6113285,0x4593218a40a70506780300c6113286,0x459b218a40a30506780300d6113285,0x419b218a40a70506780310c6113285,0x459b018a40a70506782300c6113285,0x443da60208246102e30c0262b36009,0x443da60208246102e22c0263d36009,0x404fa62242240d18606c4306740318,0x444fa62242240d12606c0306740318,0x443da60208646103630c0262b36009,0x443da6020864610363041262b36009,0x4587a0c248270101f80240729260f8,0x458da0c248270102f802006310e1a9,0x4437a60209246101e3044272f1e020,0x45b1a01a4827010a70820180720cf8,0x443da60208646103622c0262b36009,0x4587a0c249270101e88200329060f8,0x458720a248271101f80240331060f8,0x442ba60208246103630c0263d2e009,0x44c7a0c221258101ec0848730c50f8,0x442ba60208246103622c0263d36009,0x403fa60208207101e18d0331f1b000,0x441f248208247101e18b0231ff8000,0x458da18202270102f80280e6149b41,0x458da18202270102f80280e6049781,0x458f20a248271101f80200331060f8,0x4437a22220240d0c6068498c0ddc20,0x41a720e248274101f803003190301e,0x441f228220247101e189083c07fc00,0x458da18202270102f02280e6149b81,0x403f268208247101e18b0231f78000,0x458da18202670103780280e6049781,0x458da18202670103780280e2341781,0x458da18202670103780280e2249781,0x40e722622025c101e60c083180331e,0x458da0c248270102f401806230e1a9,0x458da18202670103780090e2341781,0x4587a18203270101f800c0f2941ec0,0x4599a18240a70104f04300c431b2c6,0x4599a18240a70102f04300c221968c,0x458da18202670103702280e6049781,0x4587a18203270101e88280b2941ec0,0x458da18202670103682280e2341781,0x4587a18203270101e08280b2861ec0,0x458da18002670102f80280e6149b41,0x458da18002670102f80280e6049781,0x458da18002670102f80280e2341781,0x4599a18240e70106704300c2313684,0x4599a18240e70106704300c03136c4,0x4599a18240e70106704300c221b684,0x4599a18200670106704300d6113685,0x458da08a482701037401806310e1a9,0x4599a18200e70106704300d2313684,0x4599a18240e70106704110c601b684,0x4599a18200e70106704110d6113684,0x4587a18003270103e88280b6940ec0,0x4587a18003270103e88280b2941ec0,0x4587a18003270103e08280b6960ec0,0x458d808a482701037421806310e1a9,0x458da08a48270102f401806310e1a9,0x4437a60249246101e4044032f1e020,0x450ba18202270103780280e6149b41,0x4599a18040e70106f04300c2313684,0x4599a18040e70106f04300c221b684,0x450ba18202270103702280e6149b81,0x442ba60248246103642c0063d36009,0x4599a18040e70106e06300c631b284,0x442ba60a48246103640c0063d36009,0x4599a18040e70105780300c231168c,0x4599a18040e70105780110c601b684,0x4599a18040e70105780110c2313684,0x4599a18040e70105f80300c2313684,0x441fa60048207111e1890131f9b000,0x443da60048646113630c0062b36009,0x4437a60049246111e3044032f1e020,0x443da6004864611363041062b36009,0x410ba18240a70106704110c601968c,0x4599818840a70105782300c611328e,0x4599818840a70105f82300c6113286,0x4583a18840a70105780300c611328e,0x4593a18840a70105f80300c6113286,0x443da60048644513630c0062b36009,0x4437a60049241d1c60644182fc0c20,0x4437a60049245111e3044032f1e020,0x4437a60049241d1c60ec01837a0c20,0x4437a60049241d1c60ec0182fc0c20,0x4437862048240d1a60ec01837c0c20,0x442ba60048246113630c0063d2e009,0x442ba60048246113622c0063d36009,0x442ba60048244513630c0063d36009,0x442fa62048240d1a606c01837c0c20,0x458da1804267010771030062341781,0x44c7a0c061258141f001403c0c50f8,0x441fa30024243141f005013187fc00,0x4587a18043270105f1014032941ec0,0x44a9a0186025814c7080318c019cf8,0x44a9a0386025814c7000318c019cf8,0x458da1084227010771030066149b41,0x4437a22220220d0c6064498c0ddc20,0x400fa60242243d186068c306759300,0x446f262242201d1860688346758220,0x443da6024864610342b20c02b36009,0x450ba08a4827010358d2018310e1a9,0x441fa28248243101c1f10c03f1f000,0x441fa28248243009c1f10c03f1f000,0x442ba6024824610343d20c02b36009,0x402ba6024824610343d21c02b36009,0x45e1a02a4227011855101060c71b89,0x45e1a02a4227011855101060c71b41,0x45e1a02a4227011855101060c69b81,0x45e1a02a42270018d5101060c71b89,0x4599a08a40a70006d9901306113685,0x44c7a0a260258101d070418c0c50f8,0x4237c301811c62c0006834430ddc20,0x9a08870718040d0c131e01806c50e6,0x980a87071804190c131e0110cc45a9,0x8a0a930478101933431801822c45a9,0x9a20870718040d06119d00c06670de,0x802e9c0460d061cc488036088ddc20,0x8228901c60d0610dc89806088ddc20,0x922887071804610190fc4033019cf8,0x4999d8000cd33261e003c3c618001e,0x48b9c88080d1b3063006063a60401e,0x45b1601c41030c5a788233801000f8,0x458760a440036051f80382309010f8,0x4e0dc300261c1ac003098410cf5409,0x458f60a440036051f80382301010f8,0x5c1986184c383019a60c30f79e0000,0x42a9f02020c5e0f023783003019c20,0x4e29c22020dc62c0006836030ddc20,0x4aa1c0e020dd82c0006930cc06701e,0x60c73062601070363c15003260401e,0x60d9288200de03300181c63a60401e,0x442b444c4003191b61cc0306140601,0x4761602c100c18d44e008418c41b89,0x4761602c100c18d44e009418c41b81,0x4551402c4003197878206300041b89,0x4763602c100c18d44e008408c41b89,0x47616034120c18d44e008408c09789,0x4761602c120c18d44e008418c01b89,0x4761602c120c18d44e009418c01b81,0x4513618c108cc1c54980041e003286,0x470d6144104cc142c8c0849e001b81,0x470d4144104cc142c9c0049e001b81,0x440f6164100cc1c1c860844e840ec0,0x440f6164100cc1c1c86084ce800ec0,0x420f6164100cc1c1c860c48e800ec0,0x414d61c4100c61c348c2060b0085a9,0x414d61c4104c61c348c2060b0005a9,0x16646610f190e819018c30018001e,0x9231001c9814633000698e006dd026,0x920700c498140f3003083e030dd026,0x923100349814633000c98c10cf5409,0x9219001c941433280068cd0067fc00,0x860ce007018c00540a289708c41781,0x9231003c9814633000e98e00effc00,0x8660e0070c0c00460860dc242632c4,0x8606602700cc10540e0a8708621ee0,0x8660e0070c0c04461868cc2606168c,0x8606610700cc804c0b0985887050e6,0x86306107060c804308c8546b1015a9,0x86306107060c804308a8645b1019a9,0x8660600f0c0c04461848cc2626b285,0x86306107060c804308a8546b1019a9,0x8606610700cc804a0b0945487060f8,0x8660e00f0c0c08461808cc0066168c,0x8660601f0c0c0c460988c4ce01b31e,0x8780e007c0030016026251a54ac00c,0x8660600f0c0c0c461848cc0626b284,0x8780e007c00300160262a1c4ad400c,0x881782022c0cc105d60408b8122f06,0x880f82022a0ca103d5040878181fc0,0x8602e007c04300160342c1a56ec004,0x8782e004c04300168362c1a54e4004,0x8780e007c003081602a2a1a4ae400d,0x8682e006c04300160362a1c5ad4004,0x8780e007c0030c1602a231a58e400c,0x8780e0064043081602a231a58e400c,0x8780e00fc00308160382b1b58e4006,0x8780e007c00308128342a1c58ac00d,0x8780e006c203041303a25164cf6001,0x8780e006c0830416036291c54e4006,0x8780e00ec08300160342c1c54e440d,0x8702e006c08300160342c1c54ec405,0x9806862730040c1a608a33831c00f8,0x9818868730043019a20bc23071801e,0x9822860730046013600b8260d281a9,0x8690e006c203001283c26165cac009,0x81869804c0d303e001614282941ee0,0x81869804f0102f8198014282941ee0,0x81869804f0103f8198014282941ec0,0x818c980cc19303e001c30286049781,0x818c980cc19303e001c30282341789,0x818c980cc19303e081c30286141b41,0x80f01c04780862cc4c006060a315a9,0x890d82024c08a54366040c15071b41,0x81e0181cf000cf981860c0c186331e,0x890b82024c088942e6040c2606328d,0x908d180426111a4c6009831c0899a9,0x908d180426111a4c6009138c0c19a9,0x9087180426110e4c6009438c0c0ce6,0x908d180426111a4c6009138c0899a9,0x8919820a488cc14662242c0606168d,0x908d180424511a48e009838c0c19a9,0x9119101c4c12329840730c0607bfc0,0x891982124c0cc14660242c0066b6c4,0x891982124c0cc106e4242c0466b2c4,0x891982124c0c454666042c04462686,0x891982124c08854666042c144632c6,0x890d8302460c4542e3060c040361a9,0x890d8302460c4502e3060c042361a9,0x891982124c0c8544e6042c044632c6,0x891982124c0c8504e6042c046632c6,0x891982124c0c8506e6042c0466b2c4,0x891982124c088544e6042c144632c6,0x83c07005e021800b02c0d161caba01,0x83c07005e021800b02a0e161aaba01,0x8606e02610cc00540e0a8708621ee0,0x83c07025e02190098260b13169ae26,0xa230601f00c9808c4c098e006dd026,0xa10c70078004604323061c042361a9,0xa106700780045041a3064c0481e0f8,0xa118700f8004c44626062c0446b285,0xa10a70078004c04626262c0446328d,0xa00a70078044c04626062c0466328c,0xa118700f8004844626062c260632c6,0xa118700f8004844626062c2606b2c4,0xa230601f00c9808c4c1846036dd026,0x98600e0f3004c406e00a30c1853284,0xa118700f8004c44624470c0446b285,0xa11270078004c04624471c14463286,0xa00a70078044c04624470c0466328c,0xa20660c706098081cc083e030dd026,0xa23060370189808c4c098c10cf5409,0xa10a70078004c04325270c05071b41,0xa23060370189048c4c098e00cf5409,0xa20660c706091081cc083c430ddc20,0xa218601f00c940864a08cd0067fc00,0xa11870178004884626051c02263685,0xa118701f80040c4626070c0606168c,0xa11270178004884626071c16063286,0xa11270178004884624270c060632c6,0xa11270178004884622270c06062686,0xa11270178004884626271c06063286,0xa01270178044884626070c06263286,0xa10670478004a041a6054c02859ee0,0xa10c70478004a04322270c06071789,0xa10670478004a041a2870c02859ee0,0xa10a70478004a04324270c06071b41,0xa01670278004d041a6068c05038ee0,0xa04c70078004604326258c071301a9,0xa01a70078044c04326068c05231b81,0xa01670078004c04624670c0626b284,0xa01670078044c04624470c06263286,0xa10c70478004a04326141869181789,0xa10a70478000a043261418e8181b41,0xa10670678000b041a61408791a0ec0,0xa128710781008c4c20740b881190f8,0xa150702780001c5821740b48058ee0,0xa28860c705080cb040778803619c20,0xa150702782001c5820740b48058ee0,0xa00e70478203404baa0e087107de00,0xa4184e063004c1063993002231168d,0xa4184e063004c1063993003231168c,0xa4184e063004c1063991102601b684,0xa40c48c60e07010323dc0212bc1809,0xa40c48c60e07010323d41202bc1809,0xa40c48c60e07010322bc0203d89809,0xa4184e0e3004450639930026112686,0xa4184e0e3004850639b300261132c4,0xa40c48c60e070102a2bc0203d89809,0xa40a4e063004c1063993002631328d,0xa01a4e063004c1063992102611b2c4,0xa01a4e063004c10639931026313285,0xa01a4e063004c1063993102631b284,0xa01a4e063004c10631b3102611b284,0xa40a4e063044c1063993002611328d,0xa41a4e061044c10639930026313285,0xa40a4e061044c1063993002631328d,0xa40c48c60e06050322bc0203d89809,0xa41a4e061044c10639930016313285,0xa00a4e063044c1063993102611328d,0xa01a4e061044c10639931026313285,0xa4184e062084c1063993002231168d,0xa4184e062084c1063993003231168c,0xa430481e08c5110a237c0202f1e020,0xa40c48c60e050502a3dc0202bc1809,0xa4184e062084c504b9330026113286,0xa430481e08c4110a237c0202f3e020,0xa430481e08c7110a22fc020371e020,0xa58048660b04414839903200780cde,0xa4184e0620c4c10631b3102611b284,0xa4184e0620c4c10631b2102611b2c4,0xa58008e60b040d4839903200780cde,0xa40648c605070101a3744202fc1c20,0xa40640e60b070101a1fc0103f64c00,0xa01a4e0620c4c1063992102611b2c4,0xa430083e08c7010a237c020373e020,0xa01a4e0620c4c10639b31026113284,0xa01a4e0620c4c10631b3102611b284,0xa18248c60e0419603b105200d019a9,0xa418419e1c060d0607f833ce078000,0xa460487e00c43118267c0002f59200,0xa18848c60d040d603b107200700cf8,0xa460403e01c62118267c0046f58220,0xa40649c606068101a7744002fd9020,0xa40a48c60e07010323dc0213d89809,0xa40a48c60e07010322bc0203d89809,0xa08a5c066018002324c381863c01a9,0xa40c4706380445032cd188030c45a9,0xa0a85c066118002c270230347190f8,0xa4184e067000cd0619e33336183300,0xa0684e0631040d0c371270007180f8,0xa01a4e063044c10338d29006141b81,0xa4504e06220419183e106080a71789,0xa4504e06220419183e106090a71781,0xa4504e06220419183e105080a71b41,0xa4504e06224419183e105080c69b81,0xa4504e06224419183e105080c69781,0xa4504e0e220415183e106080c71b41,0xa4504e0e224419183e106080c71741,0x84524e06220415183e106080c71b41,0x84584e0622041d183c903080658fc0,0xa0524e06224419183e105080c71b41,0xa0524e06224419183e105080c69b81,0xa01a5c066018000b32c602190aba01,0xa0584e0623040d183c907080658fc0,0xa4184e067000c502f82300c611328d,0xa4184e067010c106704210d611b2c4,0xa418460e7010c106780300d6113685,0xa4180e0e7010c102f82300c611328d,0xa4184e0670104506780030d6113684,0xa4184e067000c504f82220c6113286,0xa418460e7010c106780220d6113685,0xa4064e0670105101f800c0f6141ec0,0xa418460e7010c106704300d6113685,0xa40a4e067010c106682300c631328d,0xa4180e0e7000c506f06300c6113284,0xa40a4e067010c106702220c611b28c,0xa4124e067010c106682220c6313286,0xa40646267010c101f8028076141ee0,0xa460486643100d1867803037ff8000,0xa4184e067010c105704210d611b2c4,0xa4184e067000c505f82300c6113286,0xa40a4e067010c103702280e6149b81,0xa4184e066050c105704210c611b2c6,0xa418460e7010c105704210d61132c4,0xa4184e0e70108505704300c61132c6,0xa418460e70108505704300d61132c4,0xa4180e0e70104505f04300c6113684,0xa01a4e066050c105780310c611b284,0xa01a4e066050c105704310c611b284,0xa430481e40d2110a6068098c0ddc20,0xa4c048664302412863880e0061cc1e,0xa4064b0651120101ec0848330c50f8,0xa430481e40d0910a606a0382fd8020,0xa4064e067010a101f800c0f2941ec0,0xa4064e067010a101f08280b6160ec6,0xa430481e40c2910a60ea03837d8020,0xa40c4e067010a103702280e6149b41,0xa40c4e067010a102f02280e6149b81,0xa40c4e067010a102f02280e6149b41,0xa40648c645128101e3024232fd8020,0xa580483e40d0515064018c031a0cf8,0xa48248c64610195064206c00b361a9,0xa40c4e067000a502f82280e6141b81,0xa40c4e067000a502f82280e6141b41,0xa40a48c646128103622a0263df0409,0xa418460e70008906704300d61136c4,0xa418460e70008d06704300d61132c4,0xa418460e70008d06704310d6113284,0xa40a4e0670008906704300c631b28c,0xa40a4e0670008906706300c611b28c,0xa4184e0670108905702300c611b28e,0xa4184e0670108905e82300c6313286,0x518598110813430801ac19c4066845,0xa4184e0660508905702300c611b2c6,0xa4184e0e70100d05780110c6113684,0xa40a4e0670108905702300c611b28c,0xa41a4e0670108905e82300c6313284,0xa40a4e0660508905780300c611b28c,0xa41a4e0660508905780300c611b2c4,0xa01a4e0660508905780310c611b284,0xa098700f80044446244704ce013685,0xa460481e40c2311461684346778200,0xa09270078044c046244704ce213286,0xa43048362191810c50c60e030f5409,0xa46048364142211461cc0306d68241,0xa460403e40c23114616c0346778200,0xa460483e40c0311461644306f58200,0xa4284b0651020d407c003183019cf8,0xa08c70478004a0432227046e041789,0xa42248364182211461ac0306d70601,0xa44248364142211461cc0306d70241,0xa08c70478044a0432607046e041789,0xa46248364142211461ac0306d70201,0xa4064e0622105101f800c0f6141ec0,0xa4184e066090c106704210d611b2c4,0xa40c470658106102ec0808630c45a9,0xa40a4e062250c103780280e6149b41,0xa430441e40d1110a6068098c0ddc20,0xa40a4e062250c103702280e6149b81,0xa48848c626100d305280387c019cf8,0xa406470651106101ec0848330c50f8,0xa4184e0620d0c106704310d611b284,0xa40607864c013121ee08083180331e,0xa40a4706581061036c0808630c45a9,0xa00a4706581061036c0818630c45a9,0xa09670078044c046244704ce203286,0xa026470654103101ec09083186701e,0xa4404e0670106103740110631899a9,0xa4404e0670106103740110623c19a9,0xa4404e0670106103740110531c19a9,0xa4404e0670106101f40140731a0cf8,0xa4404e0670104503740180531c19a9,0xa4404e0670104502f40180631c19a9,0xa4504e0670101908f1006300c71789,0xa4404c2670106101f40140331a0cf8,0xa4404e0e70104503740180631c19a9,0xa4424e0670106103740180623c19a9,0xa0424e0670106103740110631899a9,0xa0424e0670106103740110623c19a9,0xa0424e0670106103740110531c19a9,0xa4424e0650506103740180623c19a9,0xa4484e0631100d0c7400314071e0f8,0xa4604e0614103101f400c133960c1e,0xa4144e067010c106704210d611b2c4,0xa0484e0651106101f40140329c0cf8,0xa4144e063050c106704210d61132c4,0xa414460e7010c106704210d61132c4,0xa4504e067010191471006300a71789,0xa4504e067010191471005300a71b41,0xa4140e0e7000c506f06300c6113284,0xa4504e0670101904f1006300a71781,0xa4504e0670101514f1006300c71b41,0xa4504e0670101504f1006300c71781,0xa4504e066050191471005300c69b81,0xa4504e065050191471005300a71b41,0x518398110c130390016511c6463006,0xa4500e0e70101514f1006300c71b81,0x518598000953079002cc29948c6031,0x5185980009130a80828c59840c64a5,0x5185981009130380828c49840ce4a5,0x5185981009130780828c49840c64a5,0x5185981009530790828c49840c60b1,0x518598100c130790034d09c4063445,0x5189980108530b90028c59840c28ad,0x5189981108530790028c49940c28a6,0x5185980108130a80828c59840c64a5,0x5185980108530b90028c59840c60ad,0x5185981108130380828c49840ce4a5,0x51a198810a13031200648875038ee0,0x51a188a10a13039000e4c835818ec0,0x51a1988108930790818c28c406328d,0x51a1988108920f80818c28c406b6c4,0x51a1988108930710818c28d4063285,0x51a118210a13139200648835018fc0,0x51a1988108530b90018c285406328d,0x50a998810a13039000e4c835818ec0,0x51a1988008d30b9001ac28c426b2c4,0x51a1988008d30b9001a438c42632c4,0x51a198810913239400644074818ee0,0x51a1980908930b90018c28c40626c6,0x51a1880908930b90018c38c40626c6,0x51a118a10a133386006c0834019ec0,0x51a1988908930b90012c28c4263286,0x41a998810a133386006c0834019ec0,0x51a1880908930b90012c38c40632c6,0x51a918a10a133394006c0834019ec0,0x51a1980908930b80818c28c40626c6,0x51a1180908930f90018c28c40626c6,0x51a1188908930f80818c28c4063684,0x51a1180908930f80818c28c40636c4,0x5189982104530788054c2293144125,0x8243c04019981a0b0d1500e3a0c001,0x8345c0001b18160d3c1500c381404d,0x8345c0001b18160d3c1500c381440d,0x80cdc008781a22880ca560e2c44209,0x80d9c010781e02880ca5a0c2a0480d,0x8d8308c0318ae2ec04d062101001a9,0x8e0302c0619e62ac00c462083015a9,0x860d86030620c5e054011380d301a9,0x860786230620e1e0540143407180f8,0x80372c0018c66ec1c30476088c5020,0x8306c1000bd8302e361430c99000c0,0x80372c0018c66e83c30636088c5020,0x80372c0018c66e83c30476088c5020,0x80f12c0006c552cc4c01b030e19c20,0x80372c0018c45ec1c30636088c5020,0x803d2c00198456c3430666082c4409,0x80a73800330a8fe00461c2c210401e,0x80372c0011c66e83c30636088c5020,0x8e050380631ec2a88184c00840168d,0x818780a3c0282061916f0a80861ec0,0x818b8183c068246311cf0a80041b81,0x8077380036045f8c046c4a00719020,0x836102318c02b8bb30b46088040609,0x831903818304acbe361700082100c6,0x98301c33662e000340c186082f5409,0x98061cc360ee000c428036088ddc20,0xb0603866cc003e06066c3c379e0000,0x83c1c00180d8320e3c1500c381cc1e,0x8c19060600db328600703c06183fc0,0x9218161b332b0001e060cc06183fc0,0x8307c3006318320e3c15000201cc1e,0x828dc009e008e22c04c4638b1005a9,0x1e6607bc0fc0c781e0cccc0003300,0x8299c011e018c2380184c11e01168d,0x8299c011e018c2308184c30c2132c6,0x8299c011e01846380184c11e013685,0x89b1011e06030e6004657bb0901020,0x5185980005122a80848c5a82144a65,0x5183980805922b88048c6a82144e22,0xd80000dcc0030ce2540143831c0c26,0xd80006180f30cd80600cccc618001e,0x5381b20003461b0311330096149b81,0x5381b20803861b0311130096141b41,0x5301b0400586190a9434028a075a09,0x90198811340b4158455013c192808d,0x90158801144b4158455003d1b60085,0x902d88013209455444b002e2d34209,0x900b88013209415044c082e2d34049,0x902d88093209415444b002e2d34209,0x903d88093209415044d08262b36009,0x90398809340b015041b102a1564485,0x903988093409095041b102c1564485,0x903b88013409095041b102c1564485,0x90398811340b0150459112c152c08d,0x938190010440d81b18c8e0d6140601,0x908390014c00d81b18c8e0d6340201,0x938190414c00d81b08ac60e6340209,0x938190414c00d80a98cc50e6140609,0x938190114c00f01e198cc0a231048d,0x9119980024c18ca9ab86c80c00401e,0x938190414c00d81a98ac60e6140209,0x938190414c00d80a98ac60e6140609,0x938190114c00f0169988d0b61180c4,0x938190114c00a41e198c90b61100c6,0x938190410500cc19986c30f2941200,0x938190414180d81b150f0300a70609,0x938190414180d81b150f0310a70209,0x938190114c40f01e198890a6118086,0x938190110440f01e198c90b6110486,0x238649980fc8f16619f030c6180000,0x90c18881034a31464a102e02257485,0x90c38881234a29464a101e02057085,0x90918881218a19434a108e0302f849,0x90918881238a19434a108e0202f849,0x90d1888921883942cb100e03035809,0x9091888122c81d41ca908e0281ec20,0x90c38881230835454a100e202670c4,0xf02011604b1300e0a4b421054e408d,0xf0201160435300e0259421054ec485,0xf6431a78380c0c3f154030e01020,0x3d84c6260f070303c75300200401e,0x7e43e26338c001b1f4c30e018000,0x20d8069c873200b1e06e09c000401e,0x5461a60000c8ce61a61c003294121e,0x5461a6000188da63261c0062340629,0x523193010094633010a98e0045d0e4,0x523193010094633010298e0045d0e6,0x523193010094633010a98e0041d0ec,0x523193010114633010298e004514ec,0x523193010114633010498c2084d873,0x5231930100d4633010898e006554ac,0x520d930024141b3012188500a2d631,0x52199300241433301218211125f086,0x52199300245417301218350185708c,0x521993002454373092182501857085,0x521993002454363092183501857084,0x520b930024141b3003381581c37801,0x5219930024542b301238250182f08d,0x520b930024142b301238350186708c,0x521b930824142b3012382501867085,0x521b830824142b3012383501867084,0x526196000314c3600190c41631328d,0x5213930024142b3112381501867086,0x523196000194636000d06a023c19a9,0x538190300c17030302330056d40631,0x523196000194636000d05a031c19a9,0x526196000314c3600150c41631328d,0x52619600031487600190c82611b2c6,0x522396000314c3600150dc06113685,0x5219930024942b301218250182f04d,0x5219930024942b301238250182f00d,0x5219930024942b3012382511867405,0x520b930024942b301238350186700c,0x5213930824942b3012382501867006,0x521b830824942b3012383501867004,0x520d930026143a3412388500c2d809,0x523193002194633010d0681c0c45a9,0x538190c00996830c00d26182bf0409,0x523193002194473010d0680c0c45a9,0x523193002190473010d0681c0c45a9,0x52319300211463301098403325d4a4,0x5231930021146330109840326cd832,0x5231930021146330103840324cd832,0x5231930021146330109842226d542c,0x5231930021146330105844132554a5,0x5231920821146330105846030554ad,0x5223930821146330105846030550ad,0x5231930021546330107842330dd024,0x523393082114632110b846024c5831,0x523393082114632100b846026c5830,0x2780e0c7018081e054018380b305a9,0x2780e06700c080a85401c2c271c01e,0x218c98c7c000806c170c5a601005a9,0x21b0981fc000806194654b809010f8,0x218c98c7c000846c170c5a601001a9,0x21e0981fc000201985654a80e59220,0x21b0981f41008061946d4b801010f8,0x2780e06504c081685400c3c071801e,0x2780e06504c081285400c3c271801e,0x218690e7c0008066178c3b3018001e,0x21e09837c000241b05c71a80a70201,0x21e0981f41002019856b4a80678200,0x21e098374040201b05cb1a80c68201,0x21629837c040201b05cf0a80c68201,0x2168981f81002019856f0ac0678200,0x61809833c000c01b05cf0a90c68241,0x218ce0c4c440818344cc0a031c05a9,0x218ce0c48440818344cc0a131c01a9,0x5231930021d4673090d842230d5020,0x523193002154673090d842230d5021,0xc186e0040e0c106c168c3a301200f8,0x101e21f930dc321800053a33960000,0x106621bd0a0c0e82180f4a80658220,0x1186261e36108e1060054b809010f8,0x11b0268e3190e210600c6a601005a9,0x11b0268e3190e210e00c6a601001a9,0x105621bd0c041f80180f4a80658220,0x238f70387e38e0e0381c0000001df8,0x4cc188c22038043102c98e20ac5438,0x4cc188c22078043102c98e208c5438,0x4cc188c220b8043022892e208cd033,0x4cc188c22078083022891e10cc5838,0x4cc388ca2038102123092e008c5833,0x4cc188c220b8103023092e2084d073,0x4cc1888a20b81030a3093e208c5038,0x4ca1884a20b848302188ce0205f046,0x4ca1884a20b848302188ce0225f006,0x4ca188e220b808302188ce0202e84d,0x4cc188322238203002d80512c75609,0x4cc188322238203002d81502c75609,0x4c4388c221380431215846032cd0a5,0x4cc188c221780830033846130550a5,0x4c8388c221380830231846030554ad,0x4cc1885221380030a33846032550a5,0x4c8588c221780830231842134cd821,0x4c8588c221780830033846134c5821,0x4f0382ca083808c20b034527120833,0x4e0582c2083808c20b034497520465,0x4e0582c2007808c20b034497520465,0x4e0582c2007808c20a23458752042d,0x4cc188c220238300a0c98c10cc54b1,0x4cc188c22063830122898c2084d873,0x4cc388ca2023830122898c208c5833,0x488d838020621b00a50f0c51041b89,0x488d0b8220231b00a50f0851049b81,0x52c190c12132110c2878318c0a6c26,0x5219930124324021a1582511a67484,0x5219930124300d3021982511a57484,0x5231930120f21130231844330a6c26,0x5431861948348062428a31b31c1026,0x4c19c180600630a63617003801968c,0x4c19c18060c630a63617000801968c,0x4c19c18040c630a6361700082132c6,0x4c19c18040c630a63617000821168c,0x4c31c300018a628c1c160060c315a9,0x4c19c18040c932078e0337c7e18000,0x66661e0f3330d806000000618001e]

private def L17 : List ℕ := [0x1ff03fe0ff87fc7fcffbffff000000000,0x407fff0000001fc1fc3f8fe7f7ffe00000,0x9f80c00003f81fc1fc3f8fe7f7ffe00000,0x8f80e00003f81fc1fc3f8fe7f7ffe00000,0xf8000f0003f81fc1fc3f8fe7f7ffe00000,0xf000007e01fbf03f001f87e3f3f7ff8000,0xf8000f803e000fc0fc1f87e3f3f7ff8000,0xfc00003e00f807cf81f07c01f1f3effc00,0x98e04e01f80038007c0f83e1f1f3effc00,0xc70041c040fc07fc007003e1f1f3effc00,0x9e0003c1cc0198007c0f83e1f1f3effc00,0x8c60870080f76009800ac30061e2af5409,0x8d80840682a700ce002a4c01878a819cf8,0xa460870080f2057181c0430061e2af5409,0xb0608431e0004182153c5c106c130315a9,0xb0608431e0004182153c58306e030315a9,0xb0608431e00041821528dc106e030315a9,0xb0608431e0004142193c58306e030315a9,0xb00384c1e0004502613190f1483c0c50f8,0xb00384c1e00045026023d071483c0c50f8,0x901c84c1e00044c20c2e519138cc01cc1e,0xb0608430630341a2150c50306e030315a9,0xbc008430630059870483303e0180cc45a9,0xbc0081307800d188942284c98314dc01a9,0xbc00813078005148982304a91384dc01a9,0xc4603301108e6011810c430061e2af5409,0x3f007e01f8003c03c07801e0f0f1e7bfc0,0xb0189802063301a099e05401e3531c0009,0xbc00800619800f00f1e07800c0c679801e,0x800fc020330660018c29b07130c3867000,0xb060910018c30622618350c60e002315a9,0xb060910218c30622618350c60e000315a9,0x801ec0426600f18a998344a183823c0009,0x80633c01c30180c46c4c22898e006c5026,0x801ec0426600f18a9982c4c18383188009,0x801ec0426600f18a9982c4c183823c0009,0x800f3c01c06180c58c682a0e08c06670c0,0x98600c31c0c19804184320c8698c0c45a9,0x98600c31c0c198040c41a068398c0c50e6,0xc0f01e6079bc0fc0c781e0cccc0003300,0xb01890421e03c028806314c052631c01a9,0x98600c31c0c19804184320c8691c0c45a9,0x98600c31c0c19804184320a8698c0c45a9,0xb018904018303182984a97cd8b80108009,0xb018804c6600f00a818c47005260d281a9,0xb018804c6600f00a858c47006250d281a9,0x98600c31c0c19804144320a8698c0c45a9,0x980c0c07c019830540702a0e083181cf1e,0xb018804a6600f00a818c47006260b301a9,0xbc0080701e003182998c462062631881a9,0xbc0080701e0030c28d8c468032331a00e6,0x98600c31c0899804184320c8698c0c45a9,0xbc0080701e003182998c462062531881a9,0xc4032230c42700c9808c1c1836030dd026,0xc460220cc40f18086083131e0110cc45a9,0xc40c2206c487030980819c18c50067cf00,0xc460220cc40f18086083123e0180cc45a9,0xbc0080681e0030c28c8a470072329c00f8,0xbc00804e1e003502e181c46143807180f8,0xbc0080621e003142998c470052631c01a9,0xe60000f0470241b9800c20c85e030315a9,0xe60000f0470241b9800c20a86e030315a9,0xe60000f0460a41b9800c20c85e030315a9,0xe60003c0484a05be003002c0d161aaba01,0xe60000c6443a46380c302289483c0c50f8,0xe60003c0484a05be003002a0e161aaba01,0xe60000c6462245398001a3094e006c50f8,0xe60003c0484a057e003002c0d161cb3601,0xe600033041c209b860c008c25464bc01a9,0xe600033041c209b860c008c25454bc01a9,0xe0180f00610a097860c008c26454dc01a9,0xe0030f0061220d380cc00b0345471180f8,0xe300108c22342611164c6009138c0c19a9,0xe6000306413a0d380cc00a8385471180f8,0xe300108c223424509a4c60098314dc01a9,0xe3001016225c1c102e38600b0649602f06,0xe003123024a49814633000698e006dd026,0xe300104c223426109a4c60091384d881a9,0xe300104c223426109a48e0098314dc01a9,0xe0c01260318402d4c2059810bc01662f06,0xe300100e227c1a101e34600a8708e01fc0,0x4bc0c03ca10dc023020c00c15263d2e009,0x4bc0c03ca10dc023020c00c15262b36009,0x4bc0c03ca10dc023020c00c15253d36009,0x4bc0c078a01dc0230218018152a2b5048c,0x4bc0c062a015c00306188183c2a795008e,0x4991c08a9104e02062307021846c0c19a9,0x43c18072a015c06302188183c2a7950086,0x5246c930490e485261236429846c2c19a9,0x503cc780601f00cf001e6600c0c679801e,0x481ea7812100c620795018c052623c0409,0x5330d980007ccc330019866c3c31863300,0x481ea7812100c620555018c062631c0409,0x481ea7812100c620555018c062623c0409,0x48cca6612018f0233198078050a231048c,0x481ea7812108c620555018c062631c0009,0x48cca6612018f02330888780d0a6110484,0x4836a7812048c1a055441e030280c70601,0x4815a7812100c620795018c062623c0409,0x4836a7812048c180d5449e030290c70201,0x4825a7812040c1a0d9441e030290c70241,0x4825a7812040c1a0d9441e030290a70241,0x4025a7812040c1a0d9449e030290c70241,0x4825a7832040c1a0d9441e030280c70241,0x48cca6612018f00315888780c0a611048c,0x48cca6612018f00115988780c0a631008c,0x5a30898d0846019300e061045302341789,0x488da6432010f02331980780c0a61180c4,0x4889a6432010f02331980780c0a61180c6,0x4885a6432010f02331980780c0a61180cc,0x5ac0883d090606101a80d4118062bf0409,0x5a30898d084601930280c5106c02341789,0x5ac0883d090606101a8094138062bf0409,0x5ac0882b090606101a8094138063df0409,0x5a0c89e108163010c280c19c0300a5168d,0x5a0c89e1081e3010c28140bc030185328c,0x5a0c89e1081e3010c281403c030185328e,0x5a0c89e1081e3010c28140bc030185168c,0x5a0c89e1081e3010c28140bc0300a5168c,0x468cb2610217800230262605145e00168d,0x5a0c89e1001e3010c281403c031185328e,0x5a0c89e1001e3010c28140bc0310a5328c,0x5a0c89e1081e3010c28100bc130185328c,0x5a0c89e1081e3010c281003c130185328e,0x5a0c89e1081e3000c681013c1301853286,0x5a0c89e1081e3000c68100bc130185328c,0x5a0c88a308163010c281c19c0301a53684,0x5a0c888308163010c281c19c0301a536c4,0x468cb261021f80021426260704cc40168c,0x4605b261024780021822a607046d201a71,0x5a09894308163010c281419c030185b2c6,0x520d898308163010c281c19c03018536c4,0x520d894308163010c281c19c030185b2c4,0x520d892308163010c281c19c030185b684,0x468cb261001f800230262447045e01168c,0x468cb261021f800230262447045c40168c,0x468cb261001f800214262447045e01168c,0x468cb260001f804230262447045e01168c,0x460da243021780023026a44704cc6032c4,0x92c0c24040f105507b6024118062b36009,0xc13070010461809a3222a60704cc40168d,0xd01847014031183181c040c18668ac45a9,0xd0184701403118318180c0c18668ac45a9,0x9211c240463131531b08a41c00631061a9,0xd01847014031182982c043006668ac45a9,0xc106700130402c18a228a0c46709c01789,0xc106710113010611473030098780c315a9,0xc106710113010601473030298780c315a9,0xc04670411c01061247c008c3845c0c19a9,0xc4c0704108c08188788aa3dc0202bc1809,0xc04670411c01045663c008c3805c0899a9,0xc1147101101918011f01b08e06330c50f8,0xc40647014304063019c04c01878a2315a9,0xc43070050e00830b30c2b993002601968c,0x8c30e0047800e30930460981170c40968d,0x8c06e0107800ec0984580e006458a41a71,0x8c30e0107800e189144308c3061e041a71,0x8c30e0107800e189144308c3051e041631,0x8c30e0107800e189144308c3061c241a71,0x8c30e0107800e189144308a3070c241a71,0x8c30e0107800e189144308a3070a241631,0x8c30e0107800e189144308a3061e041a71,0x8c30e0107800e189144308a3051e041631,0x8c30e0107800e189144288c3061e041a71,0x8c03e01078006509c04a0e007438641e38,0x8c30e0107800a149184308a3061e041a71,0x8c30e0107800a149184288c3071e041a31,0x8c30e0107800a149184288c3061e041a71,0x8c30e01078002149184288c3171e041a31,0x8c30e0107800a149144308c3061e041a71,0x8c30e0107800a149144288c3071e041a31,0x8c06e0127800ec09c0580a206468a41631,0x8c05e0107800ec0984580e006458c41a71,0x8c30e0047800e30124460982370c2132c6,0x8c30e0047800e30924460922270a212686,0x8c30e0047800e30924450983061c2132c6,0x8c30e0047800614930450981170e01168d,0x8c21e0047800e30124460982370e0132c6,0x8c21e0047800e30924450983061e0132c6,0xd0304e01260201710598018cc8a631328d,0x8c21e0047800a24930450983061e0132c6,0xc4c04070503c81f3001c20fc0380e39df8,0xc4604430483c41f1810c20f0780f039df8,0xc4604430483c21f1810c10f07e03039df8,0x878000f13300663860f000e07070e39df8,0xb30088301e0029b3011c04c062531881a9,0xb30088301e0029b3011c04c062523c01a9,0xb30088301e0029b3011c04c052631881a9,0xb30088301e0029b3011884c062523c01a9,0xb30088301e002993051884c062531c01a9,0xb0188e0006c029b3011c04cc6a501081a9,0xb0188e0006c02973011c04cc6a501081a9,0xb0118e0006c029b3011c04cc6a501081a9,0xb1809c000f001da1800b0aa4e151c02601,0xb0c08e0006c00d70615004c153e0d30009,0x9e0003c1cc0198005c0782e0f171ebbe00,0xb1809c000f001561800b0ec4d161c02601,0xb1809c000cc017a0e0230aa7846c201809,0xb1809c000cc017a0e0230aa7146c201809,0xb1809c000cc01560e0230bc7146c201809,0xd0184701230201b181c040c18668ac45a9,0xd0184701230201b18180c0c18668ac45a9,0xd00c0781218240f401604060c30679b31e,0xb03083806183832c0460282f00c0a5328d,0xb00683806033846c2060310c6302341789,0xb03083806183832c0860304610c12532c6,0xb03083806183832c0860206610c1a532c4,0xb03083806183832c0820a06f00c0a5168c,0xb801838061808a84f10621b810279580c4,0xbc01838061808f0cc106604c00c2b5048d,0xbc00838061800accc106604810c79580c6,0xb80180e07800e309304509a0362e0036c4,0xac0180e07800e30934450982263e0032c4,0xac0180e07800e30924450982263e0032c6,0xa80180e07800e309344509a2263e0032c4,0xb80180e07800e309304509a1162e003685,0xb801821c6600aa0f011861206300c71741,0xb801821c6600aa0f011861206300c69b41,0xb801821c6600aa0f011861206300c69781,0x8306b8001e028380d87815230290c68241,0x8306b8001e028340d87815230290c70241,0xbc0080f07800e809185088c1851b0019a9,0xbc0080f07800e809185088c1151b0019a9,0xbc0180f07800e809185008c1851b0019a9,0xbc00809c78006a09c0540a20d468c01781,0xbc00809c78006a09c0540a20d458c01781,0xbc01809c7800ea09a0540e006458c01b41,0xb401809c7800ea09a0548e006458c01b41,0xb801809c78006a09c0540e20d468a01b81,0xb801809c78006a09c0540e20d458c01b81,0xb80880e07800e189184309c1151d001789,0xb80880e07800e189184289c3049d001781,0xb80880e07800e189184289c1149d001781,0xb80880e07800e189144309c3049d001781,0xb80880e07800e189144289c3069d001b41,0xb80880e07800e189144289c3049d001781,0xb80880e07800a149184309c3069d001b41,0xb80880e07800a149184289c3069d001b41,0x820eb8001e03c180d83095030290a70241,0xb80880e07800a149144309c3069d001b41,0x820db8001e03c180d87815030290a70241,0xb80880e07800e189184289c0951d001781,0xb80880e27800a149184289c3069d001b81,0xb80880e27800a149144309c3069d001b81,0xb40280e27800e24930458983062e003286,0xb00380e07800e309304589a1162e003684,0xb00980e07800e189184289c3049d001781,0xb40880e07800e189184708a2849e001781,0xb40880e07800e189184708a2849a201781,0xb40880e07800e189144708c2849e001781,0xb40880e07800e189144708c2849a201781,0xb40880e07800e189144688c2849e001781,0xb00980e07800e189184709c2851e001781,0xb00980e07800e189184709c2851a201781,0xb40880e078006149184708a2968e001b41,0xb40880e07800a149144708c2869e001b41,0xa0388e01860201909b1003085a631881a9,0xa0388e01860201909a1083045a623c01a9,0xb40880e27800e149184688c2868e001b81,0xb40880e27800e149144688c2868e001b81,0xa0318e01860201909b10830c6a623c01a9,0xa40980e07800e189144708c2869e001b41,0xa40980e07800e189144708c2849e001781,0xa40c80e07800e0c91c45886286cc800fc0,0xb0098700630305a85804f0060151caba01,0x9302c030461128931382030d021034506d,0x9302c030461128931302830d0a9014d065,0x9302c030461128921782030d0a9014d065,0x9302c030461128921782830d0a8014d065,0x9302c030421928931382022d02103450ac,0x38c0c380e18083081581682300c631328d,0x38c0c380c18882483081782220c6113286,0x38c0c380e18083003481f04210c611b2c4,0x38c0c380e0308c08a084f1005300c69b81,0x38c0c380e0308c08a084f1005300c69781,0x38c0c380e0308c08a084f1005300a71b81,0x38c0c380e0308c08a080f1005300a71b89,0x38c0c380e0308c08a084f1005300a71b41,0x38c0c380e0308c08a084f1005300a71781,0x38c0c380e0308c00a58471005300a71b41,0x3803c206a420860860c26068418c0ddc20,0x38c0c380a01883083081f80030c6183fc0,0x38c0c380e0308c00a484f1005300a71b81,0x3e00c882c98023021425244704ce0030cc,0x3818c2308130a80b0190e7006c00b301a9,0x3818c2308130a8090590e7006c00b301a9,0x3818c2308128a80b0190e7006c00b301a9,0x38c0c380a0288448a184f1006300c71781,0x2618dc0002f4600178cc08a26454d04409,0x2618dc0002f4600154cc08a26464d06009,0x2618dc0002f4600154cc08a26464d04409,0x2618dc0002f4600154cc08a26454d06009,0x3980e40008a91800390b42b806092b3a01,0x3980e40008691800590b42b806092b3a01,0x3980e4100cb11800590ac2d806090aba09,0x3818e44002f16001191348c18557d00409,0x3838e44002f16001152344c18557d00409,0xec00018c0e0cc003181b05a352e6140201,0xe0c00c60c1444c181a83111c0090a71781,0xe0c00c60c1444c181683111c0090c69781,0xe0c00c60c1444c181683111c0090a71781,0xe180183013c4983060f04c180060a315a9,0xe180180c53049830180c431801e2af5409,0xe00c0cc0f00d048780a8301120c385540d,0xe00c0cc0f005048780a9301110c2a6680d,0xe00c0cc0f005048780a9301110c2a2e80d,0xe00c0cc0f005048780a910312093866c06,0xe00c0cc0f005048780a91031209384ec06,0xe00c0cc0f0050487802990312093866c06,0xe00c0cc0e00d048780a9301110c382e80d,0xe00c0cc0e00d048780a9301110c2a6680d,0xe00c0cc0d00d048780a9303120c384ec06,0xe00c0cc0c00d048780a9303130c382e80c,0xe0c00c62c18440d83284905c030185b286,0xe00c0cc0c00d048780a9303130c342f00c,0xe00c0cc2f00504818429b01120d3a66804,0xe00c0cc2f00504818429b01120d3667004,0xe0c00c60c14442581a83111c0300a71781,0xe0c00c60c14442581a82911c0300a71b41,0xe0c00c60c14442581a82911c0300a71781,0xe0c00c62c14442581a82911c0300c69b81,0xe0c00c62c14442581a82911c0300a71b81,0xf8000c0c01b04a5906e005130066b70201,0xf8000c1a01e048db02c0845300c79580c4,0xf8000f000c305148a23801a4628e041781,0xf8000f00046853088e380164c31e01b284,0xf8000f000c285188a63801a4628e049b81,0xf8000c6000a8438a26e001b06306d70601,0xf8000f0005305188e22884c4631b1001a9,0xf8000f0005305188e22884c4531b1001a9,0xf8000f0005305188e02884a4638b1001a9,0xf8000d8005304988e28884d05c031881a9,0xf8000d8005304948e28c04d06c031881a9,0xf8000d8005304948e28c04d06c023c01a9,0xf8000d8005304948e28c04b06c023c01a9,0xf8000d8005304948e28884d06c023c01a9,0xf8000d8005304948c68c04d06c023c01a9,0xbc00878001f03182998c462062531c0009,0xbc00807c1e003182998c462062531c0009,0xbc00807c1e003182998c46206253188009,0xbc00807e1e0014c28c8e45813233960000,0xd0c0420230910b10b3e00022d1a54e4045,0xf80000f80c5053188a30b194530e0100cc,0xd0304480380123113398004854ce01168d,0x3cc0e0606600830425052192182611b2c6,0xf18980c18c4c1b06060140c0a00b361a9,0xcc6860c6604f020398041230096141781,0xcc6860c6604f020398041230092341781,0xcc6860c6604b060398041230296141b41,0x28e9e000637300c181b01a30286140641,0xa89860c660431bc000301a30286141781,0x9806846124460188a09826dc0012b70609,0x98c0840d21863008198458c30362340629,0x98c0840701a630080c8610e34336160218,0x9a01811909178004c03810a4a4ce00b28d,0x9e00811909858044c011918c2c2626b284,0x9e00810b098380448c38118c2c0606328c,0x9e008151082b82043823160c1c00d81b41,0x98c08419210c7010c098604f00c0a530cc,0x98c0840b098620483181780300c611b28c,0x981885810906060b00d057101060d305a9,0x98c0840d28463008148758b08306141b41,0x9e00811303858044c0389184a4cc403286,0x9e00811303158044c0389144c4ce003286,0x9e00811b03158044c0389144c4be003284,0x9e00811303158044c0389184a4ce003286,0x800f886198010ff030199805cac2718000,0x4318e60006030620e1e054006250b301a9,0x10c6380a98c60c4001e0540062631c01a9,0x3f18661e1bc0c33c661983c3c6180000,0x5086a1c060c6304c018350c189800f5409,0x3f219e981f0300c0a1d064c8c6180000,0x5184cc08411260b808241236011c09612d,0x5184cc08411260b808241236011c08e12d,0x5184cc08411260b808240236011c29612d,0x5184cc08410260b80824131411882a4c2c,0x5184cc08411260b808241316018c0a448b,0x5184cc08411260a804241136018c096165,0x5184cc08411260b80824131211842ae0ad,0x5184cc08411260980c249316018c296066,0x5184cc08411260b808241302111c0ae0ad,0x5184cc08411a60b808240236011c29612c,0x5184cc08411260980c249316018c0a24e6,0x5184cc08411260880c209236018c0a60ac,0x51a0cc4042824238200312306111c6da01,0x51a1cc4042824278200312306501c6da01,0x458dd0c29015030607c00241c60a057045,0x4599d0c29025060607c00c0192288550a5,0x458ed0d0900d018623c00a01621a02da09,0x4d09c4c084170044612214498e00895073,0x4d09c4c08417004461031c098a208d5063,0x4d09c4c084170044610314498e008d5063,0x4d1984c28417004461031c098e008550a3,0x4d18c4c084170084250294298e0085d0e4,0x4c12c4c0800f008461221c098e202cd033,0x4d18c4c0041f0104652098298a208554a4,0x4d18c4c084170104450198298e008554ac,0x4d0ac4c08487008431281a08ca1042f04d,0x446cd300109510487306220602aaa1440d,0x446cd300109510487302a20602ab81440d,0x446cd300101d18087306022602bb214086,0x446cd300101d10487306220602aaa1448c,0x446cd300101c18487306222602aaa1408c,0x4c50c418841704058102918e095005708d,0x4c50c40c80470405810310ae096102da29,0x4c50c418801704058102918e09c045548d,0x4c50c40a80470405810310ce095102da31,0x4c50c41884170405810510ae09c002f08d,0x4c50c412801704058106118e099045f086,0x446dd102109518083706024602bb814044,0x4c50c41880170405810510ae09c042f08d,0x446cd102109508883706220602bb81c044,0x446cd102109508887706022602bb81c004,0x4449d202109510887306220606cb604c06,0x4449d202109418887306224606cb604406,0x45e0d018901ce011438800a600a2a6680c,0x45e0d018901ce011438800a600a266700c,0x4598d0c09024e01047018c018238a550ac,0x4598c0c29024e01047c08c0182288550ad,0x4598d0c0802ce01063c00441903885d4a4,0x4598d0c0802ce01063c00061922885d4a4,0x459990c29024605063c00c0192288550a5,0x4598d0c0102ce01067c00441803885d4a4,0x4598d0c0102ce01067408441823885d0a4,0x459990c29014e05063c0044182288d5026,0x459990c29014605063c0044192288d5026,0x4445d30080c481918302b00686eb004589,0x4425d30080c481918302b00686eb00c189,0x4429c302109483118b05b00606ca40c306,0x404bd300908482510b06302606ca404f06,0x4598c0c4102ce0102fc10c01821884d0e4,0x4598c0c4102ce0102fc10c018210acd0a4,0x440bc302908483110b06b00606ca40cf04,0x419a90c4802ce09063c0046196088cd024,0x419a90c4800ce09063c0046196088cd026,0x419a90c4802ce09063c0006196088cd424,0x4436d30082448c1017109104e2e8b80241,0x4436d30082448c1017109104e2d8d80241,0x458cd0c0009ce01037408a01c612457004,0x458cd0c0008ce01037408a01c612457005,0x4505d0c08094e01033808a01c22265700c,0x4509d0c08094e01033808a01c22a257006,0x458d90c28094605033c00a01d22a057005,0x458d90c28094605033c00a01d602457005,0x4598c0c21034e01053c08c0182288550e8,0x443cc30212148c1127189040c2a9980086,0x443cc10212148c1127189040c2b9980086,0x4485d0601844b0141b8085006c06149b81,0x4485d0621844b0141b8005006c06149b81,0x403dd10292148c103215483802b9980084,0x4a09e1820983832c0018262820c7950086,0x9230800f26028c330003a61c0076f40238,0x86303083c181904430452188ab0826328d,0x86603007c30180c4604c22898e006c50e6,0x860c3007c06180c580702c0e08c067c3c0,0x86303083c181904430452148cb0826328d,0x8660300dc3018184604c22291e00cc45a9,0x818c4c053062607e000e0c01122a05e486,0x818c4c05102a603e000e0c25022a05704d,0x80f00e031e010c6cc2608180c0a185328d,0x91188807130246298201cc1804436dd026,0x908c8c0309822324c300a4470c0446b685,0x8918c108900998106b21109800736cdc20,0x83c0380378043040b0150382c1a54e404d,0xa01927018c00981061cc4c204228a550a5,0xa40927018c08981061cc44404600cd5063,0xa41827058c00909061cd44204600acd821,0xa40a270188189810618ccc204608ac50a4,0xa580047182c0819481cc40c4005c0299a9,0xa409270188189810618d48404608cc5862,0xa40a20638380e010311e700013dc468085,0x845127018880835181e0c14100a3866c04,0xa058270188c0819181e441c11052c2f401,0xa058270188c0819181e441a10052c2f841,0xa45027078890815181f0418100c3854c0c,0xa4092701980814902bc10a01c60a267006,0xa4092701980814902bc10a01c60a266c06,0x51a0cc40021a6139000d10d094230c5862,0x51a08c04422260f1040c30919403095832,0x51a08c04422261b80808b0b184030d5c28,0x803696000630856c1a1811cc0896140601,0x90310e18d985c0003206860c1837950084,0x9380c82053001b00a8c62161c60a214486,0x521ac184092a8533009160ca01813c0061,0x5011c980086200f3008641903c06113684,0x4e04c160800f010c20508d092749008a65,0x4c18e0c01031262078700ccf8550c00409]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_0 : List (ℕ × List ℕ × List ℕ) := [
(0x130c21839044c20d80780c315a9,[0xab438c409d40,0xeb329050102c,0xa432da8381ca,0x1655048771900,0xeb284ca01188,0xab2214e38026],[0x18b7b44951cc570483020dcc0d08,0x606bdc7224251194c5a0dcc1054]),
(0x1031a60251101f06601828c50f8,[0x22339276a060,0x41434e6025ca,0x41480c7521c3],[0x1ee6b0415a90928c0731131800d1,0x416b1ee4256a28c073113180131,0x1697b9ac41c83314410292302214,0x1e70a86911160299886b87844405,0x18b7b5483144120c0e3a4dcc5401]),
(0x10c1a07263101c3f8060a07fc00,[0x64115090058a,0x83115090818a,0x222254828dc0,0x41511c01b505,0x4122540195c8,0x834940c121e1,0x22495c0221a3],[0x106205e01b8ab69d22530e2c00a5,0x1ac7b8625a924404073153340151,0x1ee6b16a104a40250730d3580225,0xb430ae6a82f4886639115c0255,0x12e6bcec20cc51040a5a0a000511,0x1485b0a4725e6384031350c41150,0x1485b1e4724e6284031350cc1510,0x1ea4a1ae610c72840312c8e8421c,0x1ed3158b490ea4384100d1a44254,0x1ed3158b490ea4384100d1a85214]),
(0x101e27023c10679830300618cde,[0x83419403a5c5,0xe8200a650d89,0x14903c8810ced,0x83521c03b4c9,0x12a6bc8708d02,0x227b40b4b1ca,0x10748064628cf,0x12a7b50309c82,0x416ad2f0298e],[0x1ee6b04102d4941cc329131c0055,0x14820de26840e3a4c562cdac0115,0x83521ed124ce3840562cdac0251,0x6241de62b14102d24734b0c0345,0x16c520c520c496840f3b90ac1111,0x1286b9eb50c41030863948e81305,0x1485b0c42840968c4f3b90ac4211,0x1ae4a1ea5b08100c463948e84341]),
(0x11236081260c8a8d9820c0c19a9,[0xe31254d0302e,0xed5044303126,0x430292e620ed],[0x1ee6898b51480324683852b42131,0x10d524cb2bd8e1048301c6582145,0x148290c91b1cb79c41034f142151,0x18b41cc92b94f104830347e42161,0x1cd5250b3bd8610483014aa82185,0x10a4846531c8e7ada26011e42191,0x1063a5ee010612b04a5b4dfc2601,0x1e072507310612b04a5b4dfc5101]),
(0x101e07023c08659930030618cde,[0x83400a6525c7,0xa603128590ee,0xa63dc2385a8,0x83039066a4aa,0xe83006462545,0x18053dc238568,0xe8028c47a46c,0xc51a1c049187,0x1c062c41329a5],[0x1ee6b16a4a0e62906208135c0055,0x626b1ee2840b525043992d00115,0x1ee6b0622ad41025043992d00145,0x1ee189ac2ad49404043992d00151,0x1ee6b16a0a507314831013642a03]),
(0x1121e081260ca2879820c0a1cf8,[0x2269c69501cc,0x2250ced0312e,0x12e4002228ce4,0x223a54d0306e,0x69409e0095ae,0x221b9aa480e8,0x224b9a718148,0x1c34096049541,0x4170cea401a9],[0x1495b0c72bd0d20c41038a7c0883,0x1ee6b16a4a0e6290620813600889,0x1ee6b0871a1462ad220813600c81,0x1ee6918b51502324e100d2b02134,0xcd785444b0a772d03100a842194,0x833b1ed721462ad220813604881]),
(0x130621c38c046207c03c0618cde,[0x16432143395c0,0xc51a8eb22180,0xc55b107011ea,0x835b8e8015aa,0xe828de0599a4],[0x1062046e281a74894f62ce080055,0x814186e2b40251d2f62ce080095,0xe97888e614c858d4103523401d4,0x14820cee289a1024cf62cdb40445,0x83520ee2b4493040f62cdb40491,0x1e43a54e618a10216313522805c4,0xe97914e614c85840313522805d0]),
(0x1123608126088a8d9820c2c19a9,[0x675082e6012d,0x6768829601ca,0x1a75044303126,0x67139aa4b020,0x1a700cca4b022,0x147035c360826],[0x83499875a9c82bc41034da80168,0x1ee5a8290350c114e6191324084a,0xe6424440b8ad1a9eb600e640854,0x1ee6b16a4a0e62904100d3600868,0x201b9e95188511d0d62c92c0e04,0xe6424440b8ad029eb60ce641212,0x18b398891a9c82bc41034da82068,0x1ac4052a3bd6e20cc510121c2111,0x81309ee030eb2a9234351942601,0x1ee6b16a4a0e6290620813684405,0x1e0708860b0eb2a9234351945101,0x1ea4b8230188511d0d62c92c5804]),
(0x1301a073830418a1801fc07fc00,[0x6412caa00588,0x412290b00dc5,0x412214b00dc5,0x641156a08188,0x830a9e51218b,0x221ada8215ca],[0x1ee6b0a41844702d494192e80145]),
(0x112c608120c83aa98320c81e0f8,[0xa75106e6012d,0xa76a923601c4,0xea68c85331c0,0xa72254d73060,0x42a90e6256d],[0x1ee5a8490350c31c232913280851,0x1ee6b0871a146104055a53600861,0x83499ee6a8e81040562cda80941,0x1ee5a8490350c31c232153281209,0x1ac4052a3bd6e314831012282107,0x81309895a8e070d057b50342115,0x148290c91b1cb104077b4f4c2145,0x10d524cb2bd8e20c4101c7142154,0x813094e030eb48d057b518c2205,0x1e2715895a8e331101034fb05104,0x1ea4b8e3118854358102c9305810]),
(0x112c608120cc1ab18320a901cf8,[0x12e004a741062,0x411bdc901d0b,0x14569067331c0,0x1a521d4c01869,0xaa231c73006d],[0x14d41d662b1ee20c410246c02154]),
(0x1121e081230c62878c20a1070de,[0x1c938c4020505,0x834a0ae79d60,0x6472d2541de0,0x41035c9620ea,0x53a86e6a56c,0x41039aa418e9,0x416a927601c6,0x413258d428ee],[0x1063a482095cd03d63530e4c0845]),
(0x112c608120cc1ab10720a901cf8,[0xad6106750126,0xe52258d72860,0x224a06e01d6f,0xa4535c73012c],[0xa7581864bd02535c3204c9c0845,0x1063a482095cd1a80f5b0e480849,0x1063a4aa011cd1882f5b0e600a41,0xa0508890a1cd19ccf5b0e481241,0x14d3158312dee410e102467c2154,0x1ee699804950252ce3204c9c2241])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_0 : OK 15 L16 (d15_1_0.map (fun x => x.1)) := bat_ok (by decide) d15_1_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_1 : List (ℕ × List ℕ × List ℕ) := [
(0x11236081244cc28d9821c0c19a9,[0xe3539a203121,0xe3131c05242d,0xea60443335c0,0x430292e620ed,0x14c0186d088eb],[0x1ee62cc92a14d1048301c5440161,0x83499875a9c879441034d8c0170,0x1ee5a8490b50c28ce60113200852,0x205152470cc8134eb7b09c40885,0x202b14b4bccd111071b8a540886,0x8329de86a8c91056c038a540e02,0x1030116a49d8f0b9a22990f01070,0x1c5008ed7ad890a1441990f01150,0x1ee62cc92a14d1048301c5401160,0x2042d4c490c313ca76b8a44120a,0x1ee5a8490b50c20ce60153201214,0x148290c91b1cb79c41034f1c2051,0x83321e9714405b4276293542055,0xe028582599c37a924434f182071,0x1cd5250b3bd8610483014ab82085,0xc31114543d2d3ac0e6050282095,0x1ac4242303c8e11d6a3152d42131,0x10d524cb2bd8e1048301c6702145,0x148290c91b1cb79c41034f182151,0x2060d046994513d2b71c5442160,0x18b41cc92b94f104830347e82161,0x1cd5250b3bd8610483014ab42185,0x10a324232144e7ada061d05c2191,0x475a48a6bd8e400a618466c220a,0x1ee6b16a4a0e62906208137c2215,0x10d4a82303c8e1198b29c5782245,0x1ac31ca103c4e591281a93542251,0x2050de4719851216969c6702261,0xc34316d7802a394497109ec2285,0x16c300ad704447a06951d05c2431,0xc31114543d2d3ac0e6050242485,0x18b09dee6a92831483100f5c2491,0x2050de43218713969694ab82601,0x1af52c67424ce104850309c42602,0x12e21467634cf1056a0209ec2605,0x16c3b9e36a928214410191c02608,0x16c139e06a928398a41850282611,0x2050de43218713969694ab42621,0x16c139e06a928398a41850242681,0xa03854243d2d22c6e6191c04085,0x3599e57118d4094938466c4805,0x1ed41c851a8c91058b038a445804]),
(0x1121e081250cc2879420c0c1cf8,[0x413b5c950c0c,0x10372565081e2,0x2238dac4a80e,0x470b1235380d,0xe20a92e60c0d,0x223b98a1b409,0x223a54d1b00e,0x684b9e508162,0x470b1c35240d],[0x1ee6b16a490622a0e10192fc2134,0x14910ce8235cf598a1030f302154,0x18b41cc92b94f20c410347f02164,0x18d40ceb4994e788a1010ef02194]),
(0x1308a1839804c20d80780c315a9,[0xab229070182e,0x16a38485619c0,0xa8238eb69820,0x165404c70114e,0xab39028301ca,0xe622de052185,0xe62016a4158f],[0x1ee6b16a4a0e620c4101533c05a0,0x1413310d2b84b201e349c7844054]),
(0x1211c60213111c99804c39830de,[0x466ad41401c9,0x225b5c648148,0x22035ca49ccb,0xcd580224a145,0x4102d4e69cc8,0x22321406b8eb],[0x1ee6b16a4a0e62906208136c00a5,0x1ac49d46439eb284031102a800c3,0x1ee6b16a4a0e6290620813700105,0x1ee6b16a4a0e6290610093740107,0x1ee6b16a4a0e6290620813780125,0x1ee6b16a104a40192341d2b40185,0x1ee6b16a20ca81192101d2b001a4,0x201b50c495e4708eb5192d40485,0x1ee59d0651469111a10312d004a4,0x1ee59d062a824009a34b12e00505,0x1ac40460495e4708eb5192d41085,0xe643d6e51469111a10312d010a4,0xe643d6e2a824009a34b12e01105,0x607304b09d0a311e92b4f081205,0xa442cea331c9784031342b81230,0x1ee6b16a4a0e6290620813801405,0x1ee6ad49618831150101d2fc1484,0x1ee6b16a4850731483101384221c,0x16a39504331c9784031342e82230,0x148299232098e59de1034ddc2234,0x18b10dc009d0a311e92b4f082405,0x16a39504331c9784031342b82430])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_1 : OK 15 L16 (d15_1_1.map (fun x => x.1)) := bat_ok (by decide) d15_1_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_2 : List (ℕ × List ℕ × List ℕ) := [
(0x11236085260cc28d9821c0899a9,[0x62035c9620ea,0x14c004e3589a6,0xe2035c96106a,0x18d0186778941,0x471a92e6808c,0x14c69c2618162,0x623b5c95010c,0x18d50cc1101e7,0x47039a323149,0xe21b5c96008a,0x14c0184d58ce1,0x18d004ea3086f,0x1204106e288ef,0xb305e56110a,0x623a92e6810c,0x807250512de7,0x1004b9e411563,0xe410625a4e5,0x15bd862a9a8,0x67adac28544,0x1e0099656208d,0xc6a9e119967,0x14c68cc110167,0x1a038cca13029,0x18d51c26101e3,0x4038dc96910a,0x4038dc96110a],[0x1075a5ca6848013d83314afc0168,0x16c31c29228087944d70d0340178,0x1075a5ca6bd8610483014afc0185,0x16c31c292144e7a80d40d0340195,0x10531c6a4b9ac00964784f200215,0x105329ab790ee4802260ca400268,0x10531c6a4896f039a4604f200270,0x1ee6b16a4a0e6290620813880278,0x105329ab7802c490e270ca400285,0x1ee6b16a490612a0e23013880295,0x26629644b9a541c0278cfa80615,0x1ee6b16a4a0e62906208138c0668,0x266296449c0f439a228cfa80670,0x1ee6b16a490612a0e230138c0685,0x1ee6b16a4a0e6290620813900812,0x10d524cb2bd8e10064384684084a,0x1af5a906290ee4802260ca480868,0x1af5a9062802c490e270ca480885,0x10d524cb2806713d847046840886,0x1ee6b16a4a0e629062081394088a,0x10d524cb2bd8e100643846700a4a,0xc54316d7892e38064504a280a68,0xc54316d7806a38924704a280a85,0x10d524cb2806713d847046700a86,0x10d60ce42b9eb300224a93240a8a,0x1ee6b16a4a0e6290620813a00c0a,0x1ee6b16a4a0e6290620813a40c4a,0x1ee6b16a4a0e6290620813a80c68,0x1ee6b16a490612a0e23013a00c82,0x16d721e9504443300329d3a80c85,0x1ee6b16a490612a0e23013a40c86,0x1ee6b16a4a0e6290620813ac0c8a,0x1ee1900c3a16d119492846840e02,0x12b729a21950033027790ac00e05,0x1ee1900c39945121696846700e06,0x106188870bd4e2adac4813a40e0a,0x1ee1900c3a16d119492846700e42,0x1ee1900c3a16d119492846580e44,0x12b729a21b02f31507010ac00e60,0x106188870ada92bd4c7013a40e82,0x6951d062b9ac00964784f201015,0x1af5a906290ee4802260ca401068,0x6951d062896f039a4604f201070,0x169531ed720e6290620813881078,0x1af5a9062802c490e270ca401085,0x169531ed710612a0e23013881095,0x1075a48a6bd8e104c500c6381105,0x1cc5904d78cc902147284f201114,0x83321e9714406ace15313541115,0xa009d887a44b335ca190ac0114a,0x1cc5904d7a14500cc7484f201150,0x1cc5904d78cc902147284f141154,0x1c5008ed7848642d8a48cfa81158,0x1075a48a684c013d8570c6381160,0xae4a0ca1b56f3802223097c1168,0x83321e972cea694410313541170,0xae4a0ca180243b5627b097c1185,0xa009d887b5c33244a590ac01186,0x600958679d0b235c2524ae4118a,0x1c5008ed7ad894048a30cfa81194,0x6951d062b9ac00964784f141215,0x124080c81b5cf3a965608d781231,0x10d524cb2bd8e10064384658124a,0xe833061239ed025655093901254,0x16f6b0c82892e38064504a3c1268,0x6951d062896f039a4604f141270,0x16f6b0c82806a38924704a3c1285,0x10d524cb2806713d847046581286,0x14f0346c5990770485124e78128a,0xc55a50a6bd8e10064384670184a,0x16f6b0c82892e38064504a281868,0x16f6b0c82806a38924704a281885,0xc55a50a6806713d847046701886,0xe520d0c6b9eb300224a9324188a,0x1cd5250b3848013d83314afc2068,0x2449d66628087944d70d0342078,0x1cd5250b3bd8610483014afc2085,0x2449d666144e7a80d40d0342095,0x1ee6a58b51cc520c4102136c2131,0xc810c2722dac79520728e802138,0x1af5954e6250439820188d782154,0x1cd5250b3848013d83314ae82168,0x1cd5250b3bd8610483014ae82185,0xc810c272152e7ada0628e802191,0x8d5250b3bd8e104c500c6382205,0x4f691cb60cc902147284f202214,0x1ee4a086194406ace15313542215,0x18f41ca10244b335ca190ac0224a,0x4f691cb6214500cc7484f202250,0x4f691cb60cc902147284f142254,0xef689c02848642d8a48cfa82258,0x8d5250b384c013d8570c6382260,0xc3520a97356f3802223097c2268,0x1ee4a0861acea694410313542270,0xc3520a9700243b5627b097c2285,0x18f41ca1035c33244a590ac02286,0x18f3146101d0b235c2524ae4228a,0xef689c02ad894048a30cfa82294,0x16c480ad718e878443228e802431,0x18b19d09311c12bd40688e202438,0x664954442dac79c410390142468,0x664954441c407ada16390142485,0x18b104ca03d2d2a1c3390df8248a,0x18b19d0933d4d291c0088e202491,0x2060de43214713969694afc2601,0x8e08807634cf4a16a28ca482602,0x8e08807634cf4a16a28ca402604,0x1af0880b2154e399281b097c2605,0x4e1900952d0f399ac284a282606,0x106188870bd4e2adac4813a8260a,0x148134a072d2c784c720d0342611,0x106188870ada92bd4c7013882614,0x2060de43396d12149394afc2620,0x2060de43396d12149394ae82621,0x16c104ed00c867a9254390142628,0x148134a0704c47ad2760d0342630,0x8e08807621654b4ca78ca402640,0x4e19009519a53ad0c784a282642,0x4e1900952d0f399ac284a3c2644,0x106188870bd4e2adac48138c2648,0x106188870bd4e2adac4813882650,0x1af0880b219233954873097c2660,0x16c104ed0292878c853390142681,0x18510c2023dca32d2869d3a82682,0x106188870ada92bd4c70138c2684,0xae68169618e878443228e804131,0x10649d83591c12bd40688e204138,0x1482146932dac79c410390144168,0x1482146931c407ada16390144185,0xc0505825bd2d2a1c3390df8418a,0x10649d835bd4d291c0088e204191,0x128188c40bd6d3b1c0514d7c448a,0x169531ed720e6290620813a0480a,0x169531ed720e6290620813a4484a,0x169531ed720e6290620813a84868,0x169531ed710612a0e23013a04882,0x1ea4a16e684443300329d3a84885,0x169531ed710612a0e23013a44886,0x169531ed720e6290620813ac488a,0x106188870bd4e2adac4813944c02,0xeb709a850cc0230257a4ae44c05,0x1cb0880f49d85320836a93244c06,0x106188870bd4e2adac4813ac4c0a,0x1ed70d093b14b29841010df84c28,0x1cb0880f4a08d31d832a93244c42,0xc7214281298f70c0d5a4e784c44,0xeb709a85302f20cc5024ae44c60,0x1ed70d09398402b141590df84c81,0x106188870ada92bd4c7013ac4c82,0x1ed7018b5248839862094d7c4c88,0x1692282c339a541c0278cfa85015,0x169531ed720e62906208138c5068,0x1692282c31c0f439a228cfa85070,0x169531ed710612a0e230138c5085,0x1e620c2c0214713969694afc5101,0xc38881734cf4a16a28ca485102,0xc38881734cf4a16a28ca405104,0x4589a17954e399281b097c5105,0xa4904372d0f399ac284a285106,0x813890333d4e2adac4813a8510a,0xae0354242d2c784c720d0345111,0x813890332da92bd4c7013885114,0x1e620c2c0396d12149394afc5120,0x1e620c2c0396d12149394ae85121,0xe06856260c867a9254390145128,0xae03542404c47ad2760d0345130,0xc38881721654b4ca78ca405140,0xa49043719a53ad0c784a285142,0xa4904372d0f399ac284a3c5144,0x813890333d4e2adac48138c5148,0x813890333d4e2adac4813885150,0x4589a1799233954873097c5160,0xe0685626292878c853390145181,0x2400d822bdca32d2869d3a85182,0x813890332da92bd4c70138c5184,0x7611e37216d119492846845802,0x1a31292e5950033027790ac05805,0x7611e371945121696846705806,0x813890333d4e2adac4813a4580a,0x7611e37216d119492846705842,0x7611e37216d119492846585844,0x1a31292e5b02f31507010ac05860,0x813890332da92bd4c7013a45882]),
(0x1121e0c1230c62878c30c080f1e,[0x18553566081e2,0x1ac2984a004ef,0x410398a414e9,0x226a927281cc,0x41535c72812c,0x220292e2a0ed,0x41035c92a0ec,0x1ac5140609de2,0x18a6940609d62,0x413a92e6810c,0x87248312de1,0x412a92e620ed],[0xe942d8a6bdc430c41015228016c,0x148290c91b1cb6bc0111cf240845,0x148290c91b1cb6bc0111cf180a45,0xe248cc42a9c86bd610310880a64,0x1ee6b16a4a0e6290620813980c05,0x1ee6b16a4a0e62906208139c0c45,0x1ee2984c4a96d384032205fc0e41,0x12b729a63b0af20403120ab00e60,0x1ee41d4c2196d484031145c01160,0x148690a932c4c1bce10390081164,0x148290c91b1cb6bc0111cf141245,0x83324a7129c86bd610310e81264,0xc349145431cb6bc0111cf181845,0xc520ce9129c86bd610310881864,0x18d52ce84bdc430c41015228206c,0x14461de87196d484031145c02260,0xa64914d42c4c1bce10390082264,0x8c41d6e2b54930c4103c6cc2660,0x169531ed720e6290620813984805,0x169531ed720e62906208139c4845,0x16571c886354930c4103c6cc5160,0x49619e57296d384032205fc5841,0x1a73292e5b0af20403120ab05860]),
(0x1121e081260ca287982087260f8,[0x4d51c6161920,0x223a92e6806c,0x2269c6a619c0,0x6032c2a789c8,0x2251c6d0192c],[0x14d41d662b1ee20c410247082107])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_2 : OK 15 L16 (d15_1_2.map (fun x => x.1)) := bat_ok (by decide) d15_1_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_3 : List (ℕ × List ℕ × List ℕ) := [
(0x1121e081230c82878c20878331e,[0x412a54d718e0,0x4169caa619c0,0x4151cad61920,0x4a69ca1019cc,0x41535c560126,0x416a547031c5,0x532c4a435cf,0x4d09ccc28149],[0x18b52507315cd03c83104eec0825]),
(0x1121e0c1230c62a79c20c060c1e,[0x223a8ad0258e,0x4169c0a2b1c9,0x1ac39406129e1,0x8342caf024ce,0x476a921615c0,0xd284cc13ce9],[0x2060de432147289cb4b4afc0155,0x1063a5ee010616958252cdfc0815,0x2050de432187289cb4b4ab81115,0x6229de8530cb491c1034af01154]),
(0x112a608120cc3aa98320c01e0f8,[0x14768c85031c6,0x1c940c85080e2,0xe56a923201cc,0xa75106e6012d,0xa72254d0306e,0x1c91a0e510480,0x1c91942838880],[0xe53250313c8d52d81038a200894,0x83499ee6a8e81040562cda40941,0x14070d89590e1309057b4f881105,0x18b48d4e010e1309057b4f882205,0x1ed718891a8e81040562cda42841]),
(0x1121e081070c62871c20a70701e,[0x416a927601c6,0x1c54806411d61,0x223b98a4b405,0x41395ac72809,0x223b5c95140c],[]),
(0x1241c0c213141c983073980331e,[0x41419c06a8e5,0xa60ace04098d,0x286ad42281c6,0x41035ca31d0b,0xa601d627a02c,0x763c8333945,0xc50b4e0409eb,0xc501d026342f,0x1025b4012b946],[0x1063904160d69015ea734e580055,0x1ee6b16a18409410e61153800095,0x1ee6b16a2a0810192311d2b800b4,0x1ac49d4608c08289e45b92e00415,0x625b4ac7a9c9410e10192e40494,0xe65352c08c08289e45b92e01015,0x1ac28d627a9c9410e10192e41094,0xe540d227b5c1011865a93741405,0x16a61d06725e3104052342c82243,0x10a48ca65918103ce26b8ddc2245,0x14c6b96f325031148101d384224c]),
(0x112c609120cc1ab18324a900cf8,[0x14561c04199cd,0xad6100750d26,0xad61c041992a,0x18a2980369d64,0xad51c041992c,0x14c68c0639165,0x85381ac4a8ce],[0x54a8c343dae3844462ce380255,0x1063a4a3011cd5082f5b0e3c0855,0x10649ca303c41539a462ce380a45,0xeb521a42b0624b9e10186080e44,0xc81a8092bdae3844462ce381055,0x167224aa6b1ee408610186081154,0x53a8c343dae4844462ce3c1245,0xa019d0933c41539a462ce381845,0xad525643b1ee408610186082254,0x1a5220ea5b0624b9e10186085844]),
(0x10661c02c32600462313469f01e,[0x6459ca8029c9,0x642b968628e0,0x8a424a302d87,0x1434ad84380a8,0x83424aa02d87],[0x1cf5a98941cc520c410342c0281c]),
(0x10c1b80308cc00a8385471190f8,[0x2250d2862dc0,0x224b94802c66,0x14800d623a42d,0x415a406431ca,0xed1940e5208f,0x1a71bdc50208a],[0xa062cc148948790677350b40815,0xa062cc148948790677351082015,0x1ee6b16a4a0e6290610093b82034]),
(0x10781c02f02180160b07163ade0,[0xcb514603a1a9,0xe9515805a086,0x10a3012759583,0xe5425c05188b,0x148481663946c,0x10a300e91958b,0x10a480cb61467,0xe82812a72d86,0xc53adc0521a9],[0x1ee6b16a4a0e6290620813b00121,0xe57b9266906c5204102ca240123,0x206b123511682bdc23992e00131,0x1ac290c77256853c610082a00158,0xe5180224192b6bdc46293800161,0x60394264ada243dc46293780191,0x1ee080e8498851b5825a935c01a1,0x1ac7b9662a0ea490620813b00211,0x1ee3952c510666a04102ca240213,0x106181253a84e0b1647b4f0c0225,0x607b9ab0984941ca46293800231,0x603942b6992243dc46293800251,0x1ee6b16a4a0e6290620813b40261,0x207b8e5198884b5825a935c0291,0x1ac081282916353dc23992e00311,0x1ee181a94184b09ca46293800321,0x1ee20d2a5a0c72b5820813b00441,0x102395a3511864bdc102ca240443,0x207b9434910b2b5823992e00451,0xe57b9020996968c046293800461,0x106204093b86a131657b4e1c0485,0xe57b9020accd48c046293780491,0x1ee6b128398a4184025a935c04c1,0x1ee6b0ab51069404023992d80511,0x1ee6b0ab51068484023992e00521,0x1ee0814b291034b5823992e00541,0x1ee3950d4acc208c046293780581,0x1ac7b8a84906b504023992e00611,0x1ee395096996208c046293800641,0x10662ce903943110257b4e1c0981,0x10662ce54a9c208c047b4f0c0a41,0x6273d0621ca962d410342b40a84,0x1ac78dc73250b514810082a01430,0x18b418e20a9c548c047b4f0c2061,0x18b418e313949010257b4e1c2091,0x1cf1890961ca622d410342b420a4,0x1ee6b16a4a0e6290610093bc2807,0x1cf5a98941cc520c410342cc2884,0x18b418e313949010257b4e902885,0x1cf5a98941cc520c410342b428c0,0x1e36b1cb52507314810082a04700]),
(0x1241c1c243141e187073980331e,[0xa611c0d5a1e1,0x162404c5034ee,0x223200d29d4b,0xc512c0768588,0xa659c0d121e1,0x4b28408399cd,0x226ad48381c5,0x412ac08699c7,0x16268408399c5,0xcb1140768588,0x226a00b29dc6],[0x148299237b9a411d8102cddc0057,0x18b525077b9a1018a4188ee40075,0xa4525077b9a10198312ceb80447,0x16c104e42b5c34bd00328dd00455,0x127415447b9a10198312ceb81047,0x243ac4c2b5c34bd00328dd01055,0x18d4a9cf399052040312c21c1243,0x10a48ca63b5c103d62230ddc1445,0x16c41d49335c323c41014ee41454,0x14f7312d399052040312c21c2443]),
(0x121c401e7011c780073f7ff8000,[0xa41ac06089cd,0x432840d599e4,0x235b582281e4,0x1a42984350560,0xc51100b08dcd,0xa61900d12d41,0x4d58403219e5,0x41181a5610cf,0x1a11888679560,0xab2184170da0],[0x1ee6b16a315241a04101d2c0004f,0x14c6b96f29109080e3119384005b,0x1cf5a9ac315220808341d2c00079,0x1ee59d06189a5225410312ec044b,0xe65352c189cb2902043d2ec0459,0xe643d6e189a5225410312ec104b,0x1ac49d46189cb2902043d2ec1059,0x1cf5a9ac314e2081041a52c01443,0x14c6b96f290c1024623a13841449,0x1ee6b16a314e820c410252c01458]),
(0x10f01863e003c00e07070e39df8,[0xa43992802d4d,0x10b524c70148c,0xe62a00952dc4,0xab3a804425e6,0x8a2ad277a0c0,0xc941c8a71560,0x1453900b425e6,0xc559007429a9,0x16a3200921d85,0x1092980722dca,0xe921808515cb,0x8b42805325e7],[0x10673c204b567188a453138400b9,0x1cf6b0a45a8204a0623992ec00e9,0x1ee6b128398a4080625a93640199,0x1cf32062081a93aca462938401a9,0x1ee6b16a29128080623992ec0239,0xc873d2d0806259ca45313840269,0x1ee419a93ac62080a46293840299,0x1ee6b14941cc55882020d3bc02a9,0x1ee4192d59c62080a453138402e1,0xc873da9080623aca46293840389,0x18d73d6a08128290623992ec03a1,0x1cf320620812d59ca45313840629,0x1ee6b128398a40806252d3640661,0x1ac73c205a8a44a0623992ec0689,0x10673c206a4eb188a462938406a1]),
(0x118611c2cc2261068343f800cde,[0x8b31c032a5aa,0x1454986462ce0,0x643240a59dc5,0xcb51407191e9,0x834a8c572ce0,0xa6228091ad87,0xca214093ad83,0x8332809595c7,0xa622c0748dea,0x1452240659d83],[0x16c4292269dc42840f198ddc005d,0x10a5b12269dc1010af198ddc0075,0x18b49d0a73da310406290eb8024d,0x18b418ea73da312405204e900255,0x12762d0a73da100c46290eb80271,0x18b5200973da730c45204dd00455,0x18b5204973da10148730cddc0645,0x14862c4973da52040730cddc0651,0x1ac5bdc941cc3114810282180a70,0x16f6b1c941cc520c41028218224c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_3 : OK 15 L16 (d15_1_3.map (fun x => x.1)) := bat_ok (by decide) d15_1_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_4 : List (ℕ × List ℕ × List ℕ) := [
(0x1198300f1c1801188c4ce01b31e,[0xa60b14b024e2,0xc551c2b0098e,0xcb12985004e9,0x22600a67ad48,0x122081666a8a8,0x413300b2a9e9,0xa65a807131c1,0x2b131467a4a0],[0x1ac1052450cc559de80392f40115,0x1ee6b1663882940ca051132c0215,0x1ee6b16941cc10148a10d3b80605,0x1ac7b90628c4b5112101d21c0817,0x1ac7b9062a48b50c4101d2280893]),
(0x1043b80308cc00b0385471190f8,[0x224994b0218e,0x4b5258140cc0,0x2258d28029cc,0x411a16a73120],[0x1ee6b16a31c41194094113300309,0x18b7b4e6708812a8091a0de40889,0x1ee419ac188812ac075253680a09]),
(0x104e38030b0c00a62353476401e,[0x645312b020c5,0x834b94802ca6,0x6443969028c5,0xed289400a1ee,0x645b10a324a0],[0x188399605346f490ae0892880305,0x188399605346f4948e1052880485,0x8062cc14894819dc57b50b00815,0x8062cc14894819dc57b51042015]),
(0x1109e081230ce2278c20878301e,[0x222b5c9300ea,0x6449d0e0156f,0x226a925301cc,0x2251cae6012d],[]),
(0x14231c03c004c08c98314dc01a9,[0x18350806385c9,0x1ae30c02090e5],[0x1cf6352b51cc520c41020b883025,0x1ee6b16a0a507314831013c03031]),
(0x14219c03c004c0869834c0a0cf8,[0x4161c6e501a9,0x1a871423209e0],[0x660904a401277b5855b92c40215,0xac1b889408ef5a8c103529c2824]),
(0x14231c03c004c08c9831c0899a9,[0x1ae020c409ca3,0x2602da5539ec,0x1cd21d0228066,0x1040356f724a2,0x1ae0044829066,0x1cd40480188c5,0x1cd21d0201466,0x10d7140120de2,0x47b5282ac46,0xf4052b2914d],[0x1ee6b16a4a0e620c410153c40158,0x1ee6b16a48c40220e13153c40194,0x45028293b1ab311c878c9001205,0x14c6bdc9580a338488118f041212,0x4502829391cf331a858c9001260,0x1ee6b16a4a0e6290620813cc2821,0x1ee6b16a4a0e6290620813d04205,0x1ee6b16a490612a0e23013d04260,0x1ee6b16a4a0e6290620813d45044,0x1a072de751524189060b13105202]),
(0x14219c03c00460868c30c080f1e,[0x644356f724c0,0x413b94c6a4a0,0x4161cae501a9,0x647a0cd581c9,0x836980f72167,0x41714ec68148],[0x1ee6b16a4a0e6290620813c40145,0x18d73d4b49d05308241813c40185,0x1ee6b16a4a0e6290610093c80944,0x18b735e80994938c45200b843030,0x18d73d4b49d05304041893c84181]),
(0x14231c03c004c08c9831c2c19a9,[0x26031ae514eb,0xec1a9c1100c9,0xd0b9e519907,0x18750c01119c9,0x3139476a428,0x1cd0144830c81,0x1c03358728444],[0x1c57b4e202d890a1441991840150,0x1ee6b16a48c40410272993c40154,0x18d73d4b49d05104830193c40158,0x85004674ac4d33d8a7213c40216,0x85004674ac4d43d8a7193c40950,0x1ee6b16a48c40310272a13c40a12,0x1ee6b16a4a0e6290620813d8280a,0x1ee6b16a4a0e6290620813dc2828,0x1ee6b16a0a507314831013e03031,0x1cf6352b51cc520c41020bb03061,0x20290e34a90e131eb6993c44150,0x8130d024aced2bd8a7013d84205,0x8130d024aced2bd8a7013dc5005]),
(0x14231c03c004c08c9138c0c19a9,[0xe31392c0282d,0x119dcd620c9,0x1cd40823014e4,0x1ae0146830824],[0x660904a401276bcab7312c40151,0x205998573daa111071a49240185]),
(0x130c03839804c20d80510c315a9,[0x1673290561020,0x165229070182e,0xeb284ca01188,0xab3902a401c6],[0x1062046e2b4e95096f030e880234,0x814186e2b5423a56f030e88024c,0x1256b0ea7a16620c4103933c0d20,0x1ac494ea7a0835984103933c2508,0x1ee6b16a4a0e6290620813e42d00]),
(0x14219c03c004c0869438c0c0ce6,[0x8d720c5081e2,0x1cd41065080c2,0xad7106609de8,0xd7106641de2,0x1a8039e509062,0xf5a0c41a9a9],[0x1ee6b16a4a0e6208610153c80154,0x85004674ac4d7990c5393c40191,0x8500469398487adac5393c40219,0x1ee6b169508e3220c10153c80270,0x1e0589a3399282848c5393d45041]),
(0x14231c03c004c08c9138c0899a9,[0x1ae01ca41a0c2,0x8d720c511de0,0x43356f3a8ae,0x1cd400a110cc4,0x2803dcd58ca9,0x1cd0106830445,0x10d7140110de4,0x1ae21ca232060,0x807b5462ace8,0x1ae0082839464,0x16f01028524a6,0x1007b52122c65],[0x1ee6b16a4a0e6290620813e82821,0x1ee6b16a4a0e6290620813ec4182,0x1ee6b169510612a0e23013ec420a,0x1ee6b16a4a0e6290620813f05044]),
(0x14219c03c004c0869438c0a1cf8,[0x10d1b9e508082,0x223b1ae50069,0x226240353907,0x4148cec029c8,0x1ae40880194e1],[0x1ee6b169508e3410a10193c80213,0x1ee6b169508e3310a10213c80950,0xac588c479daa7250100ca142814,0xac1b888488ef5a8c10352982824,0x146139e838d24595810352982c04,0xac590c179daa72503100a383094,0x1ee6b16a4a0e6290620813fc4209]),
(0x130602c38c046087807c8600cde,[0x7784cc1154d,0x64395c853566],[]),
(0x14219c03c004a08e9834c0c0cf8,[0x1cd1a0c508082,0x223b1ae48c0a,0x1a81b9e508082,0xe20b1ae50c09,0x1ae1a0c501c82,0xe20a9a363809,0x6e6802839446],[]),
(0x1446180f80c98119304ce01bfc0,[0x83620ee101aa,0x64431ae100ea,0x41521e062d24,0x416216022923,0x41031eb42544,0x41501847a06b,0x83429cc100e1],[0x1485a5832182579dc2034ff40015,0x1ee6b16a4a0e6290610093c00017,0x1ee6b16a4a0e6284041893f4001d,0x1ee6b16a4a0e6290620813f80095,0x66090487adc76952a0312dc0215,0xac590cf4b50e38c41028a38025c,0x1ab7b1c828c464a88101d3f40294,0x1ee6b16a4a0e6290620814000815,0x1ee6b16a4a0e6284041894040891,0x18b7b5c90a90311cc52001740a4c,0x1ee6b16a28c46391010253e00a54,0x1ee6b16a4a0e628c410114080a90,0x1485a5832182579dc2034fc81015,0x16f31d4e4b58310405220278124c,0xe672dea6a583114810212ec2470,0x18a72de7424c31148103429c2c40,0xa46396a4a0e678c41034eb82c50,0x16c5250618404788e57350484015,0x8951da8639e1014c312c28c4244,0xcb61de8539a311481024284424c,0x16c5250e31067794410350104254,0x1e359584424c1029c7134f3c5005,0x1e43a9256a18312cc10392285244])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_4 : OK 15 L16 (d15_1_4.map (fun x => x.1)) := bat_ok (by decide) d15_1_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_5 : List (ℕ × List ℕ × List ℕ) := [
(0x130603c38c066087807c0600cde,[0x8331c0852da5,0xc5220075a9e3,0xc52280b3a183,0x6432c0a41dc5,0x6441d6569940,0xc552ce361100,0x83438ab3994d,0x8332ce8501a5],[0x1ee6b16a4a007314831053e40115,0x884a8ad7b8c31040762cf6c024d,0x53202d7b8493a86462ce540255,0x12a220ad7b8c100c4762cf6c0271,0x1694354f638c100c4521c5b80a70,0x12b6a1c6629e31040521c5b8124c,0x10d5a54f638c31040521c5b8224c,0x1a84adc6629e100c4521c5b84270]),
(0x14231c07c004888c9838c0c19a9,[0x10d0144e78c81,0x1eb080a64a888,0x207a5a85146b,0x16f094064a888,0x6285cd790eb,0x207b54642ce5,0x1e10192b2a14d,0x67129a04b82c,0x1eb01541424c4],[0x1ee6b16a4a0e62906208140c0151,0x4f0102c68cca5a4e57209940185,0x1ee6b16a4a0e6290620053d8018a,0x4f0142d628e35a4c47209980261,0x12e3a901100653348b7b09a41045,0x12e3a902094803346b7b09e01061,0x12e3a901100653348b7b09d81085,0x6f328e0688a17308b4a1288120a,0x1ee6b16a4a0e6290620814102814,0x1ee6b16a4a0e6290620814144182,0x1ee6b16a4a0e629062081418420a,0x1ee6b16a4a0e62906208141c4212,0x1ee6b16a4a0e6290620814204302,0x1ee6b16a4a0e6290620814245042,0x1a372de751524105060313405202]),
(0x14219c13c004a0869838c0c1cf8,[0x2249d03501ac,0x413a5a36010a,0xf1954b6a4c8,0x470a80c1b92d],[0x1ee6b16a4a0e6290610094280154,0x1ee6b16a4a0e6290031053dc0189,0x1ee6b16a4a0e62906208142c0215,0x1ee6b16a4a0e6290610094300254,0x8c1206e6ad2f398a10289080264,0x1ee6b16a4a0e6284021913e80909,0x1ee6b16a4a0e6284021913cc0a09,0x1485a583209c5798e10350bc1054,0x1cf6352b51cc520c41020bd01064,0x626b947414cb231e10247401087,0x16c52507310612bc026b90601095,0x41619aa391051bc095b93301209,0x1ee6b16a4a0e6290620814344209,0x10c3b56530923791c10291c45044,0x10c0356638444795c34a915c5085,0x1ed2848e3b12b32903100f645094]),
(0x14219c43c004e0868c2cc0e4c1e,[0x10d29040785c3,0x1057b52022c43,0x1050246b091e2,0x1e54012b68d44,0x413a9a04b8ac,0xa86806f09162,0x1056bc4020523,0x837a0cd581c5,0x647990d595c0,0x16f291401a4c8],[0xac1b889408ef6ad4101929c0154,0xe46bdc0184a81192a62d1040215,0xac1b888488ef6ad410192980254,0x1485a585219c311de103501c1054,0x10d791ca499853844b00c56c1095,0x4c7b8cb5212768403214c1c5041,0x1ee6ad8639509204031293385050,0x10d791ca499853840b10c5545091,0xc8224ab7314f6840311c9685210]),
(0x14039c03c004c0869834c0a0cf8,[0x1cd1a0c508082,0x413b94c6a460,0x1ae01903388a4,0x10070c8513561,0x1e40190b3a4ad,0x1cd2990320407,0x41720e06b123,0x1a800c8513dc1,0x180508c33adc9],[0x20290e34a90e608cf5b53c40191,0x1ee6b16a4a0e6290610094382824,0x1ee6b16a4a0e6290620814405041]),
(0x142a1c03c00418b08327c81e0f8,[0xe56106e481aa,0xc3031ae508eb,0xd70888315e3,0x667098069d61,0xc30b94c6ace2,0xe68c850a182,0x33394c0aca2],[0x18d73d4b49d0520c410193c80143,0x1e030d024aced629c52054140215,0x1ee6b16a4a0e6188052053ec0249,0x1ee6b16a4a0e6188050913ec0911,0x1ee6b16a4a0e6188052054142809,0x1aa61c46215cb40d2103c6d03064,0x4951566635c8190e103c6f85060]),
(0x14229c03c004c08c9138c0c19a9,[0x671392c6a820,0xc07158169d64,0x1c101d0d61466,0x1ae41404188c1,0x1e4020cb128ad,0x43354f72c45,0x1cd09d0301446,0x1ae4140110cc4,0x1006848573d63,0x2e698603a185],[0x1ee6b169510612a0e20193ec024a,0x1ee6b16a4a0e62904100d3fc0268,0x1ee6b16a4a0e6284430113d00a0a,0x1ee6b16a4a0e629062005418280a,0x1ee6b16a4a0e62146200541c2812,0x1ee6b16a4a0e62904100d4342828,0x1ee6b16a4a0e6290620814444260,0x1ee6b16a4a0e6290620814485042,0x1ee6ad86395091048302933c5060]),
(0x14099c03c00460869c2cc0e4c1e,[0x223b92c028ad,0x105680640b962,0x412b1ae020e9,0x1ae28c04120c1,0x227310503527,0xa8700221b524,0x1c56802222183],[0x1ee6b16a49061015071193d00145,0x1ee6b16a4a0e62906208143c0205,0x1ee6b16a49061014c23a13d00a05,0x1e8389647158d3254100cb2c2814,0x1ee6b16a4a0e6014831054444205,0x4740d647198d2840953cb345081]),
(0x142a1c03c00418b08727c01e0f8,[0x1ae40c85080e2,0x1c333587080a2,0x6e680e610588,0x6e684e610188,0x416bc6803966,0x221ada6039e8],[0x1ee6b16a4a0e6188052054202809]),
(0x14099c03c00460869c3cc0e0c1e,[0x1c56904818406,0x1ae2a0c410061,0x6442dc57b4c0,0x1cd2904818406],[]),
(0x14218c43c00460a68ca0a70701e,[0x223b1ae280ca,0xe92818a20443,0x837b5682a5c0,0x22018ac7254d,0x223818a2a4cd],[0x1ee1a48b1150651da10313b82844]),
(0x14219c13c004a08698a087260f8,[0x416192a71c60,0x41518ec1a5c0,0x223b94c6a4c0,0x91ac2a78985],[0x1ee6b16a4a0e62906208144c0115,0x1ee6b16a49441410071993d80151,0x1485a582094c0790677351481015,0x1ee1a48b115063b5810293b824a0,0x1ee6b16a4a0e62906100945428a0,0x146139e742d2c290610352942c20]),
(0x14219c13c000a08698a08f060f8,[0x4138d8a024cd,0x226192a71c60,0x41198ea0258d,0x411b54772406,0x223b06a024ce,0x12351de012ca1],[0x1ee6b16a4a0e6290620814504109,0x1ac791c941d461882b0152e85009]),
(0x140a1c03c10418b08323c03e0f8,[0x61b94c12ce1,0x1c06988711581,0x870c8513521,0x35a1490b0a2,0x2230deb73500],[0x1ee6b16a4a0e610c052053d40151,0x4530de449d4872d81034c1c0194,0x1e058da239928629c52054240215,0x1e0589a339928629c50913d40219,0x1ee6b16a4a0e610c052053f00251,0x1ee6b16a4a0e610c050913f00909,0x1e0589a339928629c52053d40941,0x1ee6b16a4a0e610c050913d40a09,0x1485a5841bcc2714e10351d42094,0x1ee6b16a4a0e6188052054242809,0x6f73589414e4599410088ac2814,0x147639653086f491010351d42824,0x4c7b8cb52127190a1034c1c2860,0x1ee6b16a4a0e61040520d4404141,0x1ee6b16a4a0e6188052054484209]),
(0x14219c43c000e0868ca0a70701e,[0x413b94c024cd,0x1272814220583,0x2261cce501a9,0x5490277a9ab,0x6469c0573d28,0x837a5a02a0eb,0x413a9cc480c5],[0xac588cf239a81a54101ca140944,0x1ee6b16a4a0e61148100d4542844,0x1ee6b16a4a0e6284041894585011]),
(0x1446180f80c98119308f819b300,[0x22401432b086,0x83620ee101a1,0x480814c28c86,0x141101835a08f,0x64029c743581,0x41599407b105],[0x1ee6b16a30c454a08101d3e00097,0xea4910f734cb60403114a380893,0x18b735e84a8e311481018b840b80,0x149639683948678c41034f682c10,0x1ee6b16a4a0e1018a41894605005])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_5 : OK 15 L16 (d15_1_5.map (fun x => x.1)) := bat_ok (by decide) d15_1_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_6 : List (ℕ × List ℕ × List ℕ) := [
(0x14229c03c004c08c98a18d061a9,[0x671394c6a420,0x6c3b942024c1,0x260394c6ac68,0x1cd0a00531c83,0x6c129c648027,0x1cd38440190c5,0x1cd098e801443,0xc51cc112dc9],[0x1ee6b169514e3310410213fc0950,0x1ee6b16a4a0e62904100d4502888]),
(0x142a1c03c00418b087a0b101cf8,[0xac3b9441a4c0,0xee68c8508182,0x411ada84b9e0,0x1cd41443204e6],[0x8130d024954e3b00f5b53d80149,0x1ee6b16a4a0e62906100945c2884]),
(0x142a1c03c00418b087a4b100cf8,[0x1ae19cc510081,0xa43b94c6a4c0,0x1ae19cc502082,0x1853b944024c3,0xac21cce50069,0x1a3720e101446],[]),
(0x142a1c03c10418b083a0b101cf8,[0x1853b944024c3,0xa43b1ae480ca,0xe900c8512981,0xa461c0e519a9,0x14c4956038cc4],[0x8130d024954e3b00f5b53dc0149,0x1ee6b16a225073144100d46020a4,0x18b52507314411b8047b4de42409,0x1ee6b16a4a0e6290610094642884]),
(0x14299c03c40460868ca0a70701e,[0x413a9cc494c0,0x1823b9412a4c0,0x22718ec69540,0x41718ec69548,0xa902c2c18944,0x223a5c0534ac,0x4c2a9c149cc0],[]),
(0x14039c03c003409ea8708e01fc0,[0x430a9a763809,0x1cd21d06080a3,0x430b1ae51c09],[0x1ee6b16a4a0e62904100d4683068]),
(0xa3066000513061007649682ee0,[0x2260c8f025cb,0x417906e480ec,0x413ac0d1918e,0x415b1c301ded],[]),
(0xa30e600841307200d291cc1981,[0x43239ab030ef,0x6269c8b4b1c0,0x16468cc1101cc,0x436256d010ef,0x1611900e61ccd],[]),
(0x140398638607010f608730ffc00,[0x620b8ac4100d,0x430a9a82b804,0x85531eb18121,0x430b10e2b40a,0x221a0aa6b1ee,0x411a9c82b4c4,0x221b88c6a928,0x411814573088,0xa46280b0a5e2,0x411b88c6a8c8,0x1a0720e6125e1,0x411910d2b8ca],[0x149220e33158d589c103d1e0002b,0x16a2a5043998e081a313ccc4003b,0x16a2a5043998f080626b8cc40a21,0x149220e33158f12c207351e00a29,0x1ee6b16a41cc548c410114680e28,0x1cf2a9ac5a4833a04101833c100f,0x1cf4b4eb530c520c410212c024e0]),
(0x140396636003c00f9f60c039c00,[0x6140804615a9,0x434840c2a1c4,0x854356f124c3],[]),
(0x142194c31c086107b340980331e,[0x22438ac698e0,0x41320ec481c5,0xc511c0c0a169,0xa610128385ec,0x97b4c819444,0xc502c4c4a0ef,0xa64856043ce2],[0x1e359581039a43890a498f380055,0x1e359581039a43890a498f400115,0xc56396f6a48311d410211740147,0x1e359581039a43890a498f340155,0x1ee6ad8922147304031153380a90,0x16c5390f31d2520c410350dc4a80]),
(0x148313831804c20ce69802c45a9,[0x69138ec69820,0x696082e301a7,0x189038c209c6a,0x1eb0214538486,0xe6021227b06b,0x152d2c7b8e5,0x642c4778d84],[0x1ee6b16a4a0e62906208146c0055,0x1ee531245b507104c500c6d400c5,0x1ee6b16a4a0e62906208147000d4,0x4f010292b98d58cc7428994012a,0x1ee6b16a4a0e6290620814740130,0x1ee6b164105494146701940c0134,0x1ee6b16438d494144101944c0328,0x4f014292398d58cc7428998082a,0x1ee6b164105493146702140c0852,0xe46bdc8288603254c5851040b20,0x1256ad817880670c8851d46c1055,0x12e3a90d5bc41314830309ac1085,0x1485a58430c41795c70350d41095,0x8f00469139ac5a8e62a097010c5,0x8d0146f339494098b3846481145,0x4500c2f228e8335c962cbb41341,0x1ee6b16a4a0e6290620814842812,0x1ee6b16a4a0e6290620814882a08,0x1cf635230816a21c462a0ba03085,0x1ee6b16518142324883854003091,0x18f6b88952d073144100cac03105,0x1ee6b16a4a0e6290620814904045,0x1ee6b16a4a0e6290620814944128,0x64014ee42829131eb69940c4130,0x1ee6b16a4a0e6290620814984141,0x1ee6b16a4a0e62906208149c4160,0x1ee6b16a4a0e6290620814a04320,0x1ee6b16a4a0e6290620814a45005,0x14821c2f339892b40258d4a45015,0x1ee6b16a4a0e6290620814a85041,0x1ee6b16a4a0e6290620814ac5045,0xae0988b3b00d7a9234090305051,0x14821c6b33022781a92b90d85085,0xae31d01191a07ac4a624ea45091,0x1ee6b16a4a0e6290620814b450c1,0x1ee6b16a4a0e6290620814b85105,0x1ee6b16a4a0e6290620814bc5141,0x1062382f035272b14258ce205211,0xae0988b3b00d7a92340904c5241,0x1062382f035272b14258ce185301]),
(0x148193831804c206e39400c50f8,[0x416246e381a6,0x224b8ec69860,0x1e802da539066,0x413a46d321cc],[0x12e3a90d5bc83314410309dc1087,0x1485a58430c41794077350d01095,0x1ee6b16540944324e100d4043094,0x14821c6b33022780a96b90e45085,0x1ed3246c22dc23a90101502c5094]),
(0xa30660085134710036086a1ee0,[0x411b92f5b080,0x414b46c03d64,0x6f48022431c5,0x41635e958c80,0x12303ca812981],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_6 : OK 15 L16 (d15_1_6.map (fun x => x.1)) := bat_ok (by decide) d15_1_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_7 : List (ℕ × List ℕ × List ℕ) := [
(0x14819233070702068fe0207f0c0,[0x22491a063903,0x64600225a505,0x189038622902a,0xcd02147139e1,0x22024cd1a1c4,0x1eb02147214c3,0x12c014245086e,0x5531eb49c8e,0x1c05358931447,0x83031eb0a0a2,0x83014497858b,0x410386c69126,0x1403b96533d8d,0x1a6039e70a142,0xf41c8b68ca6],[0x1ee6b16a4a0e62906208147800c5,0x1ee6b16a4a0e62906208147c0145,0x18e4ad4743444794c100cff80154,0x1ee6b16a4a0e6290620814800225,0x1ee20c28118ab0358752538c04a5,0x1ee20c28119650358752538804c5,0x1485a58430caf6840e11d0f80621,0x1ee6b16a4a0e62906208148c0625,0x12e3a90d5bcc260c810149dc0827,0x1ee6b16a4a00628c8111d47c0845,0x1ee6b16a4a0e6290620814b00a25,0x16f7358042889394c110c86c0b05,0x16f7358342849394810188840bc0,0x623b0af5b888684095185580c0d,0x6441dc66bcaa58409130d6c0c21,0x148789c4304ad031271ad4ac0c25,0x1ee6b16a4a0e6284041894c80c41,0x1ee6b16a4a0e6290620814cc0c45,0x1ee6b16a4a0e6284041894d40c61,0x1ee6b16a4a0e6284041894d80e01,0x1af22dc04b0e6184485149780e05,0x44331e86b9454840b19cd5c0e21,0xa0088881996f71d4d62538810c5,0x10d2acef63883125410185581107,0xcd124af5398459d0100c6a41114,0xc55a5aa620ef710610094c81144,0xc55a5aa620ef708241814cc1145,0x1ee6b16a4a0e6290610094ec1154,0xc55a5aa620ef710610094d81304,0xc3724805b0ed7a1411149781305,0xc710cac2292e7b50102cc101314,0x1ee6b16a4a0e628c410114f020d0,0x1ee6b16a4a0e6284041894f82421,0xeb198482b1e47040d5251c42461,0x127729e5610cd5840312140824d0,0x16c2904a1a1e6384096b90bc2621,0xa459d8f734ca40c41024f642660,0x8f521275b44c7040530cff82841,0x6f388882b5667040c52517c2861,0x6f3888b2b5067040c5250882a21,0x1ee6b16a48507314831015082b10,0x8b2a84f4b9866840740c6a42c01,0x64535863bca8584024b8d6c2c21,0xc55a5aa620ef704041894ec2c41,0x1cf2904c1a9263840d42cc102e01,0xa459d8f734ca40c41024f2c2e20,0x1ab7b1c5510c938c4102140830d0,0x1ee6b16a4a0e62906208151c40a5,0x4c42ced53cc9704032149dc410d,0xce214e8135637b14102517c4154,0xc55a5aa620ef708241814804205,0x1ee6b16a4a0e6290620815204225,0xc55a5aa620ef708241814b04305,0xce214eb135037b1410250884314,0xc55a5aa620ef710610094f85014,0x8e11468331e75b5410251c45054,0x16008888198af71d4d62538c5085,0x14b735063bca322441030d6c5104,0x1a0719e4104aa41c6c4ad4ac5105,0x10b61d466bca320921038d6c5114,0xc55a5aa620ef710610094d45144,0x1ed6196448caa4384101d0f85204,0xc55a5aa620ef7082418148c5205,0xc710caa221eb625a10390bc5214,0x1486396f3b4c520403124f645250,0xa97b4c86394222c6101cd5c5304,0x1486396f3b4c520403124f2c5310]),
(0x14b0123307041ac0ec83201c0de,[0x1892b867510c0,0x8329de062d09,0xe6491a01b90c,0x643b10049965,0x416a14f3016e,0x1607a88508d82,0x1e042da220543,0x836196049507,0x12c3940e21943],[0x1485a58430cee6844f0150e40125,0x1485a58430cee6844f0150d80825,0x1485a58430cee6844f0150d00865,0x1485a58430cee6844f0150d40925,0x1482386b33122384057b51300c21,0x1ee6b16a4a0e628c410114dc0c23,0x1ee5090d4ad8019cc52054a40c25,0x1ee2ada849d4c20c410186340c2c,0xa0409443052e68cef5b0fb41125,0x10d2acef63883125410185541164,0x1ee6b16a4a0e628c410114e82423,0x6f52125135667040c39119c2861,0xed2a48f4398b50c410185d02c20,0x16c1b4ca2a1222040f3b903c2c21,0x6f38885435667040c5251a83061,0x1ee6b16a4a0e6290620815044105,0x1ee51d0d4acac20c410194dc5050,0x1ee6b16a4a0e6290610095105104]),
(0x148313831044c20ce69802c45a9,[0x69638c201da1,0x623358901dc8,0x69138ec0182d,0x46034e923068,0x16f0214538486,0x1a402145139e6,0x12c01dc132862,0x1531eb494ee,0x6389e862c89,0x106009e41ada7],[0x1ee6b16a4a0e6290620814c00055,0x1485a58430c41795c703510c0095,0x1ee531245b507104c500c6d800c5,0x1ee6b16a4a0e6290620814c400d4,0x4f014292398d58cc7428978082a,0xe46bdc8288603254c5850b00b20,0x1ee6b16a4a0e6290620814d00e02,0x10d2acef6392a104830185781126,0x4f010292b98d58cc742897c112a,0x1ee6b16a4a0e6290620814e01320,0xc3724801290c3ac2d7949c41322,0x1ee6b16a4a0e6290620814e41328,0x4500c2f228e8335c962cbb81340,0x8f0046c1356a4a0e62b892c1360,0x16f735830812821c462a88a02085,0x41619a5410e01bd2b72932c2091,0x16e025ea620e6290620b54984160,0x16008888198ec2bd4d7253a850a4,0x16e025ea620e6290620b54bc5120,0x1a0719e4104e92a86c42d4bc5124,0x1ee6b16a4a0e6290620814f45128,0x1ee6b16a4a0e6290620814fc5300,0x1ee6b16a4a0e6290620815005320]),
(0x148c121f00c622309be000ddc20,[0x1e342da708142,0x1e35a147081a2,0x16f40cc710141,0xa4480226b10e,0x222b0604a164,0x4100c897b0a8],[0x1ee6b16a4a0851880730548400c9,0x1ee6b1651008a1a5073054840145,0x1ee6b1641050538c0a4994100149,0x1ee6b164104c538c095214100851,0x12e3a90d5bcc520c41030a041094,0x4e0302b6bce64a0a3228a3c1095,0x1485a58430de571c410350e810d4,0x1ee6b16a4a0e62906100950c2850,0x1cf6356941cc520c41028bec3094,0x1ee6b16a4a0e62906100951430c4,0x440302d5b9e74a90530cae85085,0x6f2adaa125877208101919c5094,0x10e60da952de4298e1008de050c4]),
(0x14819273030682069fe0007fc00,[0xa440c415812f,0x64289684bc01,0x222250560da0,0x10f2ada7180c4,0x16f41c6501146,0x83101054856c],[0x1ee6b16a4a0a401cc310548800a5,0x1ee6b16a4a0e6290610095180154,0x16f43946291a760c410248e81093,0x1485a583289e4384067350a010d1,0x6f2ada74118a484027191a85091]),
(0x1486130f30019a18cf336183300,[0x417990b29c0d,0x1e112da6380a8,0x1e20990b29c0d,0x834012c11dc1,0x227ada639408,0xa67b40a12dc1,0xe812c8078d81,0x643b589121c1,0x417b4e332085],[0x18f4996d50c4743881014b081017]),
(0x1411970330180046931c18e701e,[0x41618ae381a8,0x413390c69ca0,0x22418ac381c9,0x41321cc380a9,0x224b8e66a185],[0x1ee6b1651a541010c23a142c0845,0x1ee6b1651a547110c10214300864,0x1ee6b1651a927110c102142808a4,0xcf230a75a9c940403134c280a60,0x1ee6b16729069119410215182824,0x10a224eb330ad78c41038d042a20,0x1ee6b16a4a0e6290620815244045,0x186289e81a48a3840b734c004091,0x1ee6b16a4a0e62840418952c5011,0x10c3b56f718a3104044a91d45101]),
(0x148191c31c046206b38c806331e,[0xc5100ec0a568,0xec3256009542,0x222a500619a7,0x12c11dc030545,0xc502c4c424ef,0x41031ae32127,0xa6389e04ad0c,0x22499c02b50c,0xa6380225a50c,0x22619c02a507],[0x1ab7b1c5511031192101d4080047,0x1ee6b1651802a1192441d4000055,0x1485a581390626bca60390640095,0x1ab7b1c752504198a10093e00097,0x18b7b5c15212520c4730019000b3,0x1ee6b16742541018a41893e000b5,0x1ab7b1c5080644192a11d4000115,0x1ee6b165411410192311d4080134,0x1ab7b1c5189010192a21d4040145,0x1ee6b1654086a2192101d4040154,0x1ee6b16a4a0e6290620815280815,0x1ee6b16a4a04101cc520d5140845,0x1ab7b1ca1212521cc100d5140914,0x1ee6b16a48507314831015300b40,0x18f21568335c950c4101c2941093,0x16c52501190e603ca26b90541095,0x1485a583718a411de103500c1114,0x1cf635464a0e31148102d384248c,0x16c52503299c101de413500c4045,0x1485a581390626bca60390544095,0x8b615e8734c100c4951c29440b1,0x1ee51d0d4ac831040c2994e85041,0xe97904d1b10b3040a2b92345091,0x14879dcd22d2c284031194e85110])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_7 : OK 15 L16 (d15_1_7.map (fun x => x.1)) := bat_ok (by decide) d15_1_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_8 : List (ℕ × List ℕ × List ℕ) := [
(0x140393831804c206e39400c50f8,[0x224b8ec0186d,0x2238d2c419c0,0x2260cc772500,0x868de511161,0x413a46d621c6,0x416246031dae,0xf410e62ad2d],[0x1ee6b16a4a0e62900310549400a9,0x64014ee42829608cf5b540c00b1,0x1ee6b164105492a0071994140129,0x1ee6b1641052a4140719941c0151,0x1ee6b1641052a314033a141c0831,0x1485a58430c412bc077351541089,0x1ee5912d531073144100d22c1094,0x1ed62964105c941403398e882031,0x1ee51d0d4ac831040c2995045081,0x1ee6b16a4a0e6290620815385101]),
(0x142192c30c046206b3cc018331e,[0x836a90f70167,0x22624ee301a5,0x22021866a4a7,0x224b1ae280e6,0x643a14d5b9e0,0x222b1a7321c9,0x6451deb6810e,0x2271d2c4140d],[0x1ee6b16a4a0073148310549c0095,0x1ee6b1641040a495071994200115,0x16e009e4605aa495071994200815,0x1a95a0a3309410118773c72010c5,0xcd5a14e63ce5204031242c810cc,0x1ed629641040e49503398ea02015,0x16d11de84998e5148100cec42114,0x1ed625683984e5148100cec42814]),
(0x1409938318046206d39c006701e,[0x223952c419c0,0x414b1ae300a7,0x22614c772500,0x412a1876b8c0,0x41718a84b4ec,0x63a56f12141],[0x1ee6b16a4a0e6014831054a000a5,0x1ee6b1641052a015071994180145,0x1ee6b1641052a014c33a14180825,0x14f22566439ac384031149fc1093,0x6b525002b02233ce46b8f4c1095,0xee6a98443ca648c4102d228109c,0x12c398ae511ab78c41020bc02c10,0x1ee51d0d4ac831040c2995105081,0x1ee6b16a4a0e6284041895345101]),
(0x1489938314046206e38c206701e,[0x223358941dc0,0x22638c929da0,0x122619c1015a7,0x224b4e60310e,0x22494ce03587,0x122638c129da0,0x413a506601a5],[0x1ee6b16a4a0c7014831054b40055,0xc8224af535cb384031309680b20]),
(0x148a138311041a30f8830819cf8,[0xa9638c401da3,0xa43358941dc0,0x863a125031af,0x125238ec69860,0xc48cc75116e,0xc7021855a48f,0x6052d2c138e1,0x4103dca58da8,0x2252daf03903],[0x1ee6b16a4a0e62906208153c0055,0x18800d4621422725677b506c0095,0x1ee6b16a4a0e62906208154000d1,0x1ee531245b5073144100c73800d4,0x1ee6b16a4a0e6290620815440149,0x1ee6b16a4a0e6290620055440831,0x12f10dc52214b3358101cc940b20,0x16008888198ea6b1257b938c1099,0x1e720c2c11408725465b53a810b1,0x1ee6b16a4a0e6290620815481121,0x1ee6b16a4a0e62906208154c1131,0x877b54230d882a5c102c9e41320,0x804314b3b526188257b94e41321,0x877b54230d882a5c102c9dc1328,0xef735832096a2a5010188c82094,0x1ee6b16a4a0e6290620815502809,0x1ee6b16a4a0e6290620815543019,0x1e23912d43145599c100d2343083,0x16c52503298412340f3b90283089,0x180190ca2a121709677b4f543091,0x1e26a50659543611c101c7403098,0x675b8265112c015a878951c3109,0x18f424653114b3b5c10088e83118,0x18f3a16d228c570c41024b0c3308,0x1ee6b16a4a0e6290620815584809,0x1ee6b16a4a0e62906100955c4a08,0x1ee6b16a4a0e6290620815605109,0x1ee6b16a4a0e6290620815645121,0xae125e8534645b0e10187145128,0x18b5386f135253110101cf905300,0x18b5386f035253110111cf8c5301,0x1ee6b16a4a0e62906100956c5308,0x1af4956c41cc450861038d645320]),
(0x1428123307041ac0ec93001cc1e,[0x643a126031e5,0x83321877a4a0,0x64614c70250b,0xe6491a01b90c],[0x1485a58430dc7104057b513800d1,0x1ee6b16410467029254194240145,0x1ee6b16410467025453214240825,0x4c7b8c74b4642a961020c1c0b04,0x12a62dc5311a778c410208b020d0,0x1ee6b16a4a04101cc520d5384105,0x1ee6b16a4a08311cc10155344304]),
(0x1409938314046206e39c006701e,[0x223a126031a5,0x413358941dc0,0x1a07246a091e2,0xe6021225b02f,0x41638c929da0],[0x1880194448c22595e77350c80095,0x1a372de130147608a94113400145,0x1e3619a1580ea708a94113400825,0x1485a58430c41015e77350c81085]),
(0x140396636010c00f8760c0ffc00,[0x430a48563408,0x624040c225c5,0x43095892200d,0x622040d415c9,0xa8489e40ada3],[]),
(0xa30660084131e060c609a832c4,[0x1c111de43006a,0x223914e699e0,0x2e39142019e3,0x12078483131aa],[0x4c324e123865401aa7ac7801821]),
(0x1403970330180016cb306122de0,[0x2248c8801d8d,0x412390c01c6d,0x2240c8961da0,0x222312871c60,0x222258801c6d,0xe8201e91056c],[0x1ee6b1651a928204023994500251,0x1ee6b16a4a0e4184023155240341,0x1ee6b1651a546204023a14340861,0x1ed629682b92418402398e842241,0x64008a63858a7b5c85a479c4061,0x1ee6b16a4a0e62906208156840a1]),
(0xa30660085134610036096a1ee0,[0x414b46c23d60,0x6f4b14510101,0x221b92f0308b,0x224b46c23d67,0x41635e958c80],[]),
(0xa3066000513461007649680ee0,[0x221bcee62c80,0x415b1c301ded,0x4173d6321d80,0x227b1c348164],[]),
(0xa3066000513461007649e80ec0,[0x4173d6321d80,0x2238dab2018e,0x411ac87039ac,0x412392f3b003],[]),
(0xa306604841317040c60988b28d,[0x18128d095bda0,0x18978483401a5,0x29415ac7806a,0x1891b5e121500,0x1830a40d2ac8f,0x1e90b00351488,0x292a06a63da0,0x12f281834048a],[0x18b0a4e37a1c651482034d2c0154,0x14b0a4a3021c261c867b4d2c4045])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_8 : OK 15 L16 (d15_1_8.map (fun x => x.1)) := bat_ok (by decide) d15_1_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_9 : List (ℕ × List ℕ × List ℕ) := [
(0x148313833810c20de0180cc45a9,[0x69131ae30027,0xec3256818022,0x189184c770900,0x43031ae3a926,0xe6025681bd82,0x18938443019c8,0x14d0146e2082f,0x1eb0214539026],[0x1cf635253216a20c4101cc400245,0x1485a58f3b44120cae0191200605,0x1487946b23989104e60355480645,0x1ee4b10a5b4e6184a41006780945,0x1034a96763c800b9a2298fac0991,0x1ac7b8c01956a40889384b600a45,0x1ee3b0a85b483105490186540c45,0x1ee6b16a4a0e6290620815700e05,0x10d2acef63949104830186541145,0x12e3a90d5bc83104c50309841181,0x1485a5867144179c830350781191,0x8f00469139ac5a8e62a095811c1,0xc5625af728e81048302cc5c1245,0x1ee6b16a4a0e6290620815782091,0x1485a5867144179c830351782191,0xa0591af63868325423853f82491,0x1ee6b16a4a0e62906208157c2605,0x10a20c25139277ada061905c2611,0xc56396a4a08379c410351782891,0xef5b12850da20b880298fac2911,0x16f7358941cc520c4102886c2981,0x18f3a16d724c520c41028ab42a05,0x1af42ce9538c5104830309842c01,0x12e188040bce65a9ac2a09582c05,0xc56396a4a08379c410350782c11,0x1275a18e6bc4120cc5028b602c81,0x16c2b4ca4a064780223b907c2e01,0x1ee6b16520142324683853f83091,0x1cf6356941cc520c41028b603181,0xa84998e6bc4120d6a01cc404045,0x530ded730894096a384b604145,0x1a95b8ec43c4120cc5028ab441c1,0x1ee6b16a4a0e6290620815944245,0x1ea6b98649483104e802cc5c4445,0x1485a58f3b4222006e298f804605,0x1ed61d6a4a0ae20c410191205041,0x16e191ea2a0e6105890355485045,0xae088881a9a07ad2761905c5091,0x1485a5af63862290e608157c50c1,0x1485a5af63862290e60815705141,0x148324ab6b022780643b907c5181,0x1ed61d6a4a06e20022298f805241]),
(0x148313833810c20de0110cc45a9,[0x1eb4048501947,0x14d700a4189e1,0x434b1ae30147,0xe662568101e3,0x14d7102510de0,0x16f400a121d46,0x60138ec5182d,0x1aa039e518482,0x10b03d87284c4,0x16f0214539026,0xe60204978d8b,0x1cd0292209065],[0x14d42d2f63885188c7080698012a,0x1cf635253214b2002219cc7c022a,0x1cf635253216a20c4101cc440245,0x1cf635253216a20c4101cc3c0246,0x1ee3b0a85b4641012a098688042a,0x1485a58f33462291c009cfec060a,0x1487946b23989104c70355440642,0x1ee4b10a5b4e6184a41006980845,0x1ee6b16a4a0e6290620815800990,0x1ee6b16a4a0e6290620815840e02,0x10d2acef63949104830186881045,0x12e3a90d5bc64100a60b09901188,0x4e020244bcc75958d50c95011c0,0x1ee6b16a4a0e6290620815882091,0x1485a5af63843284c72015882098,0x127621cb6bc22200a61a88742188,0x16f7358941cc520c410288742881,0x1485a5af63843284c72015802910,0x16f7358941cc520c4102885c2980,0x1af42ce9538c5104830309902c01,0x8f0a402439ac5a8e628c9502c02,0xa84998e6bc222014b19cc44402a,0xa84998e6bc4120d6a01cc7c4045,0xa84998e6bc222014b19cc3c4062,0x1ee6b16a4a0e62906208159c4224,0x1ee6b16a4a0e6290620815a04242,0x1ed6196a4a00e2844321cfec5041,0x16e191ea2a0e61012c0b55445042,0x1485a5af63843284c72015845140]),
(0x148193833810c207e0140ec50f8,[0x414b8ec69860,0x416246e381a6,0x14d70c85081e2,0x2270d2c680ea,0x14d1b9e510081,0x416254e38da6,0x411b8ec6812a,0xe6020297898b,0x4100cc76a58a],[0x1cf635253214b20c4101cc600223,0x1ee6b16a4a0e6290031055740229,0xec534c92904f7216100c6d00247,0xe80a4025914c7b5c530cabc0605,0x1485a58f334622902e01cfe80609,0x1487946b2392c104063b55500621,0xc4181a129dca43c4c4ad51c0645,0x1ee6b16a4a0e62906100958c0990,0xcd130af5b949410e100c67c1047,0x1ee6b16a4a0e6290610095a42094,0x127729ed62c83314410214042494,0x1ae0a4025116c79d0530cab42605,0x4559d261b90a7b1a1010dd42614,0x10f7358b524c520c4101c8e02807,0x16f7358941cc520c410288702884,0xc56396a4a08379c4103517c2894,0x16d33c65111c93b10102887c2910,0x1af42ce9538c520c410309d02c04,0x16f0a402439ac398a3228a282c05,0xc56396a4a08379c410350882c14,0x1275a18e6bc8331441028b6c2c84,0x1ee6b16540944324e100d3f43094,0x1491a0820956f6b0ce01d1144029,0x1ee6b16a4a0e6290620815b44221,0x27525ec7140832da219138c4245,0x1485a58f134a43986e0050044605,0x16e191ea2a0c7104096355405021,0x804a968698ec2bdc31053a85045,0x110d2a5988c7b5c7414ac05205]),
(0x148313833810c20dc1180cc45a9,[0x189184c770900,0x1873206958820,0x1874982810163,0xe60256813d83,0x691300e3b426,0x1687982701584,0x12c38823401c6,0x16f400c409547],[0x1cf635253214b2002238cc7c012a,0x1ee6b16a4a0e62906208157401a8,0x1cf635253214b2002238cc44082a,0xcf004a4139ac5a92838c99c1181,0x1ac7b8c12016a40869394b681182,0x1485a586714413bc8303509c1188,0x1ee6b16a4a0e6290620815902091,0x8140d4b4b0402bcee69911c2098,0x1485a586714413bc830351b02188,0x1ac3a92f5b84120cc50212202411,0x452046a425c06b16f399114280a,0xc56396a4a0833bc410351b42888,0x1af42ce9538c5104830309882c01,0xc56396a4a0833bc410350a42c08,0x1ee6b16a4a0e6290620815982e00,0xa84998e6bc4120d6a01cc884045,0xa84998e6bc4120d6a01cc804064,0x1ed61d6a4a0ae20c4101913c5041]),
(0x148313833810c20be0180cc45a9,[0x1874a04600d61,0x69138ec0182d,0x12c19c0133902,0x62031ae3a926,0xec3206958820,0x14d7102500de2,0x1aa7140110de4,0x1aa0144e08c8f,0xec0182910d0b,0xe60256813d83],[0x1ee3b0a85b4641012a304688012a,0x1cf635253216a20c4101cc500245,0x1cf635253216a20c4101cc4c0246,0x1ee6b16a4a0e6290620815b00e02,0x1277adc330142234a86052202091,0x1485a586714413bc830351b82188,0xcf188040b9ac5a9283949402c02,0xc56396a4a08379c410350682c10,0x1275a18e6bc4120cc5028b682c80,0x3205ca49c4d5990c7949884045,0xa84998e6bc4120d6a01cc684064,0x1ed61d6a4a0ae20c410191405041,0x1ee6b16a4a0e6290620815cc5120]),
(0x1486120f20d202198f408183fc0,[0x1096006430445,0x8360022720e9,0x41400645a4ec,0x18802c6231025,0x12c0382428866],[0x1cf63569428e310405218bf4028c,0x18b735e9520e311481018bf40303,0x1ab7b1c652127104032153e00991,0x1ee6b1664292710c810153e00994,0x1ee6b16a4a027314831015a809b0,0x16c5250f698a3204071390b81111,0x1485a58f334a321c410390b84094]),
(0x148313833810c20bc1180cc45a9,[0x189184c770900,0xc202c672258a,0x18938443019c8,0x123131ae38026,0x187320690082b,0xe6025681bd82,0x1cd0292320445,0x1870256618901,0xc202c6c224ea,0x80514cb6890e],[0x1487946b2392c100c768554c012a,0x1ee6b16a4a0e6290620815ac01a8,0xc30048f131483956973497c0266,0x1487946b2392c100c7685548092a,0xc30048f6a9883944972c9ec0a26,0x16d624a1111c833c603a938c0c2a,0xc4180eb4b5ca43d8510551c0e22,0x10d2acef6392a1048301872c1126,0x1ee6b16a4a0e6290620815b8112a,0x1ac7b94120128308672acbb81182,0x10561da3100ca4902b7b892c11a2,0x1ee6b16a4a0e6290620815bc2188,0x1ee6b16a4a0e6290620815c0280a,0x1ee6b16a4a0e6290620815c42888,0x60409cc3942b234ca7a49cc2c02,0x1ee6b16a4a0e6290620815c82c10,0x60119ca49cad22d0c7849f02c80,0x1115ca49ccd22d0c78c9bc4064,0x1ee6b16a4a0e6290620815d05120])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_9 : OK 15 L16 (d15_1_9.map (fun x => x.1)) := bat_ok (by decide) d15_1_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_10 : List (ℕ × List ℕ × List ℕ) := [
(0x14b0123323101aa19003c01cf1e,[0x127618ae181a4,0x8362ce602548,0x8332d2c51d00,0x410356f2a14e,0xe600dc953584,0x835980a63ce8,0x6441d6a4bccc],[0x1ee6b10012c6951cc52055840125,0x1ee6b10012c6951cc52055b00185,0x1ee6b1001ac4951cc52055700245,0x1ee6b10012c69518e50915840845,0x1ee6b1021ac89504073155ec0c21,0x1485a5c0334ec78c452055cc1105,0x20199ae3bd85591225215601245,0xc56a9c219c8c7a5610207401264,0x1ac3a92f5b8c5204031212282603,0x16f734e42b0c848c4102889c2620,0xc55250b2086e604077b50082621,0x1ee6b16a4a0e6284041896002821,0xc5639021ac89504077b51ac2c01,0x16f734e42b0c848c4102888c2c20,0x1ee6b16a4a0e6290620816044245,0xec6988e2bd6a484031209fc424c,0x16e1910263d25518e103555c5104,0x142199ae3bd855912102156c5244]),
(0x14819233231282078c50267fc00,[0x14d2b9e7100c1,0x1aa714c7081e2,0x222b88050d8d,0x417358950065,0x222b48070d2a,0x64609604a0a1,0xc1a568090c2,0x145039e70ada2,0x22491a01b8ac,0x830ad2c78905,0x90b1ae188c4],[0x1034a96763dc13100d114fac0055,0x1ee6b16a4a08501cc31055800145,0x1ee6b16a4a08511cc100d58c01c4,0x1cf6356242924394c100cc080217,0x221910953dc03956d3311500455,0x16c198442a1ed7040951caf80611,0x205a5af6384a4148730d5540615,0x16c525072b9e33040d1110740621,0x453292b1b9ec4040d3903d40651,0x1ee6b16a4a025018e21915800845,0x1ee6b16a4a0e6284041895e00c41,0x1ee6b16a4a0e6284041895ec0e01,0x626a50f5b8862a98101c6d01017,0x1034a96763dc13100d114fa81055,0x1ee6b16a4a0e6290610095fc1144,0x1ee6b166494ea40c410114f020d0,0x127729ed62cc52040312140824d0,0x1ae198442a1eb6040951cad02611,0x875a9282b9ec68c41018de02650,0xa4188cb7b5875040e4a087c2841,0x1ab7b1c951cc520c4102140830d0,0x1ee6b16a4a0e6290620816104215,0x149220e313d856acc10391a84454,0x871146a321eb625a10390a04614,0x804b168698af728e310538c5015,0xab419af6388311d210296005104,0x432312a599ed70407414ae05211]),
(0x148192c32c120207b040866331e,[0x18902046204a3,0x22724ed628a0,0x1206088e28da6,0xa71c6d091e2,0x1e059c6a291a6],[0x1cf63569428e520c41018bf40283,0x1485a58f334a100c8e11d0940605,0x1034a96763cc0204a26b8fac0915,0x169635e87286101cc52095a8098c,0x1ca63da859869288e10113e00994,0x1ee6b16a4a0e1018a41895d40c05,0x1ee6b16a4a0e3104062915d80e01,0x1ee6b16a4a0e6290610095dc1114,0x14d22d28639e530c4101ca0c1190,0x16f7358941cc520c4102888420c0,0x1265a18e6bce100c45228bf424c0,0xc973dab6214101c43214b7c2905,0xea4990f5b5c101483130d10290c,0x14d3b0885b9e100c45324a082c01,0x1cf63569418e520c41028bf430c0,0xea720ab2192f60c41034c145110]),
(0x148193833810a207e0140ec50f8,[0x14d1b9e508082,0x1863a56810081,0x4149dc03346c,0x41038cc19d2a,0xcc49c8810161,0x410246d3a9c6,0x2270d20530ed,0x143039e50ada2,0xc70256813d81,0x1aa70c85101e1],[0x1ee6b16a4a0e6290610095e401d0,0x1ee6b16a4a0e6290610095e80223,0x1ee6b16a4a0e6290620815f00229,0x16c525051b8c77848d0090500609,0x1ee6b16a4a0e6290620815f40621,0x1ee6b16a4a0e6290620815f80629,0x1ca63da85992511c8100d3e00998,0x1ee6b1604a0c7285421915740a29,0x1ee6b16a4a0e6290620816080e01,0x1ee6b16a4a0e62906208160c0e09,0x1af299843b94b48061120a281129,0x169635e771540404c21915741229,0x169635e67146a410e10095e42094,0x6e388862bd8a42d210350802198,0x1ae320a23a8647802b624a942609,0x18d2a0463b88a7a56100cdd42618,0x1686b1c67a464388a1028b7c2918,0x187315ab7a46470141120a282a09,0x16c2b4ca4a08379c410390882e08,0x1ab7b1c55088831d2100d3e03098,0x1cf6356441ca648861028b7c3188,0x1034a96763c85704cd0090504029,0xa7419a473c225006b624a944129,0x474158a6bd667248100cdd441a8,0x169635e67146a410e20815f44221,0x169635e67146a410e20815f84229,0x1034a96763c85704cd0090444429,0x16c525051b8c77848d0090444609,0x169635e67146a410e20816085021,0x169635e67146a410e208160c5029,0xc96956363c4a41c810390885128]),
(0x1483138338008a0dc1180cc45a9,[0x1823292301dc4,0x1eb414c438141,0x10b790e030585,0x434b8cc01d4d,0x1c068c8a49581,0xc3112259dc8],[0x241804d5b1453b9e64a13c400d2,0x1ac7b8c21954b41c89080b7c0a2a,0x1ee6b16a4a0e6290620816142098,0x1ee6b16a4a0e6290620816182888,0x1ee6b16a4a0e62906208161c2980,0x18f5b440184ee514864a13c44052,0x1ee6b16a4a0e6290620816204064,0x1ee6b16a4a0e6290620816244224]),
(0x148c120f20d22229836030ddc20,[0x224a08c19560,0x850384c6852a,0x414a08c79563,0x14d039e720cc5,0xa9209a063861,0x410256c29103],[0x1cf63525320831040a59cc780215,0x1cf63525320831040a59cc740219,0x1487946b2384131c0963553c0609,0x1ee6b16a4a0c720c410155e009c0,0x169791c5408cd38d8102922c20c4,0x16f7358941cc520c410288902184,0xc56396a4a0ef20c410351bc28a0,0x1485a5af638c720c410155fc2940,0x16f7358941cc520c410288882980,0x1496b9ec3ac83104082991ec4205,0x1ed61d6a4a0831040e2990e05005,0x16e191ea2a0414b0063b55585009]),
(0x1483138338108a0be0180cc45a9,[0x18612d2700d04,0xcc3890b48083,0x1cd5044029123,0x14d70485009e3,0x1863a04b48c80,0x69038cc69c41,0x62031ae32927,0xe602c624258f],[0x1ee6b16a4a0e6290620816280226,0x12a3a0862880e68deb6051e80246,0x16d624a1111c833c6051d38c062a,0x1ee6b16a4a0e62906208162c0642,0x1ee3b0a85b4641012a304654092a,0xc72a9641bc226010d72526c0990,0x12b611e5409ca334e3080ae00c2a,0x169634e00bcaa4184e20d6100e0a,0x1ee4a8283998d2804322d3a4102a,0x29409a760de5339405913201034,0x10609d2f538432818d5913a0112a,0x1ee6b16a4a0e629062081634122a,0x1ac7a1c33004a22ca74852242098,0x6659187101257a82d439024260a,0x8e61cad33c224814b40ca34280a,0x1af491c51014b31c234309bc2888,0x8e61cad33c224814b40ca28290a,0x1ee6b16a4a0e6290620816382910,0x1af22dc648c223810a2b09742980,0x148789c6201893b46159551c2a0a,0x12e09c0233c8558d8d5209802c0a,0x26391895a9e51b500708f884064,0xc71a16a63c85705a0124e74412a,0x1ee6b16a4a0e62906208163c4224,0x1aa639e33010221ca15a4b00442a,0x1ee6b16a4a0e6290620816404640,0x1ee6b16a4a0e6290620816445024,0x1ee6b16a4a0e6290620816485028,0x1485a5af63862290e60055b8502a,0x1ee6b16a4a0e62906208164c5120]),
(0x861ec010826801ec39c40670c0,[0x41235c800cec,0x221b5c8600e4,0x8369428509c0,0x8303022539af,0x2261c6d49106],[]),
(0xa30e6048413461006609c81b41,[0x6d01d820a564,0x620308f5b92d,0x800a869335e7,0x1ab00cc1620e2,0x2d180e4624cb,0x1201bc241354c,0x436ac803a5cc,0x202192d38d0a],[0x1ee6b16a4a0e6290620816300309]),
(0x461cc0d3430801ec09c4067c00,[0x241158353500,0x821b0a10290d,0x41215801b4ea,0x832bc4a005ae,0x441a141034ac],[]),
(0x14131c03c004c08c98314dc01a9,[0xe3131ae4802a,0x1c100cad3a0cc,0x1ae30823014e4,0x183129c648027],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_10 : OK 15 L16 (d15_1_10.map (fun x => x.1)) := bat_ok (by decide) d15_1_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_11 : List (ℕ × List ℕ × List ℕ) := [
(0x14131c03c004c08c91384dc05a9,[0x433b94c6a4c0,0x1833b942024c1,0x6c11c0e4982a,0x10f080ab6a487,0x10f0940b6a487,0x1010352f72ce5,0x748de1521a2,0xe360440729a9],[0x1e030d024ad4e290ec0b541401c2,0x1ed6296e490412a067018f00210a,0x1ee6b16a4a0e6290620816502811,0x2019944609af5a4e572097c3045,0x16c5250273c0d398a418501430c1,0x1ee6b16a4a0e6290620816585042]),
(0x148192c32c026281f00c061b31e,[0xc54a02c00967,0x224b1ae28146,0x226254e301a5,0xa662c08125e1,0xa65a02c78920,0xc54b1e811d61],[0x16c525c56a0c323c0111d07c0415,0x16c525c56a0c323c0111d0780c15,0x1ee5240d62167314831055981015,0x127734cb43d8100c45228b7421c0,0x1483388b4958101de31351742884,0xe65350c4bdc31040522c8542980,0x18b789a67006929d412210404415,0x1a7619e97116100c455205bc4431,0x1ee6b16a4a0e62840418966c5011]),
(0x148c120f20c22229876030ddc20,[0xa46254e101a1,0x224a08c01563,0x184014ca0adc2,0xa9200226b06e,0x1cd0292530c87,0x224012c1acaf,0x410256c29103,0x1e040cc712da1,0x41620a959060],[0x1ee6b16a4a0a110c063915700929,0x1ee6b16a4a0e62906100965409a0,0x1641890763cae6a54101908c09c0,0xc30058e490ed589e851497c0a19,0x169634e00bd06138655116100c29,0x205a5c33344a3b1042bd5540e09,0x1ee6b16a4a0e6290620816601029,0x1ee6b16a4a0e62906100966428a0,0x6f5b1a62a507129c10110882928,0x1ee6b16a4a0e6290610096682940,0x8b7a1c55098649da100c71c2980,0x1ee6b16a4a0e6290620816744211,0x1ee6b16a4a0e6290620816785009,0x1ee6b16a4a0e6290620816805201]),
(0x1486120f10d182194330e063fc0,[0x644a1cd60142,0x41620eb481e3,0x644254d101cc,0x4c48ce120168,0x69621c4101a1,0x41431eb180e4,0x4c4256100ce4,0x414256c00ce4,0x12440c0c089cd,0x644240c089cd],[0x1ee6b16a4a0e62906208165c0015,0xc57b98b689283a8610115e40017,0x169635e6708a83840a1915e4001d,0x1485a5af601c521cc31055780095,0x1485a5af601c5098e21915880115,0x1ee6b16a489052040730d5a40191,0x1ee6b16a4810520c473055880195,0x8140d4b4998579dc203511c0215,0x10d224ef519631040e2b0294028d,0x8140d4b499a57b0e20395900295,0x1277adc3304046950a1312200495,0x1ac7adc930c410154821d2340685,0x1ee6b16a48105088663915880815,0x1485a5af609c521cc100d5a40894,0x1485a5af601c521cc31055880895,0x1ee6b166490a7504031214f00990,0x169635e6708a82040351d5e40991,0xc57b98b6892820d4101d5e40994,0x16f73589428e31040521888409b0,0x16f31d4c6b903104052242780a8c,0xc520cef709885b54102558c0a94,0x169791c54284669c6103122c0c94,0x1ac3a9c42a1231196103d2280e84,0x60719e9584e46a8454312201095,0xa2721eb22926684071b122c1191,0x16c52504198257880773511c4015,0x1eb3a888499a3138a10302944087,0x1485a5af601c521cc31055904095,0x188534cb3b9e3114810242784183,0x1ec3b886188a85840d52558c4191,0x1ee6b16a4a0e1018a418969c4285,0x122719ed58d810208551d2345085,0x89714ed52183104065bd2285181]),
(0x1498130330005c610bc0163ade0,[0x1462b1ae40067,0x1466146e381a8,0x12d7106101845,0x4148c8b681ee,0x2223dcd5a460],[]),
(0x14119c13c004a086983847c10f8,[0x413b94c6a4c0,0x4151ccc481c3,0x1233a90f08162,0x12351d6f10101,0x4161cce481aa,0x413b06a724c0,0x6703c2a68928,0x6f41d6969540],[0x6a0904832405638ef5b54840115,0x1ee6b16a4a0e6290620816700215,0xaf12183711ab518e102545c0948,0x1e83896e235864a861014b2c09c0,0x1ee6b16a490e3298410214380a48,0x1ee6b16a4a0e62906208167c1015,0x12d13d483acc5611c100c7401047,0x18b238091a8482bda73050ec10c5,0x14063967310412bda91a115c5045]),
(0x14129c03c004c08c98314dc01a9,[0x671394c6a420,0x18351cc1481c2,0x26031ae5946a,0x1cd30440190e5,0x6c3b942024c1,0x6c118ea0242e,0x1ae0a0c500c87],[0x1ee6b1695104129867021444090a,0x1ee6b169518e0290620a144409c0,0x1ed6296e49041414e3018f042114,0x64008a163dae3290b49c79c2888]),
(0x148193831110c207e0140ec50f8,[0x41638c901da3,0x414b8ec69860,0xe6020495858f,0x16f014c851c83,0xd2254e41446,0xc049c8863562,0xec300224246b],[0x1ee6b16a4a0e6290610096840990,0xc56a8e36092b23dc10205581123,0xae1a88d5bd09381811189801129,0xa2711275306b335e10209e41223,0x20711e5328671350c4ad6041229,0x8c1386a4a0e67aca10352442890,0x8813c6e5a8a9331a101d4582910,0x8f11c6e3316a4a0a10348fc2980,0x16e00dea120e6290296354904061,0x16e00dea120e6290296354ac5021,0x18e589033912d299e1028d6c5023,0x1ee6b16a4a0e6290620816905029,0x16e00dea120e6290296354a45061,0x1ee6b16a4a0e6290620816985221]),
(0x148313833050c20dc1180cc45a9,[0x189184c70090e,0x1874982818162,0x69138ec0182d,0x10b794e130184,0x14d010622b8cf,0x16f02144094c7,0xc70204958d8f],[0x1ee6b16a4a0e62906208168801a8,0x1485a58f134a4399c100d04001aa,0x206a50559d4313d847186740266,0x20199ae3bc89128ac42d5600664,0x452046a425c06b16f399118082a,0x16c52505138c7785a3010fb408aa,0xc5625af7290710064584c5c092a,0x169635e7715404044321957409a8,0x202accd51d2313d847206600a26,0x452046a425c06b16f398fc00a2a,0x1ee6b16a4a0e6290620056340c2a,0x1ee3b0a85b4831052a0186740c62,0x1ee3b1a651483105690206600c64,0x148795cd38d89104c402d5600e22,0x148795cd38d891048602d5640e24,0x607998d728a121d024acb00112a,0x1ee6b16a4a0e6290620816a411a0,0x207112c59c65135467a094011a2,0x20711e532867135895a160411a8,0x1af3a9895b8c51048302094011e0,0x1874ad43411e06882e2991184064,0xb50ded7308711928284c5c4164,0x1ec3b886095a05a0695095b041a8,0xe9521ac73c4120cc502cb0041e0,0x8040d4b4b4462bd877056344264,0x1874ad43411e06882e298fc04464,0x20734a8128677ad26610fb45064,0x8140d4b4b4462bd877016885120,0x24288ef7306042daa4995745124,0x10a28cc409d205bdcd6095b05128,0xc06b9ec12c243a92540d0405160,0x1ab530af339271048302160451a0]),
(0x148191c32c106207b040866331e,[0xa63b1eb08102,0x223b1a0329c5,0xc561d0b101e1,0xa6604093a04b,0x22019c93b585,0x97204c204c3,0x14069c8f08d62,0x41399a062925,0x414b1ae28146,0x413b1ae2a926,0x22624e5019ae],[0x1485a586715a113c0321d1800115,0x1485a586715a103c4321d17c0135,0x1ee6b16a4a0e62906208168c0415,0x1485a586715a113c0321d1780915,0x16f7358941d4520c41018884094c,0x6e388862bdac521610250800994,0x1ee6b16a4a0e1018a41896940c05,0x1446a0af5b927604031185bc1113,0x1ee6b16a4a0e6290610096a01114,0xa04094470da13bd693310fc1115,0xc7224aa721a313d610310001134,0x10d4b08a7adc100c4531c6f42c01,0x1ee6b16a4a0e520c410196a82e00,0x1ee6b16a4a0e6290620816ac4015,0x1ee6b16a4a0e6290620816b04115,0x895150b73d8100c463b48cc4131,0x1ee6b16a4a0e628c410116b85110,0x4f40dc75a9246040533566c5111,0x8361d0252d266bca10391385114,0x10d49d6e33d8520c410296a85130]),
(0x14b0027323101aa19c03c01cc1e,[0x8362ca8325e0,0x1844a0c329d60,0x644300b2bcc9,0x644990c39560,0x18321d062ad20,0x832b1e848167],[0x1ee6b16a4a04301cc520557c0055,0x127621cb6bcc5204031288b42980])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_11 : OK 15 L16 (d15_1_11.map (fun x => x.1)) := bat_ok (by decide) d15_1_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_12 : List (ℕ × List ℕ × List ℕ) := [
(0x14129c03c004c08c91384dc01a9,[0x671392c0282d,0x6c11cce4802a,0x6c3b942024c1,0x2e68c0732185,0x1cd308a3004e4,0xce6844501183,0x1c169cc340185],[0x1ee6b16839483518410255682888,0x1413218258c092bdc43b47845014,0x1ee6b16a4a0e6290620816b45042]),
(0x141a1c03c10418b0832371380f8,[0x1852192a01c6e,0x185518e4025c3,0xac51cc4481c3,0xc30394c0aca2,0x853b94c024cd,0xc070c850b542,0xa461cc04a9ae,0x14c49563380c4],[0x1e0589a1490c361dc55215380115,0x1ee6b16a490e3104054194400119,0x1e2591a34a8c561dc10215340194,0x1ee6b16a4a0e6188052056580229,0x1ee6b1695104119c054194480251,0x1ee6b1695104119c053214480909,0x1ee6b16a490e3104053214400a41,0x1cf4984b4346c2a8e10112342027,0x1485a583110c171c057b515c2035,0x1485a5841bca2718e10351d02094,0x140639673104148d057b515c2825,0x6f73589414c459d410088a82834,0x1ee6b16731123104055215382841,0x147639662bc62491010351d02884,0x1ee6b1673292520c4102153428c0,0x1ee6b16a4a0e6188052056b44209,0x12d731e730c8259501028a884228]),
(0x141c041f01ce02713f007ff8000,[0xc51100c08dc9,0x4328409619e4,0x4160ca459920,0xc4614430052e,0xc5101241b1a1,0x86130050a5c3,0x4328121611e6],[0x855b58673ce102903124eb8014b,0x18b2b88f6992a0806241ceb80159]),
(0x1486130f30d18219c330618331e,[0xe86088958c01,0x4b0a0cf61407,0x10c49c2218164,0x1074b0411bd64,0x1076002b209e3,0x415810c29d26,0x415a0cf61407,0x10c3888958c01,0x415950c31d2f,0x4159ccf615a8,0x1074b441231e3,0x22595073312f,0xe862c8312541,0x830390969d8a,0xa60284f6856e,0x834b1ae40147,0x415b0c53bdc8,0xa67adaa081c2,0x10760c414ade4,0xe860c2b209e9],[0x128729ac78c410148732c4ac2903,0x1ec7354849cc52040312c4ac46c0]),
(0x148a138338101a31c4033019cf8,[0xec4986820165,0x1256106e301a7,0xa9238ec69860,0xec320a959060,0x85031ae3a926,0xe6020a95918f,0x1406bca4138c1,0xec4a00331564,0x12c298672010e,0x1e05a8e60a082],[0x1ee6b16a4a0c710c052055940055,0x1ee6b16a4a0e610c0520559c0131,0x1ee6b16a4a0c7188052055a00149,0x16d624a1111c8180e653d3880155,0x1485a58f2344170c073150180189,0x1ee6b16a4a0e61040520d5b401a1,0x27525ec7150010c865b538c01c5,0x1ee6b16a4a0e6290620816d40415,0x16d20c2f10187499c55214f40455,0x1ee6b16a4a0c7188050915a00831,0x1ee6b16a4a0e610c0509159c0849,0x242898b4b460720e653d3880855,0x16c52507238416940f198fc40889,0x1ee4b10a5b4e62904100c7580954,0x1ee6b16a4a083104073156100985,0x16d2086f48187099c55216900c15,0x1ee3b0a85b483524410187200c54,0x1485a5af638a4398620816d41045,0x1e00888b1b52661dc55214f41055,0x1ee6ad8941cc520c410292341087,0x16300488129a649d8f2b91d810c5,0x1e01a48b1342661dc55216901145,0x10d2acef6394920c410187201154,0x12e3a90d5bc83314410309a01184,0x6b525006b022214cf3b8f541185,0x1ac7b96821cc548c41028bd41188,0x14f11564339ac4a0e100c9dc11c4,0x1e23994b4b4a8611c100d69c2087,0xee4114b4b1a51040f198fc42121,0x10c00961690c71a54f2b90ec2185,0x127621af5b883314410292342407,0x10a2080b08d276998f2b91d82415,0x1485a5af638413980520d5b42809,0x1857b94149c43400865b538c2815,0x1ed6116a4a1c3104073150182821,0x245b4081306931d4f2b90ec2885,0x1485a5af6384120c073156102905,0x16f7358941cc520c410288802984,0x1af42ce9538c520c410309a02c04,0xc435434ac85088cf3b8f542c05,0x8e5984a2bd286b0e100c9dc2c14,0x107591ed7312331441028bd42c20,0x1ee524ed620c520c4102d66c2e00,0x1a83b14f4b8833144102d66c5180]),
(0x1488138338106207d00c06670de,[0xec498a810161,0x223012c79dca,0xec32568100a1,0x41019aa3b9ec,0x414b8cc69d40,0xc7020297898b,0x1e05188b10d01,0x220254d3bdc6,0x8302daa439e5,0x22019aa4b9ec,0xe6942918984],[0x1ee6b16a4a0e6290620816bc0125,0x1ee6b16a4a0e6290620816c00145,0x1ee6b16a4a0e6290620816c40185,0x1ee6b16a4a0e6290610096c801a4,0x1ee6b16a4a0e62900110d6c00825,0x1ee6b16a4a0e62900110d6bc0845,0x1ee6b16a4a0e6290620816cc0885,0x1ee6b16a4a0e6290620816d00c05,0x1ac7b8c84896a38403214c001181,0x1ee6b16a4a0e6290610096d82124,0x1ee6b16a4a0e6290620816dc2805,0x834bd45419623b9a10316682824,0x18f498482b96a384032349f42c01,0x124419aa73cac5840311cb282c20,0xcf591a82b927504031314dc2e00,0x1ee6b16a4a0e6290620816e04045,0x1ee6b16a4a0e6184440156d44085,0x10a388060b9242bd6d1b109040a5,0x10a288040b8e91bd6d3310f440c5,0x1a7328af48c8c704025a055440e1,0x1ee6b16a4a0e6290620816e44125,0x1ee6b16a4a0e6290620816e84145,0x1ee6b16a4a0e6290620816ec4185,0x1ec3b866111aa2a1610256c841a4,0x1493a066111eb2b9a103160041c4,0xa8391ab73d4648403130ab041e0,0x16d52504180ec095e23396344445,0xea5904c1bd0d704053248804461,0xc4188ed73d0b2b1410251a444a4,0x1cf215a73314b40c410249fc5043,0x149719ed62c4740c810156a05044,0x1ee6b16a4a0e6290620816f05045,0x1ee6b16a4a0e6284041896f45081,0x18b21c2a3012343ca26b918c5085,0x1ee6ad8941cc520c41029228508c,0x1ee6b16a4a0e628c410116f850c0,0x1cb10daa218e94040563d51050c1,0x1aa2992e3bc4860c8102d33450c4,0x1ee6b16a4a0e6290610097005144,0x8d5150e3accc78c410256b85180,0x4f58dca43086284093b552c5181,0x4b30ca86b08953ce10391ac5184,0x1883114b3b9256840313d4dc51c0]),
(0x148293833810c20dc1180cc45a9,[0x12c38443019c8,0x12c184c770900,0xc011c8f1a96c,0x4030c8a3bda9,0x12c38d02019c1,0x1e4500ab69902,0x69138ec69820,0x8f514cb1010d,0x123601c2099a7,0x1873206958820],[0x242898b4b46033dc83a9388012a,0x1ee6b16a4a0e6290620816fc01a8,0x663900c4b8a27a1a15a8f2801aa,0x201914e2a0cc588ed7a49800266,0x16d624a1111c833c603a9388082a,0x663a40c238a27a1a15a8f2008aa,0x1ee6b16a4a0c728443011594092a,0x201994e2a08c588ed7a497c0a26,0xe4180cb4b5ca43d851054780a2a,0x1ac7b8c12016a40869394be81182,0x1ee6b16a4a0e6290620817041188,0x1485a5843846d794c0708fa42098,0x18e010e3499a17a0a25a8f20212a,0x1ee6b16a4a0e6290620817082188,0x1485a5af63862290e60816fc280a,0x18e024e3219a17a0a25a8f28282a,0x1485a5af63862290e60817082888,0x1485a5af63862290e60817042c08,0x20311ed730694096a394be82c20,0x1ee6b16a4a0e6290620817142e00,0x1c851461200ed588cc7a49804066,0x16d324670118543dca105478412a,0x1c851461300ed5888c7a497c4162,0x1485a5af63862290e60817145180]),
(0xa30661086130708036016c2de0,[0x22491ac78d60,0x12c13da320101,0x41680695b1e7,0x1897a043005a5,0x22031cb79c83,0x224b48c1bd60],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_12 : OK 15 L16 (d15_1_12.map (fun x => x.1)) := bat_ok (by decide) d15_1_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_13 : List (ℕ × List ℕ × List ℕ) := [
(0x148a138338101a29c4033019cf8,[0x1874a08601563,0xc76110b281e9,0x12c29c0323906,0xc722d2c79500,0xa9238ec69860,0x802a98671d6d,0xc4031eb2a8e9,0x410356f1a14e,0x1ae0292510c81,0x16f028e60a082],[0x1ee6b16a4a0e62906208170c0055,0x1ee6b16a4a0e6290620817100149,0x1ab7b1ca38d253110208170c01a1,0x1ee6b16a4a0e6290620817180451,0x1ee6b16a4a0e6290620057100831,0x1ee6b16a4a0e62906208171c0c09,0x1ee6b16a4a0e6290620817200c11,0x1ec338a81a9a14804b21d62c0c49,0x620808a3950b33d2e6b16dc0e09,0x1aa639e73090428d2102cb0c0e28,0x1ee6b16a4a0e6290620817241121,0x10d2acef6392a20c410187401138,0x1ee6b16a4a0e6290620817281149,0xc56a8ef6396920c410207141158,0x1ab7b1ca38d25311020817182121,0x1ab7b1ca38d253110208171c2809,0x1ab7b1ca38d25311020817202821,0xc57b988688690814b21d62c2909,0x241804a424e65bcae6b16dc2a09,0x18f6b947424c520c4102cb0c2a18,0x1ee6b16a4a0e6290620817302c01,0x14f390461b9ac4a0a102c9d42c08,0x1485a5af638413980520d6982c09,0x12e62ced53c833144102094c2c18,0x1874adcd20946195e102094c2c28,0x142595c3334893b10103d56c2e08,0x1ab7b1ca38d25311020817244051,0xa742daf4898450dc10187404078,0x1ab7b1ca38d25311020817284149,0x1a7328af5898448dc10207144168,0x4f4246b238ac31da102956c5058,0x103125eb2b48661dc102956c5128,0x1ed4986c13945220e102cd645148]),
(0xa30660086122720032816c1de0,[0x430a567039af,0x223ad2d70183,0x226ac67625c0,0x2273ce302d24],[]),
(0xa30660087122728032816c1cc0,[0x417b1c448d60,0x4119c8e4bd60,0xe1902253d65,0x413a5c3681eb,0x413806e6ac89],[]),
(0xa3066048613072005281cc9981,[0x18978d01015a2,0x18178d09215a0,0x6c0912f5804d],[0x1ee6b16a4a0e62906208172c4302]),
(0x1470146326003cc087870039df8,[0xa4531e938166,0xe65388c0150d,0xe62214c025c5,0xac3a5040196a,0x184298084acea,0xec2a906481c4],[0x1e43a9262b968080626b122800b9,0xe97a885338205a0626b122800e9,0x1e35958e1354921c20418f3c0129,0x16c794627348752420418f3c0229,0x1e2391262b96850c206b123408a9,0x1ee51d0521989188206ad4e80921,0x14879dc429862624206ad4e80a09]),
(0xa30e6008613072005291cc1981,[0x620112c735eb,0x16100cce610ed,0x1c011c8a5bcc3,0x6b090ee6804c,0x18302de20a48d,0x80185ec708ab,0x76986b089c8],[0x223916f5200c498ae68c7d40819,0x1200a166715433b44463c7800d10,0x1ee6b16a4a0e62906200572c2242,0x122199e8395817100d52c7804c80]),
(0xa21e6008c121f400c503863cc0,[0x41235cb180e9,0x6412d2d0818e,0x220390a224e3],[]),
(0xa606c0009061e46c09848c60e6,[0x22510cf6a5c0,0x417912a019ae,0x2249de66a9c0],[]),
(0xa30660004930e220a609a93305,[0x1e96148010c28,0x602256d09d8f,0x14103cce49ca3,0x141180ed7a4ce,0x64680eb0b1c9,0x1400a4cd19d0f,0x2e00caa219e7,0xd1b14958504,0x2321d2d7014f],[0x54b0ca43c8e1b4223ac7e01380,0x10928dcd00886628ef0ac7e0600a]),
(0x143c160366003cc01f070e39c00,[0x187428a6491c0,0x855b061489c8,0xa43010961d6e],[]),
(0x1460009d30f90028c39b48c6020,[0x4128d0c790e0,0x2223d855a060,0x4160c85021e7],[]),
(0xa306604049307200b60989b306,[0x181425e20148d,0x2c12564781a8,0x18979101189a0,0x297910c115a0,0x2c7a408215a2,0x1840a56d1006f,0x1844846d78162,0x1891208103da5],[]),
(0xa30e600049307200b619893306,[0x2202ca6221cc,0x18400c2b789a9,0xe5886409de6,0xd2052c38d0b,0x2b21c0d730c2,0x801b98f3a44b,0x8b039a30b0e2,0x1334483958b,0x1640b9a713060],[0x2c225aa719632a04703c78c014a,0xc461daa285627006943c78c0851,0x1ee6b16a4a0e6290620817341881,0x16778986228657342802479844c0,0x10d7096a2bce3484cc201734600a]),
(0xa30e604049307200a60989330d,[0x109605e568940,0x6d01d8452561,0x6d0b0e90288b,0x1897a060111a5,0xa09867435c5,0x1416992040ca7,0x1a11ad40624c7],[0xca69d840a56270c0543c7740851,0x1e2031ae090c72a0695a8d4c0c11,0x1af731614a0e6288640287680c12,0x10928dcd00886628ef5847e00c82,0x4c30069238a7429eb0b476c10c8,0xeb024430958a321ae79077842c0,0x10d7096a2bce3484cc0117344304]),
(0xa30e604049307200a60989330e,[0x109605e568940,0x1282a981789a0,0x105105e933140,0x284a8456b0c0,0x1050a40a619e2,0x12c1008f0a065],[0xae434cf4b14419c4b080d500143,0x6a49c24035c2594cc43c78c0851]),
(0x461cc0d30390028c09848c6c26,[0x412a9040316d,0x4152ca44b500,0x4123168028ed,0x440a1a55a980,0x222a14463560],[]),
(0xa30e604049307200b609893344,[0x181209a900d0b,0x1841a5617b440,0x2c6a56440c40,0x12c12081781a5,0x1a1180eb4b0c4],[0x1af720c24b0eb2054500c7680c12]),
(0xa306600049306220a629a83705,[0x6123da973140,0x291a98f010ad,0x1801b5e958504,0x237a989011ae],[]),
(0xa606c0009061e46c49840c60e6,[0x227912a019ae,0x414b5ea39880,0x22534c923ce0],[]),
(0xa306600061306280b688e81ce0,[0x227b1c418169,0x225b5c70106c,0x223ac6d70184],[]),
(0xa306604049307200b62988b306,[0x2c110af5a120,0x12c79101015a3,0x2c4244f0148d,0x18f0a08928062,0x1817a089289a0,0x181235e90090b,0x2c79109115a0],[0x1af71cc242caa6052301077c0852,0x455212b198876bd800b8d1c0c14]),
(0xa306600061326280b688e80ce0,[0x2270d67011af,0x2259c0d73064,0x417b0044b963,0x22030eb239af],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_13 : OK 15 L16 (d15_1_13.map (fun x => x.1)) := bat_ok (by decide) d15_1_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_14 : List (ℕ × List ℕ × List ℕ) := [
(0xa30e60004930f200a62988330d,[0x6d02d41624e4,0x2a024ed41865,0x2a035c749868,0x34bc2a635c4,0x20539a3324e5,0x2a039063b4a3,0xeb70cc4009a1,0x1c008caa399eb,0xd1858959107,0x2d5186740169,0x1670102d71862],[0x1ee6b16a4a0e6290620817380511,0x25625a37a167518440387d41c80,0x1443b106195c97ac020b477c42c0,0xcb7a18e508653848d024d546204]),
(0xa30e604049307200a62988330d,[0x6d024e122d4c,0x141024ed29868,0x1a150cc702169,0x6d0ad270288c,0x18043da910485,0x34902d7a8ec,0x1a150d0939980,0x1a1029893a066,0x1a30812c3ac8a,0x1603b44433981,0x1a1030eb49868],[0x1ee6b16a4a0e62906208173c0431,0x1ee6b16a4a0e6290620817400c11,0x1af72d4141cc5608640247c00c12,0x1245a0c2614ee785aa00d6300c82,0xc8239ed3ad89088051a973810c8,0x169718e8214627b00a68541c1128]),
(0xa30e604049307200a62988330e,[0x1a1020e662d49,0x1804902d7a163,0xa094e6435c9,0xa8024c16094f,0x20b0eb41885,0x282b0c0129a9,0x1050a44c501e6,0x206a0e64a84c],[0x2410dc9434e56194b03cd4000ca,0xae434cf4b14419c4b080d500143,0x18b714c410ce17a00a6a53180834,0xaa00cec488cb0b5cf4116740c03,0x45518ec1a0896b96103cd2c0c14,0xc24a9eb0b5843a0a01b973810c8,0x1ee6b16a4a0e6290620817441c01]),
(0x461cc0d30390028c49840c6c26,[0x222a9040316d,0x2242ca43b140,0x222010b628ed,0xac40022191ae],[]),
(0xa30e604049307200b629883344,[0x2b209a760cc0,0x1a3224e00ad4c,0x2b69d8430c40,0x6023cee4ad4c,0x811b0eb03449,0x2469d8b02443],[0x1ed714e23290b2052c00c7c00c12]),
(0xa306604061307200d689c89981,[0x18f4844328088,0x163230e20b9a0,0x163111ac3802e,0x1ec08d0401449,0x43230eb7b9a0,0x4323cec72d20,0x18908c0f4144d],[0xce1b52f3acac510410212680858,0x8a188ec4956f719a00a12686084]),
(0xa30e600061307200d618cc3981,[0x8362de20a5c0,0x4362de46a5c0,0x4322d2c73da0],[]),
(0xa3066008512263003609681ce0,[0x227906e600e9,0x807854e114ec],[]),
(0x427a60f93018307334c7980000,[0x8359cce5140c,0x833ac4c5040e,0x222018728d06,0xc5201cb08de2],[]),
(0xa30e600061307200d699c81981,[0x6b230e2039a1,0xeb70443201a6,0xeb1b5c1010c2,0x1c72184058d41,0x8170ca03998b],[0x1e901848590ed185c5530e842105]),
(0xa326600061327200b689680de0,[0x223b48b1b980,0x225b5c761060,0x2272de418187,0x167139a3080c4],[]),
(0xa30e604061307200d689c81981,[0x163230e20b9a0,0x6b130e46b820,0x401bcee62d49,0x16720cc1101ae,0x6b3b4820b980,0x6222c07639af],[0xe812d8a2b9e9204033347dc00ca,0x1ee6b16a4a0e6290620817480819,0x1e901848590ed185c5530e842105,0xe812d8a2b5e9204033387dc2484]),
(0xa30660082120f1016222c75609,[0xa36844b4b1c0,0x65139ab0302f,0xa3635e91002b,0x622b1cf5848d,0x65635eb48820,0xc68cc24ac85],[0x4f3ac6a438a6611a10247980e10,0x4f3ac69438a6611a10287981206]),
(0xa3046108612673803608683cc0,[0x224b48303cec,0x222392f38d80,0x891a84f40405,0x411b5e901187],[]),
(0x83266008612671803608682dc0,[0x22224e37b9a0,0x221b5c701169,0x4173c6459d20],[]),
(0xa30660884110f200a60981b344,[0x18913da029068,0x12f4018251481],[]),
(0x1028108d30f18018c31f6063000,[0x227ad8830ce0,0x640382c2890d,0x41395003308b,0x64405cc101af,0x2200ce82ad84],[0x1cf5a1263a9ac28c410107944980]),
(0xa306604841307220a60989330d,[0x1217a06c501a5,0x1092844c781aa,0x12160caf0214d,0x12178d0c515a0,0x323cee62d49],[0x2f0356e1254c29cc32212680851]),
(0xa30e608841307200b619893306,[0x1a262161490c0,0x1822242d02d0f,0x2d1188b430e0,0x8d58c4c38520,0x16409d8d0086e,0x1a460c2b488e0,0x1ab00464330e2,0x2d5998239100],[0xac238433056d3814943c7700851,0x1ee6b16a4a0e628c4101172c11c0,0xec224430996a2a1ae03c770404a]),
(0xa30e60c841307200a60989330e,[0x109605e568940,0x102615a1024cf,0x4c481a17a165,0x1a20ad2c32080],[0x1434b82c008ed598a443c7700851]),
(0xa3066008252171014602a6ca15,[0x237b9842a4c0,0x61614cb481cf,0x12c1808f68505],[]),
(0xc604c0d0838801ec08c467f0c0,[0x4a0bc6433409,0x83135ea604a0,0x646840a615e2,0x83609c00a1ed,0x14279120199a1],[]),
(0xa30e6048212171014602864a55,[0x2c68d093008b,0x181191a64ad00,0x2c311a342d20],[0x121708e8794cb2306a0356301182]),
(0xa31660084130f200a62988314d,[0x6402d2c73da7,0x23029677b5c9,0x1a01b0eb20449,0xee0188b08c4a],[0xe91990572dec22841034d400158,0x16e790c86b121380451a87c40350,0x1ee6b16a4a0e62906208174c1105,0x123328ec41564781ae0897481181,0x1c3495e6391015804c534d404481,0x1af7212459cc560c410287c44c80,0x12d728ec795624046620174c600c,0x1061b16a4bcee285a40097486018])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_14 : OK 15 L16 (d15_1_14.map (fun x => x.1)) := bat_ok (by decide) d15_1_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_15 : List (ℕ × List ℕ × List ℕ) := [
(0xa31660084130f200a629a83345,[0x6121dee6814b,0x830ad2d3818e,0x8b3886d70580,0x1670b9a618044,0x1a41b0eb00449,0x2e1ad403bcc4],[]),
(0xa31660084530f200a629a83305,[0x612392f3814b,0xee0988b00c4a,0x1641b5c760440,0xeb710c2081a3,0x2e1a967790c0,0x167239a2080c3,0x16419d8d72441],[0x1ee6b16a4a0e6290610097341244,0x1ee6b16a4a0e629062005750201a,0x1047352b31d85788201a948c600a,0xcd710415946079d4962138c600d]),
(0xa316604841307200a62988314d,[0x184035e959462,0x230256d79d8a,0x2d02d2c32067,0x83030eb7b9a9,0x600adec6a487],[0x1ee6b16a4a0e6290620817501882,0x1c902d8a29de8218411b47dc4043,0x1ea580a9605c440c473347dc40c8]),
(0xa316604841307200a629883745,[0x640ad2c3bc0d,0x616a4e062d44,0x1ac2002910d0b,0x8b1b5c70804c,0x2c4900d7a163],[]),
(0xa31460484130f200a629883345,[0x8b1b9a70044c,0x640a56d79d80,0x16d2082700ccc,0x1641b5cc0bc47,0x167235c2080c3,0x2068cc722d49],[0xc5204683ac4c535cf4813180419,0xe42b86b321ec034225253181054,0x1600984878ced238aa4b0e84400b]),
(0xa30e60084130f200a62988330d,[0x83030eb7b9a9,0xd185893910b,0xc101caa5a1cd,0x25998d71107,0x16771023301a2,0xee0188b08c4a,0xd5998239101],[0x1ee6b16a4a0e6290620817540511,0x16c519043b92f105a500d73c0c12,0x6d7192c2a902784e402c7a00d10,0x1ee6b16a4a0e6290620817581105,0x1641a12a79cae308206b16801181,0x1600984878ced238aa624e842811,0x14e6b1061bc892ac0209c77c40c2,0xae6b1061bd24504e202c79c42c0]),
(0x831e60084130f020a629883344,[0x8d00c4762c29,0x4b0188d730e5,0x6073c2a59d24,0x4d00564430e6,0x27039a430c4a,0x1c05bcc520943,0x2d010c21a0e9],[]),
(0xa30e604841307200a62988330d,[0x18d02d2122062,0x36a4e162d44,0x4063d64435c5,0x20334a85a927,0x6402d2c3bdae,0x25998d3910e],[0x16c0b9ed291283984050c7d802c8,0x1ee6b16a4a0e62906208175c0431,0x1c763d26195a45082042cd580c11,0x16c519043b92f105a500d7400c12,0x8d718685bce92a8020b0e881128,0x1047352b31d857882050d48c1882,0x1600984878ced238aa624e842811]),
(0xa31e604841307200a62988330e,[0x4b690c7605c0,0x20699285b147,0x4b3902d71980,0x4d0b0eb01888,0x413216d01d85,0x2828926629a0,0xd6046b410e9,0x203354859527],[0x12d728ec795624046601174c081a,0xaa4804f0a0665b9ac3916241141,0xcd710415946079d4943138c1883,0x16e2bce14a1ac5006620897c1c03]),
(0xa11e600841307200f23989b300,[0x83139ab030e1,0x1ac200221ad09,0x416b0c8180a4],[]),
(0xa34662084130720072486a0cf8,[0x416a46c3ade0,0x2263d634b5c0,0x411b9ab030ef,0x1ac0246222c28,0x225b40763923,0x3608af6a1cb,0x1a05b0c411d03],[0xae434cb4b144184023bcd500e01,0xae434cf4b1441840712cd501205,0xae1352f511881ace101924c4340]),
(0xa3466208413070803608681df8,[0x12c6a043205e0,0x4119d8d72560,0x1891bc08134a1,0x12c7a023289a0,0x2263d604b5c3,0x1e348022431ca],[0x1ee6b16a4a0e62840418975c0309,0x1ac71c643204f2ad2102910010c4,0x1ac710471a0af32d210290881984]),
(0xa34662085130720032486a0cf8,[0x12c034a813c81,0x3604af5a1c2,0x400b98f5a467,0x607b8aa120c1,0x100615a47a4c3,0x41581c33b1ed,0x10550d2f31180,0x2262d2d1bce0,0x1804902d40965],[0xae4254b6b0c4184023bcd540341,0x1ee6b16a4a0e62906100976004a4,0x1aa409e33256723981014ffc0c24,0x168494466288d3b9e100d4d40c84,0xae434cf4b1441840712cd501205,0x1ee6b16a4a0e6290610097642340,0x1ee6b16a4a0e6290610097742c08,0xaa4804f0a06659c8e6b16244301,0x1ee6b16a4a0e62906100977c4340]),
(0xa34662084530f2006618c819a9,[0x62030eb7b9a9,0x1a402d2c3a046,0x1890204d28c8f,0x2e01caa5bcc3,0xeb0184d08c8e,0xa853c8909980,0xa80298933c81,0xaa019280bc8e,0xeb035c320446,0x622967435c5,0x145400c123dc9],[0x613316d481ea7110711571800c5,0xcb6846012485639ea41d6f0024a,0x1ac708070ac6f320a951102402e8,0x6242ccc7952d511c009d0fc030a,0x6242ccc7952d511c009d0d4031a,0x10d61d2502dca784432194e40348,0xca2ac886892f1b0e1038d30034a,0x1a8624e27280b08c8579954803c8,0x1ac7250a22c6f30022394f500438,0x1012b1cf381aa590691197240485,0x6d628c84adc47802229d67c04a1,0x1ac710071acaf3204950517804b8,0x18d704e403ccb2a06950915c08b8,0x106615ae784435a8043a5034091a,0x1ee6b16a4a0e6290620817680c05,0x1e95b8e8195a451841030d680c11,0x1c27950c504c702da41a54f40c18,0x1c259509504c76bc041b14bc0c1a,0xef70085130683254d5856ac0c21,0x1ee6b16a4a0e62906208176c0c38,0x1ee6b16a4a0e6290620817700c81,0x95142622c6743dcd6095940c98,0x1ee6b16a4a0e6290620817781085,0x1a67a9696050e180a4388f7810c4,0x433b5ec70168498aa20561010e8,0x4d798a90390152d8438ce38114a,0x1a279ca43200e1ad8a48507811c8,0xcb6846012485639ea41d6e0124a,0x1ee6b16a4a0e6290620817801268,0xa9580877a86d619c8089180130a,0x1ee6b16a4a0e6290620817841348,0x182404e4794c052d2e68d0601388,0x2d788853b86832d8a4810a01468,0xe412c2900dae6290f29955414a8,0x1047352b31d857a84100d4801881,0xce291e30342c1290b49d0601c28,0x1a579c623200e0ad8a4910141c88,0x1ee6b16a4a0e62906208178c201a,0x1a07a9696050e114c720d018210a,0x1ee6b16a4a0e629062081790211a,0x1c1218a70090d1b16f4a8e14214a,0x1e2328ec2a16d491c0185778221a,0x1ac7146622d0f500223a4f582238,0x1ee6b16a4a0e6290620817982242,0x18a4188138cad4bc0b7094b8224a,0x1ee6b16a4a0e6290620817a0230a,0x1404b4ef605c810c85598fa02318,0x6b488c503104535c77851482340,0x6d628e832dc4780222a544c2348,0x6721548488cb031ae7856602412,0x1ee6b16a4a0e6290620817a8241a,0x1ac7250a22c6f30022394f182438,0x160220aa7852e134e61b15582818,0x1ee6b16a4a0e6290620817ac281a,0x14b3808173468118ac7a55042830,0x1a860ce4728cb280227a55382838,0x123531e769168280227192082c0a,0x1ee6b16a4a0e6290620817b02c10,0x1ee6b16a4a0e6290620817b42c18,0xef70085130683254d58568c2c20,0x1202a087184ce1356f62942c2c28,0x1eb10ca64308d3840e524f604085,0xcb634ae125e138c8a40118444c8,0x1e03a12a58c4d218ae6050e06810])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_15 : OK 15 L16 (d15_1_15.map (fun x => x.1)) := bat_ok (by decide) d15_1_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_16 : List (ℕ × List ℕ × List ℕ) := [
(0xa3466208513272803608680cf8,[0x6f4a820289c8,0x105511e900d86,0x1e91a04050585,0x1054906a63cc0,0x1451992803c8e,0x2202c6e63ced,0xa1992873c87,0x22030eb7b9a9,0x1280314f68ca4],[0x1ec3b968029a12992418974400c5,0xa3328e2230080ad2d73d67401c5,0x10b49187134aa339e100d4d80344,0xc01bc89384ae1358b4296f00345,0x10f5a886634472b92100c9a803c4,0x1042ad8d79d2e3284100d4d81184,0xcf280816246d138eb4296f01185,0x1ee6b16a4a0e62906100978811c4,0x1ee6b16a4a0e6284041897441301,0xaa00cec488cb0a08d73d6741305,0x1ec3b9681a9a4299210097881344,0x10a13c8d4996e29d8100c9a81384,0x1ee6b16a4a0e6290610097942c10,0xef6b8445a928330a30049ec4115,0x16f6b8e8104a45312019897c4185,0x10e5258513c6622da101d4384248,0x16e2bce14a1ac5104019897c4305,0x1ee6b16a4a0e62906100979c4c10,0x1091b98f6954b2184101d43850a0,0x1ec3b9681a9a42992100979c6410,0x1ee6b16a4a0e6290610097a46810]),
(0xa10e608841307200c60988b28d,[0x12c0208d08c45,0x4d02d2c32087,0x37b0e42b969,0xf4a882430e5,0x12f6144041143,0x202a12c50da6,0x18d4848018968],[0x1c902d8a29de8208c36847dc0309]),
(0x180b3802600303c109161aaba01,[0x1a31148e5802a,0x16360824281aa,0x6b2882d6008a,0xa250d005b1cd,0x1402ad0c189ed],[0x1ea40d2e394c46b04102c8f05600]),
(0x1988108d30391838c08c607b0c0,[0x836b84a60405,0x416988048dea,0x4a0a48d30c0b,0x1420986d59009],[0x14b2bda4620e930c410387941e00]),
(0x1809b80261030349481316bae20,[0x2510d6a0358e,0xa253461031cb,0x416a9c059065,0x143615e8100c1,0x41590ad629c0,0x2228d6c6808a],[]),
(0x1809b80261030309481316bbe00,[0x22531ab01483,0x416940e5906a,0x4553461031cb,0x41590ad629c0,0x412b96d02883,0x416ac6453985],[]),
(0x180b3806600303c148161aaba01,[0x145131ab00c28,0x6b694811018a,0xaa0b58332c40,0x1631148c5002d,0x6d110ab0282e,0x16c091430144f],[]),
(0x180b3806600303c148151cb3601,[0x1456886b30580,0x1412ad0c181ed,0x1630914c69440,0x6b62882281a1,0x1455b4020b0c3,0x436914b0158e,0x16c090a30284f,0x655080d585cc],[]),
(0x1816300ec00607802f1c5ee40c0,[0x8b13583018a1,0x462040c58d2d,0x22619e9200eb,0x16430c0c088ad,0x640980d609cb],[]),
(0x180b3806600303c148151ab3a01,[0xaa6856330980,0x1456086b405a0,0x1611914c695e0,0x163610a1029a2],[]),
(0x831e60c841307060c6098833c0,[0x226a48361c08,0x226b06441d20],[]),
(0x461cc0d3438801ec08c4067c00,[0x4121588180ea,0x222a46a011a7],[]),
(0x100bb802610303c1481316bae20,[0x222adcd1808a,0xa258da1629c0,0x4b2b58100c8a,0x22590ad629c0,0x451a9c1601ab,0x226b94522c60],[0x1e370086589413b1a92a12740445,0x18b734e62914f104091a0de40851]),
(0x4618c4d2439801ec08c40e3c00,[0x64095a203148,0x1a01248a38de1],[]),
(0xa30e60c8213070405602865254,[0x18969502185e0,0x28699803a482,0x102099206b147,0x12c411a178860],[]),
(0xa3166088213071015612a65215,[0xac6a42302de2,0x1830bda522d20,0xad5b00209d23,0x1851a56d0044f,0x1ab094c71804c],[0xca4244309d6c215cd03c77010c4,0x1ee6b16a4a0e6290620817b81881,0x16a4a1c369cc52304103c7704c80]),
(0x107870000d98301ad1a80c70601,[0x1072856c019ae,0x6272809315e4,0x10761401335cb,0x43524ce010af,0x62b9881ac82,0xe8015ac72c26,0x478543609cd,0x4a03cc45b869,0x62039ea31125,0x1606a5877a0aa,0x10c02c2d310e5],[0x817304541c6a4996f03541c0834,0x1c9214cc03d6a0886743541c2260,0x1e36100b4152d3a8227192743208,0x14808da5624e032de4708de43300,0x2651563711e0434e9608de44811,0x1877ad447082d181254192744c10]),
(0x106c701030d81c46d4b801010f8,[0x10719420609cb,0x854196c71da0,0x18b1b4e50208f,0x1071b9850ac82,0x4149c0373d0a,0xe828dc05904c],[0xc5621477b5c34ac410108ec0548,0x83424cf288203b9aa62d10808a1,0x1897ad4e389a62906102129448a0]),
(0x107870000dd81c1634a80e78200,[0x411912e31540,0x2272483019e5,0x4172869015e4,0x224a86e79480,0x222286e79920,0x411b9e930144],[]),
(0x107870100cd81c1674a80e58220,[0x1672b123301a8,0x16c1b4a779900,0x1633b12d301e5,0x519c26589cc,0x41039e930d44,0x62a04e5848c,0x65339670b122,0xa732dc01a12c],[0xc56290722d2e6bc4100c8ec082c]),
(0x107870100cd81c1634a80e78200,[0x32ac29309ec,0x4199ac0bd02,0xc50398812ce1,0x120185af2ad42,0x41019e372485,0x41039e428d46,0x414b9ea28083,0x2223dc30192a],[0x1ee6a54411d053316100c6bc0514,0x1ee6a924620e62896100c6bc082c,0x1ee6b16a4a0e6290620817bc4061,0x1ee6ad8a21d05324620817bc4091]),
(0x107830100dd81c16f4a80658220,[0x66280e812d81,0x6532c404052c,0x414814f28c8e,0x227192550064,0xa7180c85b1c9,0x2272804499e5,0x91bceb095a2,0xe310e8115a1,0x22038652192a,0xe83018b70da5],[0x148610ab181263bda11392740285,0x1e36100b4152d3a8c11392740621,0x1480b46559d260304f238de40a11,0x12e790ab198ec6a8410209b82150])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_16 : OK 15 L16 (d15_1_16.map (fun x => x.1)) := bat_ok (by decide) d15_1_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_17 : List (ℕ × List ℕ × List ℕ) := [
(0x1068f0000d98341af0a80c70601,[0xe82856c019ae,0x40a98d1a1ee,0xc02ac62639e8,0x801982e1290f,0x9185ea709a5,0x4372804299e9,0x60110ae3242f],[0x14b4bd0468583038a73087dc0682,0x1ee6b16a4a0e6290620817c0080d,0x1ee6b16a4a0e6290620817c40815,0x817304541c6a4996f0354180834,0xee5bd0c11480685235194d02089,0x12e7948b51ccd60c4102098c20a8,0x1ae2150a03d6908867330e882260]),
(0x1019f0003c1a2510332b0e59220,[0x4128d8b719a0,0x415b4cc01483,0x16500cc23b029,0x413116c715a0,0x41618045b5c5,0x1271bdc05150b,0x127180ae5a90f,0xc02890e59c8c],[0x1ee6b16a4a0e6290620817c82205]),
(0x101b70003c5e0512362d0c70201,[0x2628d0e61c80,0x2e410a651c60,0x1c5300e818522,0x62610a602dcd,0x6c30804285ab,0xce0948338048,0xc31148e6002b,0xc1714833a988,0xa0339620b127],[]),
(0x1019f0103c1e0510332b0e59220,[0x182599a128c80,0x225b4cc19480,0x413116c015ae,0x22634ab01864,0xab188e00a4cc,0x4c599a008c85],[0xc3690475bd00730254a90240455,0xc36904743d60730254a90140515,0x1ed52d2621ca3139010309b04c20]),
(0x101b70043c1e0510362d0c70241,[0x1833044b015a4,0x433116c715a0,0x6c599a128082,0x6c12c8d28026,0x18b019a12bc62,0xc50396343047],[0xec3280b68c4f484a871176800a9,0x1ee6b16a4a0e6290620817cc0245,0x1c9214c060ce1521eb68941c0622,0x1487312522de7300620b549408b0,0x1c9214c260ce1521eb68141c0a14,0x817098543d603b4695196143208,0x1ed6382b510a9408673012884818]),
(0x101b70043c1e0510352e0c70209,[0xa15992760103,0x433116c715a0,0x16c0b4c30144f,0x6c5b4c101482,0x62b98340487,0xa60b96343047,0x183134ab01824,0xe84b82053cc5],[0x81309455a1e74b86c0356500512]),
(0x101b70043c1e0510352e0c68201,[0xc558ce2601c1,0x6c134cb01424,0x2c58ded28086,0xc31116c0142e,0x18b1840d289e6,0xa600cee0a04b],[]),
(0x101b70043c1e0510352d0c70201,[0x66610a202dc1,0x1835b4c101482,0xc31116c0142e,0xa00ad0761923,0x6c090a66ac40,0x18b0b4c379440],[]),
(0x1019b0103d1e0510372b0658220,[0x6532d0708122,0x165180c13b049,0x413116c715a0,0x12743ca053963,0x41615a0591c6],[0x817098543d603b4c34a96142111]),
(0xa306604829307161424a064a46,[0x12263c2829140,0x1045044f32580,0x1220a98f01107,0x10463c2900943,0x1e240144485cc,0x1217880a610e8,0x224240a23cec,0x1040b00f4886a,0x824bc0a621c1],[]),
(0x100bf0003c1e0510332b0e59220,[0x411b1c5680cb,0x182599a128c80,0x413396503064,0x4160cc56adc0],[0x18b69cc5229ee104091a0de41091]),
(0x1031c60087ca9f06600c3867000,[0x222b927180ca,0x6e5158410161,0x832b9eb0818a,0x837158b081ea,0x8353dc50096c],[0x1647b94549d06604031349103210]),
(0x100bf0003c1e2510332b0659220,[0x2228d8b019ae,0x223116c015ae,0x4158cc56b1c0,0x1077014928de6,0x41610a602dcd,0x127181485b9e5],[0x265156e19d28030447b4de40621,0x265156d19d280304f238de40a11,0x1ca0950c19c440192f5b53e82205]),
(0x101bf0003c1a2510332b0e58220,[0x2230d8b015ae,0xa610c0b730e1,0x221aca66b980,0xc57002240d87],[]),
(0x1031c070e0c37c3e606cb804000,[0x225248540c0e,0x2252060490ce,0x141115c91a184,0x643940d099e2,0x64114c7505a0],[]),
(0x10c1c1c083cb9ce7800c9803300,[0x22510c71940e,0x413948a30c09,0x4a09c642b806,0x64538e10096c,0xa609d09501a2],[0xc7431ca2906f584024b54540a11]),
(0x100787004cce7d870c006183300,[0x41480e428d06,0x10708064525a2,0x6403448704eb,0xc5625417b84b,0xc5539ec10161,0xa6039eb1258a,0x22039243206a,0x83039026a42b,0xe8034447a46a,0xc50296c139e1],[0x1647b9456a4e1020c31309100944]),
(0x1061f0000bc8e45853a33964000,[0x222b96718104,0x6471549081e2,0x83339ea08122,0x2243967330a0,0x227200719586,0x83289e00a4ce,0x4133988200e3],[0x1cc79ccb52505204031349103030]),
(0x130186c06ccb9b194c00800331e,[0xa6128e102568,0x222a80b31dc8,0x2232c0a3a1c5],[]),
(0x11b0423018cae5d81383200401e,[0x643a50a299a0,0x83434ea79920,0xc70388a12121,0x63a02223983,0x41039eb31587,0x41639eb400a6,0x1463a1c01a584],[0x83415e7734410192a62d10c0055,0x1ee6b16a4a0e6290620817d04085]),
(0x1181c23018c8fd1e50e02067000,[0x412b86939140,0x831250a081a5,0x832b4490054f,0x415388900ca6,0x642a50d0bd42],[]),
(0x11e040b030de6558032321040de,[0x64518ad425e0,0x1272b88a58d00,0x8a4b50329cc0,0x646a8062bd09,0x644a1aa014c7,0x6a220a73012d,0x1444b50019cc5,0x644a9ed394c8],[0x1487148311cc10258f5b54a80055,0x1486916938dcc3040f1151cc005d,0x1486916938dcc3044f0151c00255,0xec32da543d2e228031057680455,0x165131a82386979cc10285580554,0x1ee6b16a4a0e6290620817d44055,0x1ab4a0e62b94478403130750405c,0x16313d054b4ea710c1030f904454]),
(0x11e0408c360e3d46143801010f8,[0xe81b82928940,0x221b50979d40,0xe85384920460,0x225350931c60,0x127181025854e,0x224286901da6,0x411992879d4d],[0x1ee6a923118a141c0c5917cc0449,0x1cc7a50732d4520c410348f83300,0x14863d6e49cc520c4103524c3a00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_17 : OK 15 L16 (d15_1_17.map (fun x => x.1)) := bat_ok (by decide) d15_1_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_18 : List (ℕ × List ℕ × List ℕ) := [
(0x11e040b030cae5581323210401e,[0xe50242b189c4,0x1070388a08d22,0x83534e9320a0,0x41581c77950c,0xa70242e20963,0x834b50a01cc5,0x2272c0c3a1e5,0x4102d0e29d8f,0x64024ca2a1a7,0xe0715091288b],[0x222b864400ca3bd6963546c0055,0x1487148311cc10258f5b54c000a5,0x1487148311cc10258f5b546c00c5,0x222b864400ca3bd696354c04015]),
(0x1061f0000fc8e45893a319e0000,[0x223158820163,0x1c51006441921,0x837192a281e1,0x832bdc648940,0x83328ae78920],[]),
(0x10c1e1818320e3c1500c381cc1e,[0x224b9882b540,0x22439a9030aa,0x109680223b1c6,0x10c6984038549,0x18d480c7121e1,0x10c488c069d41,0x1ac480e6121e1,0x1ac400c7125e1],[0x1ee6b16a4a0e6290620817d80905,0x1ee63565424c7510620817d81085,0x1ee6b16a4a0e6290610097dc2184,0x1af524c541dcb2040313094421a0,0x1af4a8c43a16e2840313094421c0,0x1ed41c83524c51040e5b093c5801]),
(0x1061f0400bd8645853a33964000,[0x2229c8058dcc,0x220196c21503,0x2261cc8581c5,0x222996c21d03,0xeb2b42c48900,0x41431c63806b,0x83339ea10121,0x16c3940d0a1e2],[0xc54106f3b9226a98102d0880057,0x834192f2b8e26a98102d0e80417,0xe24246f338856a98102d0880817]),
(0x1183c38006db1dc6189808c5020,[0x22519c940c07,0x1420a507180ce,0x22524c71a00e,0x4a099c938c08,0xea305a910068,0x14209dc930068,0x225250671c03],[0x1ee6b16a4a083104073157d00a81]),
(0x11e040cc331f85660c0f001b300,[0x1464092509da0,0xa6534e912001,0xc5508e80a40d,0x2278cc52350c,0x1462a1a248027,0x227b48c30c05],[]),
(0x11e040f030cae5581323210001e,[0x833350a78125,0x642a4cd3bd40,0x2201d88299cb,0x4171d8859805],[0x148710a2198e00a58f5b54c40055,0x1487148311cc10258f5b54c400a5,0x1487148311cc10258f5b547000c5]),
(0x11e040f030c6e5581333010001e,[0x832a1a63bd40,0xa67902068903,0x6431548780ed,0x64428a6381a9,0x1e02b44b18584,0x415b9ec280c7,0x225b0a079cce],[0x1487148c49cc31040f5b568402a1,0x10e7a84532d8768c81024a100454]),
(0x1061b04007d86458d3a31964000,[0x4133988180e4,0x41718e820183,0xa20810b230e3,0x22018ec72d04,0x41015c459868,0x64339ea10121],[0x1457a0cb724ec6840311091002d0,0x1ee6b16a4a0e628c410117e40603,0x1cc79ccb52505684031109100a90]),
(0x1007cb000cc67d870c336183300,[0x834a1c03ac4d,0xe8691401bc49,0x833852b135c8,0x107209a01a541,0x12d03c68610eb,0x220390431c65,0x107185af12544,0x8342440685c7,0xb73069311a5,0xe8201a910de1,0xf5310d31d25,0xe82342048943,0x834012d09d62,0x410288828ce6,0xb724ac219e3,0x833b4484840b,0xc5039ec12961,0xf6a96c3a4c8,0xf534ac41967,0x1071a4446840f,0xe34112d13d61,0xa60296c0b9e2],[0x62291073298f6a561038b0c0057,0x14829dee131266840322d4f80151,0x1ee6b16a4a0e6290610097e00154,0x1ac515ee018eb1a1211113580155,0x1ee6b16a4a0e6290610097e80454,0x1ee6b16a4a0e6290610097ec0554,0x1ee6b16a4a0e1018a41897f00845,0x1ee6b16a4a0e6290610097f40854,0x1ee6b16a4a0e6290620817f80855,0x10a3ade5325831040e2356f80941,0x10c708eb494c100c8a6bd1d00945,0x8f6a12662c4a2840e19d77c0951,0x8f320ad51c4c4b86102d79c0954,0x1ee11d48284066b12322d4f81015,0x1ee6b16a49d0610c810157e01054,0x1ee015ac5212b198e11113581055,0x16f6350a314831040e3a48dc140d,0x16c23d4838c45304096b90c41411,0x1ee11dab18406524ac2216641415,0x1ee6b16a4a0e6290610098001454,0x1e532d0a384031258e2356f81805,0x1266208f6840a2ac4e19d77c1815,0xeb4890c70c81014ca6bd1d01845,0xad5208f3386c49c4102d79c1854,0x14e691ec5a121018e31148a81944,0x18f535c758c4941481018d18250c,0x1ae3bd6c3148100c49428b483b00,0x16a4b1ee690662a0e10097e84054,0x1483bd6c2040530c496b90c44111,0x1ab19dee124a65040c2216644151,0x16a4b1ee690662a0e10098004154,0x10a3356f604031148e3a48dc41c1,0x16a4b1ee690662a0e10097ec5054,0x1c75b58f5148940c41018d1852c0]),
(0x1031ce001b0a9fc0130c380401e,[0x2239509719a0,0xc7039021a424,0x60214c75a9cf,0x9409ed3a8a6,0x83601465b8ef,0x412b927580cd,0xc071c640b142],[0x14871cc56248313d610354ec0154,0x1ee6b0cb52507204031146b00350,0x1ee6888b4a8a6184074306bc08a1,0x10e7894d1916c4840531ca102821,0xcf5a0643b449715410317604114,0x1ee6b16a4a0e628c410117fc4150]),
(0x11e0007034dee5580323010401e,[0xe8281230a882,0x415b9ec394c0,0x143424c4281a7,0x12a38064715a8,0x415bdcc29cc0,0x830192879d4d,0x83514c0435e7,0x1c0389480a4cb],[0xa408de959c0e520c26b132c00a5,0x10d7a9262b1647040311c28022a0]),
(0x11e0c0e0319ec570062601005a9,[0x1494048501dae,0x274a16e2806a,0x14938485401ae,0xee40d2112960,0xaa2350901c26,0xe8481c12a864,0xaa4b50409cc0,0x1c70a16350049,0xa4018e87a54d,0x145234e97a026],[0x1ed3158a124eb70028190e1800d5,0x12e7ac663b1a8214410289740548,0x10e698a2090607a56c51c6d822a0,0x1ea299ae49d0c20c4102cbb84091,0x18d7a50732d451048303892c40d1]),
(0x11c0c0e0319ec570062601081a9,[0xaa4048901da6,0x12a4048501dae,0x149284e8691c0,0x107038aa11123,0x1452350901c26,0x149015c869c24],[0x1ee6b16a4a0e620c410157d400a5,0x1487148311cc16256f0354a000d4,0x1ee6b16a4a0e6290620818040415,0x12e7ac663b1a82904102898c0550,0x1ae2014f5852c2a067308e880988,0x1ae2094f5852c2a067300e880a50]),
(0x1036600de02880d85c63a60401e,[0x416bccc29d40,0xe660064135c1,0x1ac3002219de4,0x643b98603505,0x1ac38022219e3,0xc7680640b1c2],[0x1af524c520d071040e5b09342061,0x1ed41c8331549139610309345804]),
(0x11c240e030dec568032301200f8,[0x1454192401da3,0x14848c8501cce,0x41730eb401e3,0x107038aa11121,0x227018b19de8,0x145224cd38068],[0x83720a20a92061ccf5b544c00d1,0x16d3a5e62a062629c10114603804]),
(0x106a70000ed81c4ed8b40718020,[0x413288e01523,0x41339e01912a,0xa83906e580cc],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_18 : OK 15 L16 (d15_1_18.map (fun x => x.1)) := bat_ok (by decide) d15_1_18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_19 : List (ℕ × List ℕ × List ℕ) := [
(0x1031e061e02820c64778a8010f8,[0x8c3150a381ed,0x223b9861b500,0x223992e60d0d,0x18d380a4119e1,0x1ac3008509de2,0xc7680222b1c4,0x22339a743060,0x8c2bcca01d0d,0x8c2980a3bd0d],[0x1cd4a88379d6c31441020b0c08a3,0x81308aa7b0e30350e4ad06008a9,0x16a030ed311e9188254397800aa1,0x14c388a87a56d311c100d7a42068,0x1ee6b16a4a0e6290610098082070,0x1ee6b16a4a0e62906208180c5801]),
(0x11e240e031dec568032301000f8,[0x683a84e28409,0x14838c85480ce,0xe81812512881,0x221b0ee32160,0x674394909402,0x1074806e22845,0xe81a84e28409,0x802b4e97a166],[0x1487148311cc14b00f5b548800c9]),
(0x101e4c0c3319e61ec0c06180cc0,[0x64500a6125c1,0x12a10064784cd,0x64100e8485ca,0x227a1403b48c,0x149200a608da2],[]),
(0x102a480c6603dc3660638e01020,[0x2229d43301a4,0x22334a779060,0x853002241d4e,0xc029d0e11161],[0x1ee6a543105072980c5917bc0831,0x1ee69143105072980b6257bc0849]),
(0x100bce0018ccdf06186088c5020,[0x412192871540,0x414a888014c3,0x41418a4525c0,0x2228d0971140],[]),
(0x100fce0018cc7f061c60a067000,[0x412010928d4e,0x832b4490050b,0x6409509101ae,0x41410c01a9c9,0x834940d12161,0x41238051a4e8,0x22710c019d05,0x22221c3494c0,0x224012450ca6],[0xc75bc854b50c70403128f2c0153,0x1cd628a9790e8584031183e00313,0x1ee6b16a4a0e6284041898100911]),
(0x106340e0c186a97cd8b80100409,[0x103115c730024,0xa83b464088c0,0x43038a8518e9,0xa819cc4009a1,0x105218ed10023,0x1c952c61100ec,0xe819020139a5],[0x12a60dc16ac87419e02896380215,0x1ee6b16a4a0e629062081818084a,0x1cc78d21118072154b4348f430a0,0x2678dc93916c2a80d4091904015]),
(0x106c408cc602b976c3a30901020,[0x2229cc8011a3,0xa403828508e9,0x223b488194c0,0x88299c011d81,0x80299ca0a582,0x149039eb20d85,0xa7209c00a468,0x41315e023468,0x22315a323ce8,0x22411a6381e5],[0x1ee6b16a4a0e6290620818140215,0x1cc7ad4941cc520c410348ec30c0]),
(0x101e1c0ccf386060c0c0679801e,[0xa650064125c1,0x12a0aca379882,0x1493104028563,0x4103cca6152d,0x22495ed32d8a,0xa6500221a584,0x149100a67848b,0x414b16f2a9a6,0x1607b5213a848,0x64039253a8c8],[0x1ee20c4d62d49404073157dc0151,0x1ee6858b5148941cc31005f8070c,0x1ae7ad852040312507328b483403,0x1af41c8a3316e2840312523c4150,0x1ca6b1652040313d073249604704]),
(0x1306070db32e0007030c6183fc0,[0x223b12f1a1a4,0xe8209601a921,0xe8124600916f,0x83428203898b,0x1e9034e22a026,0x16a038e432065,0x10722c201892a,0x41411e01a587,0xe80912253c03,0xa6039ed5258b,0x1072002250deb,0x834014b11dc1],[0x1ee6b16a4a0e62906208181c0055,0x1ee6b16a4a0e6284041898200251,0x1ee6858b525073148310182405c0,0x1ee5358958c47314810215a83803,0x12a7356f60c47304052215a8380c,0x14d7312f5a0e6290610098204054,0x1ee6b16a49cc520c4102183042c0]),
(0x1031b8021b0c03191c63a60401e,[0x223a8ab031a6,0x222b9876acc0,0x47598a1031ca],[]),
(0x1007b8020ccc0361700f981b300,[0x182081442ac66,0xc5720e9101e1,0x410394442c66,0xc501d0e6092f,0x8302c223b98d,0x640816a731a2],[0x1e76a9c962d03104052192a80503,0x1ee6958b4a883120e10197e40b04,0x18b10c88324e57a9c1034efc2054]),
(0x101e7000c0de07803c3c679801e,[0xcb2904c68403,0x1865904568403,0x1a4180ab41987,0xcc2b44b20403,0x83698e562dc0,0xa658483135cc,0xc55b44c18404],[0x1ee6b16a48c48398a10118280514,0x1ee69ccc594831292102182c0d04,0x1ae5148f5840312507330b481130,0x1ae32d8f3840951483120b701510,0x1af72d4941cc520c41030254203c,0x1ab4948a79cc3131010395a82134,0x1e17358b525073148310183c5c00]),
(0x101e700ccc1e07800c0c679801e,[0x16c0b4a379882,0x225bcc96954c,0xa6600221ad44],[0x1ee6b16312928384062918340451,0x2f7148312d4733589400828203c,0x10a4948b79cc1039a31315a82134,0x1cf0a50d62d4730c452008282330,0x1af72d4941cc101483130cf03003,0x1cf68c4521cc10250b530cf06c00]),
(0x10c1a0c2633003674300818331e,[0x122620e1281c6,0x29431c2300e5,0x83728eb425e0,0xa6035027a42a,0x643b1c97810b,0x18901ca221823,0x188024a119844],[]),
(0x1062c0e0c186f17cd8b10100009,[0x68115c720026,0x1053b464008c1,0x85118e878da0,0x10328820219c7,0x10521cc30082d,0x4341cc571009,0x622152733808],[]),
(0x1043c0e0c0c6d976d8b40120020,[0x2228ce8311c0,0x4122127281c6,0x22438c339540,0x41415c732404],[]),
(0x1063c0e0c0c6d976d4b80101020,[0x223952323808,0x48091c728c06,0x10110c85018ee,0x223a085700c3,0x223b8a819009,0xe2095c322408],[]),
(0x1407dc000f078186f0f01860cc0,[0x41628644b80d,0x18a4ac4d18404],[]),
(0x1609ce0018c364c01c6cb80401e,[0x181125c54016a,0x182095497200b,0x4162d482a40e,0x22624ab4380a],[]),
(0x1051f000f008a470072331c10f8,[0x10712dc360121,0x483b1c158cc0,0x4158d07031cd,0x4142ccc181a7,0x4159dac41803,0x2242c033b9ac,0x10758d824840e],[0x1ee6b163114c1510074257c00849,0x1ee69483120e162c0a4998042049]),
(0x1051f000f008e4581323396401e,[0x413958b721a0,0x41634eb320a0,0x415b50c01cc5,0xe80396253029,0x224196c01dae,0xe05a1e961542],[0x1ee6b163114c1029283917c40485,0x1ee6b163114c1028874257c40845,0xef5b4c90202c710a3128d1c0905,0x1ee6b16a4a0e6290620818382015,0x12e798ec6a96428c410209f82053,0x16d030ea7a4ce414831055002055,0x1877950b6988e4840a10cd642151])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_19 : OK 15 L16 (d15_1_19.map (fun x => x.1)) := bat_ok (by decide) d15_1_19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_20 : List (ℕ × List ℕ × List ℕ) := [
(0x1047c1c0c305f9f8b3f00018000,[0x821992143805,0x441b8c849401,0xc521c48005a3,0x41238a849803,0x28115c468066],[]),
(0x10537004f018c470062631c05a9,[0xe14258b50de0,0x1033b1c2080cb,0x1835b50201cc1,0x1831350b31c20,0x10758923005cc,0x2b381834a1af,0x6c5844d380c8,0xe04258b709ea,0x434196c71da0],[0x1ee6b16a4a0e6290620818400095,0x1ab1a4a6530883bc027056800215,0xc590a81844679d2d728f5402c5,0x1ee6b16a4a0e629062081844044a,0x14c31dc978c4141564035748050a,0xee5bd091b40a604853094d0084a,0x1ee6b16a4a0e6290620818480891,0xc5a4a81844679c8d728f4c0ac1]),
(0x1501c603030284c1806cb81cc1e,[0x83718a7029ec,0x558c4e2054f,0x224a96c2a1cd],[]),
(0x121e4c0203d98606c0c079e0cc0,[0x4c0a08e38c0f,0x64730cb11401,0x6451820489c5,0x41611e072143],[]),
(0x1131c07300c364c01c6fbe04000,[0x22398a45006e,0x2231c83500ae,0x41391461b805,0x643940d099e2,0x16c039e909502],[0x1ee6b16a4a0e62840418984c0151]),
(0xa21e60084122720280b58c4d06,[0x41215ac02d0e,0x4169c8b031c8,0x4161564035c8],[]),
(0xa30660082930f1214242864a45,[0x8f0b90a1a440,0x128110ea7802c,0x1282082a780ec,0x1282082a03cec],[0x77a8a82092c32c6e68478408a8,0xb6a0870a9e22b9861a47682242,0xe033d424046e590a96355684111]),
(0x1071f04023d8651853e32067000,[0x22398ab70188,0x480b986180e4,0x470a0ac32c0e,0x470adc662005,0x41620a03ac86,0xe660028689cb,0xe20a16c714c3,0x10e00cc221c2a,0x837240a0a1e2,0x4143083338a7,0x223950e6188b,0x16c2b447784c0],[0x624152f21cce6a98102d0a00417]),
(0xa30660082d30f1414252864a44,[0x148208c1480ef,0x1e2205280314e,0x1c12184a1bce0,0x484bc0a61c24,0x447a5ca60408],[]),
(0xa306600029227101221a84d265,[0x1047844c524c0,0x1046052f00946,0x2610af425c6,0x1207a0ac209aa,0x2a021cf30c8d,0x1339ab53064,0x1e0610a2425c1,0xe32d4111067,0xc7a0a9089a4,0xd584e361546],[0xd704821bd493b0a832c7dc00e2,0x2e680a9431423bc8332c7dc0348,0xc16012f52ca321dcd4092681380,0xc099c369caf22d2a409268202a,0x1642a0415186e61de90353184811]),
(0xa606c0005045e26c0a82944e26,[0x224b5ea39480,0x417912a015ae,0x41534a903ce4,0x4129d4973da0,0x2271de541120],[]),
(0xa3066000292271012622a4d625,[0x2f0148972983,0xa102de36a5cc,0xa6a02938c86,0xc2082f424a6,0x1c02882f38c8b,0x163d65235c9,0x230154f6b92b,0xd19d2a2850b],[0xd704821bd493b0a85987dc0152,0x1a9614e37190b2284f0055680829,0x1405944d0a48c720ef30d7380c09,0x1af72d4941ca6004432307bc1221,0x1c56810b3912c5082f30d7382409,0x851a54c120cb69dcf0055682421,0xe11358e2a9e9010685987dc4086]),
(0xa30660002922f121262a845625,[0x14178d09711a0,0x12178d0a291a0,0x14148c8f021cd,0x2a40c8f3a5cd,0xee00c4b098aa],[0x861b161494ef039aa1212684086]),
(0xa30660002d22f101263a845264,[0x2e110e602d4f,0x1c13296700864,0xc1110ee42d40,0x2e50cc70116f,0x1e4428404b1c1,0xee08c4b518a0],[0x2b525a343ca2230e60387dc0509,0x1ee6b16a4a0e6290620818546012]),
(0xa30e60002922f101262a845265,[0x141010ee48cc8,0x2601d0a591ae,0x1a10296740cc9,0x141320043b92d,0x1416a4c019c88,0xee02d4110cc5,0x2a6a00938c86,0x2a039063b483,0xc04302d12964,0x6130eb239a8],[0x1642a0415186e61de96813180143,0x1ee6b16a4a0e6290620818500509,0x8f6990559d220b98a00cd4042c0,0xac5388d19d067ad220058546204,0xa61316a7a4ed221c100d7486208]),
(0xa306600829236121062aa456a1,[0x2f028a92306e,0x1c3028a712c2f,0x14f00823225c8,0x2f00c8973145,0x6103925535e7,0x2303ce5535c9,0x6e01de159542,0x14f00c891202e,0x14e0082f39066,0x14e00c82099e7],[0x1e51346b031ca4990121d37c6205]),
(0xa21e600851267202047d085e18,[0x620b90a580a7,0x611296e280e8,0x4119caa7200b],[]),
(0x18c0200c9611a706005471180f8,[0x332d4f684ae,0x65246123c4e],[]),
(0x198020313021800653a3396001e,[0x4179cc5601c8],[0xef515ae4b168304031112a82430]),
(0x1980203130241860f0a3187b3c0,[0x4122daa78dc0,0x1446852303162,0x8a1ad890b402,0x225900a7b9a3,0x41790c01a1ab],[]),
(0x1980200d3020606074a80e58ec0,[0x414a80b60c8d,0x415912a781a3,0x4122daa1812f],[0xad705ea32d87424831017e4240c,0x16c124271a0a4780ca734f044015]),
(0x198020193020486071a80a71b81,[0x1c022026534ab,0x16403d480b843,0x123dc61b4ab,0x1600a4833bc4e,0xe5a027524a4,0x17112b69c66,0x871c8b2a9e6,0x1e041c8b2882c,0x1205b84a38da1,0x1a04b1c5184c2],[0xe1b5e1518892a16261d2740505,0xe53501199242bd6261d274100d,0x6f035c43282b1312541d27420a8,0x1ee6858b52507314831018582409,0x6f33584029611392541d27424c0,0xcc1b5eb500892a02271d2742700,0xcc5350b181242bc2271d2743208,0x148035c930c2b1308579d2744029,0x1483358900d611388579d2744441]),
(0x1980200d3020606054a80e59ec0,[0x226a86460169,0x225a48353da0,0x1c06a48a19965,0x8b029e240c2e,0x6b0248273c27,0x1607112351c48,0x1406b0864b902,0x1206b1c550ce2],[0x1af60dc521cc942d41008910240c,0x6f7358b52507314810089103300])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_20 : OK 15 L16 (d15_1_20.map (fun x => x.1)) := bat_ok (by decide) d15_1_20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_21 : List (ℕ × List ℕ × List ℕ) := [
(0x14c0c06918130704196088dd026,[0x1a54b08218500,0x281112c334a0,0x1816a009209c5,0x4d61005485e8,0x2848804614cd,0x8243405625e1],[]),
(0x1b00003e60031bc1500f38670c0,[0x416a8e658103,0x2253506180e4,0x4133d433b488,0x64581a262825,0x4133da042867],[0xad73d465b0e848c410117e40503,0x1ac7b9092ac83118e10298581304,0xaf7358b5250730c410109143600]),
(0x1b00260018c298d85c6cb80401e,[0x224954b7a1c0,0x415392b320a0,0x2243d69328a0,0x225b90a024c5],[0xa45a927320620bda07313080305,0xa45a927320620bd8e0353080485]),
(0x1980201d30244068f4a80658ee0,[0x1836a4c5080e2,0x653992c401af,0x41629e048d6d,0x410248b6bd43,0x1e3600e511901,0x225356463c09],[0x141200a37190b4bce26b13300185,0xad705ea32d87424031117e40a84,0x1063a46c515647b8410354380b40,0x141701e321968494e26b13301085,0x106525cc3948b78c410354381a20,0x14e400c5230e31052f5b53cc4085]),
(0x1980a01930244060f0a80c71789,[0x1216b1c5180ea,0x6a4ada203081,0x1216154d38dc0,0x1a9628a110dc0,0x2951dac70cab,0x295398d58ca0],[0xef2398200ca1335685247700485,0x89299a75a9e31050c0397c00542,0xc80a802495647b8ec1b54340942,0x140408c46b0e91acaf70541c0a81,0x1cf61c8d028c1289681a478c1085]),
(0x1982200d30244068f0a80e58ee0,[0x6d4b1c5080c2,0x1a361549309c0,0x1834b4e5080ca,0xe5331c378128,0xe530c0c73d28,0x12a6802273163],[]),
(0x1b0020c060ca1b194c30e00331e,[0x22538ab018e8,0xa6005ab79d42,0xa652c41600ed],[]),
(0x186020c180e819e130c0186331e,[0x22400a671dea,0x417292b381e8,0x417a54b281c6,0xc54342060927,0x10733420609c5,0x413a8c85940e],[0xa43986112d2a435cc03d3040055]),
(0x158040c130047e06c08c6160fc0,[0x2223503539e0,0x837ac48005c6,0x83438415bd40,0x222200f734e3,0x1c20912019d48],[]),
(0x158040c030e46066c38f6160300,[0x8313dc830560,0x22798e520183,0x2271c8860de0,0x4133d85180e4],[]),
(0x14c0407118121f001c648ec4c18,[0x411b4ef2ad40,0x6f59025009a6,0x226a86f014e9,0x4f1b4e12ad40,0xa463563481e8,0x41039eb514e9],[]),
(0x18c021808720e700601c1ee3cc0,[0x4163da752560],[]),
(0x18c0218085a0b70060161aaba01,[0x202354c5bd2e],[]),
(0x18c0206091a2370018454d061a9,[0x20531c879da6,0x1eb00ca711026,0x613d2a1b98b,0x16700caf71022,0xa11d2e79903,0x1c012d261a9a7],[]),
(0x18c0200c9622c70003547100ce6,[0x1e459cc510141,0x6a039e63b0a8,0x1c602d441a4ad,0x16f39065080c2,0x66039ea5b0ad,0x14603dc4624a3,0x6e01ccb434aa,0x8b03dc509cc2,0x1ca018e3220a9],[]),
(0x18c0206091a2370018454b061a9,[0xc1039ea6b06b,0xe202d4e2206f,0xce0044a6a46b,0x1e10296761466,0x2b03dc63b465,0xa33dc2624e1,0x261ad4f6b00e,0xb3848573da3,0x4a039e349cc8,0x4e00d0a5a4e6,0xe07914228d0b],[]),
(0x198020b13026004653a3396401e,[0x832ada90314f,0x83628a933560,0x4179cc5431c0],[]),
(0x1980208d3026007054b80f190f8,[0x18268cc14a9e0,0x411ad890354f,0x226986c525e0,0x416192d78d40,0x2c688861a9e9,0x415356960066,0x416992a1816c],[0x6f31d8022d4d089c92a12740161]),
(0x198020e13026004647a329c10f8,[0x18d314402046a,0x18569060325ea,0x41034ee62066,0x227a060331c7,0x34b98d3944b,0xf320a413161,0x220186d4398f,0x221bdc70350c,0x85601493356f,0x4179cc3431c0,0xd6192512881],[0x6f31d840296d495011392740161,0xa4b48b0b8c560d023bcd500a41,0x1ee3804b428236b12629078c1049,0x16f7358941cc520c410288f83220,0x49191657a14e619a101c71c4814]),
(0x198020b130248046c3b319e001e,[0x2279ca8019cc,0x56b88a10d61,0x83530a6035e9],[]),
(0x198020e111260046c3a329c10f8,[0x1456106968166,0x2243da63b980,0x18d3008a09522,0x22039e36b0e8,0x227b0061a1a7,0x85601493356f,0x22400ee3346f,0xac2012a3346f,0x1e0304ac11068,0x12a2b56020dcc],[0x309d055b882331ed52568c0905,0x30a56c42882398ad73d6cc0a05,0xa135657b12e4102719941c1051,0x106525c7614831040f5b542c1901,0xe452de97350c3144100c8904814]),
(0x198020b11426004653a3396401e,[0x64615490356f,0x64628a968166,0x227b0062a1a7,0x41339e56b0e8,0xd6282648903],[0x4519d0c5b8c47840d5256940911,0x106525c7614831040f5b54301901]),
(0x198020b124248046c3b319e001e,[0x83629e6480ad,0x64530a6481ed,0x2279ca8019cc,0x413a00e634af,0x4133c0c2b4e8],[0x47191896bcce2840b4291440231]),
(0x18c0218085a0770060161aaba01,[0x133d2c2b54b,0xb138e41bda5,0x14013d051b984],[0x34a08532967105af7312f00125,0x4131ca44ad4800daf7312f01805]),
(0x18c0218085a06f0060151caba01,[0x82039eb51c69,0xaf02d4233061,0x2e0148b4346a,0x1420148e6246f,0x8b03dc13b462,0x8e029614b462,0x1e20296461c65,0xaa03dc162062,0xa102d4e3206f,0x15b8c523d03,0x16f010a139862,0xe5082522069],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_21 : OK 15 L16 (d15_1_21.map (fun x => x.1)) := bat_ok (by decide) d15_1_21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_22 : List (ℕ × List ℕ × List ℕ) := [
(0x186000cd430679e7f0030003300,[0x470988828c0d,0x64121403bdc1,0x644b9eb40147,0x833a4487040b],[]),
(0x158040c100c07e18c0c0679b300,[0x1424848e30c05,0x1420a4832b806,0x83728e9105a0,0x640a9e0709a9],[0x1ee0b58b525073148310185c2403,0x2e7b1a3125073148b50185c2b00]),
(0x198000cd03187986c0c06183300,[0x20110c91b54f],[]),
(0x198220e130260046c3a329c10f8,[0x1456906933160,0x6d62420509c5,0x185680c44a9e3,0xaa610693016d,0x1aa60069315c4,0x1ac181250a882,0x1491ad850348e,0x85501865b5e9,0xa4625e05196d],[0x14e408c42b0697ada101d4381148,0x66215020bce04b9aa62d0141815,0x8139983495e0135cb4290601905,0xc32910971ded1040a62d0241a05,0x16f7358941cc520c410288fc3220,0xe452de97350c3144100c8884814]),
(0x158040b114019e06c0a0396001e,[0x22515a6701e9,0x41334aa78128,0x220214d7a4c7],[]),
(0x18702460c1e43ec098800039df8,[0x620bdcb52009,0x620ad2f4280e,0x620b92a43c0b,0x853a40c335e8,0x872ced118a3,0xc72a00d4b1c4,0x953cec198a2],[0x1cf4a18d51c833144102c2983c00,0x1ee425ac3a8c520c4102c2985a00]),
(0x1031a60063f063071360a067000,[0x6411509705e0,0x221b9002a4c4,0x6443c29008aa,0x830096e428a1],[]),
(0x678ccf0f181e06cccc6180000,[0xc52016c10de1,0x683b0445840e,0x413012a215a3,0x222a40a219a3],[]),
(0x1019b00103d86180c3c36183300,[0x4103068590e6,0xe190274a04a],[0x1cf63563125073148102985c30c0]),
(0x1099b80143ce61e1f000061b300,[0x644b96238028,0x22490ce59403],[]),
(0x106180f2330199fff00f0000000,[0x10730402291c3,0xc410c050a1e7,0x83114060a1e7,0x2440c0229947],[]),
(0xa30660083d3171010432a65680,[0x41bd424b82c,0x2e12de3390a0,0xa1206f23926],[]),
(0x1fd80e1c0c637970038660000,[0xa61a0444840e,0x413018719564,0xa620c2270189],[0xec52de84b4c52040313879404b0,0xef629a95990311481038794240c]),
(0x15c0407198031b061360a06701e,[0x834a8ac43560,0x8c495430216d,0x832ad2c0354f,0x1a549020189ec,0x8c4a8a303568],[0xa8731ea219a958c4101d7fc0950,0x10d7316f19142394c10246b410a4,0x10d7316f315492040311c7182910]),
(0x1506404de00a80d8600f3e1cc00,[0x831300a095cd,0x41230aa68d60,0x640b40c2a8c2,0x6413405628e1,0x640a8cc2b5c2,0x83129a5600e1],[]),
(0x156044318c099b870300618331e,[0x224b4cf41407,0xe86904960403,0x1076b020209c3,0xe84b48312981],[]),
(0x1411cc010d06a186d8b801000f8,[0x226a5075006c,0x22629c64806d,0x4150da9330e0],[]),
(0x461cc0d3038805044a829450f8,[0x221b1676a500,0x225a86901da8,0x69008ab0bced],[]),
(0xa30e604031307101422a8552c6,[0x14413c280192e,0x416b14859880,0x2a4192d100e4,0x1012092c301aa],[0x2c1396f499a4414ea00c7c4002d]),
(0xcc058300c311b21402c99800de,[0x4159ccf6a9c0,0x1ea0102628963,0x223216a73da0],[]),
(0x140c44193015047106382bf0409,[0x1a32882c20126,0x1a3124ac0102f,0x4363569201e5,0x6c6882928164,0x12b79c6140182],[0x10a4b4ec1bd6e214410192681308]),
(0x1403c4613015044718232fd9020,[0x1a51106c30121,0x412986d23140,0x226b143201c5,0x183280225b5c9],[]),
(0xc224c0c06388016c8242f1e020,[0x227a4ca201a5,0x412bc6a200c9,0x224bdaa200c5,0x2253da628c09,0x16049d456bc68,0x41518af6a403,0x41534a91bc06],[]),
(0x140e440d30150439032c3f7c000,[0x1a4118a30b140,0x4163464480c5,0x223356f18124,0x2d208ac18126],[]),
(0x1418443120d41c610c3379f8000,[0x413388028d6a,0x6433440285ec,0x22299ca22003,0x64309802b561,0x1eb0242340887,0x83301ac09522],[0x1cd43cea4ad8520c410181f001b0]),
(0xa706c80070666185083201cc1e,[0xa4184d20583,0x85182d18964,0xa073d6218584,0x1404348610d21,0x1005348608ce2,0xa07b923110e1,0x1407a42c189a4,0x833a5062b940,0x415b40c71548,0x85b8c713481,0x83498075150f,0x4162d4d03d05],[0x1270b16f438c300945234d440285,0x1ca60d215a04d01ccf2157b82085,0x14e624681056d01ccf2157b84205]),
(0xa706c8001c61e06449808c50f8,[0xca0248d0a182,0x10071c8b114c1,0x850218a73dab,0xa7a48c094c2,0x669d495b048,0x1403208d130a1,0x80429c56ade6,0x853446204e5,0x223a5061814e,0x22481e331dca],[0x1272a0cf63963129a1010d6402a3,0x1062b16979dc468460508d3002a9,0x1ee6b16a4a0e62906208186012a1,0xcd7a504728ab61c23100f6c12a8,0x1ee6b16a4a0e6290620818642089,0x1cf6ad883a926290620818644209])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_22 : OK 15 L16 (d15_1_22.map (fun x => x.1)) := bat_ok (by decide) d15_1_22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_23 : List (ℕ × List ℕ × List ℕ) := [
(0x678f0f33181c660c3c6180000,[0x83120c009587,0x22524cd39408,0xa6201cc08de2],[]),
(0x140e440d28150439032c3f7c000,[0x2263569281e4,0xad100640b149,0x22031eb2992d,0x6402845305ae,0x4c2a40169163,0x1a22a401611e3,0x83134c060545,0x22481855b48f],[]),
(0xa606c0002c61e1654a02941ee0,[0x4148c8f029c7,0x417b9441a500,0xf6254429843,0xa302d2c3bdae],[0x12f5a18e3a8626840629078c0509,0x12f5a18770d4d104062907700681,0x1065b9893b5e11a8440158040c05,0x428dec3892a32c286b877c0e01,0x40684e8628665948f4b97341301,0x12f5a08e3a8626840533078c4601,0x68534c51316e3a5e10116646014]),
(0xa606c0003862e1a50a02141b81,[0x144788230250c,0x831392f02828,0x1e450823481cc],[]),
(0xa606c0003c61e1e50a02941ec0,[0x43225c103cea,0x447b9411a500,0x222206e53ce0,0x4148de43a9c0,0x6f229c260409,0x8f1a5c25040c,0x830bd4973002],[]),
(0xa606c0003c63e1650a42140fc0,[0x8250468781c9,0x4373d0121d40,0x68708c408147],[]),
(0xa606c1002c61e1650a02941ee0,[0x1e91b04a28480,0x12a1b02f68880,0x14f4b004188c1,0x41490e050dcf,0x144788c00b109,0x2221de972868],[0x1ee6b16a4a0e6290620818680605,0x1482b16f4b8e6690620818684405,0x10953d82591a53b8c100d19c4b04]),
(0x120c620090ca2247388071c10e6,[0x2233dc9610e0,0x223bdc9400ca,0x41339ea230e9,0x2271cc9511e0,0x4163c8650128],[]),
(0x1206e200984912a11c813857085,[0x27030ca2b903,0x18008d0b2a9a4,0xb0988e40c4a,0x7605e81a8c5,0xe094c722923],[]),
(0x120362049a0b42b115803c35809,[0x1242b9e7180c2,0xa34882d2018e,0xef31029400aa,0x18d0806b2a04f,0xef30121220aa,0x1ac094037ac48],[0x1ee6b16a4a0e62906208186c0125,0x148624ad5b84103ce61915544151,0x223994b2a1ac48c8e78186c4818,0x1a71286943885799600b15545111]),
(0x120e6200940b02870f901e67c00,[0x222258d701e3,0x2228cee2012c],[]),
(0x100de401211604471423373e020,[0x222b1c3200cd,0x8d0052551d82,0x22614c3201cd,0xa4030eb6b922,0x850242d58987,0x41698ac0106a],[0x1092196a61dae1bca20817bc0889,0x1092196a601ae1bca111d7bc1091]),
(0x1202e2009a0b42b115803c35809,[0x12513dc400ced,0x12571c4400de1,0x12523c623b9a0,0x1251848e688e0],[0x434142b019c77912c53575c0851,0x1ee6b16a4a0e62906208187010c1,0x14c71d61799050248313573c1121,0x434142b019c77912c53573c4850,0x223994b2a1ac48c8e78187050c0,0x14c71d61799050248313575c5120]),
(0x1203e2009a0b22b11380361cd20,[0x414b4851b980,0x124714c7081e2,0x2270ca9591a0,0x8071547119e1],[0x1e6195ac0a488708075a98540a09,0x10d638a313d644994101d24c10c4,0xcc3b9e56a8885892100d77c1144,0x223994b2a1ac48c0473d86c2209]),
(0x1203e2009a0962b11380363cd00,[0x8e48ce610141,0x224b9a320165,0x2270ca9591a0,0x222b5c961060,0x897040339845,0x1c4014c70a922,0x8929c2e3080f],[0x10c11969228ed70de10146bc1124,0x434142b019c7791a962973c4209]),
(0x12076200980b02a10e802a6da01,[0x1a412d2360028,0x45b9a30b126,0x16460823435c0],[]),
(0x1203e200930b42b113803e1dc00,[0x8929c43005cf,0x227156320189,0x1c32802222567,0x4128c0c73569,0x412806e69169,0x654802271187,0x2203469590ac],[0x1636092d399c54288103d2300854]),
(0x1203e2008b0b42b113803e3cc00,[0x8e48ce610145,0xa248da12018e,0x6e018295888a],[0x623b14b6a48f720a10193c8008b,0x223994b2a1ac48c0473d8704209]),
(0x1203e2009b0b42b11384361cd00,[0x1c419c40304aa,0xca1a0875b9e0,0x1c419c453052a,0x8e38ca152446,0x1c4488c009c65,0x412b5c961160,0x352c8e41c4c,0xe4718a9181ea,0xe653dc400d28,0x2270ca45a580],[0xad7216723d8a488c100d1bc0a0c,0x1ac43d6a11dc00a4a321951c202d,0xc86292f72ca41b44101d43820d0,0x1a712869438857998b005554220d]),
(0x1205e200980922a11388263ed20,[0x416906b601c5,0x41235cb2806c,0x8c6950012ce1,0x416a4851b1c0,0x22239ab2b060],[0x18e7904b0b4e8280665247c44a01]),
(0x1205e210980b02a10b84265de20,[0x226148d1ad20,0x1a2610a158d20,0x1a2614811ad20,0x1a20956c01069,0x18b00503129a4],[]),
(0x1205e200980942a113042e5de20,[0x221b5c55812c,0x2268c8b281cc,0x222b5c960083,0x1836ade011541,0x221b5cb2808c,0x416a465031c4,0x1832b4ef12801],[0x1ee6b0e520d46104085a47a008c1]),
(0x1205e200990942a113042e5ce20,[0x1c01982b50887,0x6061c45785ca,0xb2354809982,0x412b4091b88c,0x1801bc25389aa,0x41039a42a563,0xe194c70a922,0x410148d1ad2c,0x226aca4625c0],[0x14341cc103922695ec5917bc0849,0xa44b0ef1a0cb6b9410090000e04,0x1ee6b16a4a0e629062081878400d]),
(0x1205e200990942a913802e5ce20,[0x69714c7081e2,0x414b9a428163,0x222b5c960c80,0x1c3014c712921,0xef1b0c02a50a,0xa31d681918e],[0x1ee6b16a4a0e6290620818740a05,0x1ee6b16a4a0e62906208187c2205])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_23 : OK 15 L16 (d15_1_23.map (fun x => x.1)) := bat_ok (by decide) d15_1_23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_24 : List (ℕ × List ℕ × List ℕ) := [
(0x100fe40130168439032c1f64c00,[0x2228d2d70184,0x417156720123,0x83694ca101c1],[]),
(0x1205c210980962a11380267cf00,[0x1641a04d50406,0x41239ab00d89,0x415b9a400d2c,0x645a02d50806,0x226b08b28dc0],[]),
(0x100fe40134168459032c1f64c00,[0x4129c8e58c09,0x222912019dae,0xa20ac8e38c09,0x412ac8e48c07],[]),
(0x1fa60d60e38418733ce060000,[0x643344070585,0x4132c8028d07,0x22190a662c08,0x83095023300d,0x41314643810b],[0xec4a96d7a0c5204031387940330]),
(0x1203e200990942a11384265ce20,[0xe19c4550526,0x1801850b2a9a2,0xb70c8a11901,0x45b4c8129e1,0x37154709982],[0x146680623a5c143cac5917bc0185]),
(0x1207e200990942a11384265cf00,[0x1632284e30408,0x415b5c460d20,0x22239a9580a3,0x14331d6871180,0x16470d4610101],[0x1ee6b16a4a0e6290620818802045]),
(0x1207e200990942a113042e5ce00,[0x1c3580ca090e2,0x41239a9180ab,0x16418022339aa,0x411948e62d20,0x1c32002232caa],[0x1ee6b16a4a0e629062081878400d,0x1e42b06a49d066b9620818786401]),
(0x1205e210980b00a9138c265fc00,[0x1ac220a3585e0,0x226156d19120,0x4d0ac6401589,0x8c5a02d0086a,0x1a262ca100d24],[]),
(0x120762009a0b02a116882a2da09,[0x180591a350448,0x272563391a5,0x15a9ac70de6,0xe1a4820ace5,0x1a00bd6c28d09,0x1805b548191e2,0x1805a02d20de2,0x2191ac7150b,0x16020d4e1182c,0xb60823435c4],[0x10e601674b544794c208c7dc01a4,0x1ab315030314413dc7484dcc05a0,0x1261940c0bc88588ee6a98500a18,0x1004b9a53916f628620995bc0e01,0x2652407235881ac4f7157c01182,0xea700cd0946b1308f4258681421,0x27699e34b1cb508802a180414a0,0x1ee6b16a4a0e6290620818842211,0x1a122d0761869539e028916c2405,0x1263b5847216f51461100f04402c,0x1263b5857216f51040184e64480c]),
(0x120762009a090aa116882c2da09,[0x1c0391223146a,0xb6206d2082a,0x207b4c84a965,0xc2204b50da7,0xca4100b785c7,0xb2186e50828,0x6539e15a124,0xe0710a23258a],[0xa67a54d10d67605040398500a14,0x1a6424a221d401b9eb604e841122,0x1092186b530ed73c410157bc1128,0x14341cc1039226958b23d7bc1188,0xa872c8c10d2f384ca034d501422,0x1ee6b16a4a0e6290620818882211,0xc72292d7316540c4103d8682250,0x4553d677192c6a0830056ec2405,0x1ee6b16a4a0e62906208188c4211]),
(0x1205e2009a0b22a10788261cd20,[0x1c0214c70a922,0x604b9a238566,0x1602184e50468,0x472cea09502,0x52382253127,0xc5b548111e1,0x410258d72ca3],[0x820b1a552dc7780c81a4d4000c5,0x1261940c0bc885894773585000c9,0x1037292d31d8b23ca20817bc0189,0x18e5a82343c454b4073113180921,0x1034b5857116f3a8410191002424]),
(0x1205e200930b00a9138c261de00,[0x60710a250587,0x1602202c509a6,0x45b8ca120e1,0x1c019c2550924,0x180589440a06d,0x36154f0a0e2],[0x109219eb5300d70ca111d7bc1049]),
(0x1205e2009b0b00a9130c2e1ce00,[0x146220675b9e0,0x1c321c20308aa,0x416340520d2b,0xc5b548091e2,0x222b12d1b960,0x410148e4ac6d,0x22031c55a464],[0x1ea41c890b0a66b963100bac0a0c,0x181425c3009e55b5473113181025,0x14341ca103882699eb6257bc1049,0x1c820de511da65258102c9e82520]),
(0x1205e200990b42a90b802e1ce20,[0x692b9e7100c1,0x22710a958da0,0xa3039ea130e1,0x657094049d81,0x414b46503984,0x412258d72ca3],[0xe24b4862a1eb6394100d0882154]),
(0x120762049a0b02a116882c2da09,[0x18b0354811023,0x206bd6c28d49,0xe072546291e2,0x18b0102813543,0x207b54849965,0x146021c40acef,0x1804348b0a84f,0x1ac0044379568,0x1a1601e558d28,0xca400870bdcb],[0x1ee6b16a4a0e6290620818900125,0x1471112663c655850d03877001c2,0x10959d4d218401b8ac7854cc0425,0x1a8188040a9e54ad877195d00521,0x187011a54ac23439467893540e05,0x18e6996f29c03220225250280e81,0x1ca2a06230187225eb6854341182,0xc723d254316d70c410298682211,0x1e620daa124a8704eb03173c2214,0x4553d677192c6a0830056c42405,0x1ee6b16a4a0e628c410118804850]),
(0x1205c210980b62a10f80261cf00,[0x22239ab00d89,0x226918b481c3,0x226a56428dc0,0x225b9a400d2c,0x60234c80ade2],[]),
(0x1205e2109a0b00a9138c261de00,[0x4162cad00d24,0x226ac6c49480,0x2228dc06a48c,0x6c03c45405aa,0x1ac1802279568,0x183020ad505e4,0x1440198838d6e],[0xad60ccf72c074a0811294b0004d,0x10d6194f72c25480e219161c0055,0x1471112663c65584086b876c01c1,0x1c941d8512da623d4100d23005a0,0x1c820de511da6525610309e81580]),
(0x123866009300791eb333801b300,[0x2243ccd19404,0x1011348f28d26,0x2813ccd21583,0x8378022521c9,0xc5034eb0b982,0x22414836bdc6,0x8303cea0b922,0xc56a16c100e1,0x480b48f28c06,0x7728cb19584],[0x1ee6b16a4a0e3104062918a81601,0x1ae7a54b620e100c462918a84601,0x14e5bd846a4c100c474146a85201,0x16e5348c7a4c3104074146a85401,0x1e17358b52507314831018d05980]),
(0x12706400a600d83663470ec5020,[0xe32024588a7,0x4103ced21865,0x606bd6c11d41,0x63b58b0a122,0x221b5c0794c7,0x2200cce790ed,0x221b9e53b480,0x1c0410e62ac4a,0x732c4e4046c],[0x1402844b7a12331c8e6b16740129,0x1c828d84585a9328023bcd500151,0x1261940c788ee411a152d8500511,0x1ee6b16a4a0e6290620818941091,0x1ae43ce560cca104045a58741121,0xec728a4321e36ac410257601128,0x10e53d896acc520c4101d8002444,0x1ee6b16a4a0e62906208189840c1]),
(0x12466400a4c318a66c5cc00401e,[0x1c54088008cea,0x10072c4a20523,0x412b9e7400ca,0xc071c8312da1,0x417a80939905],[0xcf5b588225c21840a29d7882421])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_24 : OK 15 L16 (d15_1_24.map (fun x => x.1)) := bat_ok (by decide) d15_1_24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_25 : List (ℕ × List ℕ × List ℕ) := [
(0x120e6400a0c299c66cec200401e,[0xc74088e08c0f,0x833b50603985,0x2241d4e780a6,0x643c8c10da7,0x10e3002219d44],[0xa66250d79c831394102d84c2284]),
(0x12706410a600d83663630ec5020,[0x2203ced29864,0xe410e62ac4a,0x6d03d6c11d21,0x85398b2a4c4,0x42b82243cca,0x18b024ed4186a,0x63b8224348b,0x1e30354911581,0x149030af59068,0x37b54c12561],[0x103691273314e589e101556c0057,0x1cd795061052c3ac032297440129,0x1ee6b16a4a0e62906208189c0245,0x169419aa3b8442b1e100d4c80254,0x187795444180e6ad231057700255,0x1ae7a54b620a43986208189c0415,0x10959d4d338ac111e100d4c80454,0x1e76208a299ab039231057700455,0x1ee6b16a4a0e6290620818a00515,0x1ee6b16a4a0e6290620818ac0605,0x1ee6b16a4a0e6290620818b00615,0x1ae7a54b620a4398620818b00645,0x6663c8d2a84871d610253440654,0x10d715477b064309610250080714,0x1ed708c8284eb4b0032297440829,0x1ae7a54b620a4398620818a00a45,0x1cd43cea2b0c2191610250080e44,0x1ee6b16a4a0e6290610098bc10d0,0x1ae43ce560cca104045a587c1121,0x85418ee6a96f488610314d41128,0x14912d03214ec6b9e10196d81190,0x1a03a1620b9e3214cc5250141445,0x1c61016c19de84954d09154c1505,0x10e53d896aca6208e100d7f41828,0x1a03ad020b9e3214cc5250241845,0x14e4352c7ac833144101d7e82214,0x83698eb43822780ac5250d82215,0x1af31dc01150b629232050842241,0x1ee6b16a4a0c71040520d8c42245,0xa459cce534684898103d4d42254,0xcf6880e3958a42d232050842411,0x1ae7a54b6204131c0520d8c42415,0x10e53d896acc520c4101d7e82444,0x1a322167339e0088ac5250d82445,0x1642a9c63b5221a18103d4d42454,0x6a5b449620e6790ae0057b82601,0x16930d0c0bc4a291a7038d442605,0x16f69105329221b98101cd6c2614,0x1af598a82286e4898101cd6c2644,0x1ae7a54b620a4398610098bc40d0,0xe0684485b88578ccc5250244115,0x14e4352c7ac82298e100d7f44128,0xe06844b4388578ccc5250144215,0x10e6b0a778c41328045a587c4809,0x105235c7329225bc610314d44828,0x4951068595ae3b1e10196d848c0,0x4670d8b01d257a14d09154c4a05,0xc872d2f63464508a101d7ec5108,0x1c8331e95b542190a101d7ec5820]),
(0x12706404a600f03c66660ac4409,[0x1c8010e62ac4a,0x43010e62b5cf,0xd38443619eb,0x1e028d21129a4,0x149030af4102b,0x16c024ed51828,0x163ced52c69,0x14b4af5a86c,0xe6009686b1c3,0x42a06253cc9],[0x1ee6b16a4a0e6290620818a40055,0x6288281b08d79d6a724f4c019a,0x1cf4b0e302cc8515a410569001a8,0x1cb10ce16bcc8514044b14ac01aa,0xcb2a92071de110dac2218480245,0x1691a9842b402419c77850b40251,0xab3380951c43785ac2218480415,0x695948c53506009c77850b40451,0x1ee6b16a4a0e6290620818b405a8,0x1842bd6638d0e6a4025051f80605,0x8e6b00f284695a0c75090ec0788,0x18e6996f3a022180a95110280790,0x12f7006762d45321a410569008a8,0x4b734271bd45320044b14ac08aa,0xa600d01131e72356a724f4c08e2,0x1ee6b16a4a0e6290401858ac0982,0x1ee6b16a4a0e6290620818b8098a,0x1ae7a54b620a4398620818b809a2,0x1495b1af185073140e1107d009a8,0x1ae7a54b620a4398620818b40aa8,0x18e6a96f3808540c22324f540b88,0x1ae61deb5010321422324f540da0,0x1ae215e0605681a4c75090ec0ea0,0x1ae61deb32060088a95110280ec0,0x1c7011a11198a42c6f494fc41092,0x1c409da21b1050196f4a8e1010d2,0x1ee6b16a4a0e6290620818c81122,0x18a02ce21b8c14bd056917a01128,0x16932983781a443822394fc41190,0x1ee6b16a4a0e6290620818cc1192,0x12a2a1663bc64101cd6056cc1428,0xe40a5c21b5450216f61947414d0,0x1691a9842b422401c77991541508,0xc96150b785a703843228e101590,0x12a2a1663bc64101cd6056d01828,0x1af129c14ac064158438ce3c20d2,0x1af31dc11810b628a4488f842244,0x72082872da61bd8a49502422a8,0x1af11dc832c032158a4850d022d0,0xcf68c2e3818a42ca4488f842414,0x870390112c6f6998a49502424a8,0x4f6990e3ac8500d8a4850d024d0,0xa231d034856f7340a6117102604,0x1c86156753c836984102551c2688,0x61388542cea785ac48d38c2690,0x188728eb2bda620c4102551c26a0,0x46020a472de13a9ac48d38c26c0,0x77082d2190b6286f494fc440c2,0x2470c4d3b0064156f4a8e1040d2,0xaa49ccb43c40191cd6056d04128,0xaa49ccb43c40191cd6056cc4228,0x2438c4e4b4085156f61947442d0,0x1ae7a54b620a4398620818c8480a,0xa60c475b92f305056917a04828,0xc95bc6c5010e69022394fc448c0,0x1ae7a54b620a4398620818cc48c2,0x695948c53500089c77991544a20,0x18933d682840e69c43228e104ac0,0x14e03523218477aca86051ec5108,0xe51069699eb11ca86051ec5820]),
(0x12706410a0c0d83654783019c20,[0x148024cb13981,0x10b61d46481c3,0x227a86921500,0x343049385eb,0xa43049585e6,0x225380443ca9,0x73350b23865,0x10b031c619d49],[0x1ee6b16a4a0e6290620818c00055,0x1ee6b16a4a0e6290620818c400c5,0xa861cc4709ea6a56100d81000d4,0xc91008d38dec2a1c152d7380849,0x123410ac6a96f708c101d1000a28,0x1af31dc0115681902c52508420c1,0x16f3110c6a545708e100d7884a08]),
(0x1211e4108e06c128c3a301200f8,[0x6714282086a,0x1603308a13921,0x22019ac70d68,0x226a00762dc3,0x74348f09522,0x220218d72c67,0x1003bc2d20865,0x6063c2d4890a,0x2202167335c3],[0x16d33125429ee20c4101d70000b4,0x10430569280437b1477357540115,0x10430569280437b1477357380151,0x1037292d018af62c8111d7bc2105,0x866a0ee50de51040b6257bc6801]),
(0x1216604088c61926ccbc018001e,[0x1003b42f208a3,0xc02a0411a9c4,0xe04388313561,0x1c032c2a20923,0xa04182223d43],[]),
(0x4e194cc0fc1e198cf0c6180000,[0x414ad0c31c05,0x222190029d23,0xc50a48250c0b,0x107089891b404,0x2229d6921983,0x22499005b085],[0x16c6b9ea49cc5204031218d00d03]),
(0x1216604088c619a6dcbc010001e,[0xe82b44f18404,0x22439e731520,0x64298e8635c0,0x223bdc928148,0xa83b44f18404,0x64419a501d8e],[]),
(0x4c1918c1bc363191f60a004000,[0x43218a1424e0,0xa2011811ad27],[]),
(0x120c62009189328d1880a3061a9,[0x4333dc9400ea,0x2a03dc63ac6c,0x6f118e94002a,0x43539e602127],[]),
(0x120c62009189328b1880a3061a9,[0x4a339e35a0e0,0x667844a4a1c0,0x1e3518e110128,0x2f018ea6b069,0x623254f020ee,0x14311ccf72020],[]),
(0x120c621090c91a871884b1050f8,[0x4a79cc11a1c0,0x223292e400ef,0x1ea10c0839981,0x413a54f00cce,0x1434302f588e0,0x6f4302a688e0],[0x511c61224c86394f5b54100095])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_25 : OK 15 L16 (d15_1_25.map (fun x => x.1)) := bat_ok (by decide) d15_1_25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_26 : List (ℕ × List ℕ × List ℕ) := [
(0x12186220918a328d2881e041789,[0x2a02cee60ca8,0x2a00cae42cef,0x207a9ac1a0a7,0x1e0190284a9a2,0x1e3100ea22029,0x1ac59020415e6,0x18d59028315e0,0x16c6950130144,0x772543285e6,0xe072922299e1,0x4301c8f5212e,0x16c03541320a4,0xc02a58d72c87],[0x1ee6b16a4a083104e601586c0682,0x1ee6b16a4a0e6290620818d41051,0x93adac509e1198a823974c2602,0x664948a400e16b9eb6090144245,0xe04844a435ee28ccb6111804251,0xa25bc0c3902e1a1a95190e44a11,0xef2358352c08499c111576c4a41,0x26514881bced031c95890604a81,0x83018e14b9ec6a0aa12d8b05041,0x1053994c1ad2d73c410116785101,0x1ee6b16a2a48730c410218c05140]),
(0x12186220918a328b2880e041789,[0x1e1020e36254d,0x120395e130dae,0x6203dc722548,0x2051d0f73065,0x6201c8f5212e,0xee4806209945,0x62780e9511c8,0x1e300449410ea],[0x16f235420958849c033387dc0864,0x1872a1405bda1324831397544848,0xc7191000ac4c6bdc5524e844a20,0x1c8495a03094178c8b3b18905101,0x1053994c1ad2d73c410116805108]),
(0x12186220918a328b2880e241b89,[0xe90b9e330045,0x1c70a54330045,0x437a547221c0,0x1c748ca111940,0x2770c0a495e6,0x6f11c0a22029,0x6f1254740024],[0x2419d86428a2725eb68141c00e4,0xa67ad400904748d8e4355240825,0x342dea49447305cd6116202128,0x1ee6b16a4a0e6290620818ec4848,0xa673540610e110d0b4bd6dc5101]),
(0x12186220918a2a8d2880e041789,[0x141039e32a0eb,0x1e2010e362928,0xe900cae79822,0x1e200d883a889,0xe970443299e0,0xee0254111466,0x9119e470da7,0x607a541221c2,0x1c70146a30829,0xe5144708ccb,0x1c70254110ca6],[0x1ae215e30314b320e1124f040192,0xb428ae6bce13248313175c0a50,0x171c891950652d8d788d40240c,0x4b71583324ea7900d4052682424,0x146188e40b12d73d602a12e82488,0xc91b16d43d4e0888029d8044a10,0x1ee6b16a4a0e6290620818d85101,0xc44152b0044f628ee68d7545840]),
(0x1218621090ca1a872884e041ee0,[0x417a54720dc0,0x6853d6c101a1,0x687a9ac08162,0x6a4304f2840b,0x227a927181c8,0x22381e34a90e],[0x342dea494473048e6b16200489,0x1874154e6bd64324610097744260,0x105399424ac6e6b1e10116685044]),
(0x1218603090ca1a8f2c80e840ec0,[0x644bccd08182,0x227a547201c3,0x4179c09511c3,0x22481e438d0e,0x223a12f70c8a,0x413bdca48103],[0x1c72150c1246f5b5410196844844]),
(0x1212622090ca1a872884e060fc0,[0x644016d130c1,0x6822c206894c,0x220254e20cef,0x1401b98b120a1,0xf209880b549,0x18b1b540320a4,0x22780e9411ca,0x22539e03a123,0x1ac200cb78ca8,0x4140de47240a,0x807a58d120c1],[0x1ee6b16a4a0e6290620818dc002d,0x10a3a46b600ad0984f238de400e1,0x6462d0e79ca9534c20818940449,0x63a5032894f5902e6b15680861,0x1cf42d8321ca9519a20818941045,0x1cd52de3324e42a0410318084a80]),
(0x121a622090c83a872c80e060ec0,[0x830256d120c1,0x120338832b447,0x44b44f30503,0x8d0190c1bd69,0x44bccd08d82,0x37256611481],[0x148624ad5b9e730c4101156c010f,0xb428ae6bce43258310576c012d,0xc5091ee6a80c1a12712cd500449,0xa66250d23cee52c4100d84c0684,0x16f2194e61c082b523105784110d,0x1cd7a18359d2629141008f2c112c,0x1ee6b16a4a0e6290620818e42405,0x1255a1ee6b0e4189410192442484,0x1874154e6bd643244100d7944160,0x1ed7312b2a144188e10192404940,0x1053994c1ad2d73c410116545108,0x16f3110c7344a29c610257885140]),
(0x1212622091ca1a872884e040fc0,[0x221a0ea039e4,0x4153dc740d20,0xa1acee608a8,0x413bc6a4b900,0x4179c09511c8,0x227a0ea201c9,0x1c038ca60a562],[0x1ee6b16a4a0e6290620818e0002d,0x1ee6b16a4a0e6290610098e80a44,0x1cf42d8321ca9519a20818941045,0x1eb708e921426501ac1a0d503081,0x144594c7439ed601231058ec3101,0x1cf02d8321ca9519a11218943201,0x95182d79d85439641897543401]),
(0x120c6080918a2acd3880f0005a9,[0x474b9e301944,0xe34844f0194e,0x1e31292741820,0xe3139e951820,0xe970c01215e2],[0xe62910c1b9495bc410354500270,0x762d062a9236848e7898702608]),
(0x12146200918a2a8d2880e041789,[0x12e00ca721822,0x250254e7aced,0x14f020e11146c,0x1c90182720ca2,0xe9039e131462,0x4303dc9410ea,0x53258d72de7,0x204b9a53bd63,0xa11d8f1a0ae,0x14013c674382c,0x4078d883a889,0xf11d8a1a0a9,0x20725653a9a3],[]),
(0x12146200918a2a8d2880e241b89,[0x2572927599e0,0xa14b5c679d60,0x12e3986008885,0xa13b80a4bd66,0xee0a54328046,0x31292e4102f],[0x4123ca3024e862d4e698f0400e1,0x1cd515e95990c00c8111c7a01405,0x4123ca3018e862d4e6a4f042190]),
(0x1214621090ca1a872884e041ee0,[0x1e3520ac101a1,0x6853d6c081a2,0x1e3429ac100a1,0x18d5a0a3201e6,0xa03a8ce1a56f,0x1e34302a68805],[0x1093154b235ee604e31003dc4254,0x88530e9135cf2986102d19c4a14]),
(0x1203e080960aa2f12380c6010f8,[0xa72254e78066,0xe54b9e419940,0xe931040785c5,0x416980960ceb],[0x89131c5418ed78d4102ca101114,0x626254f72da7310a10213c81430,0x10920dcb330af69d41008a1c2154]),
(0x120e608090c89ac73c80d88001e,[0x224b9e729940,0x83330ad3a560,0x1262b440185e4,0x413814f71909,0x2203dc831547,0x223bdca48106],[]),
(0x1216624090c91aa73c80990001e,[0x413b8a903cca,0xa03bc6c091a9,0x224b9e731540],[]),
(0x1019cc01233980068f4ce01b300,[0x227010433065,0x64720eb601e2,0x83620ef0816e,0x6442d8e788e0],[0x1aa5a50f638c31040521d2a82a80]),
(0x181c2500e0103eb020278f001f8,[0x616ace2301ee,0x430bccb53407,0x6172d42301ed,0x8542980498ee,0xc07116d40985],[]),
(0x18c021828260b70060151caba01,[0x62590ae7b540,0x6572962035e1,0x1c312d4468025,0x1632882f6808e,0x440296f71c69,0x1e40044b51c6c,0x17a965619c4],[]),
(0x18c0219282209f006417169ae20,[0x222bdcb1b480,0x225b9e568d40,0x22590ae0354f,0x222ad4f1808d,0xa06a04e18546],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_26 : OK 15 L16 (d15_1_26.map (fun x => x.1)) := bat_ok (by decide) d15_1_26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_27 : List (ℕ × List ℕ × List ℕ) := [
(0x1c0188b04b260259c0035ee40c0,[0x415316d181c4,0x18432923100a1,0x64614ca485e0,0x64331e9500a2,0x2269d805a8ce],[0x1e7439864b56a20c410157e40aa0]),
(0x1e000458235301c096e000aba01,[0x816392b00d48],[]),
(0x1e02044c22d301c093e008bae20,[0x415948c02503,0x16c4948268023,0x412a16c0248f,0x414948f5810c],[]),
(0x79833f33181e06f0f00003300,[0x22400a619da4,0x6400568130ea,0x1075988128c4c,0x2221d23428a0],[0x1cc68c4942d473148103d85c50c0]),
(0x1e00045c22d3219093e0089ae20,[0x224b1e500d0b,0x412a12c02c8f,0xab1b42930980,0xa20a40c1a16f],[]),
(0x1e040458259301c096e010aba09,[0x6958825031e4,0xa34b0015bd02,0x6c5940209109,0xa313d8902c28],[]),
(0x1e040458259301c096e002aba09,[0x16c18489009a5,0x1691902c115a0,0x654bd820ad00,0x436212502de4,0x14d7016121927,0x1aa7016431d21],[]),
(0x1e040458259301c096a110aba09,[0x6c5882520109,0x164625cd10143,0x434b1e558104,0x16c20523708ad,0x14d71d6030524,0x65621220ade0,0x1ae5016139984,0x622812b4308f,0x8b4b14d181c2],[0x1ee6b16a4a0e6290620818f00605,0xeb6008d7b8254a0433298d40611,0xc879d2b538a460c410356700710,0xab4900873cc119c4d6293300930,0x1ee6b16a4a0e6290620818f41031]),
(0x1e040458259301c095e010aba09,[0x12b6344408d40,0x6c5882522500,0x654b1e11010b,0x16c0b4690148e,0xa10250f5986c,0x12b20183688aa,0x1834882502d04],[]),
(0x1e04044c21d301c093e0109bf00,[0x1825946149100,0x415a403291ec,0x1220948b00d8f,0x16c090a0489a3],[]),
(0x1e040458255301c096e010aba09,[0x1895882568064,0x18b1a482281a1,0xa313d6903028,0x654882f6010b,0x12359402091ec,0x1835882520109,0x189590231140d],[]),
(0x1c18082c42e60217c0307738120,[0x413106a031e5,0x221bd8a49880],[]),
(0x1059f000c3047998b3f0001b300,[0x224188e28c0d,0xa6434070b982,0x22301c85948d,0xa6684e8031c2,0x64724ea081e2],[]),
(0x1059f000c31c1d803070181b31e,[0x22720c5501a9,0x1020994e6a405,0xc5688e8081cb,0xa6135c8584e0,0x480992e6a805,0x22321602b52e],[0x18e698a41880953ce142d2482015,0x16e6a9283988100c4c2bcd045081]),
(0x101fcc0030d87e1e303079e0000,[0x41199442a40e,0x4408cce4940a,0xc570c04089ab,0x411b9272a904],[0x14871cc103d69614831355a82053,0x1ee1ad47335810250520882820c3,0x1cf69ccb5148940c41030cf0600c]),
(0x10c3f8001e0cc0ce6760c0001f8,[0x620a4ee69808,0x620b4ec49808,0x430b98749808,0x23139a938106,0x411b8064b0e8],[]),
(0x1059e100c304789eb3738003300,[0x1020988e28c0d,0xa6135c800567,0x414188e68c05,0x101139a6200a3,0xc542c2d0098e,0x64709400a4e8],[0xa44bd863b9a100c4a5a0c541181,0x18e698a778c495040442d2582211]),
(0x1191e0403301783ecc9c469c000,[0xc20a88e48c0d,0x413248e68c0a,0x22339a920143,0x2670969229a3,0x460b9a922803,0x1493056d70182,0xc11248e50ced,0x1aa02422614cb,0x2230daa224ae,0x8370022398a8],[0x8513d6770d06635210290a02164,0xc85b1e968947704032157ec2181,0xc85b1e968947704032158002281,0x622a166711e76b1410250a02464,0x18d5994f425c728c410115082560,0xe42b5e65212e58403130b082720]),
(0x1033e200c600f93e6787c0c6000,[0x620a0ed29804,0x43094ee41804,0x620b4a839006,0x2270ca43a906,0x430b90538086,0x430b9a7280c4,0x2270d67219a5],[]),
(0x33c398219c0c00e077ffe00000,[0x430958771804,0x6209dc53100c,0x623040c21de5,0x412b8c301de4],[]),
(0x4f0419e663000ce1f070ec6000,[0x4309cac69006,0x430bced29804,0x61131e4380a6,0x23018a269187],[]),
(0x1879c310f3e000630307ff8000,[0x81199422a40c,0x640b1422a406,0x62204c54b1ca,0xc52316008de2,0x640a4c553162,0x4119cc5491ca,0x411b149291a6,0x4123143325a5],[0x1ee6b16102928398a41898f80055,0x1ee6b16312921020e62918fc0845,0x1ee6b1652292838c410199002053,0x1cf6352732d43104052207543803]),
(0x466424e433081c723c0008701e,[0x22418ad381ec,0x2233d0d49ca0,0x83538ab3a120,0x54bc6b09142,0xe040ccc209ca,0x413212c6bca0,0x64029872a1cb],[0x16a40883024262b5c763d6c40095,0x16a40883024262b5c763d6ec0115,0x18f6b8e62906102d024a91600905]),
(0x41e413e4c32011f834ce000cc0,[0x643a84d28406,0x4143c8d00ce9,0x22220ed181ec,0x64608a0418e1,0x83384c51298d,0x64380222b50a,0x28131a378089],[0x1ee6b16a4a0e3118a10119043084]),
(0x33c39801fccc00e0767ce00000,[0x4119187700c5,0x623840c299e4,0xa43204150dcb,0x8502867404cb],[]),
(0xfc419ce603fc3e60070e00000,[0x62095a751804,0x6209d453100d,0x622040a395e6],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_27 : OK 15 L16 (d15_1_27.map (fun x => x.1)) := bat_ok (by decide) d15_1_27 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_28 : List (ℕ × List ℕ × List ℕ) := [
(0xde05c0001e03980383871c1df8,[0x620a16a72407,0x620a9c849c0b,0x61125c8580ea,0x23509075a5c0],[]),
(0x67c0f330d86618f0f00000cc0,[0x480b0677100b,0x41411c03b143,0x641012a405a7],[0x18e68c4942d473040523d85c30c0]),
(0xa4664c080146660434ce00168c,[0x4d3982c02d24,0x1120ee6bd69,0x141694493a1e3],[]),
(0xa4664c080546660424ce00968d,[0x1a202ccc424e4,0x1a70308b28c46,0xe202ccc23dae,0x263d674b5c6,0x233c87635c9,0x40220cd59d2e,0x405a18d21d2e,0xe058d8d208ae,0xe033c82635c5,0x720ccd708ab,0xe063d622b5c6,0xed1182c22caa,0xd6156730869,0xd3148760869,0xd20cc7588a8,0x1a058d87408a4],[0x1ee6b16a4a0e6290620819100228,0x1ee6b16a4a0e629062081914022a,0x1ee6b16a4a0e629062081918022c,0x1cf6ad8a424e4198a20819180238,0x1ee6b16a28c46491070819140268,0x1ee6b16a28c464910708191802a8,0x1cf6ad8a19444419270819180328,0x1ee698814a0ec2ac625019100c01,0x1ee698814a0ec2ac625019140c03,0x1ee698814a0ec2ac625019180c05,0x1cf690c1424eb1b0a25019180c11,0x1ee6988128c4c4ad075019140c41,0x1ee6988128c4c4ad075019180c81,0x1cf690c11944b431275019180d01,0x1ee6b16a4a0e6290620819241054,0x1285358e208eb2bc66080f30106a,0x1ee6b16a28c46491070819241182,0xa31316a7b9a6491070819141228,0x884a9eb100ed1b026714d78144a,0x1044bd4b008ec0b466714d781862,0xa3118817b9ac4ad075019141c01,0x12852de1208ed2b066700f301c42,0xa31316a7b9a6491070819182228,0xa3118817b9ac4ad075019182c01,0x6512d8a73da4419270819184228,0x65110c173dab431275019184c01,0xa31316a7b9a6491070819246042]),
(0xa8c698000c8dcc698e006c5026,[0xa97106b081a2,0x1a8030ab39066,0xe67a90c081a2,0xea33dac10061],[0x1ee6b16a4a0e6290610099080053,0x1ee6b16a4a0e62906208190c0055,0x1ee6b16620cea2a50208190c00d1,0xc41b16f734ea2a50208190c1051,0x14c5b9e7418622902d024ee81095,0x18a5bdc8398a41882d024ee810c5,0x12852de411da560cc1038f3010d4,0x16d639e849c8331441028ef01494,0x1ab63dc941cc520c41028ef018c4,0x1cc79967521a41a4a20814681c84]),
(0xa4664c080946660404ce00968d,[0x16a0a91b14b,0x71118673dab,0x1a008d855a4e8,0x2399c462d4f,0x140125c83102f,0x150d2543dae,0xe06b08b28c46,0x1a03b06b29026,0x40519c44a0ef,0xa0b92f19448,0x1470bda510cce],[0x1ee6b16a4a0e62906208191c021c,0x1283b16a7b9a530c8110191c022c,0x1cf6ad8a424e4198a208191c0234,0x1093ad8a73da3214c110191c0238,0x1283988128c4f6396a68191c0582,0x109390c11944e5bd8a68191c0982,0x1ee69462310296216a38191c0c82,0x1cf68ca2218285a58a38191c0d02,0x18b525073102578dcd10191c10a8,0x16c5212721823715ed10191c1128,0x18b53dcd28c464910708191c1188,0x16c539ed194444192708191c11a0,0xc40a50762d4f2b86268191c2054,0xc4094627b9ac4ad0750191c2c01,0x860a1275b14e1bca268191c4054,0x8608ca273dab4312750191c4c01,0xa313dcd62d493208138191c6044,0x65139ed5b148224c138191c6050,0xa3118814a0ec7adcd50191c6401,0x65110c1424eb731ed50191c6801]),
(0xa4664c080946660414ce0132c6,[0x1c45a00309d42,0xcc4b5e1008e5,0x8b01d0e0886d,0x1c442c03128e1],[0x1ee6b16a4a0e530c81009914002b]),
(0xa4664c080946660014ce01b2c6,[0xcf6144938540,0x2012ccc23dae,0x10470c2b009aa,0x20bc8e62d46,0x8858c4e0054d,0x201218973dab,0x1267942c509a0,0x400b92f4314b,0x12663c0513541],[0xc419ca07b9aa625620a190c002b,0x1ee6b16a28c493208101d914022a,0x18b53dcd28c493208009d9141029]),
(0xa4664c080946660414cc2132c6,[0x1860a4ed100af,0x1867a4e5101a1,0x1864942f008ed,0x1e64942c008ea,0x20bc8e62d46,0x112d2c719a4,0x8b71d03089a0,0x8e58c4808147],[0x1ee6b16a4a0e629062081920002b,0x1ee6b16a28c493208101d918022a,0x1ee6b16a310292a06201d91c0268,0x61028e65b104789c56a52a00982]),
(0xa4c65808114c6c0031bc6c5026,[0x416b0ab39006,0x22698a43ac0c,0x1a20accc29c04,0x1877a426189a0,0x416accc29c04,0xa47204b505a0,0x41680c72b1eb,0x226808562dc7,0xec33c0913461],[0x1ac7250a5bca4188e1018f301053]),
(0xa4664c0809466604149e213286,[0xcc0944f68127,0xcc2a42f69c40,0xcc7a42501da2,0xcf2b14908047,0x2763d602b5c6,0x181399602b44f,0xe168186215eb,0x270308b339af,0x203bc8e32c45],[0xa83a9cf3102d6246012d39c002b,0x1283b16a28c4f3388103591c0268,0x1cf69d8b0940919148308dd80582,0x23039e562d02391464b52a00d02,0x1c87ada261009514c708d8181d00,0xca3a1cf6ac45225801858184054,0x1c10250a62cc5209e33b52744504]),
(0xa41e4c012141e6048c45018ee6,[0xa61b5ec51d20,0xcc7a46521da0,0xa678d2a381ac,0xcc2a4ef00c8d,0x33bd0e62d45,0x33a0c55b1ae,0x60395c832d4f],[0x1ee6a50732c25628041899180069,0x1ee6b16a4a0e6290620819280071,0xc728d0263d2453561038a2001d0,0x1ee6a5072ac466280320591c0261,0x1283bdcd2ac466280320591c1061,0x6831c8102c4d525857b93ac1225,0x1486acc513d2c2386101c7201234,0x1ee6b16a4a0e6290620059284805]),
(0xa4364c01214366048c15031789,[0x1aa0212209865,0x28039aa3946b,0x4302d4d2250e,0x14d0146830829,0x1438aa1b5eb,0x100538a1134e3,0x813b5ca5bc6c,0xd42ca11a982],[0x1ee6b16a4910731440184d800072,0xe830881715aa1a5eb600e64009c,0x1ee6b16a2888649d0100d92800d2,0x1ee6b16a4a0e62906208192c00e2,0x1093b9ed230235a8c500991c0262,0x1cf6a127230235a8c500991c1062,0xe830ca0711aa105eb624e3c1285,0xc229c646bdc94054c5810e81291,0x128514665b0246b9e0388f241305,0x14541923639677b441010f141311,0x86094e06396a7b5234091701811,0x1ee6b16a4a0e6290620819301904,0x1ee6b16a4a0e6290620819341c01,0x1ee6b16a4a0e6290620819381d00,0x801942231d0f62d4e6a4f042510,0xa7010c16396a7b5234091704211,0x18b53dcd4a0e6290620819304304,0x12661540120236b8e47ad8884805,0x18b53dcd4a0e6290620819346201,0x18b53dcd4a0e6290620819386300]),
(0xa41e4c012141e600cc05838fc0,[0x411b5cb49100,0x834bc20309cc,0x415b48303928,0x2272d48201a3,0x1864948f68ce0],[0x1ee6b16a4a0e62906208193c4301]),
(0xa41e4c012141e4848c05838fc0,[0x1236a986101e1,0x69535e608182,0x417288042d23,0x12663da520143,0x225010d1a56e,0x221b9aa22500,0x225392343480],[]),
(0xa8c698001c8fcce98e00ec6000,[0x22181c43a4a6,0x430a8a939006,0xe67a90c081a2,0x854b80b1b501],[0x1cc79967521a41a441015468002f])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_28 : OK 15 L16 (d15_1_28.map (fun x => x.1)) := bat_ok (by decide) d15_1_28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_29 : List (ℕ × List ℕ × List ℕ) := [
(0xa4364c012142e6048c15031b89,[0x14101468339af,0x2802d4d3946e,0x1aa00ca149902,0x620296e4910d,0xc57a42a381ac,0x16956850ce6,0x1401852d408ce,0x14d0146848826,0xa069901628e9],[0x891bdcd51d0562c41018da81029,0x1ee6b16a4a0e6290620819401225,0x14541923639677b441010f4c1231,0x12830ca013c2a7348c59ce381285,0x823a4a66bdc34054c5810881291,0x16c68126438af3902250d4b01890,0xe66a88b1b1097b8410157c81c10,0x1ee6b16a4a0e6290620819444304,0x1ee6b16a4a0e6290620819486201,0xa81bdcd4ace66284101193c6208,0x1ee6b16a4a0e62906208194c6300]),
(0xa8668c010c27ce68cf00603300,[0x223814623ca3,0x413bc8e30c05,0xc57a90c081a7,0x647250b11da0,0xe20b8cf21403,0x834b9ab10101],[]),
(0xa4364c012142e6248c05031b89,[0x1aa4844328106,0x2a2a50d3006f,0x2a025037b9a6,0xc54b02f028ed,0x1e64948c080ea,0xa60bda93a980,0xa67b0293a9a0,0x1414946d3010f],[0x16c6852a0390f29c4321961c1890,0x1ee6b16a4a0e6290620819544302]),
(0xa4c65800194c6c00686c0c45a9,[0x1e76180918542,0x1aa014e941824,0x12d500e121586,0x1e73246c0082a,0x1873246f0082d],[0x1ee6b16a4a0e62906208195000c5,0x14b498e57a04120dcd030a781245,0x14c59d06714627900d0a4eec1285,0xe8308817146a7ada0624e801291,0x128514665b1a4780223b8f2412c1,0x10950ca639162635c17811e01311,0x1ca6a1677b04120cc5024aa81341]),
(0xa70640c06170606189806dd026,[0x14d3250710061,0x1aa4986710101,0x417b149281a4,0x4163da928144,0x16870cc0291a7,0x1c801cab51066,0x16801cae69066,0x10b700e6291a3],[0x1ee6b16a4a0e62906208195c0291,0x18b53dcd4a0e62906208195c1091]),
(0xa46658000d466c00383a0670de,[0xad4806462967,0xef33149080a2,0x642b9aa5a500,0x646a0aa5a5c0,0x12a694c700de4,0x125535e718184,0xa969c0a611e3,0x64520ad72560,0x1aa490c019d05,0x145491e301dcd],[0x1ee6b16a4a0e6290620819580045,0x1ee6b16a4a0c7014831059500055,0x1ee6b16a4a0e6290620819600105,0xe8308817146a03d6d4b0e500125,0xe8308817154303d6d4b0e400145,0xe8308810306a5bca96b8ee00185,0x1ee69d004accc514831059500245,0xe83298b010620bca96b8ee00505,0xe8328a0710620bd6d4b0e500905,0xe803dcd4accc514831059501045,0x1ee6b16a4a0e628c820059601215,0x14b498e57a0831040d730a7c1251,0xe4620ab4b5c650c4103c6c41350,0x14c59d06010620bca96b8ee02105,0x14501d06710620bd6d4b0e504105]),
(0xa4c65800194c6c0068682c45a9,[0x1e73246c0082a,0x1873246f68820,0x18779829101a3,0x14d494c438101,0xef6240130d42,0x1a95182728184,0x14d4900538506],[0xe830881715435bda9030e640152,0x1ee6b16a4a0e629062081968082a,0x27025ea4144d3106e62c8f40d02,0x18b53dcd4a0e629062081968402a,0x12f504e04144d3106e62c8f46102]),
(0xa4c65800194c6c00586c0c45a9,[0x1e76244608d40,0x1e73246c0082a,0x1873246f68820,0x168700a110da4,0x10b7102010da5,0x401b8cf4314b,0x31310b3b826],[0x1ee6b16a4a0e62906208196400c5,0x1ee69d004ad86290620a995000c6,0xc40316a2b9e91a0223b592002c2,0x61028e67888b731a54252a4082a,0x14e7b52b320ac20c4101d39c10c1,0x14e7b52b320ac20c4101d39812c0,0x148391ed72563314410309f01c20,0x16f7104130ca93b5406212f42111,0x1ee6b16a4a0e62906208196c4111,0x1cf0258b428e6290620b51906101,0x1074b56c7b84120cc5028be86300]),
(0xa41e58006141ec014988819cf8,[0xc763da920145,0xef6248601543,0x1e7324ac51060,0x1e7300ac2246a,0x416a96040dc9,0xec79860215a9,0x4168d004a9cb,0x80299c862d47,0xa022cec4186e],[0xc403dcd2ad2c1054341d9200055,0x1ee6b16a4a0412140730d95c0071,0xc40316a2b92f089a341d9200249,0x1ee685004ac4c2914730d95c0849,0x1483952273d66191a10309f418a0,0x148399ed7256520c410309f41c20,0x1ee685004ac4c2914719995c4031,0x1ee6b16a4a0412140719995c4809,0x10748dc27ac8d29981028bf86104,0x1074b56c7b88331441028bf86300]),
(0xa4c658001948ec00686c0c45a9,[0x2a014e943dae,0x8d014c94314b,0x10e5940408943,0x10b7140110da4,0x1a95180728584,0x1aa4902501d06,0xa484857b5c7,0x1a0495840996a],[0x1ee6b16a4a0e62906200596800aa,0x18b53dcd4a0c72804320596800c5,0x61028e67888b731a54a12a4022a,0x1ee685004ad82398a41a995c02c2,0x14730c2078964724ad6212a41045,0x2803dcd4ac4c38c8532995c10a4,0x161028e6788a4639a81a52904910]),
(0xa4364c012542e6048c15031b81,[0x20538cf194e8,0x620296e69109,0x20395c87ad46,0xa0a0c51bdae,0x605082e4a08d,0x472de718582,0x1e0219c161d49,0x1e60148c0a4ea,0xe20de159d42,0x20728ef190c8,0x153c6e32085],[0x1ee6b16a4a0e629062081970002d,0x1ee6b16a4a0e629043005930012c,0x1ee6b16a4a0e6290620819740225,0x1cf68cc01142b411893a9974022d,0x1ee6b16a4a0e6290620819780291,0x1ee6a0026296520467324e880511,0x10d71ca41a5ea3304102d8800cc0,0x891bdcd51d0562c41018da81029,0x18b53dcd4a0e62904100d93c10d0,0x1cf68ca01202a4988c59cecc220d,0x18b53dcd4a0e629043005944410c,0x1ee6a8c361d6208125410f944229,0x1641a8e6795a2081cc4a127c4302,0x1ee6b16a4a0e62906208197c4304,0x1ed72969090653310201c78c4882,0x18b53dcd4a0e629062005954600a,0x16d2a8c71a18973c410118146108,0x1051314048d66391ae78560c6201,0x1ee6b16a4a0e6290620819806202,0x1051314048d66391ae7856086209,0x1ee6b16a4a0e6290620819846300]),
(0xa41e4c013143e6848c05018ec0,[0xc97940c511a3,0x221910e4a960,0x224280d1ad2e],[]),
(0xa4364c012542e6248c05031b81,[0x1e6490a1028ec,0x1e6285874808a,0x20538cf414e3,0xa0a5c33204f,0xc92b02f6a880,0x1e609d2522980],[0x1ee6a0026296520467324e880511,0x18b53dcd4a0e6290620059804302,0x1ee6a1226296520467300e884620,0x1cf689684a983398a40812886a00]),
(0xa41e4c003143e6848c05038ec0,[0x41535c800d69,0x221910e4a960,0x1401a0c513dae,0x60538cf11488,0x417200b511a3,0xcf4818450ce5,0xc54bdac180ea,0x1e64b00450ce5],[]),
(0xa41e4c013103e6848c05818ec0,[0xcf4b065228e0,0x1434bc20309c5,0xc92b06f0288d,0x60538af118e1,0x2272c08229a3,0x227288358128],[0x1aa79c88489c532d8100c9e84290]),
(0xa41e4c013143c6848c45018ec0,[0x22535c848d60,0x4172d4820da0,0x6053c4e28486,0x4142c6e0288d,0x1401a0c513dae,0x2240d6e6808a],[0x693b9e00b0485a9a6291980002d,0x1ee6b16a4a0e6290031059380129,0x1ee6b16a4a0e6290620819880225,0x18b53dcd4a0e62900310594c4109,0x18b53dcd4a0e6290031059844301])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_29 : OK 15 L16 (d15_1_29.map (fun x => x.1)) := bat_ok (by decide) d15_1_29 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_30 : List (ℕ × List ℕ × List ℕ) := [
(0xa4c65800154c6c00586c0c45a9,[0x1877a44608da0,0xe67a98248da0,0xe66092d78143,0x4a019043b9af],[0x18b51d004b9e6290620b596400c6,0x1486acc50058413d2371c6641262,0x6831c8102d4d2bc4c7253ac12c2]),
(0xa4664c010d466604383818331e,[0xc57b149081a2,0x4163d67281c6,0x417b1c730165,0xa663da908142,0xc503daa0a122,0xa60314d0a122,0x6402d4d72507,0x4103d6e320e5,0x22031cb320e5,0x8361d0b4b5cf,0x86a8642adc6],[0x1ee6b16a4a0e62906208198c0095,0x12400d480adac395e23395b80295,0x12b221477b8a31040c6989fc02b1,0x1045a4ea2b9ec684031189fc0493,0x602250a6ac22315ec3b95b80495,0x1ee6b16a4a0e6290620819940815,0x1ee6b16a4a0e6290620819980895,0x6a424800adac395e23395b81095,0x10a3a5647b8a31040c6989fc10b1,0x18a415ab13dc73040920d56c1491,0x1275208b2b9ec684031189fc2093,0x12850c046ac22315ec3b95b82095,0xad5b14813dc73040920d56c2291,0x1ee6b16a4a0e53100110d9944015,0x18b53dcd4a0e6290620819984095]),
(0xa70643004d686180393187fc00,[0x222bd6e1a004,0xa20b88f40c0b,0x6463da908142,0x1c82ad47080c2,0x41291601a18f,0xa11386f59148,0x412bd0e1ac04,0x1c8594c710141],[0x1ee6b16a4a0e6290620819900055,0x12c5b8434288f69cc10150804254]),
(0xa4664c01094666042c2606168d,[0x1496982500de4,0x12b4ec4bd6a,0x1492986d0048f,0x1c85886438141,0x1a928cc053081],[0x1073104158d857a9cd024e501251,0x16d728e833c69280440b0ae41285,0x1af7296909407111061b136012c1]),
(0xa4664c01094666042c2226168d,[0x12d5182500d84,0xa90b14d78cc0,0xa953da100d86,0xa9684cc501e3,0x250314d78d27,0x1aa00cc40a125,0x1aa1a50409805],[0x1ee6b16a4a0e62906208199c00f0,0xe830881715a353d69030e640116,0xad021c91282f19c8662d8f4082a,0xe830881715a353d6c024e641203,0x10e495a01282f19c8662d8f4402a]),
(0xa4664c01094666042c2424b2c6,[0x1aa010c919428,0x1a95142620183,0x12392a5b5e2,0x122d2d72982,0x1404bc812b5c6,0x1aa1a4e5220c1,0xcf0314911427,0xcc0244f29c2d,0x1a04b0812a966],[0x1ee6b16a4a0e6290620819a000e2,0x107310417a92558dcd600e640168,0x1ee6b16a4a0e6290620819a402a2,0x18b53dcd4a0e6290620819a410a2,0xea30560715a24bc8362128c120b,0x10931143789a56382059cec81223,0x1285104762c236bcce28119c1309,0x107310417a80558dcd624e681321,0xa823dc060d464ac413b59481c01,0xef704a21910c4a9ab0197041c04,0x1ee0150460d464ac413b59486201,0x2511dee1910c4a9ab0197046204]),
(0xa4664c01094666042c2226b685,[0x12a0b5e5180c4,0x6d0a96428109,0x12d504c520183,0x6a0b5c428109,0x149684c520de0,0x1a148d8051564,0xa90b14d78cc0,0x1aa19509010c1,0x2d1a4055a984,0x296940a611e3,0x64535c808169,0x1aa1a500290c1,0xe25182f4398d,0x1430b5c42a500,0xa96b14130de0,0x141491e3695c0],[0x1ee6b16a4a0e6290620819a80054,0x16c520e023c2e299236899640055,0x1ee6b16a4a0e6290620059a000d4,0x1cf6ad8a19848215270819a8010a,0x18b51d004b86f31481689964010b,0x1cf6ad8a19848215270059a0012a,0x16c539ed21c28299230099640254,0x18b53dcd4a06731481009964030a,0x1ee699004acec290625059a00454,0x1cf6a0c01b04b215275059a0090a,0x1cf6ad8a21c28299230099641054,0x1ee6b16a4a06731481009964110a,0xe830881715a353d6c024e40120b,0x1073104158d857a9cd024e401251,0xc803dcd4acec290625059a02054,0x106039ed1b04b215275059a0410a]),
(0xa4664c01094666041c2606168d,[0x16b10b28ce9,0x1a30212a59481,0x125035e60a983,0xa6990448c45,0x10b7006111da4,0xa903daa60cc1,0x1256b14600de1,0x16870064089a7,0x12d5182520d82],[0x1ee6b16a4a0e6290620819ac00d1,0x12419d8b0940e13d48698da812c0,0x169330a01282d191cf41d8481428,0x1cf6a0a01182b1b1275119781c01,0x6a404a6391c963d6d0095d01c08,0x1461890571de16b12b0117201c20,0x1ee6b16a4a0e6290620819b02015,0xe50258b42866711ed0891642105,0xe1231cf5b526428a300963c2214,0x1ee6b16a4a0e6290620819b46005,0x18b0184138d257a1cd2299386101,0x2511dee1910c4a9ab0197146204,0xa1328685a5a47b0ee0095c46210,0xa113cee6b164524680197086300]),
(0xa4664c01094666041c22263685,[0x11acad72584,0xa6988828c49,0xa9004cf1a98d,0x6d025040ad45,0x64035cb4850a,0x1256982c181ea,0x646a02b525c0,0x1a7131460a0ab],[0x12d5a0a71a80e230c278539c0055,0x891bdcd51d0c28806584da40074,0x1ee6b16a4a0e6290620059a400d4,0x1a95a9cf320456106038539c030a,0x12419d8b03cce11548684da4050a,0x1cf6a0c01b04b215275059a4090a,0x1ee6b16a4a0e6290620819b812a0,0xca19c2048968635cf29171814a0,0x1454052058da27b0ee31172418a0,0x1cf6a0c11b04b215275019b81c01,0x1461890571de16b12b0117181c20,0xaa40c46385c963d6d0117241c80,0xe1219a05b92c428a378964c2015,0x145021ae225e638c4162d88c20d0,0xe1231cf5b526428a30096442214,0x27234c02b06e521697896444109,0x272398f2986d5216900964c4308,0xaa024cc1202d19c8f72d88c480a,0x25324803a9c363d6d4097086005,0x25324803a9c363d6d4095bc6009,0xa13112058daa7b0ee4097046101,0x2530d48391c963d6d0097046204,0xa1328685a5a47b0ee0095bc6210,0xa1328685a5a47b0ee0097086300]),
(0xa4664c01094664242c2604b2c6,[0x2a010c943dae,0x14d010a909868,0x1c82006b088ea,0xcf6244501d41,0x12a0046d79486,0x14d010c919428,0xe012dec418ae,0x40b4484b96a],[0x16c520a023c2e199271359ac00a3,0x1ee699004acec290620a99a000e2,0x16c539ed21c282992300996c0254,0x1ee699004acec290620a99a402e0,0x16c69460224ef438415194c0080b,0xc40a58b715a71bd404090341289,0x1cf6ad8a194081192709194012a1,0xca40ce42a42f601ae588eb41321,0x6a404a6391c963d6d0095c81c08,0x1ee6b16a4a0e6290620819bc6201,0x2530d48391c963d6d0097146204,0x1ee6b16a4a0e6290620819c06240]),
(0xa4664c01094664242c2426b2c4,[0x14d19429410c0,0x2a480837b5c6,0x12d0986a610a0,0x1496980508de4,0x1401a5c1691e5,0xcc7a401289a7,0xcf6240509d42,0x645200e68569,0xcc7a4e1009a5,0x56b10b48ce6],[0x1a50390923cca38c415b18f400f0,0x2f0250a6adc221cc560d160100b,0x10d728a0225e638c415b188c10a2]),
(0xa8c69802108dcc7846036c5026,[0x41694ea49804,0x41699243940a,0x82094ca73409,0x41224cd728e5,0x4d0992451407,0x14209cad79006,0x1252056e68062,0xe6535ec08102,0xa46a441029cb],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_30 : OK 15 L16 (d15_1_30.map (fun x => x.1)) := bat_ok (by decide) d15_1_30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_31 : List (ℕ × List ℕ × List ℕ) := [
(0x4f0383380c083c1500c381cc1e,[0x2203d2e5a0aa,0x64028e65b58f,0x57b86d110e1,0x1803292821c23],[0x1ee6b16a4a0e6290620819c40055,0x1ed7316a39928288241819c40115,0x16a3a50c6b8447840530d5d40451,0x1675250c111ae794c100d5d40514,0x1ee6b16a4a0e628c410119c80550,0x1483156f4b8ed610620819c40845,0x1cb1bce963504504450198dc0855,0x1464156f3b52e608241819c40905,0x1c35bce94118d514011198dc0915,0xcf7350762d4920c41014ccc0950,0x10951c83315cb1040f634bf00951,0x10a49c8372cc513d81034bf00954,0x1ed63949315072040312d8280c13,0x1493a083104c502dee6b15280c15,0x1ec6b94941cc520c4102d8280c1c,0x18e23d0b6a8474840530d5d40c41,0x1ee6b10920cc71040b5159d00c51,0x18473d0b11daa494c100d5d40d04,0x1ed7310931c8312d410159d00d14,0x1483156f4b8ed60c410119c80d40,0x1ee6b14b424c720c410159c80d50,0xe95910d539ec28403118cd812a0,0x1ee6b16a4a0e628c410119e01480,0x1ee6b16a4a0e628c410119e414c0,0x1483148f4b8ed60c4102d9e41580,0xeb4910d7b14e28c41018cd822a0,0x1ed7316a39928284031119e02420,0x1483156f4b8ed60c410119e42460,0x1ee6b08a4a0e628c4102d9e42520,0x86625ca2bd6d4040311d83442a0,0x1655110f31dcd604031255d85280,0x16a2910f734c760c410255d86220,0x1ae61507525eb20403118cd87020,0x1ac715077ad4920c41018cd87080,0x14f6a1c42996c4840311d8347200]),
(0x431a633e00080d85c63a60401e,[0x223b98668145,0x4171d4668185,0x2271d603158d,0xc76886071181,0x41328ee0356c,0xa06bc4e19d64,0x64025a541dec],[0x1ee6b16a4a0e6290620819cc0115,0x1ee6b16a4a0e6284041899d00151,0x1ee6b16a4a0e6290620819d40905,0x18e23ca65a0e21840d5255d40941,0x1ee6b16a4a0e6284041899dc1111,0x1a8138863ade3484055317741301,0xa9511ec31d6e68c41020c0c20e0,0x1ee6b16a4a0e628c410119e822a0,0xa9591ec31d4e68c41020c1430a0,0x1ae5196c3a1e448c41014cdc7020]),
(0x43c260fe00020361778a819c20,[0xc72398a68165,0x85680e60b982,0xe62280c6956e,0x1c7300ad5906a,0xc4031c5534e8,0x1e048d4b121c1,0x606bcee09562,0x22011282bd8d,0x41025a3615e8,0x1880116a124c1],[0x1ee6b16a4a0e6290610099d80154,0x4c6bd485a4c4395c30049800839,0xe51896e428cd231e10249340854,0x4c6bd485a4c4395c300497c0859,0x16c029a4399287946e08978008a9,0x1ab530e243dc9190a1018b7c08b8,0x1ee6b16a4a0e6290620819ec0941,0x854996f121477358100d4ec0950,0x103118012bd4d3b1c45a53a40a49,0xa3389af3248a43961030ae00a68,0x233918a7944d301c85a50600a89,0x127289ee5350c3116100d8f80d04,0x18e23cc742daa1152100d5e00d10,0x65589ec21cc9539a1020c1010a8,0x1ee6b16a4a0e6290610099f01120,0x1ee6b16a4a0e6290620819f41121,0x8830d4913d6c3b5c10158bc1160,0x1ee6b0405a928398a32059c41209,0x1ca1350b31d2c78c810158bc1320,0x8830d492bd6c3b5c10098bc2118,0x1c563c646a90b389210196d82308,0x1ee6b16a4a040398a32059cc40a1,0xea42ca67b12d209c100d2584288,0x1ee6b16a4a0e6290620819f85021,0x1ee6b16a4a0e6290610099fc50a0,0xea610a67212d589e100d2547008]),
(0xa68643000d686180393187fc00,[0xa872d47081a2,0x1055b9a708142,0x647b0090a9a2,0x10e594c710141,0x640b14d1152f,0x6463da908142],[0x14732c20789cc4948d40d28c0055,0x161028e6789cc4948d40d2900845,0x1095088778d856acc103919c1254,0xc229c64429eb625a10390e81294,0xcb4a8e4721ec68c41014de012d0,0x12a590c74158f70403134cc41350,0x14732c20789cc4948d40d2904045]),
(0xcc0383180c303c1500c381cc1e,[0x563449205c3,0xa07b867091a2],[0xcf7350762d4920c41014cd81910,0x1683114f4b8ed60c410159e43410,0x1ae799075258b20403114cd86050]),
(0xcc038c183001b074030e01b31e,[0xc57a8eb08182,0xa653d8b100e1,0x83020ee63d2a,0x1e052c26208a3,0x64628e05a5e8],[0xc74a0a110c8b035ca63d3d40115,0x1af3b96a624c520c41020bf41c80,0x1493996d63dc520c41020bf43440,0x1ee3b10920c410296d2999dc4205]),
(0xc30260de000c0361778a819c20,[0x22180af6248d,0x22011282b1ed,0x227a06928184,0x606b1c711561,0x417812819185,0xa46b820389e6,0xf4116a0a5c2,0x18048d4b120e1,0x41024a3435ec],[0x1ee6b16a4a0e629062081a0000a9,0xc450c4169caf4a00b6398980131,0x6a2196c3b5092bdc20818980149,0xc74a1ae290625302b03d4240249,0x18773c83425a51040a5999cc08a1,0xa83296f20d271040e6b15240a41,0x4658dec21ca9539a1020bfc10a8,0x10a49cc51056e20c0f634c181821,0x1282a8646b16f708e101909418a0,0xa83094923d6c3b5c100d8bc3104,0x1a87b88659caa4898100d7744490,0x127309ee5350c28d610118f84504,0xea58ca67212d609e10112546014]),
(0x431b832630083071360a06701e,[0x41339883812d,0x413b9862810d,0x22320ee63409,0x41700c72b589,0xe66894072d81,0x4e0b5003a4c5,0x54bc2e209a3],[0x1cb1bc222808831d2c6a98dc0055,0x14831483105a702de97319c40845,0x1ee6b16a4a0e629062081a041015,0x1ee6b16a4a0e629062081a081085,0xab3118a73ced404031248b022a0,0xe95a0c57b14e20403134c2460a0,0xe9734a67914b60403120c287020])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_31 : OK 15 L16 (d15_1_31.map (fun x => x.1)) := bat_ok (by decide) d15_1_31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_32 : List (ℕ × List ℕ × List ℕ) := [
(0xa4664c010d4666043c22263684,[0xe202dec4182e,0x1404986d79105,0x1a01a0aa5a4c4,0xa90298f684c3,0x475182f6b988,0x207b1c249d65,0x663da512547,0x872c64129a7],[0x103310e17a9cb2b4024b13ac0055,0x6831c8102c4a695ee4b13ac010b,0x12d5b94f19408230c23853980254,0x16c510c043cee1a4a16899200255,0x1ee6b16a4a0e6290620059b802a2,0x1cf6ad8a19848215270059b802e0,0x1a95a9cf3204561060385398030a,0x18b518802b82f48d07689920030b,0x12850c046ad8273ca70995b80415,0x1cf6ad8a19408119272059400455,0x14b4b5ee01187195060893a0050b,0x126195480308271ded584f4c050d,0x8e5982078ca7428496b154c0515,0x16a4bdae41cc428c0c0893a00855,0x10950064288eb7b9ac0995b80909,0x1ee6b16a4a0e530860205940090b,0x1c4584c011d23521e56b154c090d,0xc91a8a8789ac3b804584f4c0915,0x1ac72de22a0c920c07504f280c05,0x1a4705ea499833ac05408e180c0b,0x1a4705e6381834ad0a288fdc0c0d,0xea60de4695cb1212101976c0c15,0x1ac72de248d4522007304f180c45,0x8d73c2a00ca659d2c408e180c51,0x18d73d62024e8190a6504f280d01,0x18d73d62014e34112a304f180d03,0xe4b4ca6106f0a1623958b40d05,0x14763c644ac25409ae01976c0d09,0x8d73c2640d405a4ec288fdc0d11,0x1ca7a5ab19408230c23853981054,0x8602d8a43cee1a4a16899201055,0x18b53dcd4a0e6290620059b810a2,0x16c539ed19848215270059b810e0,0x14e7b52b3204561060385398110a,0xc40316a2b82f48d07689920110b,0xe830881715a353d6c024ed0140b,0x4c5b9ed21c6929948004f58140d,0x18e79c245b526428a30096481414,0x14e7b0800a4ed320a258d3a41415,0x1241b9ed0b00711548598d901445,0x4d7b96c428a0198e4484f6014a0,0xc40b9ed195074a98b008f7414c0,0x860bdcd61d6552468008f741822,0x1073104158d857a9cd024ed01851,0x1a27adcc3808a30d05484f6018a0,0x891bdcd51d0c28820598d901903,0x1cc784e42986d521690096481908,0x1ca791802b4494182758d3a41909,0x1825bdcd5250731483004f581911,0x1ee6b16a4a0e629062081a0c1c00,0x1ee6b16a4a0e629062081a101c01,0xca020a248d67635cf2055f81c02,0xca020a248d67635cf2055f41c03,0x6a404a6391c963d6d0096fc1c04,0x1cb69cc01bc89105855213881c05,0x6a404a6391c963d6d0095ac1c08,0xcb7344c481042a86f09d54c1c09,0x143414265a5a47b0ee0095ac1c10,0x166709ac191e05152809d54c1c11,0x1461890571de16b12b01170c1c20,0x1460150271de36b12b2055f81c40,0x1460150271de36b12b2055f41c41,0xca1a04548567635cf01170c1c80,0x143414265a5a47b0ee0096fc1d00,0x16e698e0624af088645213881d01,0x602250a6ad8273ca70995b82015,0x16c539ed19408119272059402055,0x1af7296901187195060893a0210b,0xaa424c30308271ded584f4c210d,0xc1011cb78ca7428496b154c2115,0x4409d06715a353d6c024ed0220b,0x1cf6898b21c6929948004f58220d,0xe1231cf5b526428a30096482214,0x184029cf0a4ed320a258d3a42215,0x1cf6a4830b00711548598d902245,0x1cb609af428a0198e4484f6022a0,0x1cf69881195074a98b008f7422c0,0x1cf6a5072186a1158b004df8240b,0x1ea5b1ae3a0c200c8548598c2415,0x14f5b58e214e118109308d742445,0x143499056b9eb38820610f242451,0x4641c2462d406bcae1a4e642520,0x1ed72d4941cc428c0c0893a04055,0x32212a288eb7b9ac0995b84109,0x18b53dcd4a0e530860205940410b,0x260388b11d23521e56b154c410d,0x14541923789ac3b804584f4c4115,0x1ee690c161d6552468008f744222,0x820a0e658d857a9cd024ed04251,0x16e6344f3808a30d05484f6042a0,0x1ee6912351d0c28820598d904303,0x272398f2986d521690096484308,0x8c0394f2b4494182758d3a44309,0x1ee6b04b5250731483004f584311,0x6a4a0c50ac0e11daf610f24480b,0x1ee6a1276296628883004df84851,0xc2404e4281cb7b58a1a4e644884,0x1ee6b16a308a939060404d744903,0x14f5b58e208a8180e648598c4909,0x16f1358e2a0c920c07504f286005,0x2f5348e499833ac05408e18600b,0x2f3348e381834ad0a288fdc600d,0x6f21d4c695cb1212101976c6015,0x16f1358e48d4522007304f186045,0x1e1511ae00ca659d2c408e186051,0x1eb131ae024e8190a6504f286101,0x1eb131ae014e34112a304f186103,0x1a6501c96106f0a1623958b46105,0x1e3228ec4ac25409ae01976c6109,0x1e1311ae40d405a4ec288fdc6111,0x18b53dcd4a0e629062081a0c6200,0x18b53dcd4a0e629062081a106201,0x1051194048d67635cf2055f86202,0x1051194048d67635cf2055f46203,0x2530d48391c963d6d0096fc6204,0xe60396d1bc89105855213886205,0x2530d48391c963d6d0095ac6208,0x1a26196e481042a86f09d54c6209,0xa1328685a5a47b0ee0095ac6210,0x4d62cce191e05152809d54c6211,0x482a8c371de16b12b01170c6220,0xa8128c071de36b12b2055f86240,0xa8128c071de36b12b2055f46241,0x1022994348567635cf01170c6280,0xa1328685a5a47b0ee0096fc6300,0xc702dcd624af088645213886301]),
(0xcc0383104c303c1500c381cc1e,[0x6452c0c7b4a6,0x579c4e20523,0xa6206d110c1,0x8379c065a9a5,0x41628ab425e0,0xf2886b0914e,0x6453d8b334a0,0x1805342818924],[0x109398a4628620b5cb03d3f00125,0x6b30888729253bd81034bfc0154,0x4658c872a54e4040f634bfc02a1,0x18773d022b4644a9610199d00914,0x10a49c8372cc513d81034bfc1904,0x1ee3b10920da51040a5999d04221,0xe9520822996e1840f634bfc6021]),
(0x4c1b8c3130003074330e00331e,[0xe062c46184a4,0x224b58571cc8,0x643816c7a54e],[0x1ee6b0831040b52507315a040855,0x16d3392a79d0520c41030b440943,0x10951c833144103d8b734bec0945,0x1af72d07524c101483130d08094c,0x1ee6b10920c4102d473159dc0c45,0x1ed3b98b525010148311982c0c4c,0x149120e62906b7b9a10315140c54,0x1ab339e74a90100c45230b700c70]),
(0xc0637014c00181f0f0079e0cc0,[0x1207a0cb39581],[0x168311ea28c41025c76b19e40505,0x10a49cc523d8312dc1034c0c0944,0xe9520c520c4f6040b734c0c4111]),
(0x1fb30cf0d986600c0c79e0000,[0x4102d28628e4,0xc52384368520,0x833342570960,0x4119cc56112b],[]),
(0xc063c0130001860cccc061bfc0,[],[0x14831d2b7040523d83134bf40d04,0xc8524eb73d8310405234bf40d40,0x1817b9a732d4520c49400cf00f00,0x2f7358b5250311cc5200cf0180c,0x1063a54100c4f62dc5234bf41814,0x10a49ccf6148102dc3134bf41904,0xc74a9031148b7040f634bf43011,0x1493990520c4b73d81034bf43014,0x1ee6b0294148732d43100cf03030,0xe64292102dc520c4f634bf44441,0x1cf0b1ab51cc522503100cf044c0,0x12a418ef62dc311481034bf44540,0x1cd605e520c4b52507300cf06003,0x127321431040f6148b734bf46011,0xe9520c523d8100c4b734bf46041]),
(0x1831b8026000e3071360a06701e,[0x2271d0668185,0xad71c8010d61,0x22700c74b585,0x41321ae61c09],[0x1ed730835a8e612501015a1420a4,0x1043b9af6254b3040311590422a0,0x10752483315cd12de10315dc3024]),
(0x1831b802070c00d85c63a60401e,[0x223358a3816e,0x413b1a603945,0x1c63b48010d01,0x4162cca01da5],[0x1074996f29041039aa1b14500305,0x1ee6b16a4a0e629061009a140a24,0x12d3096a7a0a4184077319fc2111,0x1a579864531c2384085a50943101,0x1e66958a190e2721610250b84a04,0x1e66ace84a984704031152644a20])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_32 : OK 15 L16 (d15_1_32.map (fun x => x.1)) := bat_ok (by decide) d15_1_32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_33 : List (ℕ × List ℕ × List ℕ) := [
(0xa4664c010d46e6242c26063284,[0x1253342a03c6c,0x10472d43005a2,0x1e62858750049,0x834342a0392b,0x125535e618580,0x83539a00a568,0x2053d0e29049],[0x1cf6a0a01182b1b127229978022b,0x2c01dc42a0c27b52a1aca400295,0x1ee6b16a4a0e629062005a1002a1,0x1cf6a0c11b04b215270299b802a3,0x145408665a5a07b0ee20570c02a9,0xaa40c46381c963d6d20570c02b1,0x1ee695004ace660c4122997802d1,0x1ee699014acec290620299b802e1,0x181038e4489486bca61aca400329,0x2801dc42b0c27b52a1aca342215,0x101038e44894c6bca61aca344309]),
(0xa4664c010546e6242c26063285,[0x143205a9400ae,0x141025c47a066,0x1430a5042b9a0,0x881b9ab50041,0x1e62a4ec50041,0x88728400ada3,0x1538af418e3],[0xca020a248d67635cf0915f402a1,0x860bdc061d65524686891941222,0xca020a248d67635cf0915f812a0,0x16c539ed19848215270059c0410a]),
(0x5861c310be6002023135efc000,[0x41218ac00dcb,0x641316628520,0x6432d8908142,0x222180c195cb,0x222b88c78cc0,0x8302c41514c9,0x830ad8a11526],[0x834840b53d06289c76b19cc0095,0x16a418a41bd2101da27319cc0485,0x1877b9ab418a920c410291c82920]),
(0xa4664841094664242c2606b2c4,[0x14d184a9200c8,0x29535e618184,0x1a90a986200a3,0x12a684a6201e3,0xcc79429009a7,0x1e66240128947,0x64535c808169,0x1a32012a584a8],[0x1450192c235e838c415b988c02e0,0xc9628a0235e838c415b988c10e0,0x1af72969114271910603136812c0]),
(0x2c18e0c86df04c0041828ddc20,[0x225950460143,0x412ad441810c,0x18b1b8450048d,0x22580851b149,0x18b28c0e091a2,0xac1b82b78880,0x1855b804089e3,0x412296503128,0x41024a353168],[0x16829d2a7340433d8110d6e80055,0x16829d2a7340433d8110d6e40845,0x437a42b63488700e53298ec08c1,0x16821923608af3b9a10291382488]),
(0x20d886e860c1f006078a819c20,[0x167338ac0106d,0x605b4ee0b1e2,0x2250128291a3,0x187338ab79060],[0x1682992a20d871040d73d6e01445,0x1ec115cd410c95a8e100cb6c1454,0xac525a878022190eb3391803405,0x16f6b98641c8352441014ad03444,0x1ec5a9c9308643a0a1034cc03504]),
(0x2c18e0c86df0488001828ddc20,[0x222a96403103,0x4122d4860125,0x41591282814c,0x1801b8457856d,0x412912a60d0b,0x462dee094c2,0xa4609e05b941],[0x16c4b5ee2150a38cc20818980451,0x416a4c071c65431ea5919f40845,0x16c4b5ee2140a38cc11218980849,0x412b500525e43986b63989408c1,0x221a40671da5431ea5919f81805,0x1ec3a5cd3144120c0a5a0c181c01,0x18d2192a10d0f2856e01d8ec2045,0x1497b1ae104855a00730d8942049,0x18d41d265bc831040e2a8e845081]),
(0x23609b2980c67000363a0040de,[0x415b1ae301e7,0x1a80242f209c3,0xa048dcd53d64,0x1cd780222a169,0x83280ea5a4cd,0x834a0ad52c06,0x83024ea418ad,0x41721806accf],[0x1682992a200221b5c763d6e41085,0x1682992a200221b5c763d6bc1405,0x16f6b98641d4920c41014ad43410]),
(0x23609b098d8e7000063a60401e,[0x415b0ae381e6,0x223ade5329cc],[0x16a438c44bced60c410159e83410,0x1ee6b0cb5250720c410158fc4310]),
(0x466307308d80180e393008701e,[0x22618ab381e8,0x10703022238c3,0x22331eb380a8,0x41331c8580ef,0x22438a0331e7,0x55bc6a091a2],[0x16a424e4198ae13d81034c200c24,0x1ed5312b718a820c4101d9040d20]),
(0x20d886e860c1e086078a819c20,[0xc75b1ae201e5,0x4152069015a4,0x225100540d69,0x1ee68cc04a187,0x604a9cf0b582,0x100485cd13d6a,0x2242c044a8ad],[0x1ae00d8f291223982b4296200055,0x1682992a20d871040d73d6e81045,0x18f10dae498885a8e1014c201054,0x1682992a20d871040d73d6c01441,0xe6520496b16f7146101114440a8]),
(0x2c18e0c93db84e0000c9803fc0,[0x411a9683b124,0x412016c50d07,0x8312ce0629c1,0x6409d8e12dea,0x14703c2328886,0x221a58b3910a,0x640b0ef5a9c2,0x41591201a0ec,0xe7b46c31165,0x1801adee111a1,0x64609e00b94b,0x83380227296f,0x225006441d89,0x84b42b30985,0x1600b128189a4],[0x1a4320a3704475a58f0297800255,0x1a9419ca7ad83204071150a00351,0x16a418831040979dcd2b1a000415,0x16a4188310409638e56bda000815,0x10b7b8ed530c3114810250dc2540,0x1eb438cc6a54321c410150a04254,0x14c79dc642da3104052250dc4a80]),
(0x236097098dc67000063a60401e,[0x2231d6c038aa,0x222a9877acc0,0x16638022231c3],[0x863a84c6ade3484054397740511]),
(0x207887c98dc66200063a667000,[0x412a987180c4,0x6451509101a1,0x223aca33288c,0x83020aa5892d,0x642a9a908102,0x22514c718184,0x223a96603065,0x834ad4169448,0x830a9a82ad22],[0x6452c49735053040763d6d80321,0x64694467290b4840763d6d80911,0x128185a023c4e62d47315a082015,0x1ab7b0ae5250730c410117e42103,0x267b58e2acea4a08200d3682105,0x863a84c5b4a87040f1a57742111,0x1287b9ac20c4102d47315a082205,0x866a04e59caa6040f1a57742301,0x1257b9ac20c41029663a1a042405,0x1ee6b16a4a0e628c41011a182540,0x1ee5b5893150720403128d144250,0x1ee6b02b52507314831019004310]),
(0x236097098d8e7000063a60401e,[0x41598a76014e,0x2232d47600ae,0x413bccc52dc5,0x6451c0542566,0x413b0a05a9e6,0x64029a542d26,0x642b54958107,0x645240531da8,0x832ad47480cd,0xc03ad81189c4],[0x10b3b064719e2284095358bc0321,0x10b3304571de3204095358bc0511,0xa37b1ae3290b4900138879c2105]),
(0x3860c3c0fde1986303079e0000,[0x412012a28d06,0x642ac4960546,0x4119cc5511e9,0x149100e8205a3,0xc5209800ade3,0x641152102986,0x62bc617104c,0xc51bd6c091c2],[0x16a438c3125e101da42b19e80845,0x1ee5b5831148941cc1028d184033,0x1ca321e5231276840312d5084053,0x1cf634a732d431040941075440c3]),
(0x20d886e850c1f006078a819c20,[0x167338ac0106d,0x16763886195a0,0x8b29c20309ac,0x225106542560,0x225106540169,0x187581c3215e6,0x2222d456a060,0xa02304a30467],[0x18f10dae49d0452ca1018c2008a8,0x1cd52408290623982b7b16142105,0x10b7b0ee20cc51040d5256b02405,0x1ee6b16a4a0e629061009a1c2504,0x10b7b0ee20cc51040d5256ac3401]),
(0x22e09b098d8e7000063a60401e,[0x41594c773140,0x2233d6c51dc0,0x640150a6992b,0x8351d262a160,0xc75888008d4c,0xeb3088060ca1],[0x1c72998f1b5024840a5919d80311])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_33 : OK 15 L16 (d15_1_33.map (fun x => x.1)) := bat_ok (by decide) d15_1_33 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_34 : List (ℕ × List ℕ × List ℕ) := [
(0x2b80ec0d0d3e418000c9800cde,[0x2243d6c025ca,0x225b90c025e7,0x1684b0c0115a1,0x224a98802de7,0xa61a0ea5912d,0xc502d474112d],[0x14f1b1ae42d21398a20107a00815]),
(0x2c18e0e81cf0488181828ddc20,[0x855b1ae081e2,0x8b014cd621c2,0xa462dee081a2,0x226114028d0b,0xa48cc7121e1,0x22595202206c,0x8b0382c688a6,0xac02dee10c81,0xf70cc763545,0x4100c8c52ca9,0x60629cf094e2],[0xa469de3509c1321805a555404a9,0x1682992a6b8803b1e110d6e00c29,0x14c10d2b439e7690a1018ff80ca8,0x149615ae31d0b78c810098bc0cc0,0x18f005ae5a924120e530cc181015,0x1682992a7348361c4103d7001114,0x607b48152169395cc3089801419,0x1ae0058f5a0e6124a32296101489,0x647b4477150b629210190801498,0xc442d8e4bd45688e100d7642114,0xe4102a3b1e34896d298f502429,0x8041d857b9a932d4110da242501,0x16f20d874b505129c10190e82c28,0x645b44961ca853dc10196d82c40,0x16f21d854b503129c10190a03428,0x623150162da7239ea0258c84029,0x55a46d320ef611c11294804089,0xc77b8ac2090b6a92100d5fc4888]),
(0x1807ac013c219e00cccc061b300,[0x1c2090cb1940d,0xc55b9e811c01,0xc5589e00a14e],[0x1cb6b14940c4521cc103d85c7400]),
(0x2360972980c67000363a60401e,[0x415b8ac01de6,0x222aded381cc,0x4172ded300ac],[]),
(0x21989ce80cb86800c0f9e03300,[0x835b1ae101e1,0xc5035474092b,0xa63a9a908102,0x83031af11dcb,0xc54a0ea5840d,0x6473d6c68407,0x23a86131185,0x640b1af59dc2,0x415b0c019544],[0xc4115076394103d634b54280145,0x642a84642d27635c103d6c81054,0x1682992a20c4d71d8103d6c81414,0x1ec42ce97354100c452192a82103,0x1cc11d452190f584034b54282411]),
(0x21989ce90cd86800c0f9e03300,[0xe20a88c30c05,0x835b1ae081e2,0x223a88c28c06,0x64601cb385af,0x410288730d85,0x413988028d6a],[0x1ec5a9c9119a100c87414cc00145,0x16f6b986410a31040951cad40c81,0x1ec42547314831040b734c042a01]),
(0x23609b318d0e4218063a60401e,[0x22600e67ad4e,0x55344f205c3,0x22398aa601eb,0x83020e66a969,0xeb2a42e18984,0x1603306809127],[0x16a49883431a57844e01d9ec0115,0x1ee6b16a4a0e628404189a200151,0x16e4358f524c520c4101c95c0453,0x16a320e51048303d89734bbc0455,0x1e740dcd3284102c854b187c0505,0x1e740dcd3284102c854b18740515,0x16a49883620ad1040e3bd9fc0551,0x1c96a18f3996a28c410119e01840,0x1c96a18f3996a28c410119e41940,0x1ee6b16a4a0e629062081a242015,0xa279ccc5a1a950c810390982054,0x1495bd0e6348638c410158a82150,0x1ee6b16a4a0e629062081a282405,0x8868d4962cee794011198e02415,0xc241d495bdcd60c810155dc2444,0x1627b5cc4a0e628c81029a142454,0xe87b48e62d464840311523c2510,0xc7428a97ac831040e6b15ec2511,0x10b3b84d78c85331410250202514,0x109338aa3b48f60c4102d9e43840,0x1ea4b085435cb384031197fc42a0,0x16e7b0aa41da920c410192605220,0x1ee530ab6a50720c410198fc5280]),
(0x2d80ec360d384800c0c8060cde,[0x10b62460110c1,0x10b030c411469,0xf7342718944,0x75344f285c6],[0x1ee6b16a398a102043225a200285,0xcd4392b2b1e32044a01d4780495,0xc542862490ef6040b734b7c0591,0xc573ce46a1831254102ca0c0a84,0xe24248550cc103d8b734b7c0c85,0x16c51dae7a121014831188841483,0x16c31dae7a121014831288841900,0x1cb399ac7a12101483128bf41b00,0x1647b0c769509504031392642150,0xaa69cce62de810403225a202411,0x18a7b48e398a858c410250c02450,0x1847350579cc950c4102ca0c2510,0x12c3bd0b335c520403128bf43900,0xae79cca69183121610250c04284,0x1077b4a461961025431392644a04]),
(0x20b886e860c1f006078a819c20,[0x1676186e201a5,0xe65b88c695e0,0x410206d22d2a,0x414b54859003,0x41500a44a163,0x855b04038546],[0xe6520496b16f7148100d14404a8,0x1682992a20cec1040d73d6d01421,0x1ee6b16a4a0e629061009a2c2904]),
(0x2c18c4f18dc04200c60a06701e,[0x41599283814c,0xc59c8e10de1,0xa063c4720543,0x41331405a0a7,0xc76002272d4f,0x1802bc27208c3],[0x8868d49280223316773d8e00815,0x1ee6b16a20c4102507315a280c05,0x1af41c8e6254b2840311990422a0]),
(0x1841b0c0c31c1d803070181b31e,[0x480b8cd4940a,0x22438cd4940a,0xa65b5ec100e1,0x22415203296d,0xa66ac0c09de2,0x1a62a1613804c,0xa669d6c009e8,0x22038a8519a9],[0x16a4984321ca1031e86b8cc01405]),
(0x18418cc3030599e08fcc001b300,[0x224348e30c05,0x22401c430d65,0xc56a4ea081e2,0xa668147121e9,0x6472cec0a1e0,0x4103468311c9,0x835b9ec100e1,0x480b8cd21403],[]),
(0x18118c3330017878e3b018e00c0,[0x413388d40c07,0x4131c8040d2e,0x22334ee1a164,0x834b5ea080a2,0x4131da371128,0x836a4aa101e1,0x22325c76a163,0xc203861391a8,0x460b88d38c08],[0x169621cf298ed2284100d0800507]),
(0xc05c42c8c182616c0307738120,[0x223106a60125,0xa6031ee12964,0x2251069281a6,0xc29c24599ae,0x1cb020ac198ef,0xca289e023861,0x41224ca6b060,0x41219a02b06a,0x160620ce3946d],[0xa6789ae620ea5a461010b900258,0x14d425c7590620940663d6b00425]),
(0xc11c48c87188646c00c5efc000,[0x832b84a5840f,0x642a841700cf,0x832bc4a7040b,0x1ee28d0b500e4,0x64509c533c01,0x222180a1952c,0x22198aa61120],[]),
(0xc41c60c931a0686300ce003fc0,[0x83509e70b808,0x14419d027802e,0x14419d027840e,0x83505c713d88,0x8301d6e131e1,0x22220ea60d20],[0x22781a33a1c54ac8a3318800055]),
(0xc11c44c83188646c00c5efc000,[0x832a96f081c2,0x8312986081c5,0x641180a615c1],[]),
(0x80fc81d18303b307867ce00000,[0xa468023408c9],[]),
(0x23989ce80cb87000c0f9e03300,[0x162090c71940c,0xc53a9a908102,0x2b11d8430065,0x223ac8330185,0x645b1ae081e2,0xa651d09081a2,0x6462dee081a2,0x16321d810384d],[0x14611d096388103d651b55180145,0xef2adcd62923220410191a41454,0x1cc124873290f584051b55182411])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_34 : OK 15 L16 (d15_1_34.map (fun x => x.1)) := bat_ok (by decide) d15_1_34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_35 : List (ℕ × List ℕ × List ℕ) := [
(0x71c5f000fce380e073871c0000,[0x23101c5410c9,0xa62396c1a802],[0x1ee6b0415a928398a4181a306007]),
(0x26393e1c1f9c000c0c00001df8,[0x2358949381c8,0x620ac08530ee,0xc522c074b50f,0x75a085119a1],[]),
(0x186030c0c31c1d803070181b31e,[0xa6135eb08188,0x41438cd4940a,0x22428a0719e9,0xc56b02b009e7],[0x1ac5250731461039e412da1c1405]),
(0x18600cc3030599e08fcc001b300,[0x220246f3116d,0xa66a849385e0,0x4140cc5235ee],[]),
(0x9986231103800620b4ce213286,[0x220188c4bdae,0x1ac0050428c46,0xe00948c73c66],[0x1ee6b16a4a0e629062081a340854,0x1ee6b16a4a0e629062081a381814,0xc52050c1014379d6e6a53182890,0x1eb735880094730ca40a53184105,0x891b9ac41ccf0156a0887d84190,0xa31054b424e4799cd601a386003,0xa31054b424e4799cd601a346041]),
(0x9986231103808608a4ce01b2c6,[0x1020b5e44ad80,0x1e458c4838580,0x415a48873da0,0x8813dac58061],[0x24039257ada63886a43098c0584,0xcd02d21731ea29d0219164c0609,0x1ee6b16a4a0e629062005a340684,0x1ee6b16a4a0e629062081a401184,0x1052082c7b9a64ac603a99301209,0x10938c4673daa2918b005a384822,0x18b0044440d4f2a5c73354d06802]),
(0x9b0626100f800c0941bc6c5026,[0x22510e65b980,0x22610e62814f,0x4172cca79c80,0x1e52050b1006c,0x22581e57118a],[]),
(0x9986231107800608a49e213286,[0xe10388f2b16a,0x8c03da838c41,0x8f5846702182,0xe1715e052d86,0x16f011c141c43,0x40205ac5a0cf,0x8f61c4102163,0xe10388f2b166,0x2e399e052c45,0x36948c520e9],[0x16c68109714e21bc2432961c0644,0x1ee6b16a4a0e629062081a3c0823,0x1ee6b16a4a0e629062005a400854,0x1095186562c2471de01352684114,0x7735867a545209035848f06110]),
(0x9986231107800600b4ce213286,[0x270388f33165,0x20a48b33d0e,0xb78dc740544,0x1e4620e310560,0x8c00c2f408ed,0x2203d2e2196c],[0x6a4044b230057a4ee6995c40823]),
(0x9986231103810428c49e0132c6,[0x203b88f53046,0x405b90f51029,0xd1190151189,0xe00b1c67a8a4,0x160125e85106e],[0x16c5200f490e62b8611359a40249,0x18b524ee418041bca20b59a4060a,0x1ee6a4eb41483130c102992c0648,0x169200e1534a27310f1997bc2980,0x12b228ac008ed405c37997bc4920,0x1ee6b16a4a0e629062081a446003,0x1cf02d46490ec2a0611359c06041,0x1ee024e85b144198a20b59c06402,0x1a87258a009e6384ab20d8786900]),
(0x9986231103810428c4dc2132c4,[0x837a02c59da0,0x64620ef0056d,0x203b88f3304a,0x70b1461b8af,0x146708a909da0,0x14e308e049561,0x18019da57a0c1,0x40535690b906,0x1e0208e15b1c8,0x551da67258b,0xca039a238525],[0x280314e3a4ab189e623595c0245,0x18b5040e3a48833c432b595c0249,0x61028c273ca7611696a12a00454,0x1ee6948b124e80b0c01a99280648,0x14730c0273da14ac8c2a12a0100b,0xa823dab1246e019813a99281205,0xe1021e2534ce22d8928d7bc4920,0x10e79c02534a14b16430d7bc6900]),
(0x9986231103818608c4ce01968c,[0x224a1cb029ed,0x225a149039af,0x149135c132ca0,0x12a0b5c22acc0,0x14e4aca0118e1,0x2b021c91a84f,0xb13d4e424e4],[0x1a601467639eb428224916440605,0x1a601467639e858549111644060a]),
(0x9986231107810608c49e0132c6,[0x2b788ee20148,0x1e40a0ec1006b,0x1eb21c411a1c0,0x25a1497b9a4,0x410388f52166,0x1ca3144908167,0x14e3242029d62],[0x18e7a04d5180129d6349163c002b,0x8b1b80251cc17958d4a12782054]),
(0x9b0626100f820c0981bc6c5026,[0x22038af3b16a,0x41591402b8cf,0x2263cc029dc4,0xa46204f0056d,0x41638af39166,0x1e55a02418980,0x14771869101a1,0xaf2316808062],[0x16c504062a1e9708e323593c0055,0x823b5c57a14c1a561019088060b,0xc22b5c37a14c3a5610110e80613,0x1093b9a5309eb2298100cefc21a0]),
(0x9986231107810608c49e213286,[0x2e3a9eb28046,0x14e308e149560,0xe10388f3316a,0x1eb21c41401c3,0xe10388f33165,0x1e45a0e308182,0x1e4020ec1046b,0xa308e169569],[0x1ee6b16a4a0e629062081a48002b,0x1ee6b16a4a0e629061009a400254,0x16c6a0a971c8113c0a1994b00644,0x10a3bd8b718241a4a01349f00823,0x1ee6b16a4a0253104038da3c2054,0x1ee6b16a4a0e629062081a4c2504]),
(0x994620d103840688347e840ee0,[0xa61b5ca61d20,0x677b1c5080c2,0x67031c6128a1,0x14e31d2019165,0x22620ef68d60,0x22635e341c04],[0x128394447b9ac1840a32da440069,0x18a025632a02d73c463916080245,0x18a025632a02d73c4639160c1205,0x18513dc63a46d42c81028b904910,0x1e512da63a46c538810214604980]),
(0x9a8623100f880c08c0fc6670c0,[0x225bd4e200c3,0x2263ce6201c3,0x836202f68960,0x22781c62314b],[0x1243942873d631198d0299c00055,0x125335c27a14c58c8101d0880607,0x10a4b9a6391eb60c41014f6821a0,0x10c5b48649caf70c41028bac60a0]),
(0x9946219107848608646e041781,[0x2e59d2a790a0,0x161021c91a88f,0x149239a6080ab,0x1ca49566010e1,0x2b0386f220e9,0x1ca490a6580e1,0x681016f6b024,0x68111eb6002d],[0x1693082a2b4ee201837a18440191,0x8608c4f62d4549d0e0359b0060a,0x18b524ee41483104cf0359440642,0x1ee6b16a4a0e629062081a50202a,0x1ee6b16a4a0e629062081a542062,0x8e3a14962da3105e50194c4240a]),
(0x9946239103800628546e041b89,[0x6c4082f680e4,0x6c120ef68024,0x1a0610a618542,0x1031300f22c2d,0xa1301c76b1e9,0xa60a4e06b14e,0x6c43c02090ed,0x806a86233169],[0x128394447b9ac1854602da480862,0x1c20808d5a4cc1bd4541d8440a42,0x16c1b9a53040f3a8482259881812,0xc53a1af2080952c6c7058444181,0x1a5488285a98f23867018f005202]),
(0xb28643020f09a188ce0207fc00,[0x222a88958c0e,0x222ac8050d0e,0x641250f08185,0xa20a88958c0e,0x16a2b9a7100c1],[0x86094ec5a9e91a1c013596c0055])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_35 : OK 15 L16 (d15_1_35.map (fun x => x.1)) := bat_ok (by decide) d15_1_35 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_36 : List (ℕ × List ℕ × List ℕ) := [
(0x9946239107800608546e041b41,[0x6813c8c0342b,0x10363c8203561,0x183120ef68024,0x1032044c5b5e0,0x88005ac4886b,0x46b1261a822],[0xec580657b9a441941124f04280a,0x1a7514895bdc8330620812f83004,0x1a7514895bdc8330430052f03024,0xe9580657b9a441941130f043084,0x1a65806953dc83b0242892f03204,0x2823dcb3946d600ca4887c44190,0x67735867a5642a0410288f05180,0x1cb4882541cc47b543030f047004]),
(0x9946239107808608646e041b41,[0x6822d820b5e0,0x103111eb6002d,0xef0082b63865,0x146484ae234e0,0x1464b8050b4e4],[0x1ee6b16a4a0e629062081a58002d,0x1ab28409721ea190c261d8140065,0xe852d8208c0d3248e794be0044d,0x16c1b9a53040f3a848491988060a,0x18b524ee41483104cf0359540642,0x1cf68d052182a600e95890580649,0x128394247b9ac180ca12da400864,0x1251182b73da820cec029968120a,0x1a9508255bdc4430e33012c43024,0x1eb408254b5845380331d2c43204]),
(0x329c43f84031a188ce02667000,[0x222a88958c07,0x22280645a5a7,0x646a50f08182,0x2229c835a5aa,0x450a4ea22c03,0x14b2b827608c0,0x222b5671a8c9],[0x18f694484a96670c8101d19c0417]),
(0x994622d113820608343c840fc0,[0x222206b601ed,0x2263c8803567,0x414316f680e4,0x414316d790e0,0x1464b805234e3,0xca481c5234e3,0xd231460a4a2],[0x1ee20c0a4a0e60b4a262da58002d,0x18e7a04d52d21280663916380065,0x128098047b9ac11c6a2ada3c0861,0x1251182e5b14820c077b59681209,0x16a70de4321256344101d45c4580]),
(0xb38453220019a1e8fb0801b300,[0x4143cce21403,0x641250f68580,0x22410a0199af,0x22401e430d2e,0x641250f68181,0xc55b5003b84a],[]),
(0xb38453020f21a188cb08003fc0,[0x220388f5a50a,0x640a50f38980,0x4121d0303d69,0x834b04f0050d,0x1007302f28886,0x41391601a909],[0x1cf2b083081ab508e94192a40055,0x16d130a873c643254101d8180095]),
(0x998620d113820600bc05059ee0,[0x6b43d47081c2,0x225910f48d80,0x414316f68c80,0x604a82b2890e,0x1eb189c009c88,0x227a00c191ab],[0x1ee6b16a4a0e629062081a5c0095,0x1ee6b16a4a0e629062081a600115]),
(0x998620d113820600bc05858fc0,[0x834b82b309e0,0x225910f18189,0x412316f68d00,0x6b4b844505e0,0x417910c181ab,0x1637b82438920,0x22201eb48d0d,0x1637914e11d21],[0x8e4086563ced329610249e86808]),
(0x998621d103800680bc45058ee0,[0x6c6a0c5100e1,0x1a343145080c2,0x183408e0095ed,0x226110f68d60,0x103614076bd41,0x2243dac00c8b,0x226a08b1a5ec,0x227910c58da0],[]),
(0x339853f90019a188cb08603300,[0x223a88928c0b,0xe208166228a3,0x836a50f10181,0x470a88930c0b,0x644b1af00907],[]),
(0x91e42cd103900388353990001e,[0x646a985300e9,0x64534e548186,0x22620ef2816d,0x101130c502daf,0x1a62a08010d21,0x64535c549d80],[0x1c922dea4186228407635a1c0251]),
(0x998623110b8006285c2606328d,[0x181020ad79867,0xee008a65854f,0x18878480389a3,0xa609d2e6014d,0x18101da540ccf,0x7131c6428af,0xa1034e61b989,0x2063ca7199c8,0x1e801c8b60c41,0x18800cef2082d,0xc6a0c1214e3,0xa6024e16b1ca],[0x1ed6214e2ac23480c2391728082a,0x6a404445a5a57b0ee0195c00862,0xa332c486100f3a5ae504f540871,0xb3a485721830a8cf13535408d1,0x1ca68d09608af098e402d8b408e1,0x1cf6a42462968198a201da481822,0x1c952c4d62066380a47851fc1828,0xc42bda201c6e431495851fc4105,0x86635c55202f1896901c7744128,0x1e438128304ae131aa1ad8b44851,0x1ee6b16a4a0e629062081a644861,0x1ee6a90249c05230c3584f5448c1,0x1022808130d6e531af49da486005,0xae3808263da34ad0a0995c06041,0x6231dca0242f5958d4117286101]),
(0x998623110b808608cc2606168d,[0x1610390f50ce9,0x470390f53166,0x30a0ad7a58b,0x1e800c4c09c8b,0x1ca0182912ca7,0x1e85806408987,0xee5002b309e5,0xe0719e22ad8a,0x16f40027189c4],[0x860a847695cb025e81b18b800d1,0x128394831280c799cd585a54012a,0x1ee6a0ca114203918b1a4e640464,0x14342da90904c395ee0195c8050a,0x1ed6214e2ac23480c221d728060a,0xc4435e0715825a82938d94006c1,0x18b688af3a468301c450548c0708,0x169334ea731e520c410218400851,0x1a87258a215e638c4102d89008d0,0x1ee6b16a4a0e629062081a681281,0x124329825a00e3942f68d75c1288,0x820ada34940763d487194a014c1,0x12b6082f29c0620dae428e0c1641,0x18b688af3a468301c45055202508,0x1a57198f088885a46051d0342641,0xe9234a21a00f5302b7197c02814,0x1ee6b16a4a0e629062081a6c4015,0xed721442bcc148c0c588f4c44c1,0x16e7b4071b0a9091065098d84850,0xa61b9ec6a167524040893a86441,0x40324a4385c85bd8d50d33c6804]),
(0x998623110f800600dc26263284,[0x475a82e03cc8,0x4f3a02b0388c,0x1715e748986],[]),
(0x998623110f808608cc260632c6,[0x415a1477b804,0x162785c720148,0x1611390f51007,0x2e12c0a3992f,0x4f09c885818e,0x10f1316438460,0x2b13dc742804,0x413a90b73c06],[0x18e7a04d5180129d69191640002b]),
(0x998623110f808608cc2606168c,[0xee104ca580af,0x16f088683808e,0xe20a80e43ccb,0x4f3ad880808e,0x1c159d2a780a2,0x1eb104883806e,0x10f1102b61c60,0x14e384c558122,0xe2081e852d8e,0x14e094474acc0,0x1e85886408187],[0x12e518282b48b01d8313d1fc00d1,0x1c952c4d62066380a40bd1fc060a,0x2551c0458da67b12e4094446120,0xa151903491c763d6d0094446804]),
(0x998623110f808608cc22263684,[0x16f1050470067,0xe2701eb50506,0x161709203a88f,0xe27b9800a0cb,0x161138803bd2a,0x1eb090e24b903],[0x644044f53527331650398701288,0xa051902491c763d6d1853fc6804,0x10148c40511c763d6d2993c87200]),
(0x998621510b800608cc2606168d,[0xe0131467b8a8,0x11ada979548,0x16f008683848e,0x18041da110caf,0x1e85806408987,0x80409ac78ccb,0x18803da311027,0xb78dc408928,0x10f02d8718444,0x1e802d8111c64],[0x1ee6b16a4a0e629062081a700641,0x10d72d8533c2951043381a700851,0x185511693b40e40c227997cc1281,0xe24b5cf20c0c42c255198501282,0x494002f2186b2b1ca69d45012a0,0x69139a861d447aca10198506014,0x1aa2ac88731e748c410197cc6050,0xc848405589a47b14e19d4506110])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_36 : OK 15 L16 (d15_1_36.map (fun x => x.1)) := bat_ok (by decide) d15_1_36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_37 : List (ℕ × List ℕ × List ℕ) := [
(0xb6064c003f01a610cc0679b300,[0x22790c971403,0x1c41ade238028,0x1c41890b79c01],[]),
(0x998621510b800628cc3606328c,[0x4f3ad8870480,0x10c0bda310087,0x1609a63954f],[0x18b688af3a468301c40a9520082a,0x18b688af3a468301c40a951c0863]),
(0x986634100f80038e093187fc00,[0x412910c1bc0a,0x412a1407916c,0x45091ec1a00a,0x41291ec1a00a],[0xc81adea49d8e28402235a2c0251,0x1ee6b16a49103018a1389a4c0825]),
(0x990e23110b808608cc2606b2c4,[0x16201c88705ea,0x29035ca22cc3,0x1c05a9e7088a9,0x880086c5b5e1,0x4703d4e61968,0x4041c2b6114f,0x1041bc2b0344c,0xca024ee088ad],[0x6723d66725a0128ac4058a0002b,0x6723d66725a0128ac4058b000a3,0x163121446bdc909cc5601008048b,0x8f3b9216a0a01acca6098b4060b,0x1ec380a45a92d105c830d76c0683,0x16e7b4071b0a9091061298d8082a,0x1ee6b16a4a0e629062081a7410a1,0x1ee6b16a4a0e629062081a781281,0x1eb7148938c28309ac02933014c0,0x1cf6a42462968198a201da4c1822,0x16038c8831589135cf505354240b,0x1cf695073080a58523610f542603,0x8051903495c763d6d08941c2805,0x12313147721ab291e00998546014,0xa648482521c363d6d01d6506404,0x1c53b1af0888b40d2a0196186500]),
(0x981e2a11038001634c80fa0ee0,[0x1ac010a608d02,0x650258673dab,0x2201d2e60d44,0xc235e809ca2,0x2251da44818e,0x653012b6bdcc,0x226a403231ca,0xc503163425ed],[0x14f688ab619c441d2100d79c1320,0x14368988719642bce10254641380,0xa8538cb7b04920da101d56c1807,0xab03ccd3a18a0a5c219176c1815,0x12d711803a9e8594c31058b41825,0x14d42d891146f3b8c10110081834,0x2c0390d4996a29de21917704805,0xad580c809d8e53d24189a746005,0x1c31358a2bd263a161011a2c6840]),
(0x98362c11238080ca8c80d81789,[0x161015ca41d2f,0x16f40480399c5,0xe01b984509e1,0x10f59ca409980,0x141038a91b567,0xe3ac4a20d2f,0x10f02d8429cc1,0x1eb01ca871824,0x161029e72a1c9,0x2b014ef53909,0x2a48d6e694e0],[0x12d715873282443c035898b800c5,0x1ee6a0e62900362d2a089a380522,0xe668d0c224aa7b84102d7c80528,0x87795a303168499c112976c06c1,0xca1a08d71dec4ac410157200845,0x1a9714c20ac044306f3a98641085,0x1cf68d0429c093054c5891682508,0x1aa711e5324e05a02260d7f82520,0x270110f188c97354c5950142641,0xed721442bcc303121588f5444c1,0xa61b9ec6a1690114708938c6441]),
(0x239c53f80039a18ccb00603300,[0x413988d28c0b,0x836a50f38182,0x22301a75146b,0xc512da750101,0xa658507139a0],[]),
(0x981e2a11138001634c80f80ee0,[0x77b1c322c48,0x60725e512cc1,0x4100c8c4b4ee,0xc690a60a1e2,0x41510076b989,0x41524e07106d],[0x1c16014869d6533d24189a780125,0x10d73c8b3958a00d21118d680815,0x1033a4ab71180535e1118d680825,0x10d73c8b3958a10d21018d640847,0x1cf6a4e86296628404189a781811,0x10e5048c12c0f2a5a719941c4109,0x1ee6a90921ca65b04100d1a04844,0x463ade92b48c1a14e0047d04845,0x1ee6a90921ca65b04100d17c484c,0x1ec208e96a0ab3394100d17c6844,0x1091356c510057b82719941c7001]),
(0x981e2a11138001694cc0781ec0,[0x8c189003bda1,0x6763c40405c4,0x67209e00a1cc,0x6c381e8090a2,0x10f60cc701165,0x223a98470da0,0x22228676b1c0,0x10f1948b61cc0,0x1832010f09ca2,0x184389000bda3],[0x14f688ab619c441c6102579c02c8,0x12e521653346f01c811317f80815,0xcd78c8b628e54384102579c4248]),
(0x98362c11278080ca8c80b81b81,[0xe47b9805a041,0x1eb098e403905,0xee204435814f,0x2e5a88703c69,0x2b7b8a939944,0xe470d6113c0c],[0x1af714820980b1b1474258e4002d,0x1af70d8a3ad06290410258e406c0,0x1813106e3a9ed1150b4811841449,0x1810106e3a9ed1150b4991847000,0x10248c0c511cf5b4272993c47004,0x484a9c41b001395eb6993c47020,0x4849caf585ac538830193c47080,0x1024ada13bca41818a7193c47200]),
(0x98362451238000ca8c80d81789,[0x18038443411af,0x1600a9e72a1c9,0x1e8618e428560,0x1eb41cc4281c1,0x77b1c442c61,0x2041dac7946b,0x188784c5011a7,0xc07b1c42ac48,0xb7b8a622127,0x1880048f698e5],[0x893086a081ed3b0a872d75402c2,0x18f721a522c60324223a98c00641,0x16e7b501130e0498a41a98c00845,0x49418e52006c729eb6854501282,0x648c45411cd61d417ad7544105,0x849ccf589ac538a41854506104]),
(0x307c54f8000fac1900cc667000,[0x412912d19c0b,0x4169c8548c06,0x416a46531167,0x12d3940f11901],[]),
(0x983c2b110382016b0c807a0ec0,[0x416a984480e3,0x1a30114242426,0xc500de84b16d,0x806890c198ea,0x225112d00d87,0x41510071b98d,0x10628ded5b080],[0x1c31358a2bd263a08102da2c02c8,0x10c510e9735e62896100cb90060c,0xae3848263dab400c34a96181811]),
(0x9e060b1043801862a1d58e4484,[0x1a23982c02089,0x47401ac484ce,0x1000b9a72b04a,0x83614c07b561],[0x1ab791c638440625051a8a48180b]),
(0x9e060b104380186291a58e4846,[0x2c110ed020cf,0x1076892a081cc,0x1070a44d73140,0xe16a009619c2,0x180134a443c67],[0x16e6b0a900861219e75213a8180b,0x1ed6184e1952852c043857281884]),
(0x9e060b104380186251a58e484c,[0x1a70a44833140,0x1070b9a24b140,0xe86892a601c1,0xc1102d7a065,0x107139a153120,0x1a1618474a003],[0xe830d24595ee6894c080e640cc0,0xe830c04595ee6894c0a4e641403])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_37 : OK 15 L16 (d15_1_37.map (fun x => x.1)) := bat_ok (by decide) d15_1_37 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_38 : List (ℕ × List ℕ × List ℕ) := [
(0x9e060b1043809842c1a52e4846,[0xed020291194c,0x20325eb391cd,0x402b1c87a8e4,0x1ca020292ace2,0x7088cd5258e,0xe01058d520ce,0x40621e5691c7,0x2059949238ef,0x1e4018ac58861,0xd3258339101,0xd620c311127],[0x12839483131ee6a8c0585a500194,0xac584c4121ee6a54301da68021a,0xe8339a522de248d41600e880270,0x1283b9a3609e5228cb005a500584,0xac5b9a4409e13254019da680609,0xe830925591ee68d4c080e880e40,0x820a9033a58b695ee019500100b,0x820a9033a58b695ee0194a0101b,0x820ada349d8a415e07194fc1029,0x820bc0361d2a4156d7194bc102b,0x2a130e073c6b4b4a8310d30104b,0x12c5b9aa28de8118e02050d41063,0x8113ced3206e4940c5a8d38120b,0x62221c03a5a67954c584d58120c,0x12b635cf3148209c68028e0c1213,0x14b6082f4008d70ce62a4e541243,0x820ada349d8a415e07194a0140b,0x12b6082f2988d71c60428e0c1603,0x820a9033a58b695ee0194fc180a,0x820a9033b12f0156e6994bc180b,0x12c5a04a195ee698e40050d41843,0xe92056278d4d2a18e0197c42860,0x6103dc242d8a2912d31d838400b,0xa101d2223d861a9c86ada604061,0xa101862791874a9cd42da604842,0x1ee6b16a4a0e629062081a7c6003,0x61331a542cef7092a0113e46820]),
(0x239c53f80039a19c0301e03300,[0x22390cd19409,0xa612da750500,0x89685e338182,0x413b566180a4,0x416a4c721563,0xa658407521a2],[]),
(0x91e42cd1038805883e0189801e,[0x416a1253016c,0x836a986480e5,0x8351c0e32585,0x41435e02b126,0x22435653012c],[]),
(0x9e060b1047809842c1a58ecc04,[0x1e42b163104c0,0x1c152c45021e9,0x14e424a138960,0xa102d0a209c3,0x2e2ad0a78920,0x14811c2e0152d,0xa15b86f1100a,0x322da60b125],[0x18e7a04d504ab498e019162c0095,0x12d5900c0a8c5139071bd38c009b,0x14e784e9220a61b58012d3a8021b,0x1ee6b169518a31110101da381214,0x14732c657118f688204252784460,0x12e13daa598e541060604a6c6013,0x1280b9a463c46028ab19da3c6440]),
(0x9c0e0b1043809842c1a58ec805,[0x12adca1a124,0x204b4c342c8a,0x22a08c73daa,0x90a8cd70ceb,0x10a72407289a1,0xa05b88f08c4a,0x64305e06b0ab,0x14a86b718a8,0x802b0237ada2,0x1480092d704e5,0xd099491a0e4,0x64014cc5b5e1,0x86882a3a4ac,0x1806910231ca3],[0x23219e263565029074b97b40095,0x1ee6b16a4a0e629062081a800099,0xac584c4121ee6a54301da6c021a,0xa101862791874a9cd5a1a600894,0xcd604e220deb721250293300990,0x1641a1456a4e103c4e618f98101d,0xe628923591ee6a14c081a801089,0x23219e263565029074b97b01095,0x1ee6b16a4a0e629062081a841099,0x16501d887a823234464b97b41209,0x1874b5ee1a8a1010465a1a60120a,0x1ee6b16a4a0e629062081a881215,0x16501d887a823234464b97b01219,0xe1039a253d641a4a8618f981291,0x1eb714893a0cd60c41029330140a,0x1ee68c4a324ac5a08101da6c1884,0x1440b9a543d6010ce6624e882023,0x1601190768d440bcae624e882821,0x6512d866a9283bc8e005a4c4160,0x1062314772c450a5ed00d7506060,0x1283b9a463c65128cb005a4c6440]),
(0x9e060b104f80180251a54e400c,[0xa25902f0398a,0x4f2902b638c0,0xaf590221b980,0x4b7940471941,0x12bc6c720c2],[]),
(0x9e060990678418025164cf6001,[0x85789cb00543,0x1c45a82503d09,0x1642a82e03d22,0x201b08532d0f],[]),
(0x964609904780190251e4cb6009,[0xa0209ca1a16c,0x2f02d83718a9,0x1801848578906,0x16f098a34804e,0x1070112e6854c,0x16f00443498ae,0xa0721e122d8a,0xa072c8a7a041,0xa02206c7082a,0x207b1c51ad06,0x62618af68164,0x6203c8c5b4a6,0xc1b42613ce4],[0xcc580a3391ee6a12a089a340702,0x14d72d89098e3221e02890d8081d,0x1862bd6e388610112a6a18a40861,0x18b6b8ef414891a8410196980891,0x6c3a8456a4267900e42cd300895,0x6f038eb414820a92c6994ac0899,0x12d5a0aa7082c03ce619173008c1,0x12838543591ee6b0c5009a341602,0x12a4358b014820bc677194ac2891,0x1ee6b16a48ce8308a4080e88410c,0x1ee6a0ca1a4ec580a4088e8c4815,0x6d23cc15b0ae4240a11cd304891,0x1e809409718e32354c5890d86811,0xa24848a68ce8339eb600e887004]),
(0x964608d05382190231b46bf000,[0x222b16f20cc0,0x14e1a488014eb,0x14e40c0921d65,0x16f18022494ce,0x222b16400daf,0x652284070568,0x10a239a728123],[0x1a95bdcc0110708c4a299610009d,0x14e784e9220a61804c6ad38c021d,0x1093b16e518a3104047b5a341601,0x16a70de43158849c4103545c6050]),
(0x851e8614126004723c029c10f8,[0x123038af0b162,0xc49446185af,0x36254f09562,0xc1a5450bc82,0x41700c819da9,0x41301c84b4ec],[0xcb734e578c4a2250103156c0907,0x27621c0509692bccd20d7840915,0xa730c88131ca7ada10254541244,0x1ea73568130c7290610254541a40,0x8d5886a73ca8618e10254582128,0x18829cca73d6d20c410254582520,0xa9599e0509870b90d20d7844905,0x1ee6a92c5850731483100f704914]),
(0x13182433b0019a180fc379e0000,[0x8d194224bc06],[]),
(0x10ce210e870c03a72300416401e,[0x83728cb40185,0x642b98a40169,0x109015a770824,0x223a580694c8,0x413bd2d280cc,0x2269ccf40189],[0x12e7b4a4188c10216762996c0125,0xa62052f009cd19d885a996c0815]),
(0x1099a2338c0a031f4c00e01b300,[0x221812d221cc],[]),
(0x10f8083f0f161b87300c1860cc0,[0xe84b4ce11401,0x415348f40c07,0x22501a821d23,0x4a0bd0d21c03,0xc50388b40d87,0x8303ccc11561,0x1093b4ce11401,0xc50310921dc3,0x6402c2a309e5,0x4a0b48f40c07,0xc57256c38068,0x107495a13094e],[]),
(0x118383e3f001f87e38380e38000,[0xa623c6d40407,0x23100854b4ca,0x620b54e32405,0xe803d4c2a566,0x12a038ec12163,0xc5234ef1a001,0x1495b8ec12001],[]),
(0x109e220f430380e7b340980001e,[0x22320ed495e0,0xe62b48e08c02,0x647254029d86,0xc53b82d20903,0xc54a1c0111a1,0xa6485c7111a8],[]),
(0x4f0207f9e00030f87183039c00,[0x430bd2d2a004,0x4100ca44bd88,0x5230ea0acc3],[]),
(0x10fc201e1e0c033f9f000039c00,[0x892a06230027,0x43095a92200c,0x622840c491e8,0x2248ca46a180],[]),
(0xfc207f9e0c030f87000039c00,[0x80414e60a542],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_38 : OK 15 L16 (d15_1_38.map (fun x => x.1)) := bat_ok (by decide) d15_1_38 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_39 : List (ℕ × List ℕ × List ℕ) := [
(0x98662c110226600a370981b3c0,[0x64039a958941],[]),
(0x98362c110223602a8708a41b89,[0x806a0623256c,0xd6102942866,0x206a8c51b0e9,0x43724043adaa,0x1a0628890a045,0xa67b00159da8],[0x1cf68c45490eb401860a99ac0065,0x610250b729e46984c29d7d00252,0x1ee6a4e41944c305680299ac042c,0x23039ea4ad026148d31d7d00492,0x1ee6a4e3130253010b5119741025,0x1cf6882c48ce85a8a6011974102c,0x1cf6882c48ce85a8a6011970102d,0x12b339e31102a2818d41d8401092,0xac5a12a7b9a730c41011204110d,0x1693082470dec6a14501d8401212,0x1855bdae42922080e61912041829,0x1cf698ac49c485a8830059901909,0xea3310b7b9a520c410252802908,0x14733dae62d02080a41a52804901,0x1cf0144c1a42a32c883b5a446009,0x1cf02d4c3a123104c523594c6101,0x1ee018241306549d0b5359b46108,0x1cf0086c310285a8a93b59b46801,0x1ee01d285b146290620b594c6808]),
(0x981e0d110221e00a8748e40ee0,[0xcf5a06521d80,0xc51b16f69d00,0x41035c452d23],[0x1a863dcb51d2520cc20812bc0161,0x1ee6a4e41944c304085a99b00429,0xc40940e1a44c7b4e85a99b01025,0x1cf6882c48ce85a80629197c1029,0x10732d8a73da520c41024ec0142c]),
(0x903e2d110221e00a8748640ee0,[0x188690a648de0,0xa61ad883b5e0,0x22539a938083,0x415380748d6d,0x40090eb68dc9,0x36944a604e6],[0x1ee6a4e41944c304085a99b40429,0x1cf02d4c3a123105a62919840485,0x1ee018241306549da85a99b40489,0x1ee6b166288281808a49da581025,0x1cf6882c48ce85a8062919841029,0x1ee20c060a0a262daa49da581085]),
(0x998623110238600834ce01b28e,[0x480bdac0248b,0x10c135e408069,0xc57054959da0,0x224b1c0699e8,0x1a01248c32141],[0x1eb7358849d4520c413012c401d0,0x1a963dca5810520c4131d2c401e0,0x1243b9af1286c4142602da6c042a,0xad0082720cce521ec5a58f40468,0x1ee6b16a4a0e629062081a8c0491,0x8e40405188c7531af5a5a5c102a,0x8101da3599c2515287b15501423,0xab38c064104a6b1ee484c301483]),
(0x9986231102386028a4cc2132c6,[0x220248c73da6,0x18d011211a848,0x91190d0b0ae,0xc0b5e44886a,0x8f00c4c3850b,0xce024e50ad42,0x1a04b0aa11868,0xb3948333d0e],[0x893886a73da50b10032da680069,0x610250b729e2611a72997d00245,0x81031034b5c23956a7998640249,0x1243b9af1286c4142602da68042a,0x1ee6a4e41944b430c102999c0468,0x23039ea4ad04689853997d00492,0x24025cd60d05588ef51986404a2,0x1895940743c467286468510c0582,0x1093bdae2b08a30c400ada500590,0x12c5a04f29c0a199cd20510c0a41,0x1283948c7b9a3128c102da500a44,0x1ee6b16a4a0e629062081a90102b,0x820a90c4bc033956d7194a0104b,0x12b635c428c0f31c41428e0c1063,0x4c580687b9a50a92621ce181123,0x16961403691c713cc80a8e0c140b,0x440a40f5310558cee6994a01423,0x1825bdae0206a4942431ce18180b,0x250110e3306a389ed4ada5c2182,0xa10186c239027a8e96ada5c4a01,0x1ee6b16a4a0e629062081a946003,0xa2025cd40563310ef628d2c6280]),
(0x98c620d1022c608a043a901cf8,[0x6a680222b0e9,0x1ac0214230c29,0x411bdac3a900,0xd5244c28504,0x227a06c581a7,0x4160c0f6a0ea,0x1603bcae110c1,0xa47194959da0,0x85039a95a8c7,0x22030e3429ed],[0x1ee6b16a4a0e131404189a8c0249,0x14763c22224c35b4054397581089,0x1664b1e27150a6802321d4cc1209,0x6f31d685398d011211153541215,0x464a8875b5cf2b10100c6b44904,0xea12d23335e42a1c103177c6104,0x1064adc250dac215e101d4646804]),
(0x998623110e386008c4ce0032c6,[0x16f09d040086e],[]),
(0x998623110e386008c4ce00168c,[0x4b381e133904,0x4f020eb63881,0x1613bda31150e],[]),
(0x9986039102386108546d009b89,[0x2803dac7246b,0x12d01901530a4,0x1ac020820a869,0xc57240a59da1,0x627a08059dac,0x6f0208259d81,0xa0719013adaa],[0x10e488cb2002a68de53b18f00425,0x1c8490c311c257adaa0318f00492,0x67215a870580329e912d8a01025,0x1a8718671002b7a925231a70102c,0xe3239aa289897a0c00ad8a01092,0x1e43b4ab30d48730011258b41095,0x86181a87b02b3b8a95090241191,0x10d7086a3102549deb031a701212,0x2398a36a9c90a1eb61107c1485,0x403b4a8331cb78c2951107c1491,0xc41bdae028292a0eb6090241885,0x1895bdae41027315421810801981]),
(0x88e608d1022e6009363d80401e,[0x167280830b8c2,0x4133dac3810b,0x415a0cf29d80,0x733c6a111cb],[0x1ee6b165308202292341da501015,0x1cf698226156400d0a49da501025]),
(0x1099c233800b831f4c00e01b300,[0x41700c5625aa],[]),
(0x9986039106386108646d001789,[0x2803cae1a56c,0x1670386f28826,0x627910c381ab,0x1490148d730c1,0xae09d2b020ca,0x207b98858d27,0x1c102d253a90f,0x6f0082b21d0c,0x6f020e261161,0xae004ca59d28,0xae01d213214b],[0x1495b9031140d61c267917a80245,0x128535c7310af5b04100d1580249,0x1a8718671002b7a8a9611a70024c,0x10e50c820940c325eb69d6700492,0xae484871a0cc029eb68941c0852,0x10951c4d70024299eb1b16600a05,0x1cf6a4e4194486054602da741092,0x1cf6a4e419448604ca02da781094,0x1855044838c0973c8d32d7cc1214,0xa301d0d52d2e208cc7856b01490,0x14523dcd61c0b320620a58ec4128,0x14763cc32002d5a4a87097584248,0x25335431240e21d8b7a18c84a01,0x43a1cf5b1aa1a4462855246120]),
(0x103e480e5011e7184033e60001e,[0xa66888a58c01,0xe62b84b20403,0x1a62888a08c0b,0xa669160509c3,0x832a0ee6992a],[]),
(0x911e0e110221e009478c6210f8,[0x6903988135e1,0x10f1b1604b885,0x16071d0f10c81,0x41539a938066,0x4172d47024c3,0x22034e64ad43,0xa4020eb619ed,0x1a04b04a184c8],[0x1cb6a0040a9ec38923315a840415,0x1474b9ec235683144100d6940434,0xc92900808ce27b16a735a801015,0x683254d2082571c0c5bd8d41031,0xeb6904a7986e2a50103155c1407,0x1cb6a0040a9ec38923315a801415,0x169694471bd8e219010294301434,0x1ee6b16a4a0e629062081a981485,0x69128e6691c87ad810152141494,0x1251206d7b0e67296101184c4b00,0x18f324ab4394d20c4101d2406240]),
(0x911c2e110231e00947886210f8,[0x605bc4e40525,0x1603988513d01,0xd328a412181,0x690390c135e1,0x4101d2e30d4b,0x41501c769969,0xa8035e322d86,0x415240e31c6d,0x1050106c5b5e6],[0xac021cd4a967099e21917b00415,0x6f2080a4b42659d854397a00485,0x1ee6b16a4a0e629062081a9c04a1,0xac021cd4a967099e21917b41015,0x4408c0a594e643d8d7258f01031,0x1895a0050bd4720c46735a8c10a1,0x1c913d6a418653b1a1011a1c6840])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_39 : OK 15 L16 (d15_1_39.map (fun x => x.1)) := bat_ok (by decide) d15_1_39 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_40 : List (ℕ × List ℕ × List ℕ) := [
(0x239853e3c301a18ccb00603300,[0x413ac8030da5,0x413ad23311a5,0x123209806bce1,0x413a56519944,0x16530022428ee,0x413a4a021943,0x223b4ab19944,0x223a869591a6,0x643a50c081e2],[0x10f70c45391aa6192102d0800057]),
(0x919c23d10239e008c4fe003300,[0x41590c719408,0x64120eb685e0,0xa6505c71016d,0x10322da17b040,0x2238caa219ab],[]),
(0x10fc401f060f030f9f000039c00,[0x620952863404],[]),
(0x1170007cde03f9ce07873000000,[0xa4398434802a,0x62095072180f],[]),
(0x14f0007c7e30c30f87000039c00,[0x61209280158f],[]),
(0xa58643090320218a3c319833c0,[0x2011da37308f],[]),
(0xa58641890720a0ca8c80d81789,[0xe023d0e1ac22,0xe02386f4094b,0x6f01d8252481,0x1cb01cc851481,0x153d6e494e3,0x6f1012a21c2c,0x1cb400a131d44,0x6f1114760029,0xcd600a849162,0x1ac0090649483],[0x1041a54b3b1e26802e29914c00c5,0x1041a54b3b1e26802e29915000cc,0x1ee6b16a4a0e628483101aa00311,0x10951440205cc68d6f31cf9c0322,0x88188256b9e93814c599150044a,0x1071254b231e16940e30d198044c,0xe8104066b9e92154c58d178044e,0x1071254b231e16940e30d17804cc,0xea60900194c97916d0b97ac0622,0x88188256b9e93814c59914c0642,0x147625617b4c2191050397ac0885,0x128531666bdc520c4101cf9c0891,0x820a06a5a5a7600af7195981045,0x820a06a5a58e380af69915c104e,0x147625617b4c2191050397901085,0x22b42850d8e3ade449935410cc,0x14242d2c79dae298830051401105,0x82484ef5a18a734c3015a881405,0x1861290573ce16ac03225564140c,0xcc1040468cea72d0f2a5548140e,0x4e2902902c6f429ac399034142a,0x402b9e93918d52c23419354144a,0xe4b0836a0ab329e111d8b4144c,0x1861290573ce16ac03225548148c,0x440b8ad3bd885806951915c14c8,0xea60900194c97916d0b97901602,0x444a8c070d815b4e8795a881604,0x4a4388028dab799276051401610,0x4409cae63da8580695195981640,0x1c22bda7430640282b499034188c,0x128531626bdc730ca0091040202a,0x8a1a040784c9734ac3ada982222,0x12c5a143711af014e1118fdc242a,0x14b48d046b9e730585008fac244a,0x1072254b0b1e36944e3011a824c8,0x6702d89729af2988808907c282a,0x146410626bdc562d2009ceb428a8,0xe820c466b9e90954c5811a8404e,0x16a49d80315e36850e208fac40cc,0xca41521601c46ac6f11ceb4482a,0x1441a4a7730c87b44102da984881,0x10951ca1301cc68d6f1110404888,0x1895bce2005a871544198fdc488c,0xe303c812a1ab7198a48907c48a8,0x21902e33cab5212c69d6046028,0x6f234ae3a00953162099784602a,0xa1135cb025e33b08a419060604a,0x2531c8e4bd4802c6c68957060a8,0x2510c883a9ed031c959906060c8,0x1071254b730c02b46478509c6220,0xe81006f290c97354c58509c6801,0x401ad2d530a43202f71d6046808,0xa13206d031474ac8f709570680a,0x1ea594c2735244306009d8606828,0x1e3225615080d3b0a87197846888]),
(0xa4364c09232406285c15031b89,[0xcf2a80760489,0x435b40823989,0x43035cb61109,0x12a1e7699cc,0x1e602825230e9,0x77b8a12190a,0xe59c6850824,0xc503dac3a42a,0x81856e608ed,0x16200d44425cd],[0x14959d857350133c620117ac002d,0x1041a54f08960395cd619634012c,0x1883ad4f70122194c16917ac0292,0x14b48d050b08d73ce01196340312,0x14b48d0501c8c6bdc11190ec032a,0x1ee6b16a4a0e629062081aa404d0,0xc011d0f20c2b615c95353a4052c,0x881882f024aa62cee69912c0650,0xa81040f1a48a62cee6990f40710,0x1af625642994e00ce81056e00712,0x2c31c8f58808715aa48d15c0728,0xa81040f1a48a62cee6990d00730,0x128531646bdc2080e628d1b4080d,0x12b1a14d60081119e7714f54090e,0x1e3539ac3010710525591a64092a,0x16e784466950c49c035118b4092c,0x16e62920695063902278d1b80a90,0x25021a733c624b88a62d3540b12,0x48330a353d276b96101137c0b22,0x128531646bdc2080e628d1b8100d,0x1601b9a6525e12b04741137c112a,0x1a34002e330aa21d227ad354112c,0x16e62920695063902278d1b41290,0x480bd676a9c30192c2918b41312,0x400b12e30d677a9a5411a641322,0x14440d26639677b441014f541330,0x2f010ec6a0a24a96670d1b81448,0xcd794677240152d824117ac1460,0xed7ad830152e0888a41912c1490,0xed7ad821912e004aa4190f41510,0xed7ad821912e004aa4190d01512,0xe22bdc90918040d4d5996341520,0x1832bdc72014b309090b53a41524,0x8c3b92030dea6a0222ad3541528,0xe220c0c2a8c85a5ae7856e01530,0x2f010ec6a0a24a96670d1b41640,0x40335e862dc148d47214f541702,0x1c1129a85bd2021c6c3147d01710,0x125398016b94c5bc434118b41720,0x1a9795c65804a21c2860d15c1912,0x1a7795c302c4c525012190ec1922,0x1c22bda75b1280988a00d15c1924,0x1ee6b16a0a50731483101ab020c1,0x1cf688a8330274ad441811842511,0x4088ab1b50e3bd8a4990f4410c,0x4088ab1b50e3bd8a4990d0410e,0x16a4b1a3289e83900e3056e0412c,0x1ec3b9a4324ab4286208118441c4,0x80398255a58a6bdc810d15c430a,0x101388c52280973d8b1b53a44312,0x1895bce2021aa20c2e29912c4805,0x1cc794e30ac4d525002196344902,0x1895bce11a1aa2880e2190f44904,0x6190e92bc4e6b1685056e04906,0xa31d2f6a0a31056c7118b4490a,0x1a9509c75982c1a0807947d0490c,0x1ca795822046941ccb0353a44912,0x1895bce11a1aa2880e2190d04924,0x1ee698436100752121594f544928,0x12f71c8831582081aa1ad3544b02,0xa82286c4b8267b562381aa46005,0x2510c8b0350e3bd8a49912c600c,0x602bccb721a261d414917ac6802,0xe52002a6b9e65b12240d1b46808,0xe52002a6b9e65b12240d1b86a00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_40 : OK 15 L16 (d15_1_40.map (fun x => x.1)) := bat_ok (by decide) d15_1_40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_41 : List (ℕ × List ℕ × List ℕ) := [
(0xa4364c092320a6086c15031789,[0x6202d8d72504,0x1395687b9aa,0x16e0044351107,0x189308042bc6d,0xd6146830829,0x1001858d708ab,0xea795c120166,0x205a1471b8ad,0x14703d6e29026,0x1cb0214711023,0x430212c711ab,0x12c008a61bda4,0x147781c121566],[0xad7204a5a58f090c019cfb4006a,0x6550888081ee4acc7635a9800e2,0xad7204a5a58f090c019cfa8026a,0x147625617b4c5438620117900305,0x67684c01118a72d0f2a5560030c,0x14100c467a5a762dc8215028032a,0x2e31c025212c6956f20d090042a,0x1c568901191403bd8932d76c046a,0x1867256a120e02b4647851b004e0,0x80598655212d0b1e7709028050e,0x2e31c025212c6956f20d078052a,0x1a9709411a1803bc855998b4062a,0x143491076b9e65b041014f4c0668,0x14b48d050988e680ec7895cc0701,0x14f2b1020102372cc76a55600708,0x1ee68d42214e862d20305a64070a,0x16e784466950c49c602298b4070c,0x8b4882571ded029834195700728,0x14d72d2c01caf190c80890e4086a,0x12c5a1421bc04734e628506808c2,0x1ee6b16a4a0e629062081aa808d0,0x1ee6b16a4a0e628483101aac1091,0x1cc790e12986a6810b4895cc1304,0x4e290235212c6816f3991241422,0x86284e013d097354c58d0a41602,0x12202c6f638a1534c72218cc1620,0xa20186f0b52a439676117901700,0x1c22bda75b128099441811841849,0x12c5a14203c24734e628d0a42105,0x4b03106504ed191e57250ec210e,0xa96184879dcb091a01a937c230a,0x10031d241146f62d4e685a64230c,0x1cf68ce2219090954c5811a4240e,0x1a5725ea1a0823302059d15c244a,0x1cf688a8330274ad4400d0ec260a,0x1a7725ea2a0c40b060589028260c,0x40590235212d331e571d15c280e,0x12f70c880b4023b0ab519350284a,0x86280e313d097354c58506828c0,0x27214cc7b969534620218cc4105,0x1a343d8e29c440282b499570430c,0x1ee6a14621c2562d20188e684868,0x479c625212c2b5667051b04884,0xc103c4d3b88a5b103494f4c490c,0x18f3a56a1a0826802e2991246005,0x18f2256a120e16940e30d090600c,0x55b0830a04d3bd497198b4610c,0x18f2256a120e16940e30d078620c,0xe8235cf3246a62c410150286308,0x1e01b0cb525050904d71cfb46808,0x9329830904e3bd056ad76c680c,0x1e8094c061d6a1912d7090e46848,0x1c763cc1400434ac85535a986880,0x1e01b0cb525050904d71cfa86908]),
(0xa41e4c09332422883c05019ec0,[0x1ea224e3338a0,0xea790061956e,0x8a3986f5b920,0x60489e40a9cc],[0x1862a90373ce0089246ad4f4030d,0x462a90c73ce01a4246ad690410d,0xc943dcc68d423aca101064c430c,0x1ee6b08b52506388a100cff0490c]),
(0xa07e4c090321a608cc06663300,[0x2248145698e4],[]),
(0xa49e47090320218a0e0189cc1e,[0x18d2888908c08,0x222a14b681cc,0x456ad2143140,0xa96104068543,0x1a54b04122d03,0x644b0ef6a8c5],[0x1ae38d62228c543d210318201414]),
(0xa42e4c092324a6086c15031b81,[0x16e20ce112900,0xea099c42ade0,0x147205e6580ae,0x16e0910350047,0x16e08c0851c44,0x1472180f0b8ab,0x144038cf5a4e1,0x16101103535c7],[0x27214c95206e6b00b13d4b8002d,0x18e7ada9428a730c4101171c010d,0x14959d857350133c62011798012c,0x21902c5b528299ea3b96f0012d,0x27214c95206e6b00b13d4a4022d,0x8298ea4ac4f6b8640b0ac00269,0x1895bcc11a1aa289c03910fc030d,0xa3a12268dcf5b0a6090ad80329,0x10351526204e0589cd63d4a4042d,0xa37a1496ad843384101d540050d,0xa9309040346c7b94b384c780708,0xa9309040346c7b94b384c740709,0x8e398054314f5b4620a54940710,0x12c5a14471da2081e3314fc4080d,0xed7208a5a58f19841014fc40829,0x27214cc7b969534434018cc082d,0x8d700e53250f5b0620a8e100869,0x8e399254314f5b4620814740e00,0xae524480b08f5b46701940c0e04,0x1840a502515c3381eb69940c0e20,0x1a871cac5a923100267917981025,0x14542d2d7b1c2080e619171c1029,0x1a9591811804f51d053396f0102d,0x1e10204a5a5a520d877195b41069,0xa850de472cc96344101d53c110d,0x16670c8f515020812c69d53c1129,0x16c6a12a794620808671d5401229,0x6e6a04938145305eb610ad8140d,0x10d1bc265b12e01d451110fc1429,0x1a3008883152a59d8f704c701449,0x1a3008883152a59d8f704c781601,0x18a418a0391c3105eb6a54941602,0x1a3008883152a59d8f704c741609,0x14c599ee3a122080a41b5a9c1700,0x12d5a14203c2c3b8a41995b4210d,0xa9309040346c7b94b384c702309,0x1624994728103205ed730ac0240d,0x128300a7711a3105eb628e10280d,0x8e381254314f5b4620994742849,0x124180a613d077354c58510828c0,0x6b6354e3bd220808541980c60c0,0x1e8100c51a48a62cee6851086840]),
(0xa43c4d09232626083c05018ec0,[0x414386b0348c,0x2258c044392d,0x416a56362080,0x3224ea118a1],[0x8f508e37192d615610209d4010f,0xa04b8ef6b164520c31054e4012d,0xae381244314f5b4c31054e4030d]),
(0xa49c47090328218a0e0181cc1e,[0x416a5650214c,0x222a50d52d80,0x10b039a239426,0x1a5025021ac24,0x225b9a851580,0x41438ab63540,0x64480aa6bcec,0x644bc0a614ed,0x1a06184818564,0xa051c2b18904],[]),
(0x98370603006314cd8b803005a9,[0x16c0b5e54808a,0x12a68443601cb,0x12a0b5c35804c,0xaf21d804182b,0x1c311d4049828,0x18b68485501e9,0x6408a473da3,0x62724ca021a7,0x85781863a1ab,0xe00bc6e2a50b],[0x14e614c1110034b4eb7a19980055,0x1ee6b16a4a0e629062081ab400b4,0x820ad89520c72bc6e681ab400d4,0x128535863b8a31056f0111600542,0x109518ed638a35bc410111600548,0x1ab798a2090604a8ee6219941015,0x16d78826290603b92a6219981034,0x1cf618ea5a4a810483035a081085,0x1ee629663a4a820c41035a081091,0x2f031a733865125685111602a20,0x1e101ccc6b8655a0495111604a20]),
(0x98670c0301e05063033187b300,[0x4100ccd71584,0xc57ac4c385a0,0x416a8c51b104],[]),
(0x981f060311e0540143807190f8,[0x160188ac0bda9,0x226a4ca581cc,0x6059c49785c5,0x66a8a413101,0x224806b7358a,0xf1a1853acce,0xaf02163230e6,0xb684ac49062],[0xc82b9696a9e33b0410118100548,0x14763c6d590c92a1c10097741184,0x10d73c67590c92a8410317641248,0xed7a16c51062714c102508c1508,0x1285358b7b8e520c41018ffc1540,0x1ca69cc0494830890c5bd8984601,0x1462906c388206b9e85a56e84821,0x693380c40447695ea5919ec6005,0x1a81952a32c8c104077b98746021,0x1ec3944968c8e5a1410190986804,0x1ec6ac4638c8a4a0a1039a146820]),
(0x98370603046314cd8b801005a9,[0xe1038af1ad09,0x1e5230eb32020,0x437240a419a7,0x12a035c36044b,0xc0688a41b10a,0xe8038af19022,0xf095c859ccc,0xe0a1433a4cf,0x10033c6e28824,0x120504435b4ec],[0x1ab798a209060525c743199800b4,0xaa4082b7b9a048cc7231678014a,0x14542de20b9a031d23231678044a,0x128535863b8a31056f0111580542,0x109518ed638a35bc410111580548,0x1ee6b16a4a0e629062081ab81034,0x1ee6b16a4a0e629062081abc104a,0x1ee6b16a4a0e629062081ac01054,0x1cf618ea5a4a810483035a081085,0x1ee629663a4a820c41035a081091,0x16e7a92521cc3600224358942908,0xca2ad04188203b1ae7a56ec2a20,0x1cb7948a49cc3089804358944602,0x1462906b408206b8ec7a56ec4a20,0x14d6082f71060399282ada246201,0x12d18444414063b98b7a98e06220,0x1aa63dc2090604a0e62ada246801,0x1a9191011140662cee7a98e06820])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_41 : OK 15 L16 (d15_1_41.map (fun x => x.1)) := bat_ok (by decide) d15_1_41 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_42 : List (ℕ × List ℕ × List ℕ) := [
(0x989f07030061946ccac210401e,[0x22538a9334e0,0x1a54816c12861,0x414b9aa014c7,0x12a68022615cb,0x1a55018b0a482,0x6463cab334e0,0x645bdac014c7,0xab611206a8e3,0x64030eb695e6,0x22024ca2b5c7],[0x1cd41062098a03a96f4b181c1015]),
(0x98c71800198c53060e00c315a9,[0x10d3848561940,0xe8330ad0102f,0xe66a16c281e4,0x1a829c0122986],[0x820bcae1816c4a9063b5ab40a05,0x1af7296c424e629061100c5810d1,0x1cf60824180c752d25435a041285,0x16d7254f3a0c510483030ae81291,0x1ee610620814b31d25435a041885,0x1ab73ce95204131483030ae818c1,0x1ab7a547730c51048302198c1a81]),
(0x981f18006181d0644e030c50f8,[0x224286d31d20,0x2268148199c9,0xed330480046b],[]),
(0x9b0703020ca85c01c8c201cc1e,[0x57adc120923,0x18043c2222963,0x417b8082b14b,0x86184a205c3,0x18042866091a2,0x6463c0b334a8],[0x18d7b96741549204031192641700,0x1ac7914e598e848c410152601d00,0x1a77a9857110b48c410190c01e00,0xca29d8d73c83121610257002054,0x12333105689c77a9610119fc6014,0x1aa6250731483139e102da206084,0x1cb790cc69d49284031218a860c0]),
(0x998730003d98466c0c31863300,[0x2253983311e5,0x4119d45638cf,0x2270cca794e4,0x41614833bd48,0x402a1c1329e7,0x412bd4e41887,0x4171c6f29186],[]),
(0x98670c000ca651870b00618cde,[0x1a82806431d4c,0x683b5c430145,0xed300645a125,0x107219c500ded,0x1a7214064a163,0x10469d43015c6,0xed3116301528,0x64439a751920,0x10669d8500de4,0xa63b5eb18188,0x226b0eb425ea,0xc56ad0700dec,0x10730c042b5cf],[0x1ee6b16a4a0e629062081ac40015,0x14941cc520c4f5840e63550c001d,0x12a4148730c4103d6e63550c0035,0x820bcae181ab6254831dab40055,0x82095e37340b6254831dab40095,0x1ee694831040b6254831dab41015,0x1ac52507314831040e7ada1810c1,0x12a4148730c4102dee6b150c10c5,0x14941cc520c4b7840e6b150c10d1]),
(0x98670c030ca651870b00000cde,[0x41428ee63d20,0x226ad0c3a9e9,0x83b8c31148f,0x227b1c801d4b,0x417200a7a587,0x1077b8a309882,0x10773c8510cc1],[0x1ee694831040c5a928399ab800d5,0x1a7710af198410216c52507020c5,0xed73c64298485840c52507040d1]),
(0x981f03018089d061c8ca07fc00,[0x4169549181c4,0x64435ec10161,0x832b5eb08182,0x41411c06a8a3,0x22291c01a50d,0x646b028009eb,0xe6428ae6bd2c],[0x14e6352b3a004794c110d9980055,0x14e625a75bc80414c110d99800a5,0x145019096b9e16116219d88c0125,0x145020cd4b02f7116219d88c0245,0xaa025a6439e16086459d88c0425,0xaa035283302f7086459d88c0845]),
(0x9a2701c261b05c0038308c50f8,[0xc801c8e0bd42,0x2260d006bceb,0xb615a32092f,0x1a301d624b02a,0x416acc061de3,0x522d497b86c,0xc03b828509e9,0x9515a321d6e],[0x16f0912c42867018456b8f1c02a9,0x8d520e6289cc4bd6100d82002c4,0x1cd3b16023d45424c110da280a81,0x14d61cc9415cf2016110da281029,0x12d1b8eb609042994103d8e81a08,0xca29d8d73c83104085a56e42045,0x10619dca5b1a513c81024f5c22a8,0x1006a5e7730a45a8611199f42405,0x1066a5e7730a45a8610099f03800,0x1066a5e7730a45a8620819f43801,0xec119c9535e342c810158bc3808,0x1ec3088b40ced525c10158bc3a00,0x1cd4296f4b082298e100d8204428,0x1661a98d73d2511c810213e060e0,0x8a3940110ccf735885a56e46401]),
(0x981f03028089c461c2c3f7c000,[0x642b5eb08182,0x4169549201c3,0x412b5c920143,0x836958b081e2,0x6403da560966,0x835958f0980d,0x224b9a530c0a,0x220154e2192d,0x1072b5c64bd4b,0x180798e822d43,0x140718e80a582],[0x82095e37190d02d8951dac00095,0x82095e37190d02d8951dab800a5,0xc962905685ee0116219d8880185,0x126615aa405ee0086459d8880485,0x1ac521263b9eb28c41011a1805a0,0x1ab7a92e39008614c110d98c1055,0x82095e371d0d0316a499ac01085,0xc419dc57a16d1040c5250e81151,0x86195e77216d131410250e81454,0x4438dc543d6c3040d4a90e81511,0x823950373d6c335210290e81514,0x1ee6b16a4a0e131483101ac81550]),
(0x98670c020d8641e303379f8000,[0x22200a650d8e,0x41799c02a08c,0x412b98f19904,0x41201ca30d05,0x411a0c5711ea,0x412a9e81b1c4,0x22238a0199ea,0x64128a0719a1,0x221a0cc515ee,0x411b1ca29106,0x412a9ec19904,0x221bd4e31105],[0x1ee69483120cb6254101dabc0055,0x10d7154b390cf1840c1257640251,0x1a872ce5510c103c6c1257640845,0x1ee6b16a4a0e520c41019ac80a83,0x16c6bd097194100c4521d5082283,0x18b6a5cf419431040521d5084883,0x1cc2a5e85b543104073118d06083]),
(0x98360442818344a18383df0009,[0x742d497b9ac,0x160635072bd24,0x802ac627b5cc,0x83bd4e5a4cc,0xf618e8205c5,0x620de51302e,0x1c04ac623a888,0x401912e32965,0x601192a2b824,0xa02306d7882b,0x20431477a5a6,0xc78485419a7,0x951c4d08d68,0xd1848550989,0xa48d0111ccd],[0x40405cc58cef2912a69989400b2,0x28009c95148d19d8b7998940191,0x4f59dcc180a8328246a4d500492,0xeb789c12194d01583424d500590,0x14f699036102e388a05a4d5008a2,0xab401a408d8e11d467a4d500a22,0x12d729033b16f214410198940a28,0x80695eb6292e088e34198940c82,0x16e7b00111c684a8a4699894104c,0x18870de65048d280e25a4d501248,0xe878daa4ad8e104850198941a02,0x2d711602b068518477a4d501a08,0x6e431e71140b090ca6a4d50204c,0x18f72c052254d38c224198942248,0x14e6a502090a062c677998944045,0x8595aa308ef1b081724d504105,0xcd7a90501c4b2046c724d504111,0xad011e7184485256c7198944510,0x8e685623a8cf60c05424d506044,0x6f41da4288205b1497198946104]),
(0x9e070300cce85401c2c071801e,[0x22330af53960,0x222a4ce5bd40,0x227adc50192c],[]),
(0x9e0706009ce2540143807180f8,[0x221accf03989,0x223306f53960,0x41729e600d89,0xc078c851310e,0x60718e87a4a2,0x2278c0b3312e],[0x1855348971d0b0bcc200d7cc0249,0xac53924685e63a16200d7cc0449,0x1a971c68510a61040c5bd8981025,0xed795ca6106242d210190b81b00,0x1a77b14e2a16920c410190b81d00,0x1a979c68510a61040b6398987001]),
(0x829d8324001794713c03964000,[0x22218a968dc0,0x641352508166,0x64125a530560,0x83125a508166],[]),
(0x79ac3cccc7819ec0c00003300,[0x831054940187,0x224b0ca21403],[]),
(0x81e6c012023001e4f9cc080cc0,[0x8111d83021ae,0x22231c369d00,0x81b981289e4],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_42 : OK 15 L16 (d15_1_42.map (fun x => x.1)) := bat_ok (by decide) d15_1_42 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_1_43 : List (ℕ × List ℕ × List ℕ) := [
(0x2660c3c3cf98006c0c00003300,[0x41480c51bcea],[0x1ee6b02b5250731483101acc4803]),
(0x39c0fe1c1de398000000001df8,[0x4150d07581e9,0xc5510e8025ab],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_1_43 : OK 15 L16 (d15_1_43.map (fun x => x.1)) := bat_ok (by decide) d15_1_43 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c15_1 : OK 15 L16 (d15_1_0.map (fun x => x.1) ++ (d15_1_1.map (fun x => x.1) ++ (d15_1_2.map (fun x => x.1) ++ (d15_1_3.map (fun x => x.1) ++ (d15_1_4.map (fun x => x.1) ++ (d15_1_5.map (fun x => x.1) ++ (d15_1_6.map (fun x => x.1) ++ (d15_1_7.map (fun x => x.1) ++ (d15_1_8.map (fun x => x.1) ++ (d15_1_9.map (fun x => x.1) ++ (d15_1_10.map (fun x => x.1) ++ (d15_1_11.map (fun x => x.1) ++ (d15_1_12.map (fun x => x.1) ++ (d15_1_13.map (fun x => x.1) ++ (d15_1_14.map (fun x => x.1) ++ (d15_1_15.map (fun x => x.1) ++ (d15_1_16.map (fun x => x.1) ++ (d15_1_17.map (fun x => x.1) ++ (d15_1_18.map (fun x => x.1) ++ (d15_1_19.map (fun x => x.1) ++ (d15_1_20.map (fun x => x.1) ++ (d15_1_21.map (fun x => x.1) ++ (d15_1_22.map (fun x => x.1) ++ (d15_1_23.map (fun x => x.1) ++ (d15_1_24.map (fun x => x.1) ++ (d15_1_25.map (fun x => x.1) ++ (d15_1_26.map (fun x => x.1) ++ (d15_1_27.map (fun x => x.1) ++ (d15_1_28.map (fun x => x.1) ++ (d15_1_29.map (fun x => x.1) ++ (d15_1_30.map (fun x => x.1) ++ (d15_1_31.map (fun x => x.1) ++ (d15_1_32.map (fun x => x.1) ++ (d15_1_33.map (fun x => x.1) ++ (d15_1_34.map (fun x => x.1) ++ (d15_1_35.map (fun x => x.1) ++ (d15_1_36.map (fun x => x.1) ++ (d15_1_37.map (fun x => x.1) ++ (d15_1_38.map (fun x => x.1) ++ (d15_1_39.map (fun x => x.1) ++ (d15_1_40.map (fun x => x.1) ++ (d15_1_41.map (fun x => x.1) ++ (d15_1_42.map (fun x => x.1) ++ (d15_1_43.map (fun x => x.1))))))))))))))))))))))))))))))))))))))))))))) :=
  (ok_append b15_1_0 (ok_append b15_1_1 (ok_append b15_1_2 (ok_append b15_1_3 (ok_append b15_1_4 (ok_append b15_1_5 (ok_append b15_1_6 (ok_append b15_1_7 (ok_append b15_1_8 (ok_append b15_1_9 (ok_append b15_1_10 (ok_append b15_1_11 (ok_append b15_1_12 (ok_append b15_1_13 (ok_append b15_1_14 (ok_append b15_1_15 (ok_append b15_1_16 (ok_append b15_1_17 (ok_append b15_1_18 (ok_append b15_1_19 (ok_append b15_1_20 (ok_append b15_1_21 (ok_append b15_1_22 (ok_append b15_1_23 (ok_append b15_1_24 (ok_append b15_1_25 (ok_append b15_1_26 (ok_append b15_1_27 (ok_append b15_1_28 (ok_append b15_1_29 (ok_append b15_1_30 (ok_append b15_1_31 (ok_append b15_1_32 (ok_append b15_1_33 (ok_append b15_1_34 (ok_append b15_1_35 (ok_append b15_1_36 (ok_append b15_1_37 (ok_append b15_1_38 (ok_append b15_1_39 (ok_append b15_1_40 (ok_append b15_1_41 (ok_append b15_1_42 b15_1_43)))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x881f88023c0bc107de1000f1e7bfc0,[0x1063b14f480b0,0x62235e10296e,0xe83314503e09,0x10783145019e9],[]),
(0xa219300220e10c181667373980331e,[0x6463d69029a7,0xc57a02201e0d,0xc581d02005ee,0x1644b9836a8e0,0x41320ef01590],[]),
(0xa431070141d41f3c10107e03039df8,[0x430bd0c4c00b,0xea335654008e,0x434860c5810f,0x853b56a719e0,0x1c75180823605,0x62624307a160],[]),
(0xa0e11c0103d03ef8400700f1e7bfc0,[0x4363e0102964,0xe642da5039e9,0xe64b565721e0,0x6413161041ea],[]),
(0x1fe07f83fc3fc7f9feffff0000000,[0x4408ca7520c9,0x1495b1ed13a01],[0x20e6290620c1ee6b16a48000000ff,0x358b52507818a4188207b80040101,0x18a4188208316a4a0ee6bc0080103,0x18a41882082d4941dcd63c00c0107,0x18a418820839ac5a9283bc010010f,0x18a4188207b9ac5a9283c000c011f,0x18a4188207b9ac5a9283c0008013f,0x18a418820741ac5a9283bc004017f,0x316a4a0ee698a41882083c0080301,0x2d4941ccf714831040d6400140303,0x14831040f72928399ac5c00180307,0x2d4941dcd618a41882083c00c0701,0x2928399ac594831040f7400180703,0x2507315ee690620818b54001c0707,0x39ac5a928398a41882083c0100f01,0x39ac5a928398a4188207c000c1f01,0x39ac5a928398a4188207c00083f01,0x41ac5a928398a41882073c0047f01,0x41ee6b16a4a0e629062080000ff00]),
(0x40fffc000001fc3f8fe7f7ffe00000,[0xc70bca413803,0x83099c27a0a7,0xc238c2403dc5],[]),
(0x807f8003f03f001f87e3f3f7ff8000,[0x86285cd78043,0xc21b5e4700a1,0x440b5e371ca6],[0x360f714831040b52507330014403f]),
(0x8f81c0000fc0fc1f87e3f3f7ff8000,[0x14b425ae3b00f,0x10b4a8ee7b580,0x1093bdaa13961,0xe84b1ea7056d],[0x41ea4a18b398a41882073402041c1,0x3e0d62d4941cc520c4103801847c0]),
(0xf8001e000fc0fc1f87e3f3f7ff8000,[0x12a69c0863a0b,0x18e4ac0d429e7,0x10a49dae82d80,0x1ae62cea7a120],[0x41ea4a1cd398a41882062c02405c1,0x41ec5a928398a4188207340280cc1,0x41ee52507315a4188205b00241c41]),
(0x9f0180001fc1fc3f8fe7f7ffe00000,[0x67310412c1e0,0x851c0c70bc02,0x830be06414e2],[]),
(0xf00001f80fdf03e007e3f3f7ff8000,[0xa4334221c180,0xc4132051802d,0xa43058d80043,0x620c1a53b0c4],[]),
(0xf80000f807cf81f07c01f1f3effc00,[0x64095ac82c02,0xa21916d80580,0x18b6804470caf,0x85136035840c,0x432ae01610cd,0x16d2302200dc5,0x6223201598ad],[0x418b7b9a4188204a0e62a801c801f]),
(0x461f878100203f8001ef0f01e7bfc0,[0x6253dc102584,0xc742d856ba00,0x6112984481ee,0x1076c0c50398b],[]),
(0xa819060240e80c18467c00c679b31e,[0x1076246b011b0,0x6463d0b51da0,0xc582921009ee,0x16440c0d3b9ec,0xa64bc220414d],[]),
(0x8331300211f860c008e27474fc01f8,[0x623c1ec680c1,0x43804ed601e6,0xa4728cb02588,0x623dc962da5],[]),
(0x80f1300241f9800c20e87e03039df8,[0x626052f401b0,0x436a1300058f,0x626a50f80580,0x434b5900050f,0x1e860043385a6],[]),
(0x83c1300205fe003002e0f171ebbe00,[0x62684b02018f,0x6223590004af,0x23131af81480,0x6261601791a0,0x43231b0780a1,0x622b1af80081,0x22241ed19cac,0x4183065235eb,0x22641e5221a3],[]),
(0xa219300210e20c181667373980331e,[0x6462de7501a9,0xc579c226a200,0xa6441e2704e0,0x645358b024ee,0x2241590300ef,0x1644b583728e0,0x895358072de3],[]),
(0x8331300211fe001c08e27474fc01f8,[0x430b0cf83407,0x433c1e1030cd,0x12559904029ee,0x854256e7a8c0,0x6281da1019ec,0xa4720c902dea,0x1245a005719ea],[]),
(0x8c31030221f9800c20e87f80039df8,[0x434be0d60101,0x620be0c6a009],[]),
(0x8f0100c209f860c008e27474fc01f8,[0x620c1863bc0d,0x4383581019e7,0x437b58638201,0x4381da1019ec,0x438198169de0,0x4179c6c69a08,0x85025864416a],[]),
(0x80f10c0281e7800c73060070e39df8,[0x627a96d60600,0x6282d416b1e0],[]),
(0x8331300209f860c008e27474fc01f8,[0x62604cf801a7,0x433860d600cf,0xa44994b0218f,0xa45a586501e8,0x433b1af080d0,0x6260607301af,0x413be0d638c3],[]),
(0x878160000ffcc00781e0f0f7ff8000,[0x43204c5801ed,0x83134d00940f,0x62834c1015e4],[]),
(0x8c31070241f9804c20e87f80039df8,[0x43831a14a1e0,0x1c53a0045a9a6,0x620b58f40130,0x1c75980851604,0x626be0102189,0x411bd0d64089,0x430a50d6020f,0xc72ac0a71188],[]),
(0x8c610e0203fb009801f0c031e7bfc0,[0x227b1a351200,0x646c1e248580,0xee324085aa05,0xcb428053a5ee,0x222300f83543,0x83134107b121,0x1664140a3b9e9,0x4123c0c6c143,0x641400d0bd2c,0x1c829c0959a0a,0x16a399802a1ee,0x237b4822b206,0x61831a2411e7,0x10732c0a4958e],[0x41ee6b16a4a0e62906208002c0455,0x31ab7c1c9520e62882418002c2055,0x41ee6b16a48408398a41880302415,0x358e83d6a4a0e1018a41880302445])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_0 : OK 16 L17 (d16_0_0.map (fun x => x.1)) := bat_ok (by decide) d16_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0x81e1380203ef02181800f0f1e7bfc0,[0x432358f8002b,0x830b1b07ac02,0x64135815be00,0x43204106b16f,0x12e32c0a3a205,0x830b58f58810,0x830c1ec5880d],[]),
(0x80f11c0301e7810c73060070e39df8,[0x620b1505b40f,0x430bd4d6400b,0x109280c753984,0x43831a1029eb,0x411b1507b50b,0x43685eb8018a,0x411bd4d5c08c,0x411c1ec6816a,0x436c16103d8a,0xe649580721e4],[]),
(0x8f01c0001fc1fc3f8fe7f7ffe00000,[0xe519841241e0,0x863942f80c40],[]),
(0xf8001e00f000fc1f87e3f3f7ff8000,[0xc523c221c1c0,0xa3341c103c44,0xc40c1e51b802,0x86115cf18410],[]),
(0xfc0000f807c07cf03c1e01f3effc00,[0x8508d8b82802,0x4428d4183160,0x1ee035075a4cc,0x14c5b4617904e,0x850b2035080b],[]),
(0xcc000f821c39c0c001e0f0f1e7bfc0,[0xe62ae096200a,0x441ba01031af,0x43235907802e,0x6223581041ee,0xe62ad096400a],[]),
(0xcc00807a03e1c0c03e1f00f1e7bfc0,[0x645b58112a00,0xa67a18770209,0x64135905040b,0xc74be050218e,0x436c16102984],[]),
(0xcc008f0278207f0003e1f1f3effc00,[0x650904e83c0c,0xc93b5885820a,0x642b1cf80022,0x107325ab62810],[]),
(0x1fc07f0307f07c000001f1f3effc00,[0x1073292e6340b,0x8228603601eb,0x128539666b0e0,0xa32418202c2f,0x1273290c6ac0e],[]),
(0x3e00e07cfc0000781e00f0f1e7bfc0,[0x640b98b83402,0x10779925829a0,0xc72a12a8340f,0x1075140f6a606,0xc82aa076bc09],[]),
(0x7c01c38060003c07be1f00f1e7bfc0,[0x835bc4153a00,0xc72b6097200c,0x44185cb8014f,0x4478c2b829c0,0xc74958d801c8],[]),
(0x7c01cc001c003c07be1f00f1e7bfc0,[0x820ba0353c0b,0x647856a101d0,0xc72c1a87b120,0x1093818d815c6,0x1cb500446846c,0xe6480b0621ed,0x2323a0253d0b],[]),
(0x3e01e000fc003c781e00f0f1e7bfc0,[0x1072b60653c09,0x441ae0103dcc,0x107299498340f,0x8208d8e82c0f,0x1aa480a75990c],[]),
(0xf8001e00ce0ce06398e070771c1df8,[0x620ba0879c0d,0xa6229ec82c09,0x62405cd801e7,0xa6611497820b,0xc56112a7ae00,0x855196c825e0,0xe880043505a9,0x1cd780436050b,0x857c1660b142],[]),
(0xc780e0070000fc1f87e3f3f7ff8000,[0xc32144f005d0,0xc578c2223a00,0x62305ee810e5],[]),
(0x1fc070fb87f87c00000001f3effc00,[0x65610415aa00,0x651114b03030,0xe9321af5b80a],[]),
(0x3f80c1fe0fc0000007e3f3f7ff8000,[0xc5241a203023,0x14b425cf69c0c,0xa2098646c00c],[]),
(0x3fe0ff87fc7fcffbffff000000000,[0xa931c4440460,0x61388a432149],[]),
(0xa131180211d11e4c60047274fc01f8,[0x620bceb64006,0x620c18733c0b,0x430c1ec018eb,0x43784ec3020b],[]),
(0x503f9f0100107ff00001f1f3effc00,[0x857846c581c2,0x10953a0602da7,0x12869d5070166,0xa32096f7002c],[]),
(0x4fc180fa0027830003e1f1f3effc00,[0xa3810226b1c0,0x451b1a103a04,0x12831d6a6380f],[]),
(0xa431030241d41f0c0c08798c039df8,[0x627b16808209,0x434860c7810b,0x4363e0808169,0x430c16963c08,0x624b20102d0f,0x227ad2343204],[]),
(0x4fc180fa003c007003e1f1f3effc00,[0x64804ad601c2,0x822b1a103a03,0x16a3a40f72186,0x832c1cd60022],[]),
(0x4fc180fa003800f003e1f1f3effc00,[0x45092037300d,0x1073256a73c0d,0x652359070022],[]),
(0x503f9f01003001f003e1f1f3effc00,[0x107525a603a0b,0xa21b9e40818d,0x226b88339586,0x12a419c7801ab],[]),
(0xa431030221d41f0c1c087f80039df8,[0x430a1706240f,0x436060978168,0x856a1c7028cf,0x628242c021eb,0x853a14d339e0,0xad3a904019ee],[]),
(0x4cf1883a2031810c10f07e03039df8,[0x624b1a183900,0x1443b80533dab,0x221a50c7020d,0xa43a80e799ab,0xeb2980f7118a,0x430c1a963808,0xc752d0f70185,0x430b1c943410,0xc72ac0f7118a,0x164538053bd26,0xea2980f72d04],[]),
(0xa8190e0280e80c98467c00c679b31e,[0x10b3912d63803,0xe85b98468c09,0x8363d0b51da0,0x41341ea01589,0x644358b01dee,0xa680142705e9,0xc5125e0829a1,0xeb434834b1c0,0x835b1a70390f,0xe85b1c923603,0xe85912d63803,0x10b3b98448c0d,0x1ae3a48828c0b,0x1ae4810b29c86,0x16821dcd00d2c],[]),
(0xa071380201e01e60070c7c771c1df8,[0x433be0142d80,0xc54b1a4539e0,0x43441e159d80,0xc553584025ee,0x8653405731e9,0x12a331c023605,0xe81bd60141a1,0x23440023bd8b,0xe880043705eb,0x12a700866958b],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_1 : OK 16 L17 (d16_0_1.map (fun x => x.1)) := bat_ok (by decide) d16_0_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_2 : List (ℕ × List ℕ × List ℕ) := [
(0xa071180211d11e1c6008747f001df8,[0x625c1e740181,0x62441e102cec,0xc5234ef52c09,0xc522d2e3a80f],[]),
(0xa4610e0203d03f183810c031e7bfc0,[0x227ad830120a,0x83640224bd60,0x1c7324082aa0d,0xa64280d3a5ee,0xcd3940a4a1ee,0xce428053a56d,0x1a77240832985,0xa67280d3a5e8,0xa6501a859d2f,0x4123c0b1c14c,0x222016f80d4c,0x83130107ad21,0x831400c5bd21,0xce680aa49d68,0xa651de172c6d,0x70090ec1212b,0xe8481c68154c],[0x41ee6b16a4a0e6290620800341055,0x316d741ea4a0e6290620800342055]),
(0xa431070241d41f0c1c107e03039df8,[0x620bd0c4c00b,0x4380569401ec,0xe67360850184,0x2313e0c5a120,0x228306942de6,0x221ad104b1cf,0x6263e0102169,0xee681062aa04,0x1aa70085419e7,0x14521d6033dcd,0x12f5802328984],[]),
(0xa0e11c0203d03e38700700f1e7bfc0,[0x641316f8040a,0x43241e10316a,0x430a9e462c10,0xe573566481e8,0x1286b98a28207,0x830ad501300f,0x620ad842aa0f,0x222316f50cb0],[]),
(0x43f1a03a8027001c471c0070e39df8,[0xc54900f72147,0x12831c0e2156f,0x626ad5070181,0x435b1a183940,0x86481e571d48],[]),
(0x607ffe000000001f87e3f3f7ff8000,[0x1895ba0a680e8,0x662b5e470022,0xc12906e7b402],[]),
(0x47e18079002e02387000f0f1e7bfc0,[0x830b17073402,0xe5799495a1c0,0xe6495c0429af],[]),
(0x93c1800107c87d0ffc0001f3effc00,[0x6412d412be00,0x10972986035e7,0x128730c7029ed],[]),
(0xc1e0e00403cc0187e1ef0f01e7bfc0,[0xe82b1c66bc0b,0x441a5a17820a,0x648092a681e1,0x441be0153520],[]),
(0xc01ee004e001c1f87e00f0f1e7bfc0,[0x821b5c103d6c,0x647096c781a1,0x820b1e3581cd,0x12a3201079da5,0xc7500af821c9],[]),
(0xc1e0e004c0003d87e1ef0f01e7bfc0,[0x441c1e10392a,0x1063956c7b5c0,0x10629d8b7340f,0xae33d68130e1],[]),
(0x87c0e007380c000f83e1f1f3effc00,[0xa3135c123e00,0x657104103db0,0x10651d8b7a5a0,0x1075196c781a9],[]),
(0x43f1a03a802e003c7c018070e39df8,[0xe523da64b808,0xe82a5e60114e,0x620ae0c6a80e,0x10649ca4039ea,0xe9790c8029c5,0x620b5507300b,0xa4438e64bda0],[]),
(0x87c0e007c003800f83e1f1f3effc00,[0xa4135c11be00,0x8383841035e5,0x62214307b9a0,0xa3209b07802e,0x107501e65a5cc],[]),
(0xa1c1180107d07ff00001f1f3effc00,[0xa31316123e00,0x6412d81041e5,0x10753566025ee],[]),
(0x83c1300207fe003003e1f1f3effc00,[0x62241e1031a5,0xa418a01031af,0x64095b06080f],[]),
(0xa1c1180207d07e706001f1f3effc00,[0x62214307ad80,0x85141830bc0b,0x6582c81131e0],[]),
(0xc380f0040e001c1f87e3f3f7ff8000,[0x14b4b40c3ba08,0x107638095b5ea,0x432840f819c4,0xc481443685e0,0x12861c0e6adea,0x62281e1311d0,0x8510206785a3],[]),
(0xc1c0780407fc007003e1f1f3effc00,[0x8513d836c001,0x64808ad601e1,0x8381441635e0,0x642c1ed60041,0xa41b59078801,0x850c1ed60803],[]),
(0x90f08c0666098203fc018070e39df8,[0x6270570781aa,0x18521da97a006,0xc74b085501e8,0x437416153da0,0xec23d062a540,0x4382dc16a9e0],[]),
(0xc00e81c6301c021c00e3f3f7ff8000,[0x432840e699e4,0x1078312a02ded,0xc57104158da0,0x14942c0f3b1d0,0x22338032b5e4,0xe97b16812a01,0x12782d482b1e4,0xa4181a61060e],[]),
(0x878081c4ce13027c60007070e39df8,[0xa6221aa5a407,0x43732017ada0,0x4382d81035ee,0x231316e041ed],[]),
(0x8f00803d81e6030c0c06078f039df8,[0x620a5ab4280c,0x10960de00b962,0xc72c1ee69180,0xa43b5e083966,0x16a1352322001,0xc7838a4635e0,0x2248dcc5a20a,0x620a54b4340c,0x1ee03087414c9],[]),
(0xb18120660c080c81c67c00c679b31e,[0xa67a92260600,0xe81b9ab23120,0x835b98783500,0x167439a403069,0x168235c760d20,0xc50c1ea4b002,0x64721405c187,0x107691201bdcb,0xc513c0a0c189],[]),
(0xb18120660c080d80466cc0f679b300,[0x418288e30c05,0x83700e882da2,0x647056712190,0xa613e0a60520,0xe86a46b7b1c0,0xa67a44a0060d,0x226186079205],[]),
(0x8f0043859c26030001e0f0f1e7bfc0,[0xc72a5ab62808,0x821b1a103e0e,0x22239a3601f0],[]),
(0xb061086780020c21a797083e060cde,[0xc5239a91b0e0,0x126235c500cec,0x644b9a5030d0,0xa669c8900dcf,0x1485c18013c81,0x1262b98403467,0x6470126815a8,0x2281d4b721e0,0x10150870791cb,0x1485c18103c62,0x646254033605,0x642a9c961a0d,0x8c1812d514c8,0x4159d107a9c0,0x83719004c185,0x1251b5c6590ec,0x14b4058f101b0,0x2b79d022aa0d],[0x41ee6b16a4a0e6290620800380895,0x41ee6b16a4a0e62906208003c0a15,0x41ee6b16a4a0e6290620800400c15,0x41ee6b16a4a0e6290620800441215,0x41ee6b16a4a0e1018a41880481305,0x41ee6b16a4a0e1018a418804c1505,0x41ee6b16a4a0e3118a10100509504])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_2 : OK 16 L17 (d16_0_2.map (fun x => x.1)) := bat_ok (by decide) d16_0_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_3 : List (ℕ × List ℕ × List ℕ) := [
(0x8f80c186cc1302060060f0f1e7bfc0,[0x128399ea2ac0c,0x14533168480ed,0x10a4b1e72ac06,0xa66290768169,0x12a2ada643007,0x83101ee68570,0x109515eb600e6,0x1266290569d60,0x41201b078d8e,0x148499eb29c0c,0xe85a8a678189,0x1283b1ea2ac06,0xca4a1ac3940b],[]),
(0x87c0c0c666098203fc018070e39df8,[0x12861da551006,0x430c14e5bc0d,0x1263954823d80,0x2313e0b035ca,0x437060b781aa,0x430c1ee6a960,0xe9328ac79008,0x43585ee68150,0x1282b0c769140,0xc75010c7a48e],[]),
(0x3f01c381e0003c0781e0f70e07bfc0,[0x1ab51d2c32005,0x830c12f72002,0x831410f72420,0x441a601039e8,0x16d530c7400a9,0x6478450401c9],[]),
(0xc0704e0401f8001c3f1f8070e39df8,[0xc54b9a401de8,0x10931c0d71604,0x6253e01031ab,0x10971cc4615a0],[]),
(0xb06108618c1a0e21a194083e060cde,[0x8c199cd2a40a,0xc51a9ac025e4,0x64732084814d,0xcd4b0e5201e3,0x8c1a5466940e,0x8c68c0e2a506,0x1844a9c32b506,0x6453208305c5,0x2259d107a9c0],[0x41ee6b16a4a0e6290620800540a15]),
(0xbc0108618c02cc399064373980331e,[0xa643c22040ea,0xa613c070c168,0x8d63963028e9,0x6462dcd524e0,0x836a4ee5820a,0x22320f0015cf,0x646396d028e9,0x8d48c0b628ee,0x189239401ad0d],[]),
(0xbc0108618c02cc78106c0f0181b31e,[0x6471d8d82560,0x1a44b963628e0,0xa679c2858a00,0x644adcd530e0,0x4180106715e9,0x223280f82185,0x2232a050212f,0x22038b061909,0x223014f41590,0x1891a9c15b444],[0x41ee315ac1880b5248141c0380315,0x41ee6b16a4a0e6290620800580a15]),
(0xbc010261e0068c89846134c389f01e,[0x1a463963028a7,0x837158d01d70,0x1e84996a08182,0x10f3258a10161,0x833adcd030aa,0x41494d07a1c0,0x647158d09d70,0x16a69dec18104,0x1093014f10570,0x22800c8725e5,0x14c3a1ab311e0,0x1283054f80162,0x1a419c0e5958a,0x6d639643a8a6,0x268206713949,0x1a43b9601a8ac,0x14862c2f19927,0x1093280f80961,0x10933cea0c162],[0x41ee315ac5a8610248241c03c02c5,0x41ee315ac52c610248241c0400345,0x41ee3158d5a8610248241c04404c5,0x41ee6b0c55a8610248241c05408c5,0x41ee6b16a314610112811c0580a25,0x41ee6b16a4a0e62906208005c0c85,0x41ee6b16a4a0e6290620800601305,0x116e495ac7a8c838c41040050830c]),
(0xc430630441f1810c10e87f80039df8,[0x430bd896c008,0x62805a9401ec,0xae3a904019eb,0x61135904810f,0x853a90e599e0,0x624c1ed0810c],[]),
(0xc460660403f301182190c031e7bfc0,[0xc54292e01deb,0x41680647c18a,0xa64bd0e01d4d,0xce4292559de0,0x64141ed0052c,0x641359078520,0x41801a458dec,0xe84ba0c28166,0x41835601b144,0x10e59cc50292c,0x1c6514e802d2f],[]),
(0xc430630441f1810c10f07e03039df8,[0x620b1e943410,0x62825016b1e0,0xc772d0c50205,0x8552da073d27,0xc75ba0c2010a,0x2240d906992f,0x43435817c120],[]),
(0xc460660403f301182180f331e7b300,[0x41690cf19410,0xe85b14e01930,0x1a20be0428c06,0x10772d2c3020a,0xab018ea121c1,0x1ca300e82ad2f,0x416c0c523d63,0x22801a460deb,0x417b4642b206,0x226807079186,0x83135900812f,0x1a110cc523cf0,0xc502de24342a],[]),
(0xc430630441f1810c20f0780f039df8,[0x620b1e84b410,0x43805a9401ec,0x853b920599ea,0x438212d605e0,0x43441ed60121,0x4148ded61110,0x411a60c6a0cf,0x624860c7810d],[]),
(0xc430630441e3810c10e87f80039df8,[0x430c1ed62408,0xe65ba0c50105,0x620b1e943410,0x1c72a16602984,0x1c53900a42de6,0x1455b9a4381e6],[]),
(0xc460660403e701182190c031e7bfc0,[0x412359078d60,0xce2a5677a900,0x1074b0ce01570,0x10e32d270158a,0x64141e063521,0x221aded61150,0x10772d2c50206,0x1072a56e32980,0x41680645bd90,0x64131e00b530,0xa63b9aa4ade8],[]),
(0xc430630441e3810c10f07e03039df8,[0x430a1af62410,0x430b1e943410,0xc75ba0c2810a,0x22821a3625e6,0xe672d0c2020a,0xa452ded3012e,0x414be032310d,0x411a1af62550],[]),
(0xc430630441f2010c20e8798c039df8,[0x620a50c6c00f,0xa4335ca02de7,0x8573cca42da0,0x1453b9a4019eb,0x434bd810410d,0x6282121635e0,0xc703a0c52565],[]),
(0xa01e7807c003c0781e00f0f1e7bfc0,[0xc82a9e783809,0x440b1c35bc0d,0x10729a0a7a40e,0x640898d72c0f,0x83135cf6040b,0xe83392502a0f,0x130500c8614eb],[]),
(0xc4606604433301182190c031e7bfc0,[0x22791c01a98d,0x221bd846c00a,0x648242d609e0,0x836a4300098f,0x41231e3835c0,0xe8580a67292c,0x1ca2ade039848,0xc5521e073527,0x14e5982541de0,0x1cb500c711501,0x411b59052c8f,0x7062444385a8,0xc503d0e6ad49,0x22611c082de3,0x107030ce82969,0x10732d207160a,0xc5700e87ad2a,0x418114d62de3,0x417808d50e0e,0x6d0be0450925,0x203090ec12d2d,0x6113590510ef,0x411be04731aa,0x221b9af5914c,0x107030cb829c9,0x23141ed610ab],[0x41ee6b16a4a0e6290620800642055,0x2c867c0ac3a5a3104085380509241,0x3e065918538c49684085380509411]),
(0xa01e7807c003c007866f0f01e7b300,[0x1a41a9e24840b,0x640a9c26bc09,0xc57204f38410,0xce2bd070c002,0x41229e34b9a0,0x12d52c230088c,0xc573e08080e2,0x640bd4d1240e,0x411b5cf490aa,0x641240d53d61,0x411bd2d72804,0x1073399078165],[]),
(0xc070660441f3009c40f38c00e39df8,[0xc522de93b40e,0x626aa017a580,0x430a5907a80d,0xc523d0e6ac09,0xc52250b6b80f,0xa432da93be08,0x1ed4804330545,0x62541e163520,0x2282923635e7],[]),
(0xc0e09c0303f1c1c07000f0f1e7bfc0,[0x830bda26400b,0x640c18b6bc02,0xe62b98f4ac08,0xc70152a5a1cc,0x62241e16b160],[]),
(0x8f00407b83e7c0000e0700f1e7bfc0,[0x831358102a0b,0xc74b9850220f,0x821aa015b1a0,0x64684505818a],[]),
(0x9e00803f01c3001c070c7c771c1df8,[0x620b20869c0b,0xc5539a40260f,0xa6535c44be00,0x624320101dab,0x6244161031a7,0x107600437860b],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_3 : OK 16 L17 (d16_0_3.map (fun x => x.1)) := bat_ok (by decide) d16_0_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_4 : List (ℕ × List ℕ × List ℕ) := [
(0x9e00860730001c1c070c7c771c1df8,[0x430b20879c0b,0xc54b5c453e00,0xc5235ca83d20,0x625840f3b1c8],[]),
(0x9e00807cf000c0781e00f0f1e7bfc0,[0x43639a102e04,0x8260dc102e0d,0x641320e6840b,0x4470d8102db0,0x626c18122dc0,0x64639a258600],[]),
(0xbc0100381e0780f003e1f1f3e39c00,[0x43095cd23010,0x8580043385a6,0x22241a3331c5,0x16f50106624ed,0x221b88d81580,0x62638a10120d,0x432c1a1231c0,0x411b8906950c,0x430b8b06100d,0x430c1ae23005],[]),
(0x8f00407d83e600380e0700f1e7bfc0,[0x645b1a112a00,0x64534410320b,0x821c161029ac,0x640b14b83402,0x830c16c6a802],[]),
(0x9e00063f01cf001c070070771c1df8,[0x10c38d4b0a402,0x620b20869c0b,0x625b50101e0c,0x433c18102da8,0x411c16d43087,0x10708d8b82402,0x14903cec72165,0x41441833adae],[]),
(0xc700838500203fc00e00f0f1e7bfc0,[0x62231707002f,0xe64940d72a08,0x83089ec5b810],[]),
(0xc0e07c0403fe00380e00f0f1e7bfc0,[0x430b1e45b410,0x1484ba0c30165,0x14e424e65940c,0x640c1ed5880c,0x432359002c2f,0x128538e6580ac],[]),
(0x63c18f038038000f83e1f1f3effc00,[0xa30c1c47b402,0x10931d6c6a80e,0xa323dc103450,0x642b5e10404e],[]),
(0x906738003c3cc066006cccc061b31e,[0x4c0a9e671409,0x1493096c095c0,0x834357001dcf,0x14932c2c009c5,0x22629e671409,0x149119cc08165],[]),
(0x906738003c2ccc6601ecccc061b300,[0x1820a9e64940e,0x1495b8cc01450,0xc5629e24840b,0xcc1152a78560,0x64781a809e02,0x22625e55186e,0x12a638ab11a01,0x1076bd601c0c4,0xa6628224bc0b,0x836bdc03c048,0x12c538ab119a1],[]),
(0x84670e060c0b0de07e00c03186331e,[0xca2a1e248407,0xc22a1813bc0a,0xe82a42a309c0,0x2251de6700a8,0x2a119c8780e5,0xe85242e28a06,0x1070b8ca01522,0xa233cea0202c,0x10a3b8c909402,0xa11298f41867,0xa60bd0a61c02],[]),
(0x8f8101c6300ce38007007070e39df8,[0xa6221ca62407,0x436ae017b1c0,0x411ad8d041ee,0x436c16163dc0,0x1493996823c05],[]),
(0xa1c108c780001c43af1e0073039df8,[0x435a201029cf,0x85640c9535c0,0x1263b984034a8,0xa44c1ac71940,0xc76a089031cf,0xa93b1c401a0d,0x625802853dd0,0x61141eb0214e,0xc7239a92b100,0x415c10353dcc,0x225b60a40c8f,0x89331c559e0d,0x2b53c8c1c0c2,0x2b7a8cd12083],[0x116e6b14f341251882041c0500d21,0x41ee6354b310624942041c0501509]),
(0xc260660403e7011821f0f001e7bfc0,[0x821c12103d8d,0x4323e014b1a0,0x10e32d270158a,0x16a300e86ba05,0x83131e103530],[]),
(0x79807e00c1cc1c0380e383871c1df8,[0x10a38d890ac02,0x18d5990e29c04,0x1cb6b0c541007,0x221c10979d40,0x1483a4626002b,0x43484103a9e8,0x43540e1021e9,0xa66bd640320e],[]),
(0x701fc079c01c03801e0f0f01e7bfc0,[0x620adc44b40a,0x107299cd7b010,0x1cc6948240c26,0x8208d4b7240d,0xe82ba0663c0d],[0x29307b9ac59cc520c41020068380f]),
(0x906738040f1c0e66060cccc679801e,[0x4a0b8cc4940b,0x646a0cf81407,0x12a119c102d85,0x1a41bd0734005,0x8d1be08280e6,0x4a0b8a959980,0x1490b8cc59402,0x496054e28166,0x181125e6700aa],[]),
(0x98e09c07e001c00781e0f0f1e7bfc0,[0x14961d0b034a6,0x187329eb49408,0xe62a56c03d0a,0x18a5a507694c0,0xeb3312879540,0xe62a9ec4ac08,0x12a41dac2ac06,0x1653a1ec4982a,0x12a5a0c76940c],[]),
(0x98070180c300fca651843836180000,[0xc12818223963,0x64428ef80920,0x644c1e72810a],[]),
(0xc78020390e131f9c000070771c1df8,[0xc54ada403e0a,0x1c83bc6c50409,0x433b16072201,0xa6535640260f,0xc56914903d70],[]),
(0x7e01f80003c03c079e0f0f01e7bfc0,[0xc72ba086bc0c,0x830ae024bc0a,0x1cd600a75990a,0x169530617104d,0x430914b7a410,0x18e6a50651cab],[0x41ed62d4940c4101cc52380683f00]),
(0x8c604863a0e4f0202184cc07818cde,[0x41535887ae00,0x102531a103e0b,0xa61a4ee6100a,0xc52018970d47,0x485b5817aa00,0x480b1ea03570,0x643398939600,0x225b1a803e0a,0x14b13d88684a0,0x225b58802a0f,0x48535817ae00,0x64740a939980],[]),
(0x81e060628cf33080207cc30061b31e,[0xe8590cc71403,0xc56290b11c01,0xe85b1c428066,0x227a92d28206,0xa661c415a9e8,0x226c0ca03d89],[]),
(0x9860841f030c0041886b373980331e,[0xc511c0e0a1ed,0x1447a4e30320b,0xc5435c2004eb,0x763cc5235c3],[]),
(0x9860841f030c0041980b3f0181b31e,[0x643c1ea0312d,0xa6135c8004eb,0xa671c28789a0,0x1837ace4029a9],[]),
(0x9980901f0c003101a07300c79e0cde,[0xe81340a0b969,0x1074b5c260540,0xa6611207b603,0x83041e672caa,0xe84b8410354f,0x18b798e500da4,0xa60248f6ad90,0x1e062c6539888],[]),
(0x9818811fc00300118262f1f5efc000,[0x832b5c2604c0,0x641140e099ed,0x64698a1589c0,0x222180d71603,0x83280227b5cc,0x413406d010ae,0x18b7a40a41da3,0x18b7a46a01da8,0x830956d71982,0x640998d1156e,0x830b5e513986,0x1eb601071a924],[0xf07acaa321cd60c2412402c1215])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_4 : OK 16 L17 (d16_0_4.map (fun x => x.1)) := bat_ok (by decide) d16_0_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_5 : List (ℕ × List ℕ × List ℕ) := [
(0x9e00811cc30300661382313469f01e,[0x642b50a03d30,0x10479ca34aa00,0x8a7952301da8,0x644a90f01cad,0x16c3012d70542,0x16c33920135e1,0x413418d72ca0,0x8850c077a605,0x1e74a160229c3,0x16c68046505c9],[]),
(0x9860841ccc0131864988343f800cde,[0xa64bdab2018a,0x647a4ea01606,0x8a31d2303e05,0xca214093bda3,0x6451c102a5cf,0x18b0b5c232005,0x22639a802e07,0x643c0ca0bd2e,0x41439ac02cf0],[0xf078c265092b2a1c46b002c0255,0xf078c26509256b90462c0344055,0x9d0794685112b384066b00304251]),
(0x9860841ccc01318649883c07818cde,[0x14431d232be00,0x1e6194093916a,0x833c1ea0192e,0xaf31d430248c,0x8a79d2301606,0x226c18802dc9,0x16c034482b826,0x18b0b5022b806,0x1e629d241a80c,0x4142e0d7012c],[0x9d0794685192758404634030011d,0xf078c265112d2a1c25b00340315,0xf078c26511255b90263402c4115]),
(0x9860821f030c0041886b373980331e,[0xa63b5c10090c,0xa67202201daf,0xa643422038eb,0x2231d0d2820e,0x41435d0300e5,0xa60b9683b5e2,0xa60b5e813967],[0xf0795ae43163099441240341055]),
(0x9860821fc0003041886b373980331e,[0xc5134070b988,0xa6134080b967,0x4131d0d2820e,0xa60b5e83b962,0xa609d6d1218e,0x22720e5019b0,0xa67202279da0],[0x9d07acea43585184062240301251]),
(0x9860821ccc0031864988343f800cde,[0xa63b48a60d20,0x83324ea79600,0x6429d2a33e00,0xca224e500daf,0x224320e580ed,0x18b435e1138a0,0x18b435e00b8c2,0x1452240679da3],[]),
(0xbc0000f9e60780f000e07070effc00,[0xad60d6412801,0x626b8a161200,0x10951cab79006,0x430c1ae23005],[]),
(0x8c6048678004f041a184c43f800cde,[0xa64b064038ea,0xa621c0e625e3,0x1a2584083aa0f,0xef588c0695c1],[]),
(0x8c6048678004f041a194083e060cde,[0xa671c8900d8f,0xc5231c900cea,0x227b9a742e00,0x4d5a0e00be0a,0xc54b0643b940],[]),
(0x8f00426660193011846134c389f01e,[0x4f694c1021c9,0x41798ae48208,0x1a2498a143e00,0x41335d0400af,0x16a3810c70d24,0x16a3b900231e3,0x643c16e028ac,0x14059de8224c3,0x4d798a102608,0x16a60c87481c8,0x412b9af024d0],[]),
(0x8c6042678004f041a184c43f800cde,[0xc57246401d8f,0xa63b0830392b,0xc54b1c3010ea,0x644960c700e6,0xc519d4c2256e],[0xf033cab621a11888e4a802c2055]),
(0x8cc044c78003e003a3098870039df8,[0x10e040e511883,0x430c14d72c08,0x14f581a230467,0xe62214c72565,0xa43b1c849a00],[]),
(0xb0613000631832263074330e000cde,[0xa65388b00cec,0x64540ab018e8,0x1226a0e103e0c,0x74bc646c0a2],[]),
(0xb019300018d80e09bc1500f3e67000,[0x641154b785c0,0x415406b010a6,0x645384b004ac,0x412c06b01147,0x2200cef518a4,0x127781062b20d],[0x41ee6b16a4a0e62906208006c4085,0x14568c5059187785264380604115]),
(0xb0193000781e02880c65303266701e,[0x834bd4802d85,0x645312802dee,0xe2698a103e0c,0x645a0a0539e9],[]),
(0xb019300060c18c298de5f6cb804000,[0x83094c713dc0,0xe4798a3105c0,0x83118a703dc1,0x87794c3105c0],[]),
(0xf80018180f00f1e07803c3c679801e,[0xcc2904b1840f,0x1ae4890a09c0b,0x185590461840f,0x1cd1012a6050b,0x18b2bc4d185c6,0x1cd1016c485ea,0x8f180a642d87,0x41038ac6996a,0x149708e06a201,0x1cd4a9613b048,0x8f180cc41567],[0x41ed62d4941cc520c410380704330,0x60f7358b525073148310009c7c00]),
(0x98601864cc3031804808343f800cde,[0x413b5cf03110,0x6431d6c501c5],[]),
(0x98601864cc30318048083c07818cde,[0xc52312302967,0x6622d4561d20,0x833b8ac01970],[]),
(0x98181e04c33301804202313469f01e,[0x83614e802d4f,0x643b148024ab,0x222b5cf030d0,0x18e78166284e2,0xc112da0641ee],[]),
(0x801f808198078ca9b07130c3867000,[0x1e641d8a48161,0x645b0ad501cf,0xe643e0a48162,0x14b63e06200e3,0x412b8e918104,0x8362dcd500af,0x2249dc530068,0x14c580d01b504,0x18b535e301890,0xe93002243cb0,0x1e650ce16204b,0x646adc55002c],[0x41ee6b16a4a0e6290620800804245,0x41e56ad8a49d06710620800804285,0x41ee6b16a4a0e6290620800884425,0x41ee6b16a4a0e62906208008c4445,0x41e56ad8a49d06710620800884825,0x41e56ad8a49d067106208008c4885,0x41eb634e42a1c650c410240904d20,0x41e462969418e570c410340745540,0x41ee62d4941cc520c410340745980]),
(0x9e0180000cc3300781ef0f0061b300,[0x107741601b0c4,0xa66c18012d01,0x837412042847,0x41491a01aa0f,0x16c4b9e76950a,0x12a5b9e36048d,0xe8838c019584,0x640382a80928,0x643c12173c48,0x222b5e930d50,0x837812138948],[0x41e17358b52507314831000704033,0x41ee68c410316a4a0e62900744055,0x41ee0b58b51cc940c4520007040cc,0x39ed8292628c4c584083900744511,0x39f06a9262b163120e10100744544,0x5f071cc31250d6148b5000704f00]),
(0xb0612200631832263074330e000cde,[0x64328eb79600,0xa65386b010ec,0x416a0e96020f],[0x41ee6b16a4a0e6290620800780055,0x41ee6b16a4a0e62906208007c4015]),
(0x807878070c0c30478868343e060cc0,[0x6f2010133845,0x64499c05a1e5,0xa652c0c21da9,0x22439b0780e4,0xa661d2a7ac0d,0x64495c1321eb,0xa6029a74bd8b,0xa65a9ac200e9,0x16953065810c0],[0x41ee6b16a4a0e628404188084021d,0x41e83b14b4b9a628404188084041d,0x41ee6b16a4a0e310406290090060d])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_5 : OK 16 L17 (d16_0_5.map (fun x => x.1)) := bat_ok (by decide) d16_0_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_6 : List (ℕ × List ℕ × List ℕ) := [
(0x98181e07c00330118262f1f469c000,[0x4e194c123e00,0x640bc062896e,0x642b988080ef],[]),
(0x98601867030cc0418868343998331e,[0xa67214978162,0xa67adc80052c,0x22441ee698e0,0xc54adc8505ec,0xc55a1490b1cf,0x4179d0e0160d,0x4e7a0e131600,0xa64396910141,0x14960c042ae06,0x41741e8019a7,0x12a6006432e05,0x223b5cf19510,0x41441ee198ed,0x64530074c1ab,0x83628074b60b,0x12b600a61a904,0x12b500a623103,0x64532075b9a9],[0x41ee6b16a4a0e6290620800940015,0x41ee6b16a4a0e6290610080980017,0x41ee6b16a4a0e6290620800a40095,0x41ee6b16a4a0e6290620800a80215,0x41ee698a950c410316441c0840235,0x35cf8292c5a0e6290620800a80815,0x35cf8254628c410316441c0840835,0x41ee6b16a4a0e6290620800b80a15,0x41ee6b16a4a0e3104062900bc0a31,0x41ee6b16a4a0e6290620800cc2015,0xa438568535cc18a064bc0402055,0x35cf8292c5a0e53100110c0cc2095,0x15010314359dc67b4891400882215,0x35cf8292c5a0e6290620800cc4015,0x1c85021415b5cc18a064bc0404055,0x41ee6b16a4a0e53100110c0cc4095,0x2828d6c51dc67b4891400884815,0x41ee6b16a4a0e53100110c0a46015,0x41ee6b16a4a0e53104100c0986094]),
(0xb0192080781e02880c65303266701e,[0x1482258f180cb,0x834a8ab781c8,0x10a4986f01190,0x41699c06160f,0x1ec3b50011881,0x1e8628e620523],[0x41ee6b16a4a0e6290620800a04105,0x15f0419ab20c41031493b80884a05]),
(0xb019208060de02880c65360a06701e,[0x417a0e663600,0x646390a6bd60,0x1e860c412192a,0x413c1e62b100],[]),
(0xb061026180c60ca1b61700c980331e,[0xc543dcc081a9,0x22440a953ce0,0xc509d0913dc0,0x49320e10160f,0x22320e979600,0x413c0c91950b,0xc53b82968903],[0x41ee20c414a00d62d4731406c0095,0x15403202922dcc38a0d1bc0600155,0x1d904288f4b5c53040312c0500453,0x418723d0a4b5c31040532c0501071,0x41ee314831040d62d4941c07c4015,0x41ee314831040d62d4941c0784055]),
(0x986018649c3031804808343f800cde,[0x861b12502967,0xa62300b3a5e3,0x227b5c83ae00],[]),
(0xb0190099980780a83191c03261cc1e,[0xc743e0a48163,0x643a0a9781c6,0x64438e903cac,0x1ec3114042da3,0x1e821d8600d49,0x6441dc9330af,0x1e63a8680258b,0xc87a54023207,0x2b508f0698ac,0x1a16088e50cab,0x14b030e66c1e2,0x1e66288858ce1,0x416ac0563a0a],[0x41ee6b16a4a0e6290620800b00125,0x41ee6b16a4a0e6290620800b408a5,0x41ee6b16a4a0e6290620800c04045,0x15f06288349c41020cd5b80804885]),
(0xb019208060c18c298de5f6cb804000,[0x222c067010c9,0x87118a3785c0,0x832b847004cd,0x417992820207],[0x41ee6b16a4a0e6290620800ac0425,0x1450a44f3208b70da76400604225]),
(0xbc0100e078018c29b191c03266701e,[0x1e651d8808122,0x2259dc53020a,0x223954b83dc0,0x128041a43b066,0x1ac40064525cf,0x109600643360f,0x22500e65be0e,0x1e63ad0a10580,0xc75002242e0f,0x834b605601c8,0x1ac0216a239e9,0x83695090320e,0x413aa00599cf,0xc70204a4adf0,0x16a019ac3b9e2,0x103499ac81147,0x14b7840261dc6,0x16a3002261dcf,0x18d1b9245a00a,0x16a3040279dcc,0xc75090103e0b,0x1e63a16a48980,0x109030e61c1e4,0xe2584067aa05,0x109610c303e0d,0x10678ce14aa0c,0x18d0216a239e3,0x10c6bc09510c3,0x1e8519ac38d21,0x1e95b0e668503,0xcf6202a1ace9,0x18a785a3321cb,0xef6a92858cc1,0x1ea599ac38102],[0x41ee6b16a4a0e6290620800c40225,0x41ee6b16a4a0e6290610080c80227,0x41ee6b16a4a0e6290620800d002a5,0x38c05a8ef0b068289a92400b402c5,0x39f04a0e66b16a290620800d00a25,0xce0b0685a8ef289a92400b40c25,0x39ed524c562d0720c41040074400f,0x41ee20c415a8c70358941408040c5,0x41ee20c4152ce6035894140884125,0x41ee20c4152cc70358941408c4145,0x41ee6b16a4a0e62904100c0c84444,0x41ee6b16a4a0e62900110c0c44445,0x8a71ad2d428cc7120103c04c4454,0x41ee6b16a4a0e6290610080e44544,0x1ca4428cc82d2d7040313c0504550,0x39f05a8c720c41035894140804c05,0x41ee6b16a4a0e6284041880e85101,0x41ee6b16a4a0e6290620800ec5105,0x3488140c7715636040f5240e85141,0x39f052ce620c41035894140885205,0x39f052cc720c410358941408c5405,0x39f04a0e66b16a290610080e45444,0x10a782d2d428cc7040313c0505450,0x208d71563140c76040f5240e85501,0x2cca3c0ae691e8604031240bc5540]),
(0x98c014c4b830618050007870039df8,[0xc72a5045b140,0xe522d4662120,0x430b5cf82c08,0x853a1660258a],[]),
(0xc460441b1038c0861064cf0181b31e,[0xc5628eb101e1,0x224354e81520,0x141338022b128,0x41728a64a180,0x414398a01925,0x485040c71a05,0x227206d3260a,0x64780ed5ba09],[0x41ee6b16a4a0e1018a41880d42035,0x41ee6b16a4a0e6290620800d82095,0x41ee6b16a4a0e3118a10100dc20b4,0x41ee6b16a4a0e6290620800e02215,0x2dae7b2032a8482192101c0d42294]),
(0x798817fc003001783e2313469c000,[0x6469422019ca,0x64134062b921,0x642b841034c8,0xe94308a78c0b,0x83094ee1190d,0x223408d00cae],[]),
(0xcf0b03c7820633030180070e39df8,[0x87325657a808,0x430c16d6280e,0x627056a601b0,0x4172e03531a4,0x10f4b0c481ca0,0x4374161629a0,0x85430cf01dc9],[]),
(0x1e60839f030c00418868343980331e,[0xa66352b02907,0xc551d6c025ae,0xa6135003b961,0x16c4bcca21403,0x22740c7015a8],[]),
(0x33c0c0f9e618030000e07070effc00,[0x18d20d2512001,0x436b88061601,0x620b88c815a0],[]),
(0x5199911844133311a21c00c47830de,[0xc28054b681c9,0x1043b1e302cae,0x41519b07012b,0x2061292d580a1,0x1e821cac58123,0x643bd0c038ab,0x416a8d072560,0x647b0e82adc0],[]),
(0xe600078130102fe00600b07163ade0,[0x14d70d2679500,0x1462b90d01c69,0x183708c00b60f,0x1cc781a3204c2,0x22641e303964,0x14d2a1c602467,0xcd4a1ca39460,0x107500c55b609,0x221ad8f03890,0x18e791a008ca2,0x1cf601a310544,0x227b16470203],[0x14c86040a3b48b1c1e24b805c2225]),
(0xe0181e01c0104f861802313469f01e,[0x83714e80354f,0x833a9c8680a9,0x1cf615a011881,0x417ad8503a06,0x1cc781a6104e5,0x886a9c349ca0,0x2233e0b700ac,0x149181075b604],[0x2a1a0e64b090795a25b80442095]),
(0x5247926024148f26121904c471c31e,[0x14e5904638403,0x64540cb6b807,0x417b0c902dc5,0x490998f5940e,0x413254b7b80c,0x4172566629e0,0x838354742dc0,0x261316e0292f,0x876c14303968],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_6 : OK 16 L17 (d16_0_6.map (fun x => x.1)) := bat_ok (by decide) d16_0_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_7 : List (ℕ × List ℕ × List ℕ) := [
(0xe600066107108f861802313469f01e,[0x10451ca303609,0x1444152301d6d,0x6469ca84aa00,0x2233e0b600ae,0xed4386a0112c,0x10351ca473609,0x14d4b88700d0f,0x1aa41ca448c0e,0x1a8524a438c0e,0x10a691c71a405,0x148691c929c03,0x6a234092ace8,0x643a14d024b0],[0x28618a359d497348283c05c0295,0x2a1a0e56918b7192283c0441095,0x1d0a18404615ab7192283c0441215,0x86a2a0e96998b7040483c0481291]),
(0xe600066107108f86180233047830de,[0x8a424a33b560,0x10a69ca470069,0x22641e603967,0x417a58e598e0,0x832adaa02130],[0x86a2a0e9699847040b7c0048014d,0x1d0a18404615a2724cb7c004401c5,0x2a1a0e569182724cb7c00440345,0x28618a359d42711a97c005c1145]),
(0xe60001e11c120f980188343e060cde,[0x8d1b8aa61920,0x834b50e28186,0x8304126634a8,0x1496b8a479860,0xa65116019e0d,0x41620f07016f,0x2243170780ee,0x28641e223963,0x647012a634c8,0x64041a6428ac,0x836b8a951900,0x6402149819cc,0x2279d0c03a0b,0x12a214061b56e,0x6402588541cd,0xa6041a45a467,0x83336004958a,0x83025882c1c6],[0x41ee6b16a4a0e6290620800f00115,0x41ac184047a8a93a0c25b80b40195,0x41ee6b16a4a0e6290620800f40215,0x41ee4a0ea6b16530c820040f00315,0x41ee4a0ea6b166290620800f01015,0x41ee6b16a4a0e530c820040f41115,0x41ee6b16a4a0e530c820040f01215,0x41ac7a8a4184093a0c25b80b41815,0x41ee6b16a4a0e6290620800f82115,0x2d8e2906d3040851d227c00fc2215,0x41ee6b16a4a0e1018a41881002305,0x1d2e53e041944c404066ac0d42311,0x41ee4a0ea6b166290620800f83015,0x41ee6b16a4a0e6284041881083111,0x41ee4a0ea6b161018a41881003205,0x1d2e1944453e0c404066ac0d43211]),
(0xe600078121102fe00600b07163ade0,[0xcd520a71b920,0x127428ad599c0,0xa641d2a835c0,0xa93a80e411a6,0xc56a80e43127,0x12d2b80a321e7,0x12a29c087196d,0xea2a40873566,0xcd3a80872465,0xe5698085260e,0xa669c085260e,0xc56a00753a09,0xad481c652187],[0x41ee524e62b10208c046ac0d82071,0x41ee6b16a498a41840241c0f82131,0x41ee6b16a4a0e6290620800fc2161,0x2d8e290666a1474be020800fc2231,0x2d8e6be062a0ea490620800fc2251,0x41ee6b16a4a0e6290620801042261,0x2d8e6be04198aa4840241c0f82311,0xc8e2b1674a1466be020800fc2321,0x1d2e53e020b10628c046ac0d82341,0x41ee4840a698851b16241c0f83051,0x41ee4906a6a0c72b1620800fc3061,0x41ee6b16a4a0e62906208010c3111,0x2e1b165499446be0241c0f83121,0x2e4be051988a6b16241c0f83141,0x2d8e18404699454be0241c0f83211,0x1d2e08c02530c82be046ac0d83221,0xc8e4be072a0ca6b1620800fc3241]),
(0xe600411908d30248018cc9c469f01e,[0xc2531610260d,0x22518ab60209,0x1c41b50f61ca0,0xc24ad810360a,0x647a00573607,0x83721872820f],[]),
(0xe060441920d90380018b3f0181b31e,[0xc559c2878980,0xc813165004ed,0xc512d88034e1,0x643b1ee029b0,0x647a4ea6ba00],[]),
(0xe600411908d24260018cc9c469f01e,[0x1c32350f614e0,0x2252d8603525,0x4a4ad81334a0,0x22480cb6aa0c,0x1c3214ef0350c,0x647a0072b60e],[]),
(0x4b19831a843600064c00363a66701e,[0x644bd0b2b80a,0x4733430730a0,0x14c03cf0418a9,0x1e95950460d40],[]),
(0x4b0783c281360001cc01878a819cf8,[0x6f5302980960,0x490a9c87ac03,0x415a12f70d40,0x12f10d0a0058b,0x414bd6853803,0xf028ccc0114d],[]),
(0x4b61807a90360018418030f8663fc0,[0xef530a901970,0xc942caf028ee,0x4161c9000dab,0xa64bd0b53807,0x641359070540],[]),
(0xe0181e0184104f861802313469f01e,[0x8353560495e8,0x1ae390c01b1e9,0x835212d29dc0,0x4132d8f038b0,0x12468c0a41d6e,0x22618b07016f,0x1093a9a383880,0x10468c0a71ca9,0x12468c0a3a16e,0x12450d0d59dc0,0x1cd38483625e6,0x1072280968e0e],[0x2d8e6be062a9231040441c108204d,0x8ae1a4ec4288d584067c00d4208d,0x41ee4a0e629061029a262c0f820c5,0x8ae1b56c52089384067c00d4210d,0x41ee48406214683a9a262c0f82145,0x41ee49068314e1029a262c0fc2185,0x41ee6b16a4a0e6290620801183085,0x41ee698aa424ec590620801183105,0x41ee6b16a4a0e62840418811c3181]),
(0xe600066107104f861802313469f01e,[0x1a74258e500c4,0x12a6b86779100,0x83514e80360b,0x1494006473567,0x41341ec5b8a0,0x644152a83560,0x1cd3a586505e8,0x1cd499070a98f,0xce63ced10121,0xe868c045260e,0x1c67b42c488e0,0x2263e0570166,0x12a3b80d191e8,0x227b00572e06,0xe85380d49183,0x12a68c0472167,0x10750c046a60e,0x6401cb04ad0d,0x1492356040de7,0x1071b60051189],[0x41ee6b16a4a0e6290620801100145,0x392830c077854c289646c00d00165,0x41ee6b16a4a0e62906208011401c5,0x2d8e6be083a926290620801140345,0x2d8e6be083a92628c820041141085,0x41ee6b16a4a0e628c820041141205,0x41ee6b16a4a0e628c820041101285,0x158a78c08304eb7244d2400801885,0x41ee524e628823031046ac0e020c5,0x41ee6b16a498a1020e220c10c2145,0x2e1b1654b488399427c00f82185,0x2d8e1840d21528399427c00f82245,0x6e0a4e54284d5b0c47c00d82285,0x86a2a0ed4b0d0784045b80482291,0x41ee4a0ed518a31040462c10022c1,0x1d2e53e02098a3031046ac0e02305,0x1d0e4be062b5431040462c1002381,0x41ee6b16419d01029223141183085,0x2d8e6be0741061029223141183205,0x41ee6b16a4a0e6284041881243281,0x6a7b0a13a0cb7244d2400805205]),
(0xe300211888e13111c99804c389f01e,[0x1ab120a9005c6,0x22498ad42d40,0x18f70064494e8,0x643b150700af,0x18e7a0a900d67,0x12d5950271820,0x4b484062a20d,0x1a2484062a14b],[]),
(0xe300211888e13111c99804c39830de,[0x169438cd004ac,0x1ee2b1a918104,0x18e78c074a085,0x833a98f838a0,0x12d438cb784a0,0x185700645be09,0x220410b3b4ca,0x41301a852d30,0x166680222a209,0x1ee6012538da4,0x1cc791001a4e5,0x12d419cb104a0,0x169419cd004a2,0x1ab419c9004a2],[0x41ee6b16a4a0e6290620801200905,0x298e5bdb04a0e6290620801204105]),
(0xe300211888e13111c99804ca11c31e,[0x1692b84d0050c,0x1a20950b51920,0x169120ad305c0,0x4b694c102209,0x22598104154d,0x1a9120ab305c0],[]),
(0xe0602418a0e43141e183043998331e,[0x1ec710c939403,0xa6725606350f,0x1cc790c939403,0x1cf624e428066,0x1ee610c919407,0x4142d50680e6],[]),
(0xe0602418a0e43141e1830c0199b31e,[0x1cf610c919407,0x1ab321c0114e1,0xa6725617b44c,0x1cf624e430065,0x6461d307814e,0x22025a682caa,0x833a98f03930,0x837a4ec53a00],[0x1c41494607920c520cd5b80580915,0xa1189277920c520cd5b80584115])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_7 : OK 16 L17 (d16_0_7.map (fun x => x.1)) := bat_ok (by decide) d16_0_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_8 : List (ℕ × List ℕ × List ℕ) := [
(0xe300211888e13111c39804c389f01e,[0x1cc3bd6818124,0x1ee2b1a920103,0x833be0a700ac,0x10b699c0124e1,0x1cc7810720d65,0x18e78d0728164,0x41480cb2a20d,0x12d589c1320a0,0x223016953510,0x1a9409c102ca6],[0x282a88760e09789666b80380915,0x2a2a08760e09789666b803c2115,0x2a2a08760e097896d3380543015,0x298e5bdb04a061010e23141284085]),
(0xe300211888e13109c99804c389f01e,[0x162494c10220d,0x16833589081c2,0x4d484062a14b,0x415b60548146,0x16d120a9305c0,0x223360a400ab,0x12d2b82b0090f,0x412a96d824c3,0x1ee60c0441ca9,0x412ad50680c9,0x12d2adee10d01,0x833a9cf030b0,0x109699c00bd8b],[0x41ee6b16a42461010e61141200125,0x282a8871b16d70a064bc0380515,0x41ee6b16a4a0e6290620801281085,0x1c4149460628cb7220d23c0581415]),
(0xe300211888e13109c99804ca11c31e,[0x12d2b84b78500,0x22598b068148,0x1a2498a102d48,0x1626840542606,0x222a92d02cd0,0x64641e733940],[0x1c41494606290b719e46c005801a5,0x282a8871b04d72de934003810a5]),
(0xe0602418a0e50141e8030b3806331e,[0x647b58e52560,0x1ec724c719404,0xc55b58e081e2,0x692358b7c1ca,0xc572cec6bc01,0x18f71c8930c05,0xa673d6d60027],[]),
(0x4b1983188436010e4c00363a66701e,[0xe20b586041c5,0x12440d4f700ab,0x647a50b501c5,0xe20b5c62b010,0x413b0b073406,0x834a9c57ada8,0xe20b1b0714c0,0x476ba0009586],[]),
(0x4b0783c081360103cc01878a819cf8,[0x490ac6f4280e,0x22429690386f,0xe62341073145,0x414ad4f70d00,0x417ad28029c3,0xc42b80c3c10d,0xf03154d60064,0xf0680c41958a,0xe53341073064,0xe62400d63945,0x224bd0b1b80a,0xe52341073066,0x121129c81accf,0x2910dcb7a0aa,0x8e61d692a026],[]),
(0x4b61807890360138418030f8663fc0,[0x4123410730e3,0xc9429657b8e0,0xa932d4f01d0e,0x646c1c250580,0xa65a0ef70149,0x1262a9c83ac0f,0x641380c0c10d,0x12b3200f71d85,0x125329c83ac6f,0x1262a0ef5814e,0xc54b8ea5bda8],[]),
(0x48798c1890303138700033ce060cde,[0x1220b0f073408,0x496a03071d80,0x6433dcb51580,0x414b0f073408,0xa651c8f00d6d,0x2913a0d01d0c,0x224b0ee43570,0x1214346e830a2],[]),
(0xe300211884e13111c99804c389f01e,[0x16d489c60a005,0x4132d50400ad,0x1095b846605a0,0x4d594c102149,0x1096b84b004cf,0x16d4a0a270406,0x1a9598a270408,0x833be0a700ac,0x12b698a24040e,0x222a92d82cc0,0x10e499805bced],[0x2a2a0871b16d70a064bc03c0515,0x1d0a204a01b16d70a064bc03c1115]),
(0xe300211884e13111c99804ca11c31e,[0x41498ab03608,0x12d598a24002e,0x415b60548148,0x223296d024b0,0x2d4980259548,0x223412b1a0aa,0x1c8499835bc8d],[0x1d0a204a01b04d72de934003c04a5,0x2a2a0871b04d72de934003c10a5]),
(0xe060241890e43141e183043998331e,[0xc55a18e10121,0x12f600642b946,0xa6731ab7a029,0x414296d014f0,0x1c5321895bc6d,0x1c62a1e95b00d,0x4169d0b01a0a,0xc573d6d62029,0xc5725687b42c,0x18f48c04338e5,0xae32dec6a468,0xae3352f5b068,0x4b081a6820a7,0x10b6840271a05],[0x41ee6b16a4a0e1018a41881302035]),
(0xe060241890e43141c983073980331e,[0xa66890b0b807,0xa63b58f081c2,0x1a6289c83ac01,0x224360a280eb,0xcd2ace24040e,0xa64340e0ade2,0xc53b58f08dc2,0xa66ace170988],[0x1d0a204a0599cc18a0d4bc0541055]),
(0xe060241890e43141e8030b3806331e,[0xa63b58f081c2,0xc513568381c1,0xa6689c80ac07,0x4d31d002ad41,0x2269d66020aa],[0x1d0a204a0119c362de96c00540495]),
(0x4c0f0f000619e33c30180070e39df8,[0x620adaf5300e,0xc72256582808,0xa43c14042de9,0x437b14102dcd,0x6272d81535e0,0xe53256482808],[]),
(0xe300203889e0e103c71805871381f8,[0x430b4ca4c008,0x620c10b3340a,0x18e79d2828164,0x430a6065a80d,0x10d5a4ee081e3,0xa4641e733940,0x221a5465c088,0x12b6b80808d82,0x411ad504188d,0x221990953590,0x221b60a4188b,0x223c10b53464,0xa43c1ec538c0,0xa479cca7020c,0x227a90d22466],[0x41ee6b16a4a0e62906100812c008b,0x41ee6b16a4a0e62882019012c1509,0x2d8e419253b46223d4104011c208b,0x41ee6b16a4a0e62904100c1403508]),
(0xe300209888e13109c99804c389f01e,[0x162694c14a200,0x412ad50680c9,0x1095b8cd009ec,0x1286b8cb78980,0x4b698a142600,0x64041ec2b8ea,0xec790c01a20e,0x169699c041581,0x18f71d2820cc0,0x416a96542606,0x161489862a20d,0x1a90950b119c0,0x18f72067490c0,0x12d0a0ab309cf],[0x41ee6b16a4a0e6290620801340125,0x41ee6b16a4a0e6290620801380485,0x298e5bdb04a0e62900110c1380525,0x298e5bdb04a0e6290620801381085,0x41ee6b16a4a0e62900110c1381125]),
(0xe0c024c0c6201d4c40e6087c039df8,[0x430a1ee8300a,0x430b1507a00e,0xc75b92d615e0,0x856a96941e00,0x1245b60530147,0xcd4ade7281c4,0x430b1107280f,0x411c1ec4392a,0x16d29d06011c9,0x12d2980752de4,0x411ba086296f,0xeb4980d615c4,0x416a1ee51864,0x1ab395c401909,0x1276ade629180,0x1654900d81d06],[0x41ee6b16a4a0e62906100813c002b,0x2ce47350a2a4cf08183140090003b,0x354972d072902033d83140090006b]),
(0xc380c1c181d81f03b81c03871c1df8,[0x430a56f42807,0x1093bdae1b001,0xa68118d501cb,0x6113d28500eb,0x6179d624aa08,0xe84b06173c4d,0x430bd6a4c007,0x1ac7008641609],[]),
(0x1f80f804ce03001c07007070e39df8,[0x10a499872ac04,0x620c18d7ac0e,0x437418102daf,0x437058b801af,0xa43992a021af],[]),
(0x30f1c30066001c038fe7f67ce00000,[0xe4314626840c,0x433040e21e05,0x14b4c1a07b1c8,0x43095c72180f],[]),
(0x6f0170001c21c0c001e0f0f1e7bfc0,[0x6223dc1831a0,0x62231e10360e,0x821bd816ba00],[]),
(0x4e19851a14380086160636398030de,[0x8329d4f6a560,0xc20b1c883407,0x2261d10599a0,0x206131a7080a8,0x89538a303dab,0x22434d0730e0,0xd011d0d604a0],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_8 : OK 16 L17 (d16_0_8.map (fun x => x.1)) := bat_ok (by decide) d16_0_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_9 : List (ℕ × List ℕ × List ℕ) := [
(0x4999911a44270206447c00c47830de,[0x64438ab03da7,0x41335305300e,0x460a92c7400d,0xc20c1cd4a80c,0x8b438a303da7,0x22341aa4b80c,0x20c4942678940,0x10f3ad89200a3],[]),
(0x49e1905a41270218417c0301662f06,[0x22540ad2380c,0x440b1ca4b410,0x241359072540,0x10f3ad8928066,0x1420c0ad63804,0x820b5305300e,0x10b31c6f2812e,0x225359071125,0x2253a042b1a0,0x9060c4a005a9,0xae68960518e1,0x22810ad629c9,0x41231aa4ba00,0xc5021ae7a967,0x141110ae63510,0x4183d4d610a9,0x2a13590711e5],[]),
(0x4879941a5024c206507300c799801e,[0x480b5900254e,0x19049c4878540,0xc57016410de1,0x1020b1ca83409,0x22615484c1c6,0xc54896063dc1,0x414292c740ad,0x2081292c704ed,0x8372d4d300e5,0x10a13590704e0,0x418214d481cc,0xa600d2f73164,0x41625102a9a6,0xa67ad8918404],[]),
(0x4bc180f2806e0230430061e2af5409,[0x16641c4e481af,0x1a220cce80165,0x1e9504c70216c,0xb01848c0094d,0xe942d4f0182e,0xe6401cb525af,0x43201cd61570,0xb0231a350820,0xe95a02f3014e,0xa3235900082e,0x12732d4f4002e,0x1a21916e280d0,0xcb3a1ae4804f,0x651359070024,0x1063b80b53c49,0x20560c01129a4,0x442b80d640c3,0x4e2350628163,0x1093280f3ad8e,0x441b9806c105,0x1063b9405bc89,0x106481cb51c4f,0xce1350b2a4e4,0xac2287048828,0x622380d2c16c,0x1e9504c762170],[0x41ee6b16a424e620c410141442138,0x41ee6b16a4a0e6290620801502154,0x41ee6b16a424c720c410141482158,0x3e0e5a9ac20c41424e60141442192,0x3e0e5a9ac20c41424c70141482194,0x41ee6b16a4a0e6290620801544c06,0x3e0e5a9ac290624a0e60801549260,0x414e6b00f4a0e6188a40ac154c406,0x2a0e03dac188a44a0e60ac154d060,0x41ee6b16a4a0e62906208015cd402,0x3e0e5a9ac290624a0e608015cd420]),
(0x4bc1807a842e0230418030f267cf00,[0xe942d4f018ae,0x836c0c013941,0x226949000d8b,0x1e95150761960,0x837090069981,0x4123590700a3,0xe6401cb525af,0x641020c6854e,0x641380d640c1,0xc740d6e7a5aa,0x1483012f19d84,0x6460202405aa,0x12732d4f720a0,0x6460022441ca,0x412359070ca0,0x6483540130c1,0x16733da0438a9,0x12f3a0aa3018b,0x1283014f71d8b,0x646c0223398a],[0x41ee6b16a4a0e6290620801442125,0x41ee6b16a4a0e6290620801482145,0x41ee6b16a4a0e62906208014c2185]),
(0x49e1807ac02b021841803cc061bfc0,[0x646410a09c02,0xe853c8c30c05,0x226a47059180,0xe8500a623d63,0x222359070d20,0x8360507129d0,0xc579c0b425ca,0x647094c6a201],[]),
(0x4999911a44270206461c00c47830de,[0x41335305300e,0x460b1ca83409,0x460b5307300a,0x1904942678940,0xc20b59072540,0x228194d601c9,0x1674392023c43,0x64438a03bd4b,0x14613590004ae,0x645bda03b8a8,0x647ad4d395c8,0x167700640a1e2,0x1460b590708a3,0x413392c540ed,0x224bcd03b1ab,0x22480cc5c147,0x41341cd62d49,0x41329906a40e,0x835a1a03b8af,0x41331ca4b4f0],[0x41ee6b16a4a0e629062080158c205]),
(0x4b19831a842e02064266063a66701e,[0x418194c69407,0x47804cd281cc,0x834a9c82ac0f,0x12478d0b501c5,0x644ad4f71408,0x2713590718a0,0x470b1c62b410,0x413b5903140e,0x413c0cd63805,0x2020994c3940d],[]),
(0x4b61807a902e0218498030f981bfc0,[0x20419c4d6040a,0x838094c09c0d,0x1262acef72808,0xc54a9683b9e0,0xa67a568501c7,0x204604e3129a0,0x6413590704e0,0x1e9320ea0158b,0x1474bc8c28e06,0x2041b1a250027],[]),
(0x4bc180da812e023040e181b2eddc20,[0x418114c68c05,0xa26907070181,0x2228dcd8100c,0xa20b1c41b410,0x228148d181cc,0x12f3a06a58186,0x2020914c68c05,0x41834851b1ca,0x2260cb0491aa,0x4183543230e5,0x1663a1ae78089,0x221b1b051480,0x416920570d86,0xe64380b53da9,0xa20c1a41b80c,0x22690b070d80,0x1cd214cb100e1,0x1274014f5986e,0x418114c28d0d,0x2020b5432b004],[]),
(0x48798c1a9028c206487803c9980cde,[0x2249dcd62010,0x418214c69c09,0x49431a1038f0,0x2023b58102909,0x416a13001d8e,0x223b1a90410a,0x228354743069,0x83301cb795aa,0x833380b2bdaa,0xc52014f70d8b,0x12111dcd62070,0x1224400d638e1,0x226c1093b98a,0x414b1c83b4b0,0x2020a0ec6a920],[]),
(0x4999911a442472604471cc0469f01e,[0x16419d2f4140e,0x41828ac6a406,0x500a5a662805,0x8f1a1253b160,0x8b195c849c0f,0x460b1aa4ba00,0x41825a62a9cc,0xa963c5020403,0x460b1ca83409,0x41341cd4814c,0x1aa7002241a07,0x12c2c08f10c01,0xa91bc2c20a0b],[]),
(0x5079941950340160079300c7818cde,[0xc323da5638e0,0x1020b53052c0e,0x2242dca83409,0x643954d301cf,0xa678c0c3a5c4],[]),
(0x5199911944344111999c00c47830de,[0x1041bda763805,0xc20adca4b410,0x460b53052c0e,0x1041b8ac3bc0d,0x4151a0b6812e,0x64621c7781a5,0x20b4944678540,0xd01292b684a0,0x2612daa4ba00,0x64434a073d47,0x1cd380640a142,0x8343da72b80c,0x4132dca4b410,0x18f4140919d64],[]),
(0x5247926124324126247904c47830de,[0x643adca43410,0x22724ed62806,0xc20b5e97300a,0x8750e0b6810e,0x8381ca852c0d,0x41339ec5240d,0x6481daa401cb,0x4670589681ea,0x41331ae7a920,0x14d3904e80403,0x2041a1472b560,0x9019d686940a,0x2041a8ab3a00d,0x1aa38c4e204d0,0x14d71c2219804,0x871adca83408],[0x41ee6b16a4a0e6290620801603245]),
(0x51999119443441119991cc0469f01e,[0x6461d2f71408,0x22828ab6a406,0x64615c849c0f,0x202584ca281a9,0x22825a62a80b,0x10438d8f700ad,0x6823dc72b580,0x2612daa4ba00,0x460adca83409,0x881bda763805,0x1cd0288730d02,0x14d304ee10110,0x1077008c50ded],[]),
(0x43e1087a802f021861803001e7bfc0,[0xe642d25029cf,0xc543dc752560,0x8313a014b1a0,0x41680645b990,0x83130104b541],[]),
(0x50799e0100f00de00783c3c679801e,[0xcc2904f70403,0x12a8204b68407,0x647190d29c0c,0x8e1b4a643007,0x1505a507081a2,0xc56104f70403,0x1498010d09dc2,0x6473586380a8,0x4103d3032965,0x10d71d4918204,0x18679464101c1,0x64700cc415e7],[0x41ee6b16941cc520c410281643330]),
(0x50c78c61843840c60c60f63a667000,[0x227188d38c0c,0x836a04e80409,0x1241a0b07016d,0x1241adc82b410,0xe20bda663805,0x644260b680ae,0x223b9ec69406,0x1a41ba080a402,0x20940d4b200ad,0x187118af70540],[]),
(0x501f8d81903900d801e330f8663300,[0x22710cd61403,0x1262adc83b410,0x1262ada83ba00,0x1c2090cd61403,0xa66a441838e8,0x417358428066,0x1262c1a85b807,0x226b86430185,0x64639400bd02,0x20b3a8a90190f,0x83600227b9aa,0xa64260b680ee],[]),
(0x50c78c61043040c60c61f63a667000,[0x836a04e48410,0x2713dc603585,0x223998f7140d,0x834ada803a05,0x692357071501,0x1ae22040184c9],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_9 : OK 16 L17 (d16_0_9.map (fun x => x.1)) := bat_ok (by decide) d16_0_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_10 : List (ℕ × List ℕ × List ℕ) := [
(0x7380f1c181c01c03b81c03871c1df8,[0x1093b86f6080d,0xa6591ac801ca,0x41180e853d2b,0x430bd703a808,0x1ac700a641149,0x430c12f5a00a],[]),
(0x481f4f04800633062a01303267fc00,[0x837142202de9,0x835b94810121,0xc743150025ae,0x64138050bd2b,0x227940d22d83,0x128329c703070,0x412156f701a3,0x640bd0b13945],[]),
(0x411f59851000f2261068f4fe000cc0,[0x833bccb11401,0x1453317001d2e,0xc558d2a3c1c4,0x1462adc983007,0xca2b17049c0e,0xa682989381cb,0xc552d893b810,0x8370028309e5],[]),
(0x481f4f04840633062a00303267fc00,[0x642a82f48960,0x4122caf70da0,0xf0498ac501a8,0x835a82f408a0,0x128329c783060,0xe6625b04014e,0x412b9e460d6d,0xe933150020ae],[]),
(0x40e75865000cc2381068343980331e,[0xc511c0f0a16e,0xee02846204a3,0x64829ab480ec,0xa6438224bce0,0x1444adc3030f0,0x12a22dc01b0d0,0xa61380743d41,0xa60bd4743962,0x417a0c569dc0],[]),
(0x5a0d13c42031810c13086f802315a9,[0x1690b98353c40,0xe5341ca41020,0x16c4b8021bcc1,0x6f1356943020,0x1834bc020b90b,0x12b638011bd42,0x85828c76a1c0,0xe6201ca41570,0x8538208719aa,0xc7514105910e],[]),
(0x4999598400cf02666600c0c6180cde,[0xe85904f1840e,0x189541c6080a2,0x414bd903a9a8,0x1683904f1840e,0x41780e86ad50,0xe87ac83081c2,0x14c498502840e,0x12a641c609402,0x149730e032045,0x413c16f4a1aa],[0x41ee0b58b525073148310016c23c0,0x24af8208d62d4730c41038070ec00]),
(0x48cd4cc4804782333301e060ac4409,[0x10e22446600e5,0x1c2190e602d05,0x1c8498a43b040,0x1902a5a140144,0x1eb184c70094d,0x12c4155070024,0x16f38443019aa,0xa4009281c1cd,0xa47352c1a202,0x109230c083945,0xe612d001b94f,0x1042a44e800cc,0x6b11daf3002e,0x6232c807b9a7,0x19049541401a4,0x62010e66bdc5,0x109018a4541c7,0xe6020624bdca,0xe6589401bd0e,0xa4621a04c04e,0xe57306b40829,0x6e4916661c45,0xc238d0e7ac80,0x10671d8959142,0xa44404c039a9,0x4333c8b039a7,0x8e119881952b,0x109230103154e,0xce209281b0eb,0x1c8110e662d25,0x4f190e66ad05,0xe67a16248dca,0xb02306d40829,0x110490e62a84c],[0x41ee6b16a4a0e6290620801782154,0x41ee6b16a4a0e6290620801802510,0x41ee6b16a4248331c410141682511,0x31cf4c0c403443504eb4141802514,0x31cf240c9504eb034434141802550,0x3e0e6ad8a39928188a40801802844,0x3e0e6ad8a20d09104c70141682845,0x398f49a0410c0d3ad414141802854,0x398f21a093ad4110c0d4141802944,0x41ee52440398a46202b1b418c2c0c,0x3e0e50920290e60ad881b418c2c12,0x41ee6b16a4a0e6290620801a02c14,0x41ee6b16a4a0e6290620801a42c44,0x41ee0244a6202b398a41b418c2cc0,0x3e0e6ad8a39928188a40801a42d10,0x3e0e0092a0ad88290e61b418c2d20,0x41ee5316d290624a0e60801a02d40,0x8f8086e5a9ac399282840ecc022,0x41ee6b16a4a0e6290620801acc028,0x41ee6b16a4a0e6290620801b0c02a,0x41ee6b16a4a0e6290620801b4c02c,0x3e0e6ad8a39928188a40801acc082,0x100f80c4e6b16a4a0e62840ecc088,0x3e0e6ad8a39928188a40801b0c08a,0x3e0e6ad8a39928188a40801b4c092,0x41ee5316d290624a0e60801b0c0a2,0x3e0e52d8d188a4399280801b0c0a8,0x41ee5316d290624a0e60801b4c0c2,0x3e0e52d8d188a4399280801b4c128,0xc2f7080d524c562d07240074ec00]),
(0x481f4f0484063207aa063032667000,[0x835a82f008a8,0x225b46f010a6,0x411acaf701a4,0x2272ce6181a4,0x12c41d50300ae,0xc7639a04c048,0x641380b0bd05],[0x41ee6b16a4a0e6290620801680155,0x41ee6b16a4a0e6290620801700815,0x41ee6b16a4a0e6290620801740855,0x41ee5316d39928288241801740915,0x41ee6b16a4a0e62906208017c2805,0x3e0e6ad8a20c41025073141702815,0x41ee6b16a4a0e6290620801888055,0x41ee5316d39928288241801888115,0x384a291e03b06d820c90ac060c015]),
(0x48374f0481060e0da8878182819c20,[0x412ac6f2014e,0x8b2984e68500,0x1641150e780c1,0x1c42984b38500,0x19048cc7021aa,0x415a8af41060,0x10e230413ad26,0x161139e82a880],[0x41ee6b16a4a0e6290620801842811,0x41ee6b16a4a0e62906208018c2c81,0x41ee6b16a4a0e6290620801908089,0x41ee6b16a4a0e62906208019480c9,0x41ee6b16a4a0e6290620801988489,0x41ee6b16a4a0e62906208019cc009]),
(0x5a0d13c42071810c13086f800315a9,[0x1235882f731a0,0x6c5882f4810e,0x853a910719a0,0x6f1250d6002b,0x2f0250d5c06c,0x18b4b8020bcc3,0xb02214d30027,0xe6201ca41570,0x12b605c078943,0xe62a9045c00e,0xce3918052c45,0x16c10cce780e9,0xb02290d30027,0xc75156e20190],[]),
(0x48c74c6484003c29a39e0032667000,[0xce59d8810121,0x10e4b0e620163,0x645159008122,0x222a8ef18164,0x1663b9a808182,0x109639a6180e4,0x2279d4558066,0x64830aa48028,0x647304048548,0x2271c8058ca6,0x1a0794c782d2a,0x1a0815097b0ea,0xce40d6161c49,0x83725454060c],[0x41ee524406216169cc520c18c20c5,0x3e0e50920585886948730c18c2125,0x41ee6b16a21443025073041a02145,0x41ee5316d4a04101cc520c18c2485,0x3e0e52d8d105280148730c18c2825,0x41ee6904061563525073041a02c05,0x310f828c45a4e570c41034074e140,0x310f82cee524c520c41034074ec00]),
(0x4bc1407c840630a803e63032667000,[0x412b47001187,0x642a83048980,0x22730e6181a4,0x6462830008a8,0x182090c01b5d0,0x830b0b04094e,0x221c0cc2b9a4,0x6462850704a8],[0x41ee0b56041927610451a81502c05,0x3e0e6ac0a4a0e628c811301708c05,0x2c0f8152e634c750c8112006cc805]),
(0x4b074364840630898b86360a00401e,[0x10672c8c10c01,0x224acaf401ae,0x223350b039e7,0x10e3016260524,0xce40c4122cec,0x415bc09338a8,0x6c241c7400ca],[]),
(0x5a0711e43030c10611980700660cde,[0x223b56f0312a,0x64434d001549,0xc57298b180e4,0xc522910180ee,0xc52291070ce0,0x4b638e103d49,0x413b1ae5a92f],[]),
(0x5a0713c42131810c13180540619cf8,[0x16260dc10254f,0x4b6386103d49,0xa43a910719a0,0x417ac091b5cc,0xc43b90054125,0x20521da83006a,0x411a98b6bdc0,0xe6221c582980],[0x2a0e088806bd0649d832ac15c8605]),
(0x5a31131c21300d301c1846330c50f8,[0x470a1c682803,0x223c0ca43803,0x470a87072006,0x1895806f2150e,0xa96106f02dae,0x413ad037418a,0xf0334480046a,0x1835bc2028909,0x2238dca81968,0xe20c1ca180c8,0x18b2b86923c20,0x18b28dc979020,0x470a14663a03],[0x41ee6b16a4a0e6290620801a80155]),
(0x48374a2480060e0dbc078182819c20,[0x222216f0154e,0x417a164015ca,0xec4c003439a6,0xe64020c225ae],[]),
(0x5ac1107c24303101d01508c067fc00,[0x64814080a982,0x4180c0a235c5,0xa06bc4940570,0x12763c065b9a5],[0x41ee6b16a4a0e6290620801b80455])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_10 : OK 16 L17 (d16_0_10.map (fun x => x.1)) := bat_ok (by decide) d16_0_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_11 : List (ℕ × List ℕ × List ℕ) := [
(0x5a0711e43030c10650140b01818cde,[0xa431d4303a0b,0xc41c165038ea,0x833952b301d0,0xc551110700e3,0x64539a02c126,0x410212c539ed],[]),
(0x5a31131c21300d305011483c0c50f8,[0x4158cc763a00,0x1256106f02dae,0x22539003c186,0xaf4b1a358104,0xe6539a00c122,0x16c48dc579020,0x220386c3a16a],[0x41ee6b16a4a0e6290620801bc0455]),
(0x5ac1107c04303101d01508c267fc00,[0x8312d412c1c0,0x24128a372e00,0x837304b004a8,0x22228b0701a3],[]),
(0x5ac1107c24303101d00509c067fc00,[0x6450510700a2,0x2412d432c1c0,0x41728834ae00],[0x41ee6b16a4a0e6290620801c00455,0x41ee6b16a4a0e6290620801c44415]),
(0x5a0d13c42071810c50306e030315a9,[0x8e2992b3804a,0x1cb608e618089,0x1e31250d5802c,0x15029da120106,0x1473151070024,0xe62c00a5b904,0x696082f581ae,0x16e3118228d27,0xce21c4b2818a,0x14521db03002e,0x1cb218622a587,0x853ac0e32930,0x1236082f02dae,0x16e208e601589,0x1cb3118228127,0xa4381cb51930,0x20a39501301a4,0xc43ac0e2a850,0xc42ac0e82847,0x1e34844c02d0d,0x1831250f7002b,0xe52020a5982e,0x491ada073c8c,0xe62296e80185,0x1e362501581a2,0xe67150a5b204,0x8551d2e33570],[0x41ee6b16a4a0e6290620801c80455,0x41ee6b16a4a0c7214430041c82055,0x41ee6b16a4a0e6290620801cc2204,0x41ee6b16a4a083104c70141b82205,0x41ee6b16a4a0e6290620801d02206,0x41ee6b16a4a0e6290620801d42214,0x41ee6b16a4a04131c8500c1bc2215,0x41ee4256a634a4398620801d42244,0x41ee4256a634c71048500c1bc2245,0x41ee6b16a4a0e6290620801d82254,0x41ee6a9241818b2a0473041dc2284,0x104100d30534a862de73381dc2285,0x41ee6b16a4a0e6290620801e02286,0x41ee6b16a4a0e6290620801e422c4,0x41ee6b16a4a0e6290620801e82304,0x41ee6b16a4a083104c70141c02305,0x41ee6b16a4a0e6290620801ec2306,0x3e0e6a50530c4122cec02818c2314,0x2dd03158f40c2d501243881782454,0x41ee4256a634a4398620801e82a04,0x41ee4256a6344120cc70141c02a05,0x41ee4256a634a4398620801ec2a06,0x3e0e199054b48b104ec02818c2a44,0x41ee6b16a4a0e6290620801f02b02,0x41ee6b16a4a0e6290620801f42b04,0x41ee00d24534a862c473041dc3204,0x10416a9301818b2a1e73381dc3205,0x41ee4256a634a4398620801e03206,0x41ee4256a634a4398620801e43214,0xc2083cc47358b524483940943281,0x28c56b1704a083105e70381b83284,0x41ee6b16a4a0e6290620801f84450,0x41ee6b16a4a0e6290620801fc4458,0x41ee4256a634a4398620801fc4470,0x100583cc37358b524483840b8c028,0x41ee6b16a4a0e629062080208c02a,0x10056b8c37c14962c483840a8c038,0x100583cc37358b524483840a8c068,0x41ee6b16a4a0e62906208020cc418,0x41ee6b16a4a0e629062080210c428,0x41ee6b16a4a0e629062080214c430,0x280b6b1d04a0e6290620bc214c448,0x280b6b1d04a0e6290620bc210c450,0x280b6b1d04a0e6290620bc20cc460]),
(0x5a0711e43030c02650043f01800cde,[0x85328e302e0e,0x64534b0498e0,0xc322d45041c7,0x1e20b5893ac08,0x227a12c3ac0d],[]),
(0x4a2742e4800632c18d86360a00401e,[0x643219071d40,0x832a8ec4ba00,0x64820e6531c0,0x4171d65025a6],[]),
(0x5a0712a42031810c50903e03019cf8,[0xe57186a58204,0x4963c615b9a0,0x417a50d5806c,0x145241c769860,0x147341c541060,0x221a12c539ed,0xa7241ca02c66],[0x41ee6b16a4a083104073141c42305,0x41ee4256a6344120c073141c42a05]),
(0x119e9998f0e3319807e0c0c6180000,[0x101391421a40c,0x1072300f10d61,0xe81bc2c20960,0x1493341009562],[]),
(0x5a0f12a42031810c50103e03019cf8,[0x1c72986b2018a,0x495bc61039ac,0x224b58302d0f,0x4160de8701a9,0xa77180a58e04,0xe5229608186e],[]),
(0x468d64c4087c002304c98384dc01a9,[0x12a1b82703d62,0xa859030731a0,0x2052196c6a020,0x16c400b04848e,0x6f11ccd4802a,0x1474bdc00ac43,0xac5c0040b8c8,0xac4103002cce,0x12750443039eb,0x12a0ade760c0e,0x1686240e090e5,0x16e424ac39140,0x12752c0e18901,0x12b728ac1a027],[0x41ee6b16a4a0e6290620801dc0195,0x3e0e6a92c59d06188a40801dc0455,0x3e0e31d285a98d188a40801dc0615,0x41ee321674b14d290620801dc0915]),
(0x468764c4093c0021846983847c00e6,[0x10b2b86c04124,0x14971d8b08062,0x10b1a4ac3c1c0,0x205220cd6006b,0x227814969dc6,0xb0620c3201ab,0x1056107002dae,0x12e3a90b08182,0x4103547239e6,0x2030190c7acad,0x18558c80438d0,0xe952c030bd0e,0x16c43a04480a3,0x12a3816313d8e],[]),
(0x468d64c4007c002304c98384dc05a9,[0x168730e928024,0x1490ac6703dcc,0x43518ef025ae,0x6f3b542024c1,0x16861125005d0,0x12a38963005cf,0x185441c402cc1,0x1497044361deb,0xa464006439ab],[]),
(0x468764c4013c0021846983847c10e6,[0xb04358402cc3,0x18b1a4a8541c0,0x10b2b86c04124,0x22798ea025cd,0xa46191072da0,0x1035c0e02a5ac,0x14938dcb0058f,0xac5901040cce,0x10b624ae190e0,0x12752c2e00903,0x22518ef025ae,0x18b40dc981145,0x16860dc9814e0,0x20522da061868,0x12b728ac0a067,0x856191072da1,0x16c1a6087140a],[0x41ee6906c584e0128a64a01c02191,0x3e0e6b162094e04906a3201bc2451,0x3e0e08966224a860c0a3b41e42611]),
(0x468d64c4087c002304c98384d881a9,[0x10b230ee28130,0x16c0a4a8041ca,0x205220cd5802c,0xac440040b8cb,0x1cb62149284e4,0x1cb62009228e5,0x205431a1200cb,0x2000b58832c8f,0x1493bd6303822,0x433a9af700c9,0x1855c004438c1,0x1cb49ca853083,0x14938d6e78182,0x14f4844361ccb],[0x41ee69ccc590412a9230201e00195,0x3e0e08964330ed48caa0201e40615,0x41ee6b16a4a0e6290620802002814,0x10a883dcd4b16a38c41018138c408,0x9cc3a904184a05bd26834038c481,0x9cc3a144184a05bd2683403cc881]),
(0x468764c4093c0021846983847a00e6,[0x16c1a4a8041ca,0x1cb430e928144,0xac5c004438c3,0x2054106d600cb,0x4179ccd50089,0x203035687b0a6,0x1854107072cc0,0x1493bd6013861,0x10559070731a0,0x413a9af700c9,0xb01990c6ac80,0x1493816e1058f,0x12a7ac47185cc],[0x3e0e2a0c41a4203ad426b01442419,0x41ee00469410c5135875a814c2819,0x41ee6b16a4a0e6290620802048449]),
(0x468d64c4087c002304c98314dc01a9,[0x10b641242b801,0x205220cd6002b,0x18559030020ce,0x14311ccf4802e,0x168610254820e,0x10c5c1240b805,0x12e5914041c4c,0x1882adc480121,0x2050b56833080,0xe3129af4802e,0x16c441242b801,0x6f3844a6a4c0,0x10559030031ae,0x1885b82524009],[0x21ca014236092733c8d82c058c481,0x21ca388296146033c8d82c058cc01]),
(0x5a29131c20318101907846330c50f8,[0x47321c102870,0xa958c8f731a0,0xa922daf7006c,0xab638041bd49,0x18b290ee78cc9,0x855812f731aa,0x1cb23146280e9,0x12c58c0f71105,0x41321c782860],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_11 : OK 16 L17 (d16_0_11.map (fun x => x.1)) := bat_ok (by decide) d16_0_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_12 : List (ℕ × List ℕ × List ℕ) := [
(0x468764c4093c0021846983447c00e6,[0x10c5b86524009,0x1885c1c41a4a0,0xea4bd6013861,0x2056190322da0,0xb04106d580cc,0xa822db07006c,0xb060c8802da6,0x4101ccd711ea,0x1c95914161c48,0x227a9a649007,0x413bdca024cd,0x2253dc7025a6,0x16c438654c004,0x10b6386524009],[0x41ee2906830520135875a81442099,0x41ee0046931105135875a81442819]),
(0x52a1107c20303101927900fc07fc00,[0x83121c580580,0x82096030290e,0x2280da8500a4,0x64540410390b,0x64121c580181],[0x3e0e0904b2a9a3020c93b01542055,0x2a0e088806bc655a0c93b015c2115]),
(0x468d64c4007c002304c91384dc05a9,[0x18b4248e09540,0x6f3b5420a4c0,0x1427192301de4,0x18559010404ce,0x85441cc02ccd,0x6251ccf701a9,0xa46191072da0,0x10b704854b207,0x18541010584ce,0x16c401c409550,0x10b0a4ac041c7,0x16c2b8282412a,0xe953d6303822,0x2052358802c26,0x62518ef025ae,0x1050b5903ac83,0x16e4a8ac3a083],[0x41ee6b16a4a0e6290620802182094,0x3e0e5082638d8022d282b41742096,0x3e0e69068484e012d862a816820d2,0x41ee4082958ce0229862b41c02194,0x3e0e6b16638ca0489440a01c82452,0x3e0e42566394206104a1b41bc2454,0x41ee6b16a4a0e6290620802202894,0x41ee09882595283a9830341e02914,0x41ee6b16a4a0e6290620802243094]),
(0x468d64c4087c002304c91384d881a9,[0x16c4248e01541,0x1c75248b10103,0xb0431a1580c4,0x1474896e1808f,0x205620c1201ab,0x1056103072da0,0x433a9af700c9,0x4351ccf481ae,0x1885c1c1224a0,0x1e3029a648447,0xea4896e78c80,0x2000b5687b086,0x6f124c053427],[0x41ee6b16a4a0e62906208021c2094,0x41ee321674b14d2906208021c2814,0x10a883dcd4b16a38022198134c408,0x41ee6b16a4a0e629062080228c448,0x1009531cb43db019446384120c488,0x41ee321674b14d29062080228c608,0x100983dcd4316a19446384120cc08]),
(0x528703e42030c106199c03c0600cde,[0xc521e0372900,0x862a8e3821c0,0xc521d43441c0],[]),
(0x468d64c4087c002304a98314dc01a9,[0x12b7214760804,0x169709843a00a,0x12b710e262808,0x6f50826481a7,0x205620c1201ab,0x1c959c881300a,0x184440054b8cb,0x142381e35a4ce,0x4753c034b9ab,0x205431a1580c4,0x184402054acce,0x1cb4a88c120a7,0x12e5a1472086c,0x1cb489843a0aa,0x1697288c12207,0x1c95914261c08,0x1c95b0ea20808,0x1cb49d881100a,0x16e4b04a41c04],[]),
(0x528703e42030c106198c3bc0000cde,[0xa621c0874183,0xc5221c780183],[]),
(0x468764c4093c002184e943847a00f8,[0x1e20b5471a406,0x417a4c33b40a,0x16e411272814c,0x85620d0701ab,0x1e20a4c353407,0x4179ccd48c0a,0xb040c8c6acc0,0x417992a19dcd,0x16c2214e80125,0x6d314100bd02,0x2278ce96a806,0x2278ce96a9c6,0x16e230ea28128,0x10c580b071069,0x417a9a638c09,0x4179c6d4990a,0x1e20b52732803,0x12a3856e1018f,0x417b547325c3],[0x8646b0b033d4b71d2102012c8740,0x866834ef72d8a2a50101013cc340]),
(0x3c61c8618c020c219064373980331e,[0xc543d8a10161,0xa63bdab10141,0x16d51483324ec,0x834adcd530e0,0x41440cf014ee,0xa67a0e00ac4a,0x836a4ee5020c,0x1e5304085a847],[]),
(0x4b0741e0900ec3c00e0030c8060cde,[0xc523a0342980,0x6433010729a5,0xa651c7001189,0x6433105829c0,0x64640c50394d],[0x41ee429804ada521cc31041e02095]),
(0x481f4f00840e33062a00303267fc00,[0x642a84f48560,0x4122caf00dae,0x2200da5731e4,0x109329c703070,0x835a84f004a8,0x8372ca1409ea],[]),
(0x48374f00810e0f01a88181828ddc20,[0x2272d2820145,0x8e5a1a608182,0x227a88b19500,0x8b2b80d0bcc2,0x20748ccc521a0,0x1278200c30dca,0x128329c783020,0x8e42d8611da1],[0x3e0e40cc04ac4c51da52041e424c1]),
(0x48674c60900ec3182800303866331e,[0xc53a84f00569,0x2233dcb381a5,0x223b4af0196c,0xab30940721e1,0x1044a9c303170,0x1c8490aa61963],[]),
(0x44a764e4083c00218468c3c476001e,[0x4a3bca1038c9,0x64431b0280cb,0x6461606701ab,0x168640a403869,0x572c4740544],[]),
(0x44a760e4083c00218468c3c676001e,[0x16c23a0828d20,0x18b23a0828123,0x223b5457b8c0,0x4a3840f724c5,0x83431b0700cb,0x4151ccf701a9],[]),
(0x44a744e4083c00218668c3c476001e,[0x184440a3038cb,0x83831a6580a8,0x223bcaa038c9,0x41515e6701a7,0x4753ca1039a9,0x836160872da0],[]),
(0xfc10c3b98219cc000e071830c61f8,[0x10730d690a802,0x16a794ec69804,0xe64056a1a582,0x16a79da061526,0x624840e3a206],[]),
(0xfc10c3b98079ccc00e070000c61f8,[0x6209dc962006,0x1eb534ec21805,0x14b794e02312d],[]),
(0x7e18661cc1c0e1e1800c0c0618cde,[0xe6291481a40d,0x1ea488cb61401,0x1497b0c709502,0x1076b8c461460,0xa63b5481a404,0x6d238c781500,0x12a5bc4130185,0x226412f0296e],[]),
(0x4c71ce0001c0fc1fb8fc73871c0000,[0x1283b4707040c,0xa623c435002b,0xc522c6f5040e,0xa623dcb10143,0x1093c1ac0b802,0x430c0cf39008],[]),
(0x33c10c3c98001d03ccf801830c61f8,[0x620a5474180e,0x12730d880b402,0xa47c18b535c0,0xa45c1af0314e,0xe640da913001,0x18d03d275a0c5,0x411a14649c8e,0x12830da70b002,0xc74346160949],[]),
(0xb00f0e018e18e31c00e073f7ff8000,[0x1093c1ae5300b,0xa620d6f12801,0xc4794625840a,0x43785ac281c4,0x14b81ca4499e8,0xa433e0b08142,0xa623d6a14001,0x620b4cf6100e],[]),
(0x71e1c78e3c1fc3f8fe7070e000000,[0x430a8e449808,0x12a42c8268c2c,0xc53b86179050,0x64104e6500a9,0x432040a2a506,0x43220e1498aa],[]),
(0x43c1f00006061cc3bf1f8000039df8,[0x430bd7042809,0x620ad2e8200a,0xe5311e96a00c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_12 : OK 16 L17 (d16_0_12.map (fun x => x.1)) := bat_ok (by decide) d16_0_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_13 : List (ℕ × List ℕ × List ℕ) := [
(0x83f1c00186061cc3bc1e0000039df8,[0x430b9704a808,0x620bd6a44009,0x620c12e5200b,0x10979861209c5,0x620bc095b90a],[]),
(0x3f8198033000e01c07007070e39df8,[0x12a3b4c85900c,0xc5229e849c0e,0xc55100e3a608,0x1074a9ac32c04,0xc42bd4782500,0x8531dca78128],[]),
(0x740726604c1332e0407300c6180cde,[0xe87104a58403,0x8b1a0d03940e,0x415350e79c0c,0x645a0d03940e,0x4a7058d381e8,0x6482ce8329c5,0x141139ec401a7,0x1c83a8640ac02,0xc5041af23123,0x41534e07212c,0x41539ac3bc08],[0x39907a9ab2a50311cc10101642a0c]),
(0x48c74c648411b131f000c63a60431e,[0x1673088e08c0f,0x4f099aa3940b,0x64720e662c09,0x227ada53a806,0x8e199885a407,0x83730eb49808,0x2279daa59406,0x4f098aa5b4e0,0x2732c4f728a3,0xeb3002f208a3,0x8372d0c32407,0x22515e769960,0x41329677b8ad],[]),
(0x430fb0c218061ccc3c1e0000039df8,[0x430ad2e5200c,0x856acf07180a,0x430bd6c4a808,0x411bd6c42a09,0x4370409521eb,0xad241cb32807,0x620b12f5a00a,0x221b94b43089,0x61139e95010b,0x231398b40149],[]),
(0x518798610c130e1e600f0f01860cde,[0x901994d2a40b,0xe8788cb61401,0x22639e8480ea,0x4c0a14e7a407,0x648352a281c6,0xa65c10f21c03,0x836c0c550169,0x416214e7a407,0x1497344c20403,0x1ca4b08d08c02,0xcb2bc9040c07],[]),
(0x518798610c33001e606f0f01860cde,[0x1e83ac4c28406,0x1a41a8d04940e,0xe87b0cb11401,0x41730e8481ea,0x2261d2e429af,0x12a6b84118184,0x83834a652c09,0x1070b0af71962,0xa65c10f21c03],[]),
(0x4b0741e49010cda1c98303cf80001e,[0xc57304b18404,0x415a4ce79408,0x901b4cc51407,0x1220a9c87ac07,0x414ad4f71c08,0x64330f0715a0,0x1097804b505cd,0x224a14f71c0b,0x204399a302985],[]),
(0x48674664c0130d81e18c030618331e,[0x415990e79c05,0x2041b50c51c09,0xe87304b18404,0x644b4f052180,0x2041a14963407,0x648314d42407,0x1620b9e641407,0x4b0b9e6400a7,0xa67ada012981,0x20322588500ed],[]),
(0x4999598400dc3067866c3c36183300,[0x104189670b9e0,0xd02b54c0a402,0x107791a21840b,0x1497308b30c05,0x416bcd039408,0xa68304d50409,0x14e4b08b28c06,0x149700a623203],[]),
(0x92c184010788550f6c080980cf5409,[0x6a7848500a09,0x827a86502e06,0x825c0a36bd40,0xa37ac820aa00,0xa3241eb0082a,0x20b2a04408da0,0x1277182a601ed,0x821c00b2bdaa],[]),
(0x92c184090788790f6c081980cf5409,[0x447a96500e06,0x2051902b1010a,0xc773149401ed,0x1ac405c70192b,0x627a8a44ae00,0x855c06243d40,0x1cd4058701930,0x187325ae0202f,0x1ae6040849a07,0x1c7618094054d,0x1ac7200132567,0x187724060a1ed,0xe64818d5390f,0x821a80f2acd0,0x2055806241141,0x652400b53c22,0x851ac107a902,0x6223c0a5c125,0x1702848368808,0x442ad4f800c3,0xa32297078022,0xee604c94014d,0x18d398284816e],[]),
(0x92c1848103c83d07ec0908c067cf00,[0x417a86402e09,0x645c1e200548,0x1c73250c534a0,0x10d6396530207,0x4182c64029e5,0x8353e0100966,0x1cd2a187024d0,0xec3250d7b8a0,0xe93018d538af,0x222400b1bcaa,0x831280f82cc1,0x2222c101a8af,0x6413c0a5c0c1,0x1ac3a0253256e,0x8312d4f800c1,0x2222970180af,0x18e3a50628da1,0x1ae3946849a0c,0x1ac720253a566],[0x41ee6b16a4a0e62906208022c1045]),
(0x9219848118c98d31e1890e0066431e,[0xe20bcab54006,0x413a8b032c0f,0x470c0ca2bc0b,0x83639e94014d,0x20b2a047684c0,0x8373149401ed,0x223c1ea2992b,0xf03090b080aa,0x413bcab54006,0x4153ce604169,0xeb099b01150f,0x470a8b032c0f,0x413ad4f81925,0x41395ea59930,0x18d7146801169,0x644818d5390f],[0x41ee6b16a4a0e62906208023c9405]),
(0xc130e004118c01a344a98314dc01a9,[0x2033844a024cd,0xae220cf6002b,0xe3504507a5a0,0x1852190e6ac20,0xe248d70781aa,0x20350806485a7,0x1c82140f6242b,0x1057048c02daf],[]),
(0xc130e004118c01a304a91384dc01a9,[0x142798e302604,0x67484507a9a0,0x703880d484ca,0xe9541e358820,0x70100e96a826,0xc68568811c6],[]),
(0xc130e004118c05a344c98384d881a9,[0x14f48dc1380c2,0x701192a01c2d,0x857190c02daf,0x6a8192209de0,0x10b238e063525,0x1c8584854b1e0,0x433c1ea6a4c0,0x10b6040e2912d],[0x41ee6b16a4a0e6290620802300415]),
(0xc130e004118c05a344c98384bc01a9,[0x1ea0992371c40,0x628192a69de0,0x12713c6a04028,0xe9804435a9e0,0xe953c020c103,0xe21a5a05410f],[0x3e09518a419c207204c6ac02c4225]),
(0xd0c08c0500c833062a0130f3e7fc00,[0x222157078da0,0x83141eb00545,0x225c0646bca0,0x830be0b70945,0x222140f1ad90,0x109335403ba0c,0x1c7600c82a54f,0x411c1855bda4,0x8313e0b08145],[0x41ee6906162d050292239823000c5]),
(0xd0188e0500c8c318381030c679b31e,[0x224b4b061960,0x8353d0e59d80,0xa6141eb48540,0x107239ac00d2a,0x2282ca66a5e0,0x64639077b540,0xa6789c00a92b,0xe8239ac50123,0x643a98b735e8,0xc582c41025ea,0x107235cc50123,0xc5582025052f,0xe86a48c80dc0],[0x41ee6b16a4a0e6290620802340055,0x41ee6b16a4a0e6290620802380455,0x39b07ad89518a8388241802380855,0x314b4c1cf68824198a83802382055,0x2d2c53a0d790620a0e62802388055]),
(0xd0188e0500c8c2985810c03679b31e,[0xe8639a30112a,0x644b5075b980,0x417a9660160c,0xa682c224a9e0,0xa67a96270600,0x225c1e569940,0x1076a483831c0,0x837312801daf,0x411aced2b20f,0x6429de172d89,0x6772488331a5,0xe809583835ca,0x4132970781a5,0x222ad4f30190],[0x41ee6b16a4a0e6290620802400055]),
(0xc130e004c00119a344a98314dc01a9,[0x6f3a9c1480c2,0x18569026581c8,0x1c523d8832c20,0x474bd63041ca,0x1ac01964820a1,0x1604c08d12187,0x143384507a4c0,0xac435c1580c4,0x1ee30823014e4],[]),
(0xc130e004c04119a344a98384dc01a9,[0x1270be0302848,0x1278082a00deb,0x141818e36a5e0,0x6f1192a01c2e],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_13 : OK 16 L17 (d16_0_13.map (fun x => x.1)) := bat_ok (by decide) d16_0_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_14 : List (ℕ × List ℕ × List ℕ) := [
(0xc106e004c101618a470832371380f8,[0x416a0c3581ec,0x1025b861035ec,0x4143d8e02cc3,0x857992a01e0e,0x2262ccd70068,0x150018e41a4ad,0x168634e013921],[0x41ee6b16a4a0e6290620802440415]),
(0xc106e004c10161aa470832369180f8,[0xaa23e0648067,0x14538c907a4c0,0x14938c10291af,0x12728c107916a,0x226990c02dc3,0x85798ea0260e],[0x3e09521641b8a23358101c0304234]),
(0xc106e004c10161aa468832371180f8,[0x20a1992501c8d,0xaf218ea0246e,0x1272414503c6b,0x1271bcaa44080],[]),
(0xc118e004c4018d91ce08c4cc6030de,[0xc279c2a0260e,0x41824e6029eb,0x1464be05080e2,0x183239a801567,0x460a5cf81c0a],[]),
(0xc106e0044c08303e660434cf800cde,[0x4173d883ad20,0x10263921035eb,0xc58246a691e0,0x415a0ee601ed,0x8331c107a965,0x6431d4f801c5],[0x41ee6ad851840a490e24182440815]),
(0x8cc1c08183043c47a0683e0207f0c0,[0x644bc410410a,0x6413c080c169,0x224c1e400d0e,0x167535e62810c,0x18d2b967828c0,0x1a762dc62810a,0x222251000dcf,0x2222130181cf,0xc75a18d029cf,0xed32c286386a,0x830a56f12150],[]),
(0x8cc1c0098604784f20c86e002f5409,[0x854bc620410a,0x704b88209500,0xeb535e660101,0x1a762dc650101,0x8513c091c148,0xa443e030092b,0x622a510791c0,0x16653da703104,0xa41a56f82142,0x62240092bdc8,0x18d0b967828c0,0xe65a18d029cf,0xa3824820a1e0,0xed6396602901],[0x2d80718ed7c10908c445140346086]),
(0xc046e08470083166780231c47830de,[0x224bd863b5c0,0x832b90a041eb,0xc2625c102ded,0x8a415e301dd0,0x4163926035eb,0x8343caa3c1c0,0x8353a050216f,0x41625c63aded,0xe88248a68de0,0x46625c00aded,0x10a380644c0af,0x64415ea59dd0,0x64415ea81dcd,0xc20a56c039af,0xcc6ac22025c5,0x18b680c2805c5],[0x41ee6b16a4a0e6290620802500885,0x41ee6b16a4a0e62906208025810a5,0x35cf820e62b16a488241802588a05]),
(0xc106e2044c08311e660c04c7818cde,[0x22639285b5e0,0xa6241ea38d20,0x224bd88535c0,0x188135cb004e9,0x83380a6741eb,0xc51a9b079d24,0x64500a67c0ee,0x1011256c039af,0xa6241ea38123,0x18b6a007141c1,0x22625c86ade0,0x22625c882ded,0x1885b467138a1,0x4863921035eb,0x22629095b5ee,0x18d0c10b288e9],[0x2920191cc7adb0098483941580495,0x41ee6b16a4a0e6290620802480815,0x41ee6b16a4a0e62906208024c0a15,0x41ee6b16a4a0e1018a418825c8a05]),
(0xc4c0e08423040c8791e8fe0207f0c0,[0xec698ab029c8,0x14b2b8ec4b4c0,0x64140090bca8,0x22201e848cd0,0x227a08302606,0x8382502285e0,0x64489b079501,0x83440416bd25,0x14b6140e3992d,0x1875180d5950e,0x1875b4062b90a,0x14b3b8053352c,0x18b2b5ca01cd0,0x1477198b795a0],[0x41ee6b16a4a0e6290620802540445,0x41e62ad874254e690620802540a05]),
(0x8cc1c02180c46cc1a31804430ddc20,[0x2280c8502548,0x2228d3051100,0xc75b40853dcc,0x2223e0950105],[]),
(0xc4068e050c203301b81300c79e0cde,[0x837b0a672e00,0xa682d8400ded,0xe872541609a0,0x226a92801dcb,0x6433c0c5c1c5,0x224280d72567,0xe81240e6a981,0x6432c0f2b150,0x1071340953a01,0xa62020b60daf],[0x41ee6b16a4a0e6290620802600055]),
(0xc430e00c380418b31cce69802c45a9,[0xc243e0720d20,0x674c0c203d01,0x1856916a005c8,0x16a0b9ac49480,0x16c5040d71205,0x1456100e585ed,0x18b2b40153a04,0xaa5b8040b5ec,0x4333c093c1c8,0xe61c0084bda2,0x624bce674100,0xe6441e368920,0x463810f80c89,0x623a40f321d0,0x18b69401241ca,0xaa7102b7b1a0,0xc21bc083c089,0x673400913c28],[0x41ee6b16a4a0e6290620802640434,0x212e6b0aa7c0c7584432002640452,0x3e012154b4a046634677002640a24,0x21212158b83cc2538e36802640a42]),
(0xc418e08438040cb19c6d39c006701e,[0x223a12603e05,0xc7120107a5a1,0x8c1b5ca42c05,0x224bcc774100,0x836954b401cc,0x8c1a90d7140b,0x8c1b5cb40145],[]),
(0x8c31c001e007189288c261863c01a9,[0xe9784430220a,0xe240d90781c9,0x203498e20a1c0,0x165235e66002a,0x62498f07a1c0,0x856994b731e0,0x1233844f020d0],[]),
(0x8c31c00066071892b8b260041c01a9,[0x1e9120c4380a3,0x1090bce32c040,0x690a0d03804f,0x107141e30242c,0xe81840f48950],[]),
(0x8c31c0006607149338d260041c05a9,[0xe88044900dec,0xe348450021cf,0x1074802f80d42,0x2031390702426,0x16a614016b9e4,0x1652280f6982c,0x1237882722206,0x2020190971c6d],[]),
(0x8c31c0006605149338d260043c01a9,[0x12f120c4380a3,0x14b61401239ed,0x701392732020,0xa443d8a03569,0x4919ccf41010,0x7048806385c8],[]),
(0x8c07c001e005509c0a838034f180f8,[0x12f22ce801546,0x12f3a88801563,0x20548c87021c6,0xa43a5d0780c8,0xe8198369c44],[0x820218a71ad8d7a50a8381c84035,0x41ee499ac5a90720c410140484134]),
(0x8c07c02060c7609c329380041380f8,[0x225bd8a33500,0xa9818e4021e3,0x125441e401cc3,0x4168c0662d2a],[]),
(0x8c07c02060c7609c3a9340041180f8,[0x1283bc602c044,0xb049cc3401c4,0x416ac0650dec,0x225b40653c6c,0xf02a0034b984],[]),
(0x8c31c021e0070c91886231871c10e6,[0x1ac1b96582880,0x10979d6a08062,0xa45998d029cf,0x6a62ce868125,0x417990921e00,0x2249cd0781c8,0x1074847078182,0x413a5d0400cf,0xad62dc4500c3,0x1283bc6014161,0x856994b731e0,0x10748c300098a,0xa45998d7a9c1,0x362a075b925,0x1074806a13d90,0x14b2b1e01910d,0x1ac59603521c4],[0x41ee6b16a4a0e6290620802700889,0x41ee6b16a4a0e6290620802740891,0x41ee6b16a4a0e62906208027808c9,0x41ee6b16a4a0e62906208027c0a49,0x41ee6b16a4a0e6290620802800a51,0x41ee6b16a4a0e6290620802840a89,0x41ee6b16a4a0e6290620802880a91,0x41ee6b16a4a0e62906208028c0c89,0x41ee6b16a4a0e6290620802941289,0x41ee6b16a4a0e6290620802981481,0x41ee6b16a4a0e62906208029c1489,0x41ee6b16a4a0e6290620802a01581,0x41ee6b16a4a0e6290620802a41889,0x41ee6b16a4a0e6290620802a81c81,0x39a22206a494c75be010300489424])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_14 : OK 16 L17 (d16_0_14.map (fun x => x.1)) := bat_ok (by decide) d16_0_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_15 : List (ℕ × List ℕ × List ℕ) := [
(0x8c07c021e007609c0b0380347190e6,[0x683a58a28170,0x12879d6a28064,0xb02392732060,0x2071b90562480,0xe5410707a5c0,0x415b40663dca,0x10728de961150,0x125441e401cc3,0x85498f0021cf,0x1283bc6504164,0x18d039621a830,0x11198d229cf,0xb0380891a0ce,0x10349d6a83d85,0x416994b231ee,0x14b600221b5e8,0x41035eb628ce],[0x2d27315ea20d82435c104025c0534,0x41ee6b16a4a0e62906208026c08c9,0x41ee6b16a4a0e6290610082901514,0x41ee6b16a4a0e6290620802ac4251,0x1026128e942d8d2c1cf00c2208089,0x1026128e942d8d2c1cf00c21880c9,0x41ee6b16a4a0e6290620802b08889]),
(0x8c31c009e007189308c261871881a9,[0x203498e20a1c0,0xab5102d7b0c0,0xe84c1401bd82,0x2d6160e580ca,0x433a5d0780c8,0xa4581ac7a9c6,0x1a56048e500cb,0x2b5152f6a0cc,0x14b61404435e1,0x1283c14303c22,0x16a03d84434a9],[0x41ee6b16a4a0e6290620802680135,0x39871050a20ca05bd268340449421]),
(0x8c29c00066070c91b87230441c10f8,[0x145221ac7ac60,0x14b1958d7b880,0x47404107a5c3,0x228390732460,0xa40194b4b1af],[0x31a04a0e6808815bdc51a815c4095]),
(0x8c31c009e007189308c261863c01a9,[0x14b61504081ed,0xab2194d0302f,0x433c1e9020ce,0x1a50adc66008a,0x1233c1e20a0c0,0x10938d4f10170,0xe94414313c20,0x1a563961028c4,0x70118e90202e,0x1c18340c19ca6],[0x3960118281b0e54bc8d82805c9421]),
(0x8c29c00066070c91b87230449c00f8,[0x16a195ac7b880,0x4181cce48068,0x14c6806e2ace4,0x1ab180aa3308e,0x165235e66006a,0x1e52016a32069,0x14b610606b9e5,0x413a5d0400cf],[0x14030ac4821d26639aa83c2440815,0x358039928188817ad458381544035]),
(0x8c31c009e007189308c261171c05a9,[0x16453da5030c9,0x20740443625c0,0x49798e302204,0x1ac0b96582880,0xa45998d029cf,0x1a562dc4500c1,0x1e940d603a8c2,0xf01a1c148182,0x181501a53adc8,0x4349cd0781c8,0x1074c14013d83,0x14b61500685e4,0x14b6110068525,0x16a61105685e0,0x1074c14313c20,0xab6a8c4081ec,0xa46994b731e0,0x62818e9721e0,0x62498f0021cf,0xe24a08a83d83,0x433c1e9720c0,0x1ab6208a09530],[0x41ee6b16a4a0e6290620802b4094a,0x41ee6b16a4a0e6290620802b80a52,0x1026124e86296e1c0ad7802b81584,0x1026128e942d8d78e050382244015,0x1026128e942d8d78e050382184035,0x41ee6b16a4a0e6214430042684055,0x14061a4e86296e1408d7842684415,0xc0d2a18b524e6811e20b82186015,0xc0a0b569639f0118872a01286025,0x18b03b1ee6a56a20c410201286031,0x3e0731483428204b9626b0044604a,0x41ee68d6a4a0e6280226102788908,0x41ee6b16a4a0e6290620802c4890a,0x41ee68d6a4a0e6280226102708948,0x186124e81a96e0c0ad7902708d08,0x39a01202a28c875bd268300449421,0x1026124e86296e1c0ad7802c49908,0x1026124e86296e1c0ad7802b49d00]),
(0x8c31c009e007189308c251871c01a9,[0xe84c1421bc01,0x2070b9030244c,0x70118e972020,0x10748d4f08810,0x1223be03020ca,0x1093c1421bc01,0x1652198d0282f,0x85035eb628ce],[]),
(0x8c29c00066071c91b87230041c10f8,[0x1223be01020c3,0x228390702466,0x16a28dac791c0,0x1223c1e100cc8,0x16a60c85735e0,0x1455806c7b504],[]),
(0x8c31c009e007189308a261871c05a9,[0xe80a869641e0,0x1e912ce830d40,0x43818e9721e0,0x1283be0350440,0xe84c14113d83,0x278312800d4e,0x855998d7a9c0,0x1a56100e504cb,0xa46994b731e0,0x12340810784c7,0x1071a40f08950,0x8b03d8a334a2,0x62498f0021cf,0xf01a1c110189,0x1e942c6251cc0,0x1ac039640a8b0,0x12219ccf42c10,0xad030c40adca,0x8502dcd530cf],[0x14061a4e86296e809a40bc2680135,0x10661058a41ca05b5307b82ac0315,0x41ee6b16a4a0e6290620802bc08ca,0x41ee6b16a4a0e6290620802c01115,0x82622d8a3a12e2b4707802c0405c,0x41e06b02a29d06589241b82ac4254,0x102e11d285a98680da503c2686054,0x41ee6b16a4a0e6290620802c8888a,0x41ee6b16a4a0e6290620802d0908a,0x82622d8a3a12e2b4707802c89482,0x82622d8a3a12e2b4707802bc9580]),
(0x8c07c021e007609c0a8380747190f8,[0x4d62dc100cca,0x2072a1c348184,0x225998d7a9c0,0x1283914f80165,0xb02390732460,0x416396d028c3,0x1247990501e0b,0x20740c85625c0,0x416396d3a8c3,0x416ac06639ea,0xa4498f07a1c0,0x4d63961028c3,0x1074c14523c60,0x892a0c07c167,0x12f42ca451cc0,0x1072b92483d63],[0x154f3b00e1106d0c1664a01c40315,0x2ca041a071844a23dcc4b41881115,0x2d27315ea20d826a20103825c4017,0x39af314f05b0622214102425c9d00]),
(0x8439c001e0070c918a6231c596401e,[0x835998d7a9c0,0x223be092a0c0,0xe2440a103dc9,0x1a462dc3014ca,0x2249cd0401cf,0x10f3a40a11561,0x413c1e80152e],[]),
(0x8c39c001e0034c91886231c596401e,[0x47440a103dc9,0x413be092a0c0,0x164535e3014cc,0x2249cd0781c8,0x8b535e0614c3,0x6462dcd500c5],[]),
(0xd0309c0498101b3033006668ac45a9,[0x1844144e681e9,0x1a8224ca2820c,0xa96102d70148,0x16313e0771820,0x167341e350820,0x884b80c53445,0xac70489021af,0x14d4c088094c0,0xeb1983078142,0x4301dcf33170,0xf030d401342b,0x882a80d730c9,0x1671c00133d42],[0x41ee6b16a4a0e6290620802cc1845,0x254b63dd020d07104c50340342311,0x35807a86b39a024a0a40b815c5841,0x31ab53c604a0a439a020b815c9805]),
(0xd0309c0498101b3022206668ac45a9,[0x8c4144e481ed,0xac70489021af,0x1aa4c088014c1,0x1a8224ca60205,0x1854902e681e8,0x1256202d2014e,0x1256848c521c0,0x4f1ad8e38086,0xe658950181af,0x162199cf38090,0xd03adaa10103,0xcb11d101814f,0x16230c8f381d0],[]),
(0xd0309c0498101b20b3006668ac45a9,[0x1844144e681e9,0x1637844701a0e,0x14d4c088014c1,0x1a8224ca60205,0x1e312c0e3b026,0x167804c3009ea,0x1254014d6102e,0x1a92a02a2020c,0xeb198301014f,0x4332d8f801c7,0x18e221e228069,0x125429c02302d],[0x31ab03a0a4a0a4398620bc15c1864,0x31a05ba0f4a062398a40a81545860,0x41ee5006d4a0e6291620b02cc9824]),
(0xc2c0700407b800b003c91980cf5409,[0x1a37844549200,0x1a580483009e8,0x70231a50082a,0x1ed2186201528],[]),
(0xc700838103e03fc00e00f0f1e7bfc0,[0x12e3a00a299ed,0xc75340572608,0x12a6a0a65b8e0,0x1c531d4d62120,0x14d7200931d65,0x1493a00d2996e,0xc76940e42989,0x1093380a69de5,0xa76992a83900,0x1c9428ed798a0],[0x41ee6b167328a4188204a02d400f1,0x41ee6b16a315241882041c2d801b1,0x3e0d72d8520ce6508204a02d40391,0x41ee6b1662a9241882041c2dc10b1,0x316d741ea31483488203a02dc1191,0x316d741e62a9241882041c2dc20b1,0x41ee6b16a31483488203a02dc2191,0x3e0d72d8520d47308204242d43031,0x41ee6b1662a883488203a02d83091,0x41ee6b16a398a4188204242d43181]),
(0xd0069064e011438801e600f3e7fc00,[0x441b4a163940,0x41235c30158a,0xe642d8f481d0,0x167794c90220e,0x10932db078147,0x646860a100ac,0x2260dee200ad],[0x41ee6b16a31c43025052042cc0155])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_15 : OK 16 L17 (d16_0_15.map (fun x => x.1)) := bat_ok (by decide) d16_0_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_16 : List (ℕ × List ℕ × List ℕ) := [
(0xd0189184e01103a0078033cf818cde,[0x83395ee50186,0xc5239a33a980,0x415a1cf80189,0xc3235c551d80,0xc42b14371da0,0x10982c22035ea],[0x358a7020b10de73250520415c1115]),
(0x9e000787300cc00781e0f0f1e7bfc0,[0x14c4240b399e5,0xe82996c82920,0x1264140a5b1c7,0x18952ce57a0c0,0xc92a8e80316e,0xe862d250194d,0x145624063adc8,0xca424053b1cb,0xc561c084ae0a,0xc8494075aa0c,0xe852c0c299a9,0x14c42c0929de6],[0x3168398aa6b9241882083c2dc0171,0x41e7418aa7106d4882062c2d801d1,0x1d10798a41a9cd4882062c2d80351,0x41ee6a928398a41882062c2e003c1,0x41e83a9c62b5241882062c2d80471,0x3167429a62906e4882083c2dc04d1,0x20f07a9cd498a41882062c2d80531,0x41ee6b16a4a0e62882020c30c0551,0x20f07b949698a4188205b02d805c1,0x1d0c5a9a4198ae4882083c2dc0711,0x41e83b9462a5a4188205b02d80741,0x41ee6a928398a4188205b02e00c31,0x1d10798a41b949688205b02d80c51,0x41e7418ae51069688205b02d80d11,0x1d0b6106a6b9262882083c2dc0d41]),
(0xe060660380ec0006218f0031e7bfc0,[0xc83b5850256e,0xc5425ae61de0,0x4a091901ac0f,0xa64380d4ade7,0x2282883601eb],[]),
(0xf800198023c331c1d800c4c601bfc0,[0x102091501a40f,0xa651dae82580,0x4140d302296f,0x4182064501e9,0xce6a9854ace0,0xce6b1455a4e0],[]),
(0xb019118063050fc00f84330e000cde,[0x836a9e828126,0xa66b88c50ce0,0x833bccc015a9,0xc53b88c00db0,0x642b4ec519e8,0x225bdc044189,0x1095bd4014081,0x6431dac281ea],[0x41ee290614240d62d423982680155,0x39a03c04f304aa2206c5a42588055,0x39875bd3031481029031340508074,0x3e025b4ce515282306101c25c8154]),
(0x9861980023c331c1d800c4c601bfc0,[0x41411507a403,0x12d505c581962,0x4144149201a3,0xa661dae02d4f,0x1c66b145024eb,0x1aa4c0ce11401,0x16d481c611581],[]),
(0xb301118063013f062e043038603fc0,[0x835bd4808122,0x8313c070c12b,0x2222cf000dcf,0xc56b92c020ea,0x1a84a9e02b166,0x6409d0f12d30,0x2258dd0780e4,0x612412713cab,0x8379c4102e09,0x8313c0b3c101],[]),
(0xb301106078014f302381303266701e,[0x10a6a566200e3,0x22794c762e00,0x10a4b4e618164,0x835390d82580,0x1091b4e6629e4,0xcb09da813d50,0x4139570019cf,0x836b92c020aa,0xeb341e10204a,0xc75a02f50920,0x10d490c063d43,0x128681e6228ec,0x1286bd4600cec],[0x41ee6b16a4a0e6290620802e400a5,0x41ee6b16a4a0e6290620802e800c5,0x41ee6b16a4a0e6290620802ec0125,0x31453c12f599a8708241802ec0485,0x41ee6b16a4a0e6290620802f004c5,0x41ee6b16a4a0e6290620802f40c85,0x31453c12f599a8708241802e81025,0x31453c12f599a8708241802f01125,0x31453c12f599a8708241802f48125]),
(0xb0191c001b014f302381363a60401e,[0x6463d0d2a4c0,0x10a4b60e18164,0x10d5388900d8b,0xc75bd4014081,0x1a84a80e23163,0x4139570019cf,0x6401daa7a4c5,0x836bd2c020a6,0x83430cd4a9e0],[0x41ee6b16a4a0e6290620802f800a5,0x41ee6b16a4a0e6290620802fc10a5,0x41ee6b16a4a0e62906208030080a5]),
(0xb0c11c001b007f062a0130f3e1cc00,[0x6413c055c0e1,0x2222cb078dc0,0x222b87061160,0x642bc223c160,0x1484b8cd01d70,0x640acef114d0,0x64094cf82ce2,0x830957078142,0xe66a9e04b088],[0x41ee6b16a4a0e6290620803081105]),
(0xb18138003c00ee180163b271638120,[0x18d40d2a01dcf,0xc5240e013d61,0x12a5b90d01d90,0x1a850cec5a5e0,0x1aa4b16801c6e,0x18d50ce8725e0,0xc5200ef80502],[0x41ee6b16a4a0e6290620803040291,0x41ee6b16a4a0e6290620803101111]),
(0xb18138003300be0e0462f3c47800c0,[0x413306f710e0,0x837944640600,0x1495b90d81d80,0x41218ef80183,0x1aa42d8901dc5,0x14d4a1c05b0a7,0x83304b01016f,0x1a83814b624af],[0x41ee6b16a4a0e6290620803140245,0x41ee6b16a4a0e6290620803180345,0x41ee2906d62d420250139827c0545,0x41ee6b16a4a0e62906208031c1145,0x41ee6b1441a50201cc15942f41445,0xc8013e07485057358b5182a48245]),
(0xb019380033024e60046e393008701e,[0x64534ac481eb,0x646ade74810a,0x41418b0381cf,0x834b0ed02dea],[0x41ee6b16a498a1020e220c3100145,0x41ee6b14849061018e22ac3080905]),
(0xd0188e048c100f18381030c679b31e,[0xe8235cc1812a,0xa6141eb08149,0xe8235cc50d20,0xa6141eb00549,0x22799805b925,0x647216063d47,0x2232d202c1cf,0x64431403b5ee,0xc50c1eb4894d,0xe81b5cc51130,0xa65c06a13da1,0xe86102e1a56d,0x10d3a98380089],[0x41ee6b16a4a0e6290620803200055,0x41ee6b16a4a0e6290620803240455,0x35cf82d89518a8388241803240855,0x41ee6b16a49cc520c410203285830,0x35cf82d895148730403120328a4c0]),
(0xb0891c0018d06f01bc0181b2ec5020,[0x2281964515e0,0x16208c85541e0,0xed331490206f,0x412196f814e0],[]),
(0xb0391c001b118f303181363a60401e,[0x836a1ec4940a,0x413c0ab33dc0,0x1285388d00d90,0x1a4195497a00c,0x1a41a1ec51409,0xc75bd400c082,0x4b3840583dc6,0x22580ef714d0,0x2b118b07b8e0,0x836b1487a405],[]),
(0xd0189384e0100fa0078033ce060cde,[0x1a6290ea1c00c,0x415b90f02587,0x417b92b620e0,0xc5690ea64003,0x646b0082a9e6,0xa66b0e01c1c4,0x1aa2a0f021923,0x12b800223a1ea,0xc5201aa70e0c],[]),
(0xa331700078019c0f8ce67070ec6000,[0x620b8f021805,0x856ad2873c0a,0x430bce62c004],[]),
(0xd0181e048c140f801980330679b31e,[0x10322587035ca,0xe823123029cd,0x4132d8f015d0,0xc513e0062da1,0x10768e0a60124,0xc51400b63d41,0x103229c70312d,0xe868e0a2152c],[0x31a05ba0f5250311cc52041540855]),
(0xd300938493100f062e0030f9e03fc0,[0x2041a84b3840d,0x83809a70a80b,0x1262a9c83b00d,0xa64314d024ee,0xa63b5898390a,0xa66a60762808,0x648284b3840d],[]),
(0xd0189e04cc100f18380030c679b31e,[0xd02a84b4840d,0x10d3a48c80c0a,0xe86b20922803,0xc582daa0a402,0xc5809a90a80b,0x1076920a1a40c,0x1072314d00d2e,0xa612d300054f,0x1a75248880d85,0xa6825626802a],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_16 : OK 16 L17 (d16_0_16.map (fun x => x.1)) := bat_ok (by decide) d16_0_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_17 : List (ℕ × List ℕ × List ℕ) := [
(0xb0310701861c1ac00c0e0510c315a9,[0x6a5844f82580,0x14248c8f58190,0xac6902f30147,0x1ea5844302585,0x18d38485019ee,0xe04388681581,0x49582037a9c4],[]),
(0x8780e063f00c0c1986630301e7b300,[0x648398d0ac02,0x16c1b52782904,0x12a600e81ade4,0x4173c6929146,0x702344e604ab,0x4173c8030d45,0x18b225a054103,0x640c14b72582,0x22838a6201e3,0x14903d680b0e2],[0x15e48250d61cc31040b538070ec00]),
(0xb0310701861c0ec00c0c4540619cf8,[0x4178d4b62600,0x12b5408013d01,0xe8338ad01070,0xa43354c381e8,0x1ac28cc7791c0,0x2253e0b0246c,0x1076980e20e05,0x14b4808f804a2,0x853300d521e7,0x227a46e5b20a],[]),
(0xb0310701861c1ac0082e0780c315a9,[0x1437856960a00,0x4a58c8f48190,0xc7438ad81180,0xa43018d41deb,0x14f1312302c24,0xed331050102e,0x1ac284c7011cf,0xad3848c019e8,0x69141ea02c2e,0xed315c82002c],[0x3e074b9485b4c520c4103003c6805,0x2dc7441896bcc5104830280587801]),
(0xb0310701861c1ac08c0e0780c315a9,[0x16a13e0900c24,0xc7438ad81180,0x6a7882b0260c,0x12358830029cf,0x16a1bc020c089,0x1a729828601c4,0x14f12d84480a3,0xed338a861020,0x1300b9433ac48,0x12b5041078903,0x8569dec30148,0x16a0bd2304045,0x12312dd05002f,0x6a588af48590,0x1300b96302848,0xed338ac41020],[0x41ee6b16a4a0e62906208032c0a45,0x358042861225c63ac4f81402c6105]),
(0xb0c10419981c62c2006836330c50e6,[0x16a1bca904087,0x1301b94502c88,0x16a4bc041c0c5,0xed321e013061,0x22699cc38088,0xa958c907a9c0,0x16a48ccf290f0,0x14f22d86480e5,0x169540e32bd04,0x1255400323dcb,0x223348c401c7,0x163481ea814e8,0x414348e3c186,0x226b8cc01c88],[0x31a242465228ee341e102c0306118]),
(0xb007070180dc62c20c0c46330c50f8,[0x413354c381e8,0x2243563301e7,0x1a7338280086c,0x416a1e33b166,0xa4541805bdc9,0x4168cc77b100,0xe64384d80580,0x4d3802c199e8,0x68386096b962,0x1071b84d004d0,0x2238d8d599e8,0x1205911050dcf,0xa45020962dcf],[0x41ee6b16a4a0c710c0520432c0055,0x41ee6b16a4a0e6290620803301055,0x2560228251310e819a33bc2388055]),
(0xb0190701831c0ec80c0d06c061c0de,[0x6d214c77b100,0x1072b88d80cc0,0x833354c401e7,0xed4180e21583,0x832bced5a180,0x22525805bdd0,0x833958d419eb,0x224814f82d8e,0x1a730064620ae,0x958910515cf,0x643b0ad321ea,0x836ace62b10f,0x643958d419e0],[0x41ee6b16a4a0e61844401433000a5,0x41ee28128131a122d433982c402a5,0x41ee29109185ac02d423982b404a5,0x41ee6b16a4a0c7010a308832c10a5,0x2560228251310d70ce683c3248065,0x1d401246522d0d7058683c24c80a5,0x1d42224b032d0d70d8103c25c82a4]),
(0xb0310701861c1ac08c0c1780c315a9,[0x1843144a681e7,0x14f590622a580,0x698054b009ee,0xed438a609180,0x1421ad8f80089,0xa4699ec40147,0x16980443429e0,0x853354c381e8,0x4a58c8f80189,0x695c00153dc2,0x1a7338a861020,0xc74388d01590,0x1ea12d84180a9,0xa4600c77b50a,0x4a5bc034c184,0x122829061b88b,0xa43300d521e7,0xe542cc483541],[0x41ee6b16a4a0e629062080334014a,0x41ee6b16a4a0e6290620803380348,0x21811bcc43c12b129a57003340350,0x41ee2912838dac5a84101828403a8,0x41ee2912838dac52c4101828c03b0,0x41ee2912838d8d5a84101829403c8,0x41ee2912838d8d52c4101829c03d0,0x41ee6b16a4a0e62906208033c0654,0x21811bcc43c12b129a570033c112a,0x31453c1a823c4159923038300118a,0x3e074b9485b4c520c410300386805,0x35c0140a333d6a0a1243b00387801,0xc8013dab640e90a0aa71829c814a,0x3e004a8261308d1a0eb2b83008254,0xc8013daa640e90a0ab7182948348,0xc8013d8b6c0e90a0aa71828c844a,0xc8013d8a6c0e90a0ab7182848648]),
(0xb0c10039981c524c00683e308c50f8,[0x165541e41a500,0x41638cd19d00,0xe663c4d50500,0xcd43c4720580,0x14958de029190,0xab540c44bd03,0xb04b9641a900,0x855a130029cf,0x4141dc36c186,0x125510707adc0,0xb02396902868,0xe643c2d0098b,0x223b10d199c0],[0x14061414c6bd07590234b826804d1,0x34015bd042c0464a9833b82cc80a9]),
(0xcf00c0c618001c038ce671f3ec6000,[0x43094f02180e,0x16a4b5c043cac,0x411bc8e31547,0x620b8ef29804,0x1ac480c75a20a,0x430c1c530087,0x620c1e721805,0x14b4b980434af,0x411c1e7200c5],[]),
(0xb0230701861c1ac00c0e0780c315a9,[0x1427912b00e0c,0x1ac38485019ee,0x14f5844302585,0x1425906f02590,0xad2310779820,0xc723608281cc,0xac684870194f],[]),
(0xb0290701861c0ec00c0c4780619cf8,[0x221b96903e0c,0x495c06153dc0,0x1a521dec40066,0xc72218d815c0,0x4958e017a9c0,0x227a40a5b203],[]),
(0xb0290701861c0e418c0c4f80019cf8,[0x4b4c06153d00,0x1a52310779860,0xed3310571060,0xed4186e20185,0x2b141e900d48,0x1220ac107b943,0x856b1075180f,0x8629d404320d],[]),
(0xa0670e030c383061b80f30f1863300,[0x262a1623bc0d,0x10d3b8c909402,0x1073242d289c0,0x645b04f50410,0x1641be0a0b002],[]),
(0xa0230701861c1ac08c0e0780c315a9,[0x18621c50281cd,0xed4388609580,0x1421b1707a480,0x14258c904818f,0xe62360c281c8,0xad200e87982c,0x123582020a9cf,0x501b16a72480],[]),
(0xbc01046198054071a06838c20670de,[0xc23a1e1825a0,0xef498aa10161,0x642b96c829a0,0x41438f00192d,0x2233e076a120,0x413212d3bdd0,0x263bd02541a9,0x413a1e6025b0,0x223a130301cf],[0x3e07724c55914868c410300507003]),
(0xbc0107018604544f20c86e002f5409,[0x6980485009ee,0x622a510201cf,0x14b63ccd09c80,0xcd3a14b0308e,0x65141e920028,0x504388301526,0x1e54902a18162,0x6222510795c0,0xc505a7499cf,0x65224107a022,0xe60310e5c1aa,0x1251882f22810,0x501a124714c0,0x442a51078cca,0xc86b88702e02,0x12328450791c0,0x85141e940d46,0x16a7818d290e1],[0x41ee6b16a4a0e6290620803408328]),
(0xb0390701831c0e418a0e0ec201cc1e,[0x122540a103dcb,0x836b106280ef,0x83695077980c,0x1ea2a48c08c02,0x64634e62810f,0x14f2848313169,0x225a510781ca,0x836950779a0c,0x1ac214c778dc0],[]),
(0xa0390701831c0ec80c0d06c061cc1e,[0x643354c401e7,0x833958d019e8,0x1225c0a153dc0,0x1a41b107794c0,0x228316a725e0],[]),
(0xa0990581831c0ee0060c03c0780cde,[0x8343567281e6,0x833354c281e8,0xa66b00e1a204,0x495c0e00bdca,0x833354c415e0],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_17 : OK 16 L17 (d16_0_17.map (fun x => x.1)) := bat_ok (by decide) d16_0_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_18 : List (ℕ × List ℕ × List ℕ) := [
(0xbc010701860478cc20d81600cf5409,[0xa313e0951020,0x1ab61c0153d06,0xa9241e340820,0x123141e571020,0x1a73218b72820,0xe60394c42db0,0x622400953dc5,0x14c03ccd19d62,0xb511a679d05,0xb510e67b105,0x65141e922820,0x821c1402bcc9,0x441aa002a4cf,0x627a580229c5,0xa47a5601a902,0xa41280f82563],[0x41ee315ac101245a82838c0384191,0x28087b12b83462290e60b81e05181,0x41e012c2a239ac29d2830c2ac5501,0x41ee1056a201ac4a0a730c2ac5901,0x41e0334ac139240a16a38c0386105,0xc10139e62342862d493940a46181,0x280d7a58b82062398a40b81e07101,0x41ee6b16a4a0e6290620803448055]),
(0xbc01070186046ccc207846006dd026,[0x222aa047a4c0,0x1ac58cc7029cf,0x22818a472540,0xa980082405e3,0x3415ab81de9,0x4103ccc23949,0x1ac38d4b719e0,0x41224d0781c5,0x822aa017a4c0,0xc03ae085388c],[]),
(0xbc0104199805e0f0231840330190e6,[0x41511ac32dc0,0x1ab608600bd0a,0x379dab4b105,0x226396d22900,0xe981403321e4,0xa73240f82864,0x853a410519cf],[]),
(0xbc0101c1e007189308c251871881a9,[0x5038c8e400c9,0x12813e0301c2a,0x6940830780c7,0xad2396c02826,0x1ac584857a9c0,0x10f3a58a10163,0x4938203520cf,0xe242a0048c8f,0x8502dc6641aa],[0x41e0334ac0ad4e4904838c0406005,0xc10121e662d270b88a6940cc6025,0x15483012e0888f3b2036ac1c46805,0x28ad79d8b20c20326024381c07005,0x3dcd2a18b524e61c0410102048191]),
(0xbc0101c1e007189308c251863c01a9,[0x12713e0352020,0x18b53cad41020,0x483aa0078c89,0x1ac584857a9c0,0x6249cd0781c8,0xad2396c32820,0xa4030ce541ab,0x2033a5c1100c8,0x100510e26260b,0x202025c641067,0x18a0350f21d65,0x10f49d6a10183,0x7048826381c8],[0x41ee315ac5a8204904838c03c4125,0x41e0334ac0a96e4904838c03c6045]),
(0xa0390701831c0e498c0d0ec001cc1e,[0x833958d419e0,0x833354c381e8,0x122596017a9c0,0xe66388d00d10,0x4b4c0a153d00,0x8d1b107794c0],[]),
(0xbc0101c1e007189308c251863881a9,[0x474aa0878c80,0x18b6bc8a09500,0x70498e2021c1,0x1023c1e922860,0x10f49d6a10183,0x1483bc8c48162,0xe84814f18990,0x1a56102e500cb,0x1ab2854c011e6,0xa40198b829ae],[]),
(0xbc0101c1e007189308c251171881a9,[0x16c6a82f20105,0xe242a0978c80,0x122441471bc80,0x4749070021ca,0xe9441421bc80,0xe2441491bc80,0x20249cc4181c8,0x1ab2b001519e4,0x16c5150023c2d,0xa40396c829a6,0x1a5639640a8c0,0x20219cce40089],[0x20a9181af5904c829c139818c124a,0x20ac1b40f11169829c139818c130a]),
(0xbc0101c1e0070c91886271469a00f8,[0x20209c6e41809,0x16d60c85028cf,0x2020990971c03,0x22824663b808,0x1e83a58a08162,0x201125c638c88,0x1a522dc66006a,0x2281cce48c08,0x22820604b9e7],[]),
(0xbc010701860454cc20d81600cf5409,[0x1a66396702902,0x1a65a187029c4,0x65790291020a,0x6523e0950820,0x13028c01121c4,0x6513e0950024,0x209195c120102,0x622814f82584,0xa313e090102a,0x73218b72830],[0x41ee6b16a4a0e629062080348112a,0x41c82b12b535e331c410101bc802e,0x41cd2a58b521e3104c70101bc803a,0x41cd1a58b521e131c850081c8812a]),
(0xbc0101c1e007189308a261863c01a9,[0x12811d6f18150,0xe3141e972020,0x1e93a84800d61,0x1a52394c02c26,0x7048826381c8,0xef4258a10023,0xa40194b731b0,0x18d2856a711e0,0x14c6bc8b09500,0x123141e702026,0x50025c639068,0x203125c640027,0x18a5bcad01028],[0x41ee3158d5a8204904838c0444125,0x1060808e12ad8d519e94381bc5025,0x251a1273398b2284f8341146025,0x41e0699850a96e4904838c0546045,0xc01814c412d2851dec6b81e47005,0x4072312b419f01a84e6940a87021,0x41ee6b16a4a0e62906208035c8311]),
(0xbc0101c1e007189308a261163c01a9,[0x18a6bc8b01501,0x10f49d6a18182,0x501990971c80,0x703b9220a0c0,0x12240c90780c7,0x10911d6f80143,0x491810f31d70,0xa4030ce541ab,0x16a6350f28124,0x1a5639640a8c0,0x433a5d07a0c0,0x16022849299ed],[0x39e6821a148d84501623941f808ca,0x41e12a88b1212e6b0670182bc288a,0x8178cc2438aa59d896c01b48298,0x41ee6b16a4a0e62906208034c8318,0x41ee6b16a4a0e6290620803508888,0x41ee6b16a4a0e629062080354888a,0x8178cc2438aa59d896c01b08898,0x3e0a284ce10ceb6810961035088c8,0x41ee6b16a4a0e6290620803588a88]),
(0xb0610e018c182e85981c0301662f06,[0x415c0aa23c09,0x2282ce92380a,0x22810ee5a40a,0x164504701012f,0x16a13e0428460,0x2091396438460,0x1ea2ad8608062,0x820a5eb72810,0x1a8038cc49467],[]),
(0xbc010439980550f023184033019cf8,[0x12521dd078066,0xcf3916a481a5,0x226adc85006c,0x411adc8041ac,0x13039503301c4,0x1aa62c8f100c1,0x411adc8641aa,0x226b96c82868,0x13029c0323906,0x14f334a401d8b,0x224346e5c180,0x416396d1a900,0xc72c00923d0a,0x22734680416c,0x415a18d029c3,0x853c00953dc6,0xe62400953d05,0x853400953dc7],[0x2d490b510730c72144f00c1d80251,0x2d4c0a1b07248531c4f00c1d40259,0x2d490b510730c72144f00c1d40271,0x188e3c1a313d6c4a9010140985d00,0xc50439e62358b524e10140986184,0x41cd1258b520e62902f00c1d88029,0x41c81312b534a43982f00c1d48039,0x41cd1258b520e62902f00c1d48069,0x41ee6b16a4a0e6290620803608219,0x41ee6b16a4a0e6290620803648229,0x41ee6b16a4a0e6290620803688231,0x292c1b9107acc7215a20803688249,0x292c1b9107acc7215a20803648251,0x41e86ad8a4b8a4398620803608261]),
(0xbc01078183013cc608780700603fc0,[0x6221d2153e00,0x24141434bce0,0x647a4415aa00,0x414bdc01c184],[0x41e012c2a2386d614e94182ac0255]),
(0xbc0101c1e007189288a261863c01a9,[0xe97850350a00,0x2033882e400c9,0x70498e2021c1,0x16c22848681e5,0x18b511e82804d,0xa4030ce541ab,0x10f1312758d40,0x10f3a84960d60,0x500392732064,0x10f4894b38183,0x1a5229c06182b,0x1a50198b0a88e,0x16c511e043445,0xd07044329120,0xe91a0207c142,0x6938450020cf],[0x41ee6b14b4a02021c4628c05c4126,0x314581d666a12e1048303c2f05026,0x29a30b9002198b4c0a778833c5406,0x29ab0a1c0618834c0a778833c5806,0x40b325a4639072a84f80c0f46026,0x41e06a98b0a12e21c4628c05c6046,0x314e82ce64a1a51048303c2f07006]),
(0xbc0101c1e006149308c251871881a9,[0x109784e358a00,0x1471350f22580,0x433a5d0780c8,0x70498e20a1c0,0x433a4907b8c8,0x1e85240b3b022,0x18d22ce0539e5,0x1c6041a4188a1,0x1283be031002a,0x52198b8282e,0x1a42b94c32ce0],[0x20a9181af5904c829c131c18c034a,0x41e062daa0a50e21c4628c0606046,0x41cd4898b398817814540c1e480ca]),
(0xbc030701860478cc20d80600cf5409,[0x18d584c7029cf,0x1a7604ce5810a,0xaf229230082b,0xa4140091bd0a,0xa34882f80144,0x16a601e13b4a6,0x1a73310e5802a,0x434bdc02c184,0xa44bd001c162,0x63ae085388c,0x622280f2a590,0xa3125408102f],[0x41ee6b16a4a0c7214430043440255])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_18 : OK 16 L17 (d16_0_18.map (fun x => x.1)) := bat_ok (by decide) d16_0_18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_19 : List (ℕ × List ℕ × List ℕ) := [
(0xb0610e018c182e859098430163ade0,[0x2020ac6953804,0x2020b9444ac03,0x440a5eb8280e,0xcc6bce502143,0x22241ea4ac0e,0x418106e5a40a,0x16409dea808a9,0x22225eb8280e,0x2044804b70547],[]),
(0xb821070183043cc62079060067f0c0,[0x18d594c77a9c0,0x22829c620183,0x834bd0508162,0x83124100a90f,0x41780645260c,0x1a76396602905,0x22240091bdca],[0x41ee6b16a4a04101cc520c3605205]),
(0xb0610e018c182e86181c0301662f06,[0x41229d05a40f,0x22225eb8280e,0x1648046a101e9,0x1420948b041ec,0x20970c2440960,0x14b78c2400a06,0x1420918f8140b,0x415160b7912c,0x9058869081ca,0x415118f815cb,0x22641ea71567],[]),
(0xb8030701860478cc20d81600cf5409,[0xa34bc4404141,0x4382544715e0,0x18d584c7029cf,0xa44c04343d40,0x62240092bdca,0x1a73396c42820,0x14413cc02c163,0x851280f82563,0x62224102a9cf,0x1ac3854b019ee,0xed60d6a71881,0x1a75958a41841,0x82281507a4c3,0xed32dc86402a],[0x41ee6b16a4a041398a400c364520a,0x41ee6b16a4a0413988500c368520c,0x292c1b9107ac41398850343685212,0x292c1b9107ac41398a40343645214]),
(0xb821070183043c47a0693d0007fc00,[0x64124a1821e0,0x83414415c1e0,0x440bd03040a9,0x224c08303d0e,0x64788090aa05],[0x3dc128c825a990019074b415c00d5,0x34017ac4653067720892c02cc1095]),
(0x83077000781e0c0d8f054182819c20,[0x4148d4b021cf,0x22428044bdcb,0x225112872de0,0xc72350f80125,0xe62410d03d85],[]),
(0x8319700060de30360c65060a0040de,[0x834bd4802cc5,0x12852c4c20403,0x835392b020a6,0x1a780022299ee],[]),
(0x83c170001e1f80c303c15182231409,[0xca4116702582,0x6d28450791c0,0x1b01848570980,0x1b028443011cc,0x109508e672de0,0xa4101b030d8f,0xca3a0a44b04b,0x148498623b88b,0x8f1180568ce8,0x1063a9e458049],[0x41ee6b16a10528398a400c36c122a,0x41ec6b96a4a041290e600c36c128a,0x41e11b9ac5a88011d28314268803a,0x41ee185ac2016a4a047314268808e,0x41cd629e510483424c702c168920a]),
(0x8319700060d470360c65360a00401e,[0x2233e07680a8,0x226be07418a0,0x41814c7635e0],[]),
(0x8307700078141c0d8f054182819c20,[0xcd220a7541e0,0x224bd4802c83,0xc76a00c7c124,0x41039e45a0a3,0x4123c082a92e],[0x41ee6b16a4a0e62906208036c02a9,0x41ee6b16a4a0e6290620803701289]),
(0x83c170001b1540c181e1f0c381cc00,[0x640bc0d140c5,0x2223c051c12d,0x640b4ef814c2,0x41195b0491cf,0x64094cf134f0,0x411c10d23dc5],[]),
(0x83c1700018d510cc03617030ec5020,[0x148325a4381cb,0x222b47078184,0x1a42a84183cce],[0x41ee6b16a105282900730c3701229]),
(0xbc010139e007509c0b0340347180f8,[0x1074c1441bc05,0x1c680880195a1,0x413346e5c180,0x12743c652400a,0x14f411803ada9,0x12541070780c7,0x12539070020cf,0x2270dac80166,0x1074bc652400a,0x1254107001ccf,0x127441e41a805,0xe941070780aa],[0x41c03a12608c851358f52c14480c5,0x41c53a50620c201358f52c1448185]),
(0xbc0101e1e0024c91886331c59e001e,[0x2020a5c639408,0x202094e872406,0x83315ab70190,0x22820c53b809,0x14c6acef18104,0x642b0ce041ab,0x3011cae49868,0xce28064141a1,0x228392732005,0x1283a80f08970,0x2020990929c0e,0x83734a60416c,0x201120c54b867,0x64315ab72990,0x201125c641467,0x14b6b12f18104],[]),
(0xbc010139e007509c0a8380347180f8,[0x12821d6f28150,0x1093a88f01563,0xb02390732460,0x20519cce40489,0xa74c0041bdc8,0x205498e4021c3,0x1e83a88961560,0x226b0ce5806a,0x10f3a58a20d65,0xe541070025cf,0x226346e500cb,0x18a0ace810ded],[0x3dc62b10b3a54d10c1009021c8089,0x3dc011023499053ad506341448145,0x41c53a4c820c201358f52c14c8185]),
(0xbc0101e1e00740918a0230c59600de,[0x223a5d0400cf,0x1283a82f28960,0x41498f0021cb,0x10f3a8490056c,0x646b00e598aa,0x22441693bcc0,0x220392733e0d,0x833396d80185],[0x41ee6b16a4a0e6290620803740485,0x41ee6b16a4a0e6290620803780585,0x29a30b9002198b126053bc33c0c85,0x41ee6b16a4a0e62906208037c8085]),
(0xbc010139e003509c0a8380747180f8,[0x10f49d6a28184,0x20521cce40069,0x10f3a8890156c,0x1e922ce869540,0x221b0ce041aa,0x416b94c02c66,0x2053b924020c3,0x223346e5c180,0x14c0a1ab189e7,0x1ab0a58a209e6,0x892a0c07c167,0xe878c856260a,0x124400b079ccb,0x12823c075c145,0x226396d028c3,0x14b6bc2c00909,0x14c589000bc6d,0xa741070481cf],[0x41ee6b16a4a0e6290620803800311,0x41ee6b16a4a0e6290620803840391,0x41ee6354b4248329cc20803800491,0x41ee6354b4248329cc20803840591,0x1ccd71600111e91850a5b031c0c91,0x1ccd2b810208281bd2a5b031c1311,0x3c86141c568d2a430e102c0e45810,0x3c8a70cb01250b634c101c0c85818,0x348a594503306973d0101c1245848,0x3c8a1ba05489a66216101c0c85850,0x106e6b16a4a0e68144103c2907810,0x3dc12a488118ed58d500301a48181,0x41c119c462212d6154f02c1808191,0x10e6114b7a44119cc56c03588301,0x41ee6b16a4a0e6290620803908341,0x41ee6b16a4a0e6290620803948381,0x10e2316a4bce6188256c03588481,0x41ee6354b4248329cc20803908489,0x41ee6354b4248329cc20803948581,0x9e54b50c3297021dc100c0e88603,0x10e2316a4bce6188256c03508681,0x10e6114b7a44119cc56c03508701,0xde4418e55a54e131a1040074c013]),
(0xb0c11c0606101903700601e2af5409,[0x65141eb50024,0xec6982f40169,0x8513d405c1a3,0x16381401139e4,0x1657848360a00,0x1e4594cc181a2,0x2021a9654100e],[]),
(0xb0c11c0606101903602601e2af5409,[0x20222963415c0,0x4322d50795c0,0xec6bd060a560,0x203538a209160,0x628140b239ea],[0x240122df02a9ac1206733835c8c88]),
(0xb0071c061810610a7000378a819cf8,[0x903296541dc0,0xeb23e050186c,0x2053906a301cb,0xc43958f52c10,0xe433d456400b,0x20558c870194e,0xe433e050296c,0x41035c97a06c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_19 : OK 16 L17 (d16_0_19.map (fun x => x.1)) := bat_ok (by decide) d16_0_19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_20 : List (ℕ × List ℕ × List ℕ) := [
(0xbc010139e007509a0a8380347180f8,[0x1093a88f19560,0x2051b92702086,0x1e83b1240156a,0x1e84ace40158a,0x16c6a88f10101,0x205198e90a08e,0x227198d80163,0x2230d608354e,0x1272bc6804144,0x220396c829a3,0x1093bc0454165,0x16c5350f08082,0x416a9c05986c],[0x41ee6b16a4a0e6290620803888089,0x41c6128e942d8d2902f00c21c80c9,0x41cd11d4962d062902f00c21c8189,0x41ee6b16a4a0e62906208038c8489,0x41e66ad8a3a12e2906208038c8889]),
(0xb0611c0603100d21e80300f8663fc0,[0x50090ea5b803,0xc56bd0c02567,0xa642dac025ee,0x500b88b38c0a,0x83789a05b141,0x415387001167],[]),
(0xbc0901c1e0070c91886231869c00f8,[0x1271206f00550,0x16a6206f03524,0xad6106b028ce,0x2248e06381cf,0x413be001b909,0x14b6b0041950f,0xe148e027a1ca,0x228392702066,0x1271206f80141],[]),
(0x8f0143806315c3018184c038603fc0,[0x836b050404e0,0x416b870510e0,0x640b4f01018f,0xa602e0e530e8,0xa6025cc440ea,0x14b03ca811921,0x830bc0d14107],[0x826800ad531e459d034b82c00155,0x8208194c2b5e458d274382c00455,0x10628194c5b5e1015274382900545,0x41c1681274198f508832ac1508055]),
(0xbc210161e0070c918862310598031e,[0x18b53505181e4,0x6451dac02dc9,0x16c5148d40c0f,0x646396d028c7,0x22821c0498a7,0x16a63c6d41005,0x10f5152159c4c,0x1283854f10170],[]),
(0x8a21406060de33300061360a06701e,[0x22830ed018a8,0x413be062b500,0x148590c01be09,0x14b410c04bdc3,0x22799a741600],[]),
(0x8a094018781e0f0c0c044182819cf8,[0x204329a501dc8,0xc479d4868205,0xed282061918f,0x8629d506810f,0x853014f3b570,0x1a53906083dc6,0x415b90a1a600],[]),
(0xb80901c1e0070c91886271871a00f8,[0x494406103cc7,0x413a5d0400cf,0x2240e0979cc0,0xe87a40a13201,0x4940e0179cc0,0x1a5599841a9c0,0x1283bc0a0c162,0x8502dc6541ac,0x1ab6140323cca,0x294096383cc7,0xad230ce5806a],[0x3dcd2a18b524e60c0021902280095,0x41ee6b16a4a0e6290620803980195,0x41e66ad8a3a12e2140310435c0895]),
(0xb80301c1e007189308c251871881a9,[0x20219cce48088,0xad63964028c1,0x47440034bdca,0x10f4a82b38182,0x1093bc0354022,0x4782868225e0,0x18d590202bdca,0xe24c00353dc8,0xad59026501cc,0x10f5258b38022,0x4740c107a9c9],[0x10664c0e8531af104ab03829c1322,0x292c70d1031cad105e402c3605242,0x292d7207029ccc105e402c3645302]),
(0xb8210161e0070c91886330c598031e,[0x222990903e0e,0x49440a103cc7,0x10f2a58b10141,0x224160901ccf,0x10f4954b10181,0x22498f02a1c0,0x294160279ccb,0xe8789400b209,0x29440a253cc7,0x646b94c32ce0,0x830194b731b0,0x18b6a8af18104],[0x41e66ad8a3a12e0148310434c08c5,0x41ee6b16a4a0e6190011143984045,0x3dcd2a18b524e6040831042284145,0x41cd588e64a08103c6c2a81b44845,0x11674b4ac429ee80c410180506043,0x18e11d285a82620e056bc2b46045,0x256231cb01b1af7040442825c6841]),
(0xb80901c1e0070c91886271869c00f8,[0xe24c06103dc8,0x16c53cad01068,0x22818e972060,0x4748e01021cf,0xe87a8490060c,0x224c06703dc8,0xa40396c329b0,0x411b92703e06,0x856a9c059a0c,0xad62dc3500c4,0xe20c1e900d0e,0x1097a8470060b],[]),
(0xb80301c1e007189308c251863c01a9,[0x2021a0c04b887,0xe91be020a140,0x1077a92200e0c,0xad59984029c1,0x1ac584857a9c0,0x12743c031402a,0x1a563964028c1,0x12280d47321e0,0x16c53cad41020,0x2023a5c3400ca,0xe24400353dc9,0x1281280f80d67,0x1487898d4ac87,0x10a78d6d4b0a2],[0x41ee6356a39883105250203685242,0x41e362daa218ee105250203685302]),
(0xb8210161e0070c91886330c616031e,[0x222b92703e06,0xe913e0828540,0x413c0a903cc8,0x16c6bc8a28d00,0x16c53c0d410a3,0x646a9c061a0b,0x4181cce40ca9,0x41498e503dd0,0x1213c0a253cc8],[0x8178cc2438aa82cec4b41b40585,0x8a798622b90182cec4b41b408c5,0x3dc151c8612d8d040a34a02144485,0x3dcd510e662c41040a34a02144885]),
(0xb80901c1e0070c91886271869a00f8,[0xe882849205e0,0x1ab60c857a8c0,0xad63964028c3,0x41498f01a1c0,0x1287a82758a00,0x413a5d0780c8,0x1077a82960a00,0x1a5599841a9c0,0xa40198b829ae,0x41825c640067,0xe84a8100888f,0x1074bc0a14181,0x2203cc33b928,0x1a52198b72860,0x14879dac4ac81,0x4181cce40c09],[0x41ee6b16a4a0e62906208039c0491,0x41ee6b16a4a0e6290620803a00591,0x41ee6b16a4a0e6290620803a40891,0x41ee6b16a4a0e6290620803a80c89,0x41ee6b16a4a0e6290620803ac0c91,0x41ee6b16a4a0e6290620803b01089,0x10664c0e8531af104055b82a41321,0x41ee6b16a4a0e6290620803b41489,0x41ee6b16a4a0e6290620803bc1889,0x41ee6356a39883104092a03645241,0x292d438703948b1040f3303605301,0x41ee6b16a4a0e6290620803c85481,0x41e66ad8a3a12e1040520c3945841,0x41ee6b16a4a0e6290620803cc5881,0x106e81d285a986104056bc2847041,0x41ee6b16a4a0e6290620803d88491]),
(0x8239700060de30360c65360a00401e,[0x644196a025cf,0x222bd893810d,0x226a4cf61d05],[]),
(0x820f7000781e0c0d8f054182819c20,[0x414116a025cf,0x2258d09029ee,0x1a72986083d84,0x225112872de0,0x1a7315807c064,0xed2c06033d84,0x10a5b04980406,0xe6221b079580,0x2248d4b021cf],[0x41ee6b16a4a0e6290620803b804c9,0x41e628c41628e82240d5b839440a9,0x41e628c41629072240d5b839040c9,0x41ee6b16a4a0e6290620803c080c9]),
(0xb80901c1e0070c91886271471a00f8,[0x16c6a86f20105,0x12782848205e0,0x1a5639641a8c0,0xad58c8c329c0,0x1077a8490060c,0x4149cd0401cf,0x1274055078082,0x4180d2871de6,0xe9428100888f,0x223a5d0780c8,0x1097a84758600,0x2200d2f31d0e,0x10f09d6c48d42,0xa40394c32db0,0x41821c049867,0x18b515e06a064,0xad3106e4858b,0x41828c53b9a9,0x1a570c8c31d61],[0x41ee6b16a4a0e6290620803c40591,0x41e66ad8a3a12e290620803c408d1,0x10664c0e8531af104055b82941321,0x106f49e086b146104055b82943241,0x41ca12ca4399037840c4b41945049,0x41c311564418ea7840c4b41945109,0x1066824e86296e104056bc28c5121,0x292c70d1031cad1040f22c3685241,0x292d7207029ccc1040f22c3685301,0x41ee6b16a4a0e61040520c3905501,0x41e66ad8a3a12e1040520c3905841,0x106e81d285a986104056bc28c7041,0x3e005a828390c3125cd2b03c08491,0x3e0358548310e0125cd2b03c08891]),
(0x8289700018df80cc03617030ec5020,[0x41234d078185,0x411bd87280cd,0x41219b00158f,0x4d28e010118f],[0x3e0e3090460da92a8e102c25c802b])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_20 : OK 16 L17 (d16_0_20.map (fun x => x.1)) := bat_ok (by decide) d16_0_20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_21 : List (ℕ × List ℕ × List ℕ) := [
(0xb40901c1e0070c9188e231869c00f8,[0x493c06103cc8,0x18a5bcad41060,0xa45998d029d0,0x18d28d6a011ee,0x223a4101b90f,0xe91206f08150,0x41498e383dc0,0x2748e02521cf,0x22818e90206e],[]),
(0xb40301c1e007189308a261863c01a9,[0x1e74a02a10183,0x623a5d0400cf,0xad63964028c1,0x10911d6f18150,0xa45b606501cc,0x1ac514015bdc4,0x1a5229c06182b,0x1e83a84960d60,0x500390732464,0xe91a02f80142],[0x41ee6b16a4a0e6290620803d05402,0x41c6128e942d8d784a400c204540a,0x10666ad8a3a12e104b003c2b05422,0x41ee6354b4a020290471983c85482,0x41ee6354b42483104a70183905502,0x41ee6b16a4a0e6104a400c38c5c02,0x41ee6b16a4a0e6290620803d48710]),
(0xb4210161e0070c918a6230c616031e,[0x18a6bc8b28d00,0x41498e583dc0,0x413b92503cd0,0xe249601021cf,0x835998d829c0,0x2939602520cf,0x41298e903e0e,0xe913c082c141,0x836ac0653a0c,0x18a5bc0d410a3],[0x8a798622b90182cec4b41b008c5,0x3dc151c8612d8d040a34a020c4485,0x16d810e6638417a8a34a02104885]),
(0xb0391c0618100d01e200c63a66701e,[0x6442dac725e0,0x22514c7741e0,0x8c6bd032a560,0x4733d415c0a0,0xe2329e182ca0,0x83495ac021ee,0x2232970781c7],[]),
(0xb0891c0606100d01e08601b2eddc20,[0x225389019560,0xa2229e102c70,0xcc3bd0d5a480,0x1063adac0248e,0x1ac3bd0602483,0xa12098f82c6a,0x120439878346a],[]),
(0xa281118603100d21ce1800f9e03fc0,[0x622296103e07,0x6412ce1829e0,0x2223d43040eb],[]),
(0xb40901c1e0070c9188e231469c00f8,[0x10f49d6a10181,0x1ac50c857adc0,0x855998d029d0,0x2281cce40069,0x223b9301a0c0,0x22480ef32070,0x1e83a58a08162,0xad2394c02c66,0xad639641a8c0,0x16a221ac495e0,0x12880960391e1,0x855b606625ca,0x1093be0150960,0x14f6200768d2b,0x1283be000896a,0x41382097a0c3,0x14f430276a46b,0x16a221ac495f0],[0x41ee6b16a4a0e6290620803dc0291,0x41ee6b16a4a0e6290620803e002d1,0x3e0b2982e38c4a680884b03540889,0x41ee6b16a4a0e6290620803e40891,0x3e0b2982e38c4a680884b035008c9,0x41ee6b16a4a0e6290620803e808d1,0x41ee6b16a4a0e6290620803ec0c91,0x41ee6b16a4a0e6290620803f81309,0x41ee6b16a4a0e6290620803fc1889,0x41e12a88b1212e6b0033982c82889,0x41e12a88b1212e634033982d02891,0x1066824e86296e104056bc27c5121,0x41ee6b16a4a0e6290620804085401,0x10666ad8a3a12e1040583c26c5421,0x41e65b54c3a020290624b83cc5481,0x41ee6354b42483104053983945501,0x41ee6b16a4a0e62906208040c5c01,0x41ee6b16a4a0e6290620804148889,0x41ee6b16a4a0e6290620804188891,0x41ee6b16a4a0e62906100841c88c8,0x3dcb194f0110ca4a1a103029088d0,0x28ef4398b814c920c4103425ca8c0]),
(0xb00901c1e0070c9188e271471c00f8,[0x10713e0918540,0x2240e077a5c0,0x47440614bdc0,0xad639641a8c0,0x1287a84758600,0x221bcc043927,0x1070a58f10d50,0x1070a86f48990,0x14b241854b500,0x855b606501cc],[0x41ee6b16a4a0e6290620803f08091,0x41ee6b16a4a0e6290620803f480d1,0x41ee6b16a4a0e6214031043d48491]),
(0xa221106618100d09c398063a66701e,[0x10c4b56f180c4,0x4151c05839e6,0x47329e102cb0,0xe67b02b00a0d,0x2733d42640ab,0x1886a4cf18164,0x834b98803605,0xe233d41040ab,0x4132d50781c7,0xe20be0602965,0x2232d5079dc0],[0x3e0122d202a848735833983d480a5]),
(0xa0e11c0603100d21e80300f9e03fc0,[0x6221d61041ea,0x645c04103d4c],[]),
(0xa0391c0618100d09e200c63a66701e,[0x47329e102cb0,0x41514c7041ee,0x64439a95b0a0,0xe67b04b68600,0x413960a019cf,0x9435ca640a4,0x836bd0c02565,0x2733d42640ab,0x4733d415c0a0],[0x41ee6b16a4a0e6290620804000125,0x240122df02a8487358339835c04a5,0x41ee6b16a4a0e6290620804040545,0x2c87331f04b50a70c410140506403,0x41ee6b16a4a0e6290620804108445]),
(0x786079bf00c3c1f87e30301860000,[0x620994472405,0xa20910619c0e,0x1494016c11de1,0xe85016c125a1,0xe80acc5509a9,0xe81012a30585,0x262b90219c04,0x6413940325e1,0xc50b46e38a08,0x413a4ce51468],[]),
(0xb0490e018c182e85909c030163ade0,[0x820a9d05a40f,0x820a5eb8280e,0x228116a481ee,0x13071c2400968,0xcc6946f38148,0x412394f4ac70,0x16a7942400a06,0x1a861c6e30125,0x41225eb8280e,0x8b0a8f0124af,0x41229d07a40b,0x2040adc9508e5,0x20459c49285c0,0x9012c09538e1,0x8b141ea080a9,0x1862a1e06a867,0x22239ea82c69,0x2223dc95c06a,0x1a83b12e28066],[0x41ee6b16a4a0e62906208042084a1]),
(0x83e170004f17c0e181f0f001860cc0,[0x8f188c90940d,0xa64a08f38c0b,0x417910919c0d,0x1074984f58405,0x1074bd6509942,0x417a5a438068,0x1093bd66100a1,0x417b507225c3,0x836bd80140c1,0x2f1110969ca3,0xe84ac402bdc6,0x1074b8cb09542],[]),
(0x8919c00198054c71a26838c206701e,[0x1222be01038c7,0xe20c1062bc09,0x20928407728c2,0x413c1062bc09],[]),
(0xa601018a30110f81060c00d6263284,[0x1c15aa03010a2,0x3061483301c7,0x1c352ca023601],[]),
(0xa603018230530b81060c08c60632c6,[0x16f110e152500,0x1e40b1680086d,0x1e25a48102147],[]),
(0x9301804118014d3170409682a25624,[0xa90b9e303142,0xa378549581cc,0x1c5184104a84c],[]),
(0x930180411849493170408682a2522d,[0x617a56c015aa,0x1451c1e1024ee,0xaf0ad2302987],[]),
(0x930180491809493170409682824626,[0x12e0a0a26014d,0x1c84b44062881,0x1427a0a9381c6,0x3002dc4389a5],[]),
(0x9301804918094911f0408682a2d224,[0x2e2c123029a2,0x61829a02ad2e,0x61734b002969,0x14570122805e3],[]),
(0x930380411809493170409682824626,[0x1c140989234a0,0x4a794c74a200,0xaf028271ac49,0x579c6b0b202],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_21 : OK 16 L17 (d16_0_21.map (fun x => x.1)) := bat_ok (by decide) d16_0_21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_22 : List (ℕ × List ℕ × List ℕ) := [
(0x93018049088941307000a492c35621,[0x2c734a320168,0x1a17107060168,0x16d10c900182c],[]),
(0x9303804118014d3170409682825624,[0x14243dc9380a6,0x2c1bdc90150b],[]),
(0x801e858224f80016306633c80e0000,[0xad100c820603,0x43204a6021af],[]),
(0x9301804918894131702086828250b3,[0xc7541e202161,0x2d438c460209,0x1c12150c83520,0x81419cd3b200],[]),
(0x920780a1300a816060614d01124e38,[0x1cd1018908c85,0x232898d03928,0x1a1289cc38d20],[]),
(0xa4070182131433018e10c707e18000,[0x253348270c0a,0x837b16938600,0xa612860090ed],[]),
(0x9301805118094110d04084a282da61,[0x20d0906e58046,0x1cd6206920022,0x1430044e79609,0x2b6980980de4,0x203212a23dcd],[]),
(0x9305804118094530704086828346a3,[0x18870449235e0,0x1221a98e7b500,0x10c4844e7b480,0x10e485ac0088a,0x3514cf8096e],[]),
(0x93058041180949307040868282d06d,[0x18870829035e4,0x10a78829301c7,0x2e1a9a983100,0x123604af7014d],[]),
(0xcc008c0205a054300ec4d769c02601,[0x1e22b0e30188a,0x70390a209980,0x47341e369480,0x65804c7609e0,0xe3790c209600],[]),
(0xcc008c0205a054300ec4d759c02201,[0x1e1390a371980,0x47341e30148d,0x62830c521de0,0xc5080ef40c50],[]),
(0xcc008c0205a054300ea4e769a02201,[0xe2341e369480,0x1e7090a371840,0xaf0b0c351c40,0x5031c0d1a085],[]),
(0xcc00801a462610302a9e0033019cf8,[0x183441e9080a2,0x12728ccf81100,0x1253906f80186,0xe682485435e0,0x607a90e29c4c],[]),
(0xcc00801a1620d0c03a9380347180f8,[0x22728c068d8b,0xe923e0803465],[]),
(0xcc0080c211a094c038b261871c01a9,[0x1e30b10702446,0x1271410303c2d,0x2f4b8e800d46,0x10710c104b42f],[]),
(0x930180511809411270409682a2ca25,[0x1c96b061400a2,0x12e6150203541,0x61814cb735e0],[]),
(0x9303808118493131704107098032c6,[0x142790c14a0e0,0x1e15240811984,0x1e40b1490086b],[]),
(0x93018081188915317001071980328d,[0x233a8b002dcf,0xeb81882281e1,0x4a780e442606],[]),
(0x9301804909894111f000c682a3c280,[0x2d10cc404169,0x1668104d38460],[]),
(0x93038061184941317040d68a805285,[0x816986b430e0,0x2c595a379120,0x65030eb74029,0x18d2382342d22,0x12e030482a9a3,0x2c5b5e919504,0xe0818ab10dea],[]),
(0x93038061184945317040c68a80528d,[0x1a402dcc82066,0x1e10150a5992c,0xa3030eb4c02e,0x1c9030481a9a5,0xf002c462a883,0x142019283b9f0,0x8d03048199cb,0x10013dc953586,0xc702d4f20830,0x16018607610c5,0x189020a168dee,0x2f019283b14b,0xa103c6c52567,0x1ea004483a4c5,0x1cd0248264103,0x2040096768cce,0x1a47418312160,0x1ea0a00939446,0x8d80c0e3098b,0x257ad203a86c,0x14f09d062a440,0x2f2a40a61d0b,0x1a48004672d03,0x8d7320340162,0xd430c470969,0xc020967441ed,0xa00a96748e0f,0xa7944749a01,0x45998d80d07,0xc043c82534e1,0x16009d8379486,0x1a06216470cc9,0x1ae0112818990,0x204034e670963,0x18008d095bda5,0x1001192f2282d],[0x41ee6b16a4a0e62906208042400cd,0x41ee6b16a4a0e62906208042804a9,0x41ee6b16a4a0e62906208042c08a9,0x41ee6b16a4a0e6290620804300c29,0x15aa7996e1206c804e92004280c89,0x39f022d8a399282b4620804241125,0x39f022d8a399282b46208042c14a1,0x39f022d8a399282b46208042818a1,0x29a50acce1b04883ce92004281c21,0x39f022d8a399282b4620804301c81,0x41ee6b16a4a0e62906208043422c4,0x402e6a0c54b0eb510437804342852,0x402e6a0c54b0eb5104378043044a8,0x148a7a1901186b70527680424484a,0x148a7a1901186b7052768042848a8,0x402e6a0c54b0eb510437804284c28,0x402e6a0c54b0eb5104378042c4c88,0x28850b1101ac4673d2768042854a0,0x3830219053ad2c534437804245502,0x3830219053ad2c5344378043058a0,0x3830219053ad2c5344378042c5c20,0x3830219053ad2c534437804285c80,0x39f022d8a399282b4620804348324,0x3830219053ad2c534437804348512]),
(0x516198010290cb81088a9648c48341,[0x2430d6f62200,0x2c411cd7a466,0x28201e64ad8d],[]),
(0x5161980002d0cb81082a8648c40702,[0xcf11c832ad80,0x160119437c1c4,0x1e2240c30ace0],[]),
(0x516188080292c380086a9648840b44,[0x6c399a17b880,0x241320d02468,0x1c061da330545],[]),
(0x516588190212c3800882d708848354,[0x1c2304ec015a8,0xcc411c10086f],[]),
(0xc0303c03087860c008c26464bc01a9,[0xed141e343820,0x165219490202c,0x201028c93b56c,0x1c0411a251de5,0x1e369cc170182],[]),
(0xc0303c03087860c008c26454dc01a9,[0xab5102c400c9,0x20d0082732069,0x1a313e063a42e,0x206031a20a46b,0x6f3882c700cd],[0x41ee62d4941cc520c410341188825,0x41e17358b52507314831000848c21])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_22 : OK 16 L17 (d16_0_22.map (fun x => x.1)) := bat_ok (by decide) d16_0_22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_23 : List (ℕ × List ℕ × List ℕ) := [
(0xcc000cc20c7860c008c26464dc01a9,[0xa44994b82180,0xe10358f42870,0x12b51025720c0,0xa45a5864020a],[]),
(0xc0063c0309380cc00b0345471180f8,[0x18602ca30be02,0x204031a63a4aa,0xe080c8c6a9e8,0xa43c1ed538cc,0xad78c8733a00,0xa4798ed03a0c,0x225a1834980a],[0x41ee62d4941cc520c4103411c8834,0x41e17358b52507314831000908c24]),
(0xcc000c1a09f80cc00a8385471180f8,[0x415990962a00,0x20303586388a8,0x224994b82180,0x6703e0d620aa,0x6c02a023982f,0xa768c107118f,0x1e5698e403983],[0x41ee62d4941cc520c410341248834]),
(0xf000123051926098a8d98004dc01a9,[0x1cb79026600a8,0x10f5902563920],[]),
(0xf000123049926098a8d98004dc01a9,[0x1721475b60f,0x200310622a92b,0x16f71025020cc,0x12600cb069022],[]),
(0xf000123049526098a8d98004dc01a9,[0x2602d2f834aa,0x2090102831ca2,0x12680443011a5,0x20149cc041543,0x2093048518900,0x2014940638d68],[0x41a17b96c5212720cc51001308125,0x41ee6858b52507314831001308131]),
(0x187861e3f03f00018063c3c679801e,[0x18b200e828d46,0xe86012a22e03,0x1ae100a68048f,0x22801ae4bcca,0x16c391481a405,0xe84b20a5bc03,0xa6700640b582,0x833016c6950e,0x1493c1887ac01,0x149401f061c4b,0x1f0500223a5c8,0x1f04890a09c0d,0xe85a88c78c09,0x645990c69c05,0xc520dcd5802c,0x227c1ae51409],[0x3dc941cc3135810148b54009c0333,0x25052360312d4101ccc7b816c0731,0x148940c473358b53dc104009c0c33,0x1cc520c4d82d4c7a50103816c0d13,0x250520c4b53dc73358104009c0f03,0x358522d4313dc10250734009c0f30,0x1cc103dcd60c4942d4524009c30cc,0x36031148730409431eb53816c70c4,0x40733dc942d4d60c4524009cc0cc,0xc4d81489431e73040b53816cd04c,0x40b5358521ccf70c4944009cf00c,0x2d410358f70c4521cc944009cf0c0]),
(0x433042f211be00100aa3e464d00409,[0xe5231a340820,0xa71848c0090d,0x169720047998a,0x1090bd805156e,0x12b411ee628c0],[]),
(0x6661f84f000cd87e1e00001e7b300,[0xa63a9884ac01,0x411b9457a4c4,0xc5500223a5c8,0x12a100a618504,0xa6500e812581,0x83129e00b9a9,0x224948f50dc6,0x18b800e87b4ae,0x6413d200a9ae,0x41229c04bcc3,0x107619a02c14b,0x1ee040445846c,0x1b003d0c19d64],[]),
(0x4c30723211a6601030120454dc05a9,[0x14b684e370980,0x16a130e303424,0xec0c16342840,0xe36aa0258181],[]),
(0x4c30722a11a6601030120464dc05a9,[0x16a0b1a301c45,0x1813a16a80ca0,0x14b3840d189cc,0x6d1416702826,0xa8231c953c20],[]),
(0x4c30622a11a6601030121464dc01a9,[0xae32de40a540,0xa94048e63cc0,0x8552dee620c0,0x1a312e0650027,0x6d12e0653c27],[]),
(0x4660459a20ec32004e083c0181b31e,[0xa6131a8484e0,0x4869a0102d85,0x83724ea7818b,0x416960802d86],[]),
(0x3861a2008f040d2611883bc8180cde,[0xa623da850d80,0x643214f69600,0x4e4b20159d00,0x49741813ade0,0xa6235e800d8a,0x22838083bd89,0xc51b5e850184],[]),
(0x38c1e0009e04190c50306e030315a9,[0x14f3848541a00,0xe5235ea0182b,0x1e5228103a426,0xed5180820585,0x20f48c0229101,0x43032085bdc9,0xa4301ea69e0b,0xe66a08a015ec],[0x3a0d7ad4849cc51048303005842c1]),
(0x86660660c3cc3df87e00000061b300,[0x1492890609c0f,0x414bc6b3118a,0x145499e238408,0x831012a6050b,0x10703526728b0,0x12a284e33208f],[0x3e0730c410358942d452380708033,0x41c730c410250d6148b53c070c300]),
(0x3e0198032601182304a98314dc01a9,[0xac6848802de6,0x8c435e54acc0,0x1e54418402cc1,0x20f098e01a045,0xaf2190c02c30,0x104581e54b20d,0x1f03102500d02,0x6e3844a824c0,0x95b44a41dc4,0xe508264b607],[]),
(0x3e0198032601182304a91384dc01a9,[0x1ac4248b09540,0xa44320f580cd,0x1ac2190552c20,0x18d5a8a4020c9,0x18579026581a8],[0x4e90194222cae6b20343c3444825,0x3a0d7a50b518e51048303005c4831,0x3a0d798a8391231056a0303044c04]),
(0x3e0198032601182284c98314dc01a9,[0x1847990512da0,0x10f584853b200,0x8c435e54acc0,0xc1039f06946a,0x1ca0052768866,0x1c35082638209,0x1c3118ea82420,0x620414e7a4c7,0x1404b06269ccb],[]),
(0x3981842302c8c1182610b84163ade0,[0x18413da9584e0,0x440b6095bc0c,0x226ad84025e3,0x18b688e4181e1,0x8c12d2f684e0],[]),
(0x3e01982320c1602a070832371190f8,[0x1025bc610360c,0x226190f02e0d,0xa43b9f0500c9,0x225b5ec1a0c0,0x1ab6244850460,0x2858de26b209,0xae2412702866,0x225bc680360c,0x12a3b963015a4,0x1686344103c69,0x1ab4306908142,0x1c53901050cc9],[0x62241613a12653dc56342040455,0x4e90194222cae1c1ed6203440615]),
(0x3e01888323010c298469c2c476401e,[0x885bca363600,0x22741472a5e0,0x2251ccf4820e,0xe272a01495e0,0x1681b5842bc09,0x836190f02e0d],[]),
(0x3e01882320c1602a070872371190f8,[0x10b1306d0812f,0x226190f6ae00,0xe5741441a5e0,0x1025bc610360c,0x8571cd0481ea,0x1ab6242850860,0x2858de24b20d,0x4158de80320d,0x80539e64b207,0x1ab4052c10143,0x857aa06385cb],[0x15445c0c861dae025e110c4104411,0x1ed8090461d462ac234b82c84449,0x1ed8110161d46588654b82b04451,0x10c4c0865156e69de31043404611]),
(0x3807c40098c451301c1846330c50f8,[0x417acca19da0,0x41321e76a860,0x12e1c18502c88,0x164039e56292d,0xc7101ea4060d,0x16c70da049045,0x1251ae0f6008e,0x12e2c18322d00],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_23 : OK 16 L17 (d16_0_23.map (fun x => x.1)) := bat_ok (by decide) d16_0_23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_24 : List (ℕ × List ℕ × List ℕ) := [
(0x3819c40083c54101927900fc07fc00,[0x43235e101548,0x440a1e36a8a0,0x6413daa00565,0x646856a401e2,0x647a822595a7,0x64289880a5af,0x1c9394105990c,0xc74c16f0314e],[0x5e57104b80183519074b41544055,0x5437088062e05799074b41544115]),
(0x38c1c4209e040d0c13180540619cf8,[0x1a75186b28184,0x14732cad0106f,0xa75106d78106,0xe6235ea01568,0x862bd0053527,0xe6235ea61568,0x18e58d2068901,0x414c18e02c6f],[0x5437088062cc83a5b02bc1541605]),
(0x3861898320c831202198340e060cde,[0xa623989501a3,0xc55380722da3,0x64540ce79520,0xa67348938d80,0x225a0ef6020d],[0x6222e0f731a13a9254182040915]),
(0x3b019c0313008c09c20234c389f01e,[0xec22d4d78103,0x64541872b5e0,0x6463d470360b,0x413260e580a8,0xec1a1eb690ca,0x1c9409400b4a6,0xcb400223a5ec,0x643c1aa7b0a0,0x6c3b4cb53d24],[0x41012dcf2198768d2a2a02080d05,0x38644a1f05a8ec3044d0143f41405,0x18830a9803a169715a283c2c41415,0x38644a1f05a8ec3044d0143f01445,0x40f221d0119276b0ab1a81b01505]),
(0x38c1870386041883301e0110cc45a9,[0x18b534012bce4,0x18b69025329e0,0xaa5848f0320d,0x1855902d0290f,0x14f0c18502c83,0x144780ac82da2],[]),
(0x3861918343010c41c808373980331e,[0xc53b98a081a2,0x64624ef52e0d,0xa613968081a7,0x12463d401b60b,0x644b20a580ed],[]),
(0x3861898210c93106680830cf800cde,[0xc5238ea58d20,0x8a38ca6801cf,0x48604097b60b,0x18243d215b4e0],[]),
(0x3861918343030041c8083f0181b31e,[0x6463d490360b,0xa6734ea10181,0x2242e0f28126,0x222ac0d33928],[0x35ea731604c10730c4520420c1415]),
(0x38c1870386041883303e0180cc45a9,[0x1ac2214502c26,0x1ea22e022806c,0x14f5906260205,0x69140ee0182f,0x1c7325a810023,0x1855340123d0b,0x184594cd7810a,0xee49828181a2,0x12370830301e7,0x8a5944f6820c],[0x41ee6b16a4a0e6290620804380a45,0x3a057a5036916a11c013302b41205,0x3a057a5026816a19c8c3042c81245,0x3a0d7a9693b022200682983301605,0x3a027a5046816a29c2c30c2b03205,0x11ed80d092b80111d6a3302b44841,0x1ed809092b88c19d6a3042c84845,0x3a0d7ad4849cc5104830300544891,0xca20114b0ba076b12833c39848c1,0x1ed811091382c29d6a30c2b04941,0x622416c7b4272a1493382044981,0x31e78256a6b868200222983304c41,0x38012ad4410d286b20733c3989205,0x1de98214b6b883104c50300549211,0x348f1b170101492a027338204b201])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_24 : OK 16 L17 (d16_0_24.map (fun x => x.1)) := bat_ok (by decide) d16_0_24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c16_0 : OK 16 L17 (d16_0_0.map (fun x => x.1) ++ (d16_0_1.map (fun x => x.1) ++ (d16_0_2.map (fun x => x.1) ++ (d16_0_3.map (fun x => x.1) ++ (d16_0_4.map (fun x => x.1) ++ (d16_0_5.map (fun x => x.1) ++ (d16_0_6.map (fun x => x.1) ++ (d16_0_7.map (fun x => x.1) ++ (d16_0_8.map (fun x => x.1) ++ (d16_0_9.map (fun x => x.1) ++ (d16_0_10.map (fun x => x.1) ++ (d16_0_11.map (fun x => x.1) ++ (d16_0_12.map (fun x => x.1) ++ (d16_0_13.map (fun x => x.1) ++ (d16_0_14.map (fun x => x.1) ++ (d16_0_15.map (fun x => x.1) ++ (d16_0_16.map (fun x => x.1) ++ (d16_0_17.map (fun x => x.1) ++ (d16_0_18.map (fun x => x.1) ++ (d16_0_19.map (fun x => x.1) ++ (d16_0_20.map (fun x => x.1) ++ (d16_0_21.map (fun x => x.1) ++ (d16_0_22.map (fun x => x.1) ++ (d16_0_23.map (fun x => x.1) ++ (d16_0_24.map (fun x => x.1)))))))))))))))))))))))))) :=
  (ok_append b16_0_0 (ok_append b16_0_1 (ok_append b16_0_2 (ok_append b16_0_3 (ok_append b16_0_4 (ok_append b16_0_5 (ok_append b16_0_6 (ok_append b16_0_7 (ok_append b16_0_8 (ok_append b16_0_9 (ok_append b16_0_10 (ok_append b16_0_11 (ok_append b16_0_12 (ok_append b16_0_13 (ok_append b16_0_14 (ok_append b16_0_15 (ok_append b16_0_16 (ok_append b16_0_17 (ok_append b16_0_18 (ok_append b16_0_19 (ok_append b16_0_20 (ok_append b16_0_21 (ok_append b16_0_22 (ok_append b16_0_23 b16_0_24))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1.H3 :=
  ⟨c15_1, c16_0⟩

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1.H3 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3.leaf
